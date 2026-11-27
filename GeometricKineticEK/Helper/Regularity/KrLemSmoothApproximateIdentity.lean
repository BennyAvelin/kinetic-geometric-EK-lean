/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqFubiniInv
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import TauCeti.MeasureTheory.Group.Convolution.Pointwise
import TauCeti.MeasureTheory.Group.Convolution.ApproximateIdentity
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! # Local kinetic group approximate identity

The approximate identity step in the proof of the defect measure and group smoothing lemma. -/

@[expose] public section

namespace GKEK.Internal.Regularity
open MeasureTheory Filter
open scoped Topology ENNReal ContDiff
private theorem qcont {d : ℕ} : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp (p := (2 : ℝ≥0∞)) x).1)
  exact continuous_fst.comp
    (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
      (GKEK.Pos d) (GKEK.Pos d)).continuous
private theorem pcont {d : ℕ} : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp (p := (2 : ℝ≥0∞)) x).2)
  exact continuous_snd.comp
    (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
      (GKEK.Pos d) (GKEK.Pos d)).continuous
private theorem mkcont {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous fun x : GKEK.Pos d × GKEK.Pos d =>
    (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ (GKEK.Pos d) (GKEK.Pos d)).symm x
  exact (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.continuous
private theorem mulcont {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1, GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) (x.1.2.p + x.2.2.p)))
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => x.1.1 + x.2.1) :=
    (continuous_fst.comp continuous_fst).add (continuous_fst.comp continuous_snd)
  refine ht.prodMk ?_
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
    exact ((qcont.comp (continuous_snd.comp continuous_fst)).add
      (qcont.comp (continuous_snd.comp continuous_snd))).add
      ((continuous_fst.comp continuous_snd).smul
        (pcont.comp (continuous_snd.comp continuous_fst)))
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) :=
    (pcont.comp (continuous_snd.comp continuous_fst)).add
      (pcont.comp (continuous_snd.comp continuous_snd))
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
      (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p, x.1.2.p + x.2.2.p))
  exact (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp (hq.prodMk hp)
private theorem invcont {d : ℕ} :
    Continuous (GKEK.kolmogorovInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  change Continuous (fun x : ℝ × GKEK.Phase d =>
    (-x.1, GKEK.Phase.mk (-x.2.q + x.1 • x.2.p) (-x.2.p)))
  have ht : Continuous (fun x : ℝ × GKEK.Phase d => -x.1) := continuous_neg.comp continuous_fst
  refine ht.prodMk ?_
  have hq : Continuous (fun x : ℝ × GKEK.Phase d => -x.2.q + x.1 • x.2.p) :=
    (qcont.comp continuous_snd).neg.add (continuous_fst.smul (pcont.comp continuous_snd))
  have hp : Continuous (fun x : ℝ × GKEK.Phase d => -x.2.p) := (pcont.comp continuous_snd).neg
  change Continuous (fun x : ℝ × GKEK.Phase d =>
    (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
      (-x.2.q + x.1 • x.2.p, -x.2.p))
  exact (WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp (hq.prodMk hp)
private instance instKrLemSmoothApproximateIdentityKolmogorovGroup (d : ℕ) :
    Group (ℝ × GKEK.Phase d) where
  one := (0, GKEK.Phase.mk 0 0)
  mul := GKEK.kolmogorovMul
  inv := GKEK.kolmogorovInv
  mul_assoc := by
    intro a b c
    change GKEK.kolmogorovMul (GKEK.kolmogorovMul a b) c =
      GKEK.kolmogorovMul a (GKEK.kolmogorovMul b c)
    ext
    · simp [GKEK.kolmogorovMul, add_assoc]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      constructor <;> module
  one_mul := by
    intro a
    change GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) a = a
    simp only [GKEK.kolmogorovMul]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rfl
  mul_one := by
    intro a
    change GKEK.kolmogorovMul a (0, GKEK.Phase.mk 0 0) = a
    simp only [GKEK.kolmogorovMul]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      rfl
  inv_mul_cancel := by
    intro a
    change GKEK.kolmogorovMul (GKEK.kolmogorovInv a) a = (0, GKEK.Phase.mk 0 0)
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    ext
    · simp
    · apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
private theorem probeGroupMul_eq {d : ℕ} (a b : ℝ × GKEK.Phase d) :
    a * b = GKEK.kolmogorovMul a b := rfl
private theorem probeGroupInv_eq {d : ℕ} (a : ℝ × GKEK.Phase d) :
    a⁻¹ = GKEK.kolmogorovInv a := rfl
private instance instKrLemSmoothApproximateIdentityTopologicalGroup (d : ℕ) :
    IsTopologicalGroup (ℝ × GKEK.Phase d) where
  continuous_mul := by
    change Continuous (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul p.1 p.2)
    exact mulcont
  continuous_inv := invcont
private instance instKrLemSmoothApproximateIdentityVolumeLeftInvariant (d : ℕ) :
    Measure.IsMulLeftInvariant (volume : Measure (ℝ × GKEK.Phase d)) := by
  refine ⟨fun a => ?_⟩
  change Measure.map (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) volume = volume
  apply Measure.ext_of_lintegral
  intro k hk
  have hmeas : Measurable (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul a z) := by
    exact mulcont.comp (continuous_const.prodMk continuous_id) |>.measurable
  rw [MeasureTheory.lintegral_map hk hmeas]
  have h := (GKEK.Internal.Regularity.fubiniInv k hk).1 (GKEK.kolmogorovInv a)
  have hinv : GKEK.kolmogorovInv (GKEK.kolmogorovInv a) = a := inv_inv a
  simpa [hinv] using h
private instance instKrLemSmoothApproximateIdentityVolumeHaar (d : ℕ) :
    Measure.IsHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  exact {}
private instance instKrLemSmoothApproximateIdentityVolumeAddHaar (d : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _
private instance instKrLemSmoothApproximateIdentityFactTwo :
    Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private def probePhaseDilationLinearMap {d : ℕ} (r : ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d :=
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  e.symm.toLinearMap.comp (g.comp e.toLinearMap)
private def probeDilationLinearMap {d : ℕ} (r : ℝ) :
    (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d) :=
  LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ)) (probePhaseDilationLinearMap r)
private theorem probePhaseDilation_apply {d : ℕ} (r : ℝ) (z : GKEK.Phase d) :
    probePhaseDilationLinearMap r z = GKEK.Phase.mk (r ^ 3 • z.q) (r • z.p) := by
  simp [probePhaseDilationLinearMap, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
private theorem probePhaseDilation_det {d : ℕ} (r : ℝ) :
    LinearMap.det (probePhaseDilationLinearMap (d := d) r) = (r ^ 3) ^ d * r ^ d := by
  let e : GKEK.Phase d ≃ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let g : (GKEK.Pos d × GKEK.Pos d) →ₗ[ℝ] (GKEK.Pos d × GKEK.Pos d) :=
    LinearMap.prodMap ((r ^ 3) • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
      (r • (1 : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d))
  have hconj :
      LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = LinearMap.det g := by
    simpa using (LinearMap.det_conj g e.symm)
  change LinearMap.det (e.symm.toLinearMap.comp (g.comp e.toLinearMap)) = _
  rw [hconj, LinearMap.det_prodMap]
  simp [LinearMap.det_smul, GKEK.Pos]
private theorem probeDilation_apply {d : ℕ} (r : ℝ) (hr : 0 < r) (z : ℝ × GKEK.Phase d) :
    probeDilationLinearMap (d := d) r z = GKEK.kineticDilation r hr z := by
  simp [probeDilationLinearMap, probePhaseDilation_apply, GKEK.kineticDilation]
private theorem probeDilation_det {d : ℕ} (r : ℝ) :
    LinearMap.det (probeDilationLinearMap (d := d) r) = r ^ (4 * d + 2) := by
  change LinearMap.det (LinearMap.prodMap ((r ^ 2) • (1 : ℝ →ₗ[ℝ] ℝ))
      (probePhaseDilationLinearMap (d := d) r)) = _
  rw [LinearMap.det_prodMap, probePhaseDilation_det (d := d)]
  simp only [LinearMap.det_ring, LinearMap.smul_apply, one_apply_eq_self, smul_eq_mul, mul_one]
  rw [← pow_mul]
  calc
    r ^ 2 * (r ^ (3 * d) * r ^ d) = r ^ 2 * r ^ (3 * d + d) := by rw [← pow_add]
    _ = r ^ (2 + (3 * d + d)) := by rw [← pow_add]
    _ = r ^ (4 * d + 2) := by congr 1; omega
private theorem probeDilation_continuous {d : ℕ} (r : ℝ) (hr : 0 < r) :
    Continuous (fun z : ℝ × GKEK.Phase d => GKEK.kineticDilation r hr z) := by
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    (r ^ 2 * z.1, GKEK.Phase.mk (r ^ 3 • z.2.q) (r • z.2.p)))
  have ht : Continuous (fun z : ℝ × GKEK.Phase d => r ^ 2 * z.1) :=
    continuous_const.mul continuous_fst
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => r ^ 3 • z.2.q) :=
    (continuous_const : Continuous fun _ : ℝ × GKEK.Phase d => r ^ 3).smul
      (qcont.comp continuous_snd)
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => r • z.2.p) :=
    (continuous_const : Continuous fun _ : ℝ × GKEK.Phase d => r).smul
      (pcont.comp continuous_snd)
  exact ht.prodMk (mkcont.comp (hq.prodMk hp))
private theorem probeDilation_scaledIntegral {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : Continuous ρ) :
    (∫ z, ρ (GKEK.kineticDilation r⁻¹ (by positivity) z) ∂volume) =
      r ^ (4 * d + 2) * ∫ z, ρ z ∂volume := by
  let f : (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d) :=
    probeDilationLinearMap (d := d) r⁻¹
  have hdet : LinearMap.det f = (r⁻¹) ^ (4 * d + 2) := probeDilation_det _
  have hdetne : LinearMap.det f ≠ 0 := by
    rw [hdet]
    exact pow_ne_zero _ (inv_ne_zero (ne_of_gt hr))
  have hco : ENNReal.ofReal |(LinearMap.det f)⁻¹| = ENNReal.ofReal (r ^ (4 * d + 2)) := by
    rw [hdet]
    have hp : ((r⁻¹) ^ (4 * d + 2))⁻¹ = r ^ (4 * d + 2) := by
      rw [← inv_pow, inv_inv]
    rw [hp, abs_of_pos (pow_pos hr _)]
  have hmap : Measure.map f volume = ENNReal.ofReal (r ^ (4 * d + 2)) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetne, hco]
  have hfaem : AEMeasurable f volume := by
    have hc : Continuous (f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
      change Continuous (fun z : ℝ × GKEK.Phase d =>
        GKEK.kineticDilation (r⁻¹) (inv_pos.mpr hr) z)
      exact probeDilation_continuous _ (inv_pos.mpr hr)
    exact hc.measurable.aemeasurable
  have hρmap : AEStronglyMeasurable ρ (Measure.map f volume) :=
    hρc.measurable.aestronglyMeasurable
  have hfun :
      (fun z => ρ (GKEK.kineticDilation r⁻¹ (by positivity) z)) = fun z => ρ (f z) := by
    funext z
    rw [← probeDilation_apply (d := d) (r := r⁻¹) (inv_pos.mpr hr)]
  rw [hfun, ← MeasureTheory.integral_map hfaem hρmap, hmap, MeasureTheory.integral_smul_measure]
  simp [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]
private noncomputable def probeKernelAt {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) : ℝ × GKEK.Phase d → ℝ := fun z =>
  Real.rpow r (-(4 * (d : ℝ) + 2)) *
    ρ (GKEK.kineticDilation r⁻¹ (by positivity) z)
private theorem probeKernelAt_continuous {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : Continuous ρ) :
    Continuous (probeKernelAt r hr ρ) := by
  exact continuous_const.mul (hρc.comp (probeDilation_continuous _ (by positivity)))
private theorem probeKernelAt_nonneg {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρnonneg : ∀ z, 0 ≤ ρ z) (z : ℝ × GKEK.Phase d) :
    0 ≤ probeKernelAt r hr ρ z :=
  mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hr _)) (hρnonneg _)
private theorem probeDilation_inv {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation r hr (GKEK.kineticDilation r⁻¹ (by positivity) z) = z ∧
      GKEK.kineticDilation r⁻¹ (by positivity) (GKEK.kineticDilation r hr z) = z := by
  have hc1 : r * r⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hr)
  have hci1 : r⁻¹ * r = 1 := inv_mul_cancel₀ (ne_of_gt hr)
  have hc2 : r ^ 2 * (r⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hr]
  have hci2 : (r⁻¹) ^ 2 * r ^ 2 = 1 := by simpa [mul_comm] using hc2
  have hc3 : r ^ 3 * (r⁻¹) ^ 3 = 1 := by field_simp [ne_of_gt hr]
  have hci3 : (r⁻¹) ^ 3 * r ^ 3 = 1 := by simpa [mul_comm] using hc3
  constructor
  · apply Prod.ext
    · change r ^ 2 * ((r⁻¹) ^ 2 * z.1) = z.1
      calc
        r ^ 2 * ((r⁻¹) ^ 2 * z.1) = (r ^ 2 * (r⁻¹) ^ 2) * z.1 := by ring
        _ = z.1 := by rw [hc2, one_mul]
    · apply WithLp.ofLp_injective 2
      change (r ^ 3 • ((r⁻¹) ^ 3 • WithLp.fst z.2),
        r • (r⁻¹ • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change r ^ 3 • ((r⁻¹) ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, hc3, one_smul]
      · change r • (r⁻¹ • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, hc1, one_smul]
  · apply Prod.ext
    · change (r⁻¹) ^ 2 * (r ^ 2 * z.1) = z.1
      calc
        (r⁻¹) ^ 2 * (r ^ 2 * z.1) = ((r⁻¹) ^ 2 * r ^ 2) * z.1 := by ring
        _ = z.1 := by rw [hci2, one_mul]
    · apply WithLp.ofLp_injective 2
      change ((r⁻¹) ^ 3 • (r ^ 3 • WithLp.fst z.2),
        r⁻¹ • (r • WithLp.snd z.2)) = z.2.ofLp
      apply Prod.ext
      · change (r⁻¹) ^ 3 • (r ^ 3 • WithLp.fst z.2) = WithLp.fst z.2
        rw [smul_smul, hci3, one_smul]
      · change r⁻¹ • (r • WithLp.snd z.2) = WithLp.snd z.2
        rw [smul_smul, hci1, one_smul]
private theorem probeKernelAt_tsupport_subset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (probeKernelAt r hr ρ) ⊆
      GKEK.kineticDilation r hr '' tsupport ρ := by
  have hsupp : Function.support (probeKernelAt r hr ρ) ⊆
      (fun z => GKEK.kineticDilation r⁻¹ (by positivity) z) ⁻¹' tsupport ρ := by
    intro z hz
    have hk : probeKernelAt r hr ρ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    have hρ : ρ (GKEK.kineticDilation r⁻¹ (by positivity) z) ≠ 0 := by
      intro hzero
      apply hk
      simp [probeKernelAt, hzero]
    exact subset_tsupport ρ (by simpa [Function.mem_support] using hρ)
  have hclosed := (isClosed_tsupport ρ).preimage
    (probeDilation_continuous r⁻¹ (by positivity))
  have hts : tsupport (probeKernelAt r hr ρ) ⊆
      (fun z => GKEK.kineticDilation r⁻¹ (by positivity) z) ⁻¹' tsupport ρ := by
    rw [tsupport]
    exact closure_minimal hsupp hclosed
  intro z hz
  have hy := hts hz
  refine ⟨GKEK.kineticDilation r⁻¹ (by positivity) z, hy, ?_⟩
  exact (probeDilation_inv r hr z).1
private theorem probeKernelAt_hasCompactSupport {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρcompact : HasCompactSupport ρ) :
    HasCompactSupport (probeKernelAt r hr ρ) := by
  change IsCompact (tsupport (probeKernelAt r hr ρ))
  refine (hρcompact.image (probeDilation_continuous r hr)).of_isClosed_subset
    (isClosed_tsupport _) (probeKernelAt_tsupport_subset r hr ρ)
private theorem probeKernelAt_integral {d : ℕ} (r : ℝ) (hr : 0 < r)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : Continuous ρ)
    (hρmass : ∫ z, ρ z ∂volume = 1) :
    ∫ z, probeKernelAt r hr ρ z ∂volume = 1 := by
  have hpow : Real.rpow r (-(4 * (d : ℝ) + 2)) = (r ^ (4 * d + 2))⁻¹ := by
    have hcast : 4 * (d : ℝ) + 2 = ((4 * d + 2 : ℕ) : ℝ) := by norm_num
    calc
      Real.rpow r (-(4 * (d : ℝ) + 2)) =
          (Real.rpow r (4 * (d : ℝ) + 2))⁻¹ :=
            Real.rpow_neg (le_of_lt hr) _
      _ = (Real.rpow r ((4 * d + 2 : ℕ) : ℝ))⁻¹ := by rw [← hcast]
      _ = (r ^ (4 * d + 2))⁻¹ := by
        exact congrArg (fun x : ℝ => x⁻¹) (Real.rpow_natCast r (4 * d + 2))
  change ∫ z, Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (by positivity) z) ∂volume = 1
  rw [integral_const_mul, probeDilation_scaledIntegral r hr ρ hρc, hρmass]
  rw [hpow]
  rw [mul_one]
  exact inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hr))
private noncomputable def probeRadius (δ : ℝ) : ℝ := if 0 < δ then δ else 1
private theorem probeRadius_pos (δ : ℝ) : 0 < probeRadius δ := by
  by_cases hδ : 0 < δ
  · simp [probeRadius, hδ]
  · simp [probeRadius, hδ]
private noncomputable def probeKernel {d : ℕ} (δ : ℝ)
    (ρ : ℝ × GKEK.Phase d → ℝ) : ℝ × GKEK.Phase d → ℝ :=
  probeKernelAt (probeRadius δ) (probeRadius_pos δ) ρ
private theorem probeRadius_tendsto :
    Tendsto probeRadius (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have hEq : probeRadius =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun δ : ℝ => δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp [probeRadius, Set.mem_Ioi.mp hδ]
  have hId : Tendsto (fun δ : ℝ => δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨hId.congr' hEq.symm, ?_⟩
  filter_upwards [] with δ
  exact Set.mem_Ioi.mpr (probeRadius_pos δ)
private theorem probeKernel_integrable {d : ℕ} (δ : ℝ)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : Continuous ρ) (hρcompact : HasCompactSupport ρ) :
    Integrable (probeKernel δ ρ) volume := by
  exact (probeKernelAt_continuous _ _ ρ hρc).integrable_of_hasCompactSupport
    (probeKernelAt_hasCompactSupport _ _ ρ hρcompact)
private theorem probeKernel_nonneg {d : ℕ} (δ : ℝ)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρnonneg : ∀ z, 0 ≤ ρ z)
    (z : ℝ × GKEK.Phase d) : 0 ≤ probeKernel δ ρ z :=
  probeKernelAt_nonneg _ _ ρ hρnonneg z
private theorem probeKernel_integral {d : ℕ} (δ : ℝ)
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρc : Continuous ρ)
    (hρmass : ∫ z, ρ z ∂volume = 1) :
    ∫ z, probeKernel δ ρ z ∂volume = 1 := by
  exact probeKernelAt_integral _ _ ρ hρc hρmass
private theorem probeKernel_tsupport_subset {d : ℕ} (δ : ℝ)
    (ρ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (probeKernel δ ρ) ⊆
      GKEK.kineticDilation (probeRadius δ) (probeRadius_pos δ) '' tsupport ρ :=
  probeKernelAt_tsupport_subset _ _ ρ
private def probeDilationExt {d : ℕ} : ℝ × (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d :=
  fun rz => (rz.1 ^ 2 * rz.2.1,
    GKEK.Phase.mk (rz.1 ^ 3 • rz.2.2.q) (rz.1 • rz.2.2.p))
private theorem probeDilationExt_continuous {d : ℕ} :
    Continuous (probeDilationExt (d := d)) := by
  change Continuous (fun rz : ℝ × (ℝ × GKEK.Phase d) =>
    (rz.1 ^ 2 * rz.2.1, GKEK.Phase.mk (rz.1 ^ 3 • rz.2.2.q) (rz.1 • rz.2.2.p)))
  have ht : Continuous (fun rz : ℝ × (ℝ × GKEK.Phase d) => rz.1 ^ 2 * rz.2.1) :=
    (continuous_fst.pow 2).mul (continuous_fst.comp continuous_snd)
  have hq : Continuous (fun rz : ℝ × (ℝ × GKEK.Phase d) => rz.1 ^ 3 • rz.2.2.q) :=
    (continuous_fst.pow 3).smul (qcont.comp (continuous_snd.comp continuous_snd))
  have hp : Continuous (fun rz : ℝ × (ℝ × GKEK.Phase d) => rz.1 • rz.2.2.p) :=
    continuous_fst.smul (pcont.comp (continuous_snd.comp continuous_snd))
  exact ht.prodMk (mkcont.comp (hq.prodMk hp))
private theorem probeDilationExt_eq {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    probeDilationExt (r, z) = GKEK.kineticDilation r hr z := by
  simp [probeDilationExt, GKEK.kineticDilation]
private def probeLeftMapExt {d : ℕ} :
    (ℝ × (ℝ × GKEK.Phase d)) × (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d :=
  fun rz => GKEK.kolmogorovMul (GKEK.kolmogorovInv (probeDilationExt rz.1)) rz.2
private theorem probeLeftMapExt_continuous {d : ℕ} :
    Continuous (probeLeftMapExt (d := d)) := by
  change Continuous (fun rz : (ℝ × (ℝ × GKEK.Phase d)) × (ℝ × GKEK.Phase d) =>
    GKEK.kolmogorovMul (GKEK.kolmogorovInv (probeDilationExt rz.1)) rz.2)
  exact mulcont.comp
    ((invcont.comp (probeDilationExt_continuous.comp continuous_fst)).prodMk continuous_snd)
private theorem probeDilation_uniform_ball {d : ℕ} (S : Set (ℝ × GKEK.Phase d))
    (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0),
      ∀ w ∈ S, dist (probeDilationExt (r, w)) (1 : ℝ × GKEK.Phase d) < ε := by
  let D : Set (ℝ × (ℝ × GKEK.Phase d)) := Set.Icc 0 1 ×ˢ S
  have hD : IsCompact D := isCompact_Icc.prod hS
  have hu := hD.uniformContinuousOn_of_continuous probeDilationExt_continuous.continuousOn
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hev : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < min η 1 := by
    have hnhds : Set.Iio (min η 1) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (lt_min hη zero_lt_one)
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds hnhds
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  intro w hw
  have hxy : (r, w) ∈ D := ⟨⟨le_of_lt hpos, le_of_lt (lt_min_iff.mp hr).2⟩, hw⟩
  have hz : (0, w) ∈ D := ⟨⟨le_rfl, zero_le_one⟩, hw⟩
  have hdist : dist (r, w) (0, w) < η := by
    calc
      dist (r, w) (0, w) = dist r 0 := dist_prod_same_right
      _ = |r - 0| := Real.dist_eq r 0
      _ = r := by rw [sub_zero, abs_of_pos hpos]
      _ < η := (lt_min_iff.mp hr).1
  have h := hmod (r, w) hxy (0, w) hz hdist
  have hzero : probeDilationExt (0, w) = (0, GKEK.Phase.mk 0 0) := by
    simp [probeDilationExt, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hone : (0, GKEK.Phase.mk 0 0) = (1 : ℝ × GKEK.Phase d) := rfl
  rw [hzero] at h
  simpa [hone] using h
private theorem probeLeftMap_uniform_ball {d : ℕ} (S K : Set (ℝ × GKEK.Phase d))
    (hS : IsCompact S) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0),
      ∀ w ∈ S, ∀ z ∈ K,
        dist (probeLeftMapExt ((r, w), z)) z < ε := by
  let D : Set ((ℝ × (ℝ × GKEK.Phase d)) × (ℝ × GKEK.Phase d)) :=
    (Set.Icc 0 1 ×ˢ S) ×ˢ K
  have hD : IsCompact D := (isCompact_Icc.prod hS).prod hK
  have hu := hD.uniformContinuousOn_of_continuous probeLeftMapExt_continuous.continuousOn
  obtain ⟨η, hη, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  have hev : ∀ᶠ r in nhdsWithin 0 (Set.Ioi 0), r < min η 1 := by
    have hnhds : Set.Iio (min η 1) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (lt_min hη zero_lt_one)
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds hnhds
  filter_upwards [hev, self_mem_nhdsWithin] with r hr hpos
  change 0 < r at hpos
  intro w hw z hz
  have hxy : ((r, w), z) ∈ D :=
    ⟨⟨⟨le_of_lt hpos, le_of_lt (lt_min_iff.mp hr).2⟩, hw⟩, hz⟩
  have hzero : ((0, w), z) ∈ D := ⟨⟨⟨le_rfl, zero_le_one⟩, hw⟩, hz⟩
  have hdist : dist ((r, w), z) ((0, w), z) < η := by
    calc
      dist ((r, w), z) ((0, w), z) = dist (r, w) (0, w) := dist_prod_same_right
      _ = dist r 0 := dist_prod_same_right
      _ = |r - 0| := Real.dist_eq r 0
      _ = r := by rw [sub_zero, abs_of_pos hpos]
      _ < η := (lt_min_iff.mp hr).1
  have h := hmod ((r, w), z) hxy ((0, w), z) hzero hdist
  have hzeroDilation : probeDilationExt (0, w) = (0, GKEK.Phase.mk 0 0) := by
    simp [probeDilationExt, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hzeroMap : probeLeftMapExt ((0, w), z) = z := by
    rw [probeLeftMapExt, hzeroDilation]
    change GKEK.kolmogorovMul
      (GKEK.kolmogorovInv (0, GKEK.Phase.mk 0 0)) z = z
    simp only [GKEK.kolmogorovInv, GKEK.kolmogorovMul]
    apply Prod.ext
    · simp only [neg_zero, zero_add]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        neg_zero, smul_zero, zero_add, add_zero]
  rw [hzeroMap] at h
  exact h
private theorem probeKernel_eventually_supported {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρcompact : HasCompactSupport ρ)
    {U : Set (ℝ × GKEK.Phase d)} (hU : U ∈ nhds (1 : ℝ × GKEK.Phase d)) :
    ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ y ∂volume, y ∉ U → probeKernel δ ρ y = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hsmallR := probeDilation_uniform_ball (tsupport ρ) hρcompact hε
  have hsmall := probeRadius_tendsto.eventually hsmallR
  filter_upwards [hsmall] with δ hδ
  apply ae_of_all
  intro y hyU
  by_contra hne
  have hyts : y ∈ tsupport (probeKernel δ ρ) :=
    subset_tsupport _ (by simpa [Function.mem_support] using hne)
  rcases probeKernel_tsupport_subset δ ρ hyts with ⟨w, hw, hwy⟩
  have hyball : y ∈ Metric.ball (1 : ℝ × GKEK.Phase d) ε := by
    rw [← hwy]
    simpa [probeDilationExt_eq _ (probeRadius_pos δ)] using hδ w hw
  exact hyU (hball hyball)

private theorem probeKernel_positive_eq {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (ρ : ℝ × GKEK.Phase d → ℝ) :
    probeKernel δ ρ = probeKernelAt δ hδ ρ := by
  funext z
  by_cases h : 0 < δ
  · simp [probeKernel, probeKernelAt, probeRadius, h]
  · exact (h hδ).elim

private theorem probeTargetKernel_eq {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (ρ : ℝ × GKEK.Phase d → ℝ) :
    probeKernel δ ρ = fun y =>
      Real.rpow δ (-(4 * (d : ℝ) + 2)) *
        ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y) := by
  rw [probeKernel_positive_eq δ hδ ρ]
  rfl

private theorem probeKernel_eventually_local {d : ℕ}
    (ρ : ℝ × GKEK.Phase d → ℝ) (hρcompact : HasCompactSupport ρ)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ∀ w ∈ tsupport ρ, ∀ z ∈ K,
        dist (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv
            (GKEK.kineticDilation (probeRadius δ) (probeRadius_pos δ) w)) z) z < ε := by
  have hsmallR := probeLeftMap_uniform_ball (tsupport ρ) K hρcompact hK hε
  have hsmall := probeRadius_tendsto.eventually hsmallR
  filter_upwards [hsmall] with δ hδ
  intro w hw z hz
  simpa [probeLeftMapExt, probeDilationExt_eq _ (probeRadius_pos δ)] using hδ w hw z hz


open Classical in
/-- The approximate identity step in the proof of the defect measure and group smoothing lemma, :
local convergence in `L²` of the kinetic group approximate identity. -/
theorem approximateIdentityL2 {d : ℕ}
    (U U' : Set (ℝ × GKEK.Phase d))
    (hU : IsOpen U) (hU' : IsOpen U')
    (hcompact : IsCompact (closure U'))
    (hclosure : closure U' ⊆ U)
    (h : ℝ × GKEK.Phase d → ℝ)
    (hh : ∀ K, IsCompact K → K ⊆ U → MemLp h 2 (volume.restrict K))
    (ρ : ℝ × GKEK.Phase d → ℝ)
    (hρsmooth : ContDiff ℝ (∞ : ℕ∞ω) ρ)
    (hρcompact : HasCompactSupport ρ)
    (hρnonneg : ∀ z, 0 ≤ ρ z)
    (hρmass : ∫ z, ρ z ∂volume = 1) :
    Filter.Tendsto
    (fun δ : ℝ => dite (0 < δ)
      (fun hδ => eLpNorm
          (fun z =>
            (∫ z', (if GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z ∈ U
              then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) else 0) *
                (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
                  ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) z')) ∂volume) - h z)
          2 (volume.restrict U'))
      (fun _ => 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := closure U'
  obtain ⟨η, hη, hηU⟩ := hcompact.exists_cthickening_subset_open hU hclosure
  let C : Set (ℝ × GKEK.Phase d) := Metric.cthickening η K
  have hCcompact : IsCompact C := by
    change IsCompact (Metric.cthickening η K)
    exact hcompact.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCU : C ⊆ U := hηU
  let H : ℝ × GKEK.Phase d → ℝ := C.indicator h
  have hH : MemLp H 2 volume := by
    apply (memLp_indicator_iff_restrict hCmeas.nullMeasurableSet).2
    exact hh C hCcompact hCU
  let hki : ∀ δ : ℝ, Integrable (probeKernel δ ρ) volume := fun δ =>
    probeKernel_integrable δ ρ hρsmooth.continuous hρcompact
  let k : ℝ → Lp ℝ 1 volume := fun δ => (hki δ).toL1 (probeKernel δ ρ)
  have hk_nonneg : ∀ δ, 0 ≤ k δ := by
    intro δ
    apply (Lp.coeFn_nonneg (k δ)).1
    filter_upwards [(hki δ).coeFn_toL1] with y hy
    rw [hy]
    exact probeKernel_nonneg δ ρ hρnonneg y
  have hk_integral : ∀ δ, ∫ y, (k δ : ℝ × GKEK.Phase d → ℝ) y ∂volume = 1 := by
    intro δ
    calc
      ∫ y, (k δ : ℝ × GKEK.Phase d → ℝ) y ∂volume =
          ∫ y, probeKernel δ ρ y ∂volume :=
            integral_congr_ae (hki δ).coeFn_toL1
      _ = 1 := probeKernel_integral δ ρ hρsmooth.continuous hρmass
  have hk_support : ∀ U₀ ∈ nhds (1 : ℝ × GKEK.Phase d),
      ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        ∀ᵐ y ∂volume, y ∉ U₀ → (k δ : ℝ × GKEK.Phase d → ℝ) y = 0 := by
    intro U₀ hU₀
    have hsmall := probeKernel_eventually_supported ρ hρcompact hU₀
    filter_upwards [hsmall] with δ hδ
    filter_upwards [hδ, (hki δ).coeFn_toL1] with y hzero hcoe
    intro hyU
    rw [hcoe, hzero hyU]
  have hconv : Tendsto
      (fun δ => Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d))
        2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (k δ) (hH.toLp H))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hH.toLp H)) := by
    exact Lp.tendsto_convolutionL_left hk_nonneg hk_integral hk_support _
  have hconvNorm : Tendsto
      (fun δ => eLpNorm
        ((Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d))
          2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (k δ) (hH.toLp H) :
            ℝ × GKEK.Phase d → ℝ) - H)
        2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm
      (fun δ => Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d))
        2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (k δ) (hH.toLp H)) H hH).1 hconv
  have hrep δ :
      (Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d))
        2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (k δ) (hH.toLp H) :
          ℝ × GKEK.Phase d → ℝ) =ᵐ[volume]
        fun z => ∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume := by
    have h := (hki δ).convolutionL_toLp_ae_eq
      (hp := (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)) hH
    simpa only [k, smul_eq_mul, probeGroupInv_eq, probeGroupMul_eq] using h
  have hglobal δ :
      eLpNorm
        (fun z => (∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z)
        2 volume =
      eLpNorm
        ((Lp.convolutionL (volume : Measure (ℝ × GKEK.Phase d))
          2 (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (k δ) (hH.toLp H) :
            ℝ × GKEK.Phase d → ℝ) - H)
        2 volume := by
    apply eLpNorm_congr_ae
    filter_upwards [hrep δ] with z hz
    simpa only [Pi.sub_apply] using congrArg (fun x : ℝ => x - H z) hz.symm
  have hglobalNorm : Tendsto
      (fun δ => eLpNorm
        (fun z => (∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z)
        2 volume)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    hconvNorm.congr' (Filter.Eventually.of_forall fun δ => (hglobal δ).symm)
  have hlocalEventually := probeKernel_eventually_local ρ hρcompact K hcompact hη
  have hsmallNorm δ (hδ : 0 < δ)
      (hδlocal : ∀ w ∈ tsupport ρ, ∀ z ∈ K,
        dist (GKEK.kolmogorovMul
          (GKEK.kolmogorovInv
            (GKEK.kineticDilation (probeRadius δ) (probeRadius_pos δ) w)) z) z < η) :
      eLpNorm
        (fun z =>
          (∫ y, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U
            then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) *
              (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
                ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y)) ∂volume) - h z)
        2 (volume.restrict U') ≤
      eLpNorm
        (fun z => (∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z)
        2 volume := by
    have hker : probeKernel δ ρ = fun y =>
        Real.rpow δ (-(4 * (d : ℝ) + 2)) *
          ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y) :=
      probeTargetKernel_eq δ hδ ρ
    have hpoint (z : ℝ × GKEK.Phase d) (hz : z ∈ U') :
        (∫ y, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U
          then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) *
            (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y)) ∂volume) =
        ∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume := by
      apply integral_congr_ae
      apply ae_of_all
      intro y
      change (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U
          then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) *
          (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
            ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y)) =
        probeKernel δ ρ y * H (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)
      rw [← congrFun hker y]
      by_cases hyzero : probeKernel δ ρ y = 0
      · simp [hyzero]
      · have hyts : y ∈ tsupport (probeKernel δ ρ) :=
          subset_tsupport _ (by simpa [Function.mem_support] using hyzero)
        rcases probeKernel_tsupport_subset δ ρ hyts with ⟨w, hw, hwy⟩
        have hzK : z ∈ K := subset_closure hz
        have hdist : dist
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) z < η := by
          rw [← hwy]
          simpa [probeRadius, hδ] using hδlocal w hw z hzK
        have hxthick : GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈
            Metric.thickening η K :=
          (Metric.mem_thickening_iff).2 ⟨z, hzK, hdist⟩
        have hxC : GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ C :=
          Metric.thickening_subset_cthickening_of_le (le_rfl) K hxthick
        have hxU : GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U := hCU hxC
        rw [ite_eq_left hxU]
        have hHval : H (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) =
            h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) := by
          change C.indicator h _ = _
          exact Set.indicator_of_mem hxC h
        rw [hHval]
        ring
    have hzC (z : ℝ × GKEK.Phase d) (hz : z ∈ U') : z ∈ C := by
      change z ∈ Metric.cthickening η K
      have hzK : z ∈ K := by
        change z ∈ closure U'
        exact subset_closure hz
      exact Metric.closure_subset_cthickening η K (subset_closure hzK)
    have hlocalEq :
        (fun z => (∫ y, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U
          then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) *
            (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
              ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y)) ∂volume) - h z) =ᵐ[
          volume.restrict U']
        fun z => (∫ y, probeKernel δ ρ y * H
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z := by
      filter_upwards [ae_restrict_mem hU'.measurableSet] with z hz
      rw [hpoint z hz]
      have hzH : H z = h z := by
        change C.indicator h z = h z
        exact Set.indicator_of_mem (hzC z hz) h
      rw [hzH]
    calc
      _ = eLpNorm
          (fun z => (∫ y, probeKernel δ ρ y * H
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z)
          2 (volume.restrict U') := eLpNorm_congr_ae hlocalEq
      _ ≤ eLpNorm
          (fun z => (∫ y, probeKernel δ ρ y * H
            (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) - H z)
          2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
  have htarget : Tendsto
      (fun δ : ℝ => dite (0 < δ)
        (fun hδ => eLpNorm
          (fun z =>
            (∫ y, (if GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z ∈ U
              then h (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) else 0) *
                (Real.rpow δ (-(4 * (d : ℝ) + 2)) *
                  ρ (GKEK.kineticDilation δ⁻¹ (inv_pos.mpr hδ) y)) ∂volume) - h z)
          2 (volume.restrict U'))
        (fun _ => 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hglobalNorm (.of_forall fun _ => zero_le) ?_
    filter_upwards [hlocalEventually, self_mem_nhdsWithin] with δ hδlocal hδ
    change 0 < δ at hδ
    simpa [hδ] using hsmallNorm δ hδ hδlocal
  exact htarget

end GKEK.Internal.Regularity

end
