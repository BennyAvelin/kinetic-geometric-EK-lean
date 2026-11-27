/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemLocalMomentNegativeNorm
public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity
public import GeometricKineticEK.Helper.Wells.BcPropNecas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Local moment oscillation estimate

The fixed momentum moment has bounded negative position derivative, and the cube Nečas estimate
controls its oscillation. Combining this with the velocity fluctuation gives the local moment bound
for Lemma (lem:local-moment). -/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal
set_option linter.style.haveILetI false

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

private theorem localMomentCompactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure : closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem localMomentFinitePositionCube {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) (localMomentCompactPositionCubeClosure c r).measure_lt_top
  exact subset_closure

private theorem localMomentPhaseProductMeasurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem localMomentH01MemLp {d : ℕ} {Q : Set (GKEK.Pos d)}
    (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ)
    (h : GKEK.Internal.Wells.HasH01Closure Q W DW) :
    MemLp W 2 (volume.restrict Q) ∧ ∀ i j, MemLp (DW i j) 2 (volume.restrict Q) := by
  classical
  rcases h with ⟨ψ, hψ, hψW, hψDW⟩
  let μ : Measure (GKEK.Pos d) := volume.restrict Q
  have hWcoord (i : Fin d) : MemLp (fun x => W x i) 2 μ := by
    obtain ⟨n, hn⟩ := (hψW i).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have hdiff : MemLp (fun x => ψ n i x - W x i) 2 μ := by
      change eLpNorm (fun x => ψ n i x - W x i) 2 μ < ⊤
      simpa [μ] using (lt_trans hn (by norm_num : (1 : ℝ≥0∞) < ⊤))
    have hψmem : MemLp (ψ n i) 2 μ :=
      ((hψ n i).1.continuous.memLp_of_hasCompactSupport (hψ n i).2.1).mono_measure
        Measure.restrict_le_self
    have hsub := hψmem.sub hdiff
    have hresult : MemLp (fun x => (W x).ofLp i) 2 μ := by
      convert hsub using 1
      funext x
      change (W x).ofLp i = ψ n i x - (ψ n i x - (W x).ofLp i)
      ring
    exact hresult
  have hDWcoord (i j : Fin d) : MemLp (DW i j) 2 μ := by
    obtain ⟨n, hn⟩ := (hψDW i j).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1)) |>.exists
    have hdiff : MemLp
        (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x) 2 μ := by
      change eLpNorm
        (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x) 2 μ < ⊤
      simpa [μ] using (lt_trans hn (by norm_num : (1 : ℝ≥0∞) < ⊤))
    have hderiv_smooth : ContDiff ℝ ∞
        (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1)) := by
      exact ((contDiff_succ_iff_fderiv_apply (f := ψ n i) (n := ∞)).mp (hψ n i).1).2.2 _
    have hderiv_compact : HasCompactSupport
        (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1)) :=
      (hψ n i).2.1.fderiv_apply ℝ (EuclideanSpace.single j 1)
    have hderivmem : MemLp
        (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1)) 2 μ :=
      (hderiv_smooth.continuous.memLp_of_hasCompactSupport hderiv_compact).mono_measure
        Measure.restrict_le_self
    have hsub := hderivmem.sub hdiff
    have hresult : MemLp (DW i j) 2 μ := by
      convert hsub using 1
      funext x
      change DW i j x = fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) -
        (fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x)
      ring
    exact hresult
  have hWmem : MemLp W 2 μ := by
    rw [MeasureTheory.memLp_piLp_iff]
    intro i
    exact hWcoord i
  exact ⟨hWmem, hDWcoord⟩


private theorem localMomentIntegrableFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have htailInt := ih htail
      have hsum := (hf a (by simp [ha])).add htailInt
      convert hsum using 1
      ext x
      simp [Finset.sum_insert, ha]

private theorem localMomentIntegralFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have htailInt := localMomentIntegrableFinsetSum s f htail
      calc
        ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
            ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
              congr 1
              funext x
              simp [Finset.sum_insert, ha]
        _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
          integral_add (hf a (by simp [ha])) htailInt
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem localMomentPhaseCubeProductMeasurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    MeasurePreserving (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let g : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d := fun x => (x.q, x.p)
  have hg : MeasurePreserving g (volume : Measure (GKEK.Phase d))
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    change MeasurePreserving (WithLp.ofLp : WithLp 2 (GKEK.Pos d × GKEK.Pos d) →
      GKEK.Pos d × GKEK.Pos d) volume volume
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hpre : g ⁻¹' (Qq ×ˢ Qp) = GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p := by
    ext x
    simp [g, Qq, Qp, GKEK.Internal.Wells.phaseProductCube]
  have hQq : MeasurableSet Qq := by simp only [Qq]; measurability
  have hQp : MeasurableSet Qp := by simp only [Qp]; measurability
  have hrestrict := hg.restrict_preimage (hQq.prod hQp)
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [g, hpre, ← hprod] using hrestrict


private theorem localMomentTestBounds {d : ℕ} (hd : 0 < d) (c : GKEK.Pos d)
    (ell : ℝ) (hell : 0 < ell) (Q : Set (GKEK.Pos d))
    (hQ : Q = {q | ∀ i : Fin d, |q i - c i| < ell / 2})
    (a : GKEK.Pos d → ℝ) (ha : MemLp a 2 (volume.restrict Q))
    (Cneg S : ℝ) (hCS : 0 ≤ Cneg * S)
    (hnegative : ∀ (W : GKEK.Pos d → GKEK.Pos d)
        (DW : Fin d → Fin d → GKEK.Pos d → ℝ),
        GKEK.Internal.Wells.HasH01Closure Q W DW →
        |∑ j : Fin d, ∫ q in Q, a q * DW j j q ∂volume| ≤
          Cneg * S * (eLpNorm
            (fun q => Real.sqrt ((∑ i : Fin d, (W q i)^2) +
              ∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2))
            2 (volume.restrict Q)).toReal) :
    ∀ (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ),
      GKEK.Internal.Wells.HasH01Closure Q W DW →
      |∫ q in Q, a q * (∑ i : Fin d, DW i i q) ∂volume| ≤
        Real.sqrt 2 * Cneg * S *
          Real.sqrt ((eLpNorm (fun q => ‖W q‖) 2 (volume.restrict Q)).toReal ^ 2 +
            (eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2))
              2 (volume.restrict Q)).toReal ^ 2) ∧
      |∫ q in Q, a q * (∑ i : Fin d, DW i i q) ∂volume| ≤
        (ell + 1) * Cneg * S *
          (eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2))
            2 (volume.restrict Q)).toReal := by
  intro W DW hclosure
  let μ : Measure (GKEK.Pos d) := volume.restrict Q
  let DM : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
    WithLp.toLp 2 (fun ij : Fin d × Fin d => DW ij.1 ij.2 q)
  have hWmem : MemLp W 2 μ := (localMomentH01MemLp W DW hclosure).1
  have hDWmem : ∀ i j, MemLp (DW i j) 2 μ := (localMomentH01MemLp W DW hclosure).2
  have hDMmem : MemLp DM 2 μ := by
    rw [MeasureTheory.memLp_piLp_iff]
    intro ij
    simpa [DM] using hDWmem ij.1 ij.2
  let wNorm : GKEK.Pos d → ℝ := fun q => ‖W q‖
  let dNorm : GKEK.Pos d → ℝ := fun q =>
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2)
  let xNorm : GKEK.Pos d → ℝ := fun q => Real.sqrt (wNorm q ^ 2 + dNorm q ^ 2)
  have hdNormEq : (fun q => ‖DM q‖) = dNorm := by
    funext q
    simp [dNorm, DM, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
      ← Finset.univ_product_univ, Finset.sum_product]
  have hdNormMem : MemLp dNorm 2 μ := by
    rw [← hdNormEq]
    exact hDMmem.norm
  have hwNormMem : MemLp wNorm 2 μ := by
    exact hWmem.norm
  have hxNormEq : xNorm = fun q => Real.sqrt
      ((∑ i : Fin d, (W q i)^2) + ∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2) := by
    funext q
    dsimp [xNorm, wNorm, dNorm]
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2 := by
      apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      exact sq_nonneg _
    rw [Real.sq_sqrt hsum]
    simp only [Real.norm_eq_abs, sq_abs]
  have hxNormAesm : AEStronglyMeasurable xNorm μ := by
    have hw : AEStronglyMeasurable wNorm μ := hwNormMem.aestronglyMeasurable
    have hdN : AEStronglyMeasurable dNorm μ := hdNormMem.aestronglyMeasurable
    dsimp [xNorm]
    fun_prop
  have hxPoint (q : GKEK.Pos d) : xNorm q ≤ wNorm q + dNorm q := by
    apply (Real.sqrt_le_iff).2
    refine ⟨add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    dsimp [xNorm, wNorm, dNorm]
    nlinarith [mul_nonneg (norm_nonneg (W q))
      (Real.sqrt_nonneg (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2))]
  have hxMono : eLpNorm xNorm 2 μ ≤ eLpNorm (fun q => wNorm q + dNorm q) 2 μ := by
    apply eLpNorm_mono_real hxNormAesm
    intro q
    change ‖Real.sqrt (wNorm q ^ 2 + dNorm q ^ 2)‖ ≤ wNorm q + dNorm q
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hxPoint q
  have hsumNorm : eLpNorm (fun q => wNorm q + dNorm q) 2 μ ≤
      eLpNorm wNorm 2 μ + eLpNorm dNorm 2 μ :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hwTop : eLpNorm wNorm 2 μ < ⊤ := hwNormMem.eLpNorm_lt_top
  have hdTop : eLpNorm dNorm 2 μ < ⊤ := hdNormMem.eLpNorm_lt_top
  have hsumTop : eLpNorm wNorm 2 μ + eLpNorm dNorm 2 μ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hwTop, hdTop⟩
  have haddTop : eLpNorm (fun q => wNorm q + dNorm q) 2 μ < ⊤ :=
    lt_of_le_of_lt hsumNorm hsumTop
  have hxReal : (eLpNorm xNorm 2 μ).toReal ≤
      (eLpNorm wNorm 2 μ).toReal + (eLpNorm dNorm 2 μ).toReal := by
    calc
      _ ≤ (eLpNorm (fun q => wNorm q + dNorm q) 2 μ).toReal :=
        ENNReal.toReal_mono (ne_of_lt haddTop) hxMono
      _ ≤ (eLpNorm wNorm 2 μ + eLpNorm dNorm 2 μ).toReal :=
        ENNReal.toReal_mono (ne_of_lt hsumTop) hsumNorm
      _ = _ := ENNReal.toReal_add (ne_of_lt hwTop) (ne_of_lt hdTop)
  have hzero := GKEK.Internal.Wells.bc_zero_trace_poincare hd c ell hell Q hQ W DW hclosure
  have hzero' : eLpNorm wNorm 2 μ ≤ ENNReal.ofReal ell * eLpNorm dNorm 2 μ := by
    rw [← eLpNorm_norm W hWmem.aestronglyMeasurable] at hzero
    simpa [wNorm, dNorm, μ] using hzero
  have hzeroTop : ENNReal.ofReal ell * eLpNorm dNorm 2 μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdTop
  have hzeroReal := ENNReal.toReal_mono (ne_of_lt hzeroTop) hzero'
  rw [ENNReal.toReal_ofReal_mul ell _ (le_of_lt hell)] at hzeroReal
  have hwRealNonneg : 0 ≤ (eLpNorm wNorm 2 μ).toReal := by positivity
  have hdRealNonneg : 0 ≤ (eLpNorm dNorm 2 μ).toReal := by positivity
  have hxLeD : (eLpNorm xNorm 2 μ).toReal ≤ (ell + 1) * (eLpNorm dNorm 2 μ).toReal := by
    calc
      _ ≤ (eLpNorm wNorm 2 μ).toReal + (eLpNorm dNorm 2 μ).toReal := hxReal
      _ ≤ ell * (eLpNorm dNorm 2 μ).toReal + (eLpNorm dNorm 2 μ).toReal := by
        linarith [hzeroReal]
      _ = (ell + 1) * (eLpNorm dNorm 2 μ).toReal := by ring
  have hrootIneq : (eLpNorm wNorm 2 μ).toReal + (eLpNorm dNorm 2 μ).toReal ≤
      Real.sqrt 2 * Real.sqrt
        ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) := by
    have hsqrt2 : (Real.sqrt 2)^2 = 2 := by norm_num [Real.sq_sqrt]
    have hsquareSum : (eLpNorm wNorm 2 μ).toReal ^ 2 +
        (eLpNorm dNorm 2 μ).toReal ^ 2 ≥ 0 := by positivity
    have hsqrt : Real.sqrt
        ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2)^2 =
          (eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2 := by
      rw [Real.sq_sqrt hsquareSum]
    have hRhsSq : (Real.sqrt 2 * Real.sqrt
        ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2)) ^ 2 =
        2 * ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) := by
      rw [mul_pow, hsqrt2, hsqrt]
    have hsumSq : ((eLpNorm wNorm 2 μ).toReal +
        (eLpNorm dNorm 2 μ).toReal) ^ 2 ≤
        2 * ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) := by
      nlinarith [sq_nonneg ((eLpNorm wNorm 2 μ).toReal - (eLpNorm dNorm 2 μ).toReal)]
    have hleftNonneg : 0 ≤ (eLpNorm wNorm 2 μ).toReal + (eLpNorm dNorm 2 μ).toReal :=
      add_nonneg (ENNReal.toReal_nonneg) (ENNReal.toReal_nonneg)
    have hrightNonneg : 0 ≤ Real.sqrt 2 * Real.sqrt
        ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hneg := hnegative W DW hclosure
  have htraceTerm (j : Fin d) : Integrable (fun q => a q * DW j j q) μ :=
    ha.integrable_mul (hDWmem j j)
  have htraceInt :
      (∑ j : Fin d, ∫ q in Q, a q * DW j j q ∂volume) =
        ∫ q in Q, a q * (∑ j : Fin d, DW j j q) ∂volume := by
    change (∑ j : Fin d, ∫ q, a q * DW j j q ∂μ) =
      ∫ q, a q * (∑ j : Fin d, DW j j q) ∂μ
    have hsum := localMomentIntegralFinsetSum (Finset.univ : Finset (Fin d))
      (fun j q => a q * DW j j q) (by intro j hj; exact htraceTerm j)
    have hsum' :
        ∫ q, (∑ j : Fin d, a q * DW j j q) ∂μ =
          ∑ j : Fin d, ∫ q, a q * DW j j q ∂μ := by
      simpa using hsum
    rw [← hsum']
    congr 1
    funext q
    simp [Finset.mul_sum]
  have hPairFull :
      |∫ q in Q, a q * (∑ i : Fin d, DW i i q) ∂volume| ≤
        Real.sqrt 2 * Cneg * S * Real.sqrt
          ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) := by
    calc
      _ = |∑ j : Fin d, ∫ q in Q, a q * DW j j q ∂volume| := by rw [htraceInt]
      _ ≤ Cneg * S * (eLpNorm xNorm 2 μ).toReal := by
        simpa [hxNormEq] using hneg
      _ ≤ Real.sqrt 2 * Cneg * S * Real.sqrt
          ((eLpNorm wNorm 2 μ).toReal ^ 2 + (eLpNorm dNorm 2 μ).toReal ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hrootIneq hCS
        nlinarith [hmul]
  have hPairGrad :
      |∫ q in Q, a q * (∑ i : Fin d, DW i i q) ∂volume| ≤
        (ell + 1) * Cneg * S * (eLpNorm dNorm 2 μ).toReal := by
    calc
      _ = |∑ j : Fin d, ∫ q in Q, a q * DW j j q ∂volume| := by rw [htraceInt]
      _ ≤ Cneg * S * (eLpNorm xNorm 2 μ).toReal := by
        simpa [hxNormEq] using hneg
      _ ≤ (ell + 1) * Cneg * S * (eLpNorm dNorm 2 μ).toReal := by
        have hmul := mul_le_mul_of_nonneg_left hxLeD hCS
        nlinarith [hmul]
  exact ⟨hPairFull, hPairGrad⟩

private theorem localMomentIntegralOfTsupportSubset {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α]
    {Q : Set α} {f : α → ℝ} {μ : Measure α}
    (hQ : MeasurableSet Q) (hsupport : tsupport f ⊆ Q) :
    ∫ x in Q, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hQ]
  have hindicator : Q.indicator f = f := by
    funext x
    by_cases hx : x ∈ Q
    · simp [hx]
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hsupport (subset_tsupport f (Function.mem_support.mpr hne)))
      simp [hx, hfx]
  rw [hindicator]

set_option linter.unusedVariables false in
set_option maxHeartbeats 800000 in
-- The frozen target has several nested `let` binders; composing the two distributional estimates
-- and the product-measure norm identity exceeds 400000 heartbeats in Lean 4.36. This local budget
-- is confined to the single export proof. Some hypotheses are consumed only inside proof-irrelevant
-- propositions, so the unused-variable linter cannot see those references in the proof term.
/-- The local moment oscillation estimate, Lemma (lem:local-moment). -/
theorem local_moment {d : ℕ} (hd : 0 < d) (x₀ : GKEK.Phase d)
    (r_q r_p γ Ubound : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p) (hγ : 0 < γ)
    (hUbound : 0 ≤ Ubound) :
    let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
    let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
    ∃ C_Q : ℝ, 0 ≤ C_Q ∧
      ∀ (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
        (hUgrad : ∀ᵐ q ∂(volume.restrict Qq), ‖gradient U q‖ ≤ Ubound)
        (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1)
        (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
        (r : GKEK.Phase d → ℝ),
        MemLp u 2 (volume.restrict Q) → MemLp G 2 (volume.restrict Q) →
        GKEK.HasWeakMomentumGradientOn Q u G → MemLp r 2 (volume.restrict Q) →
        GKEK.WeakNegativeGeneratorEquationOn .forward Q U γ ε u r →
        ∃ c : ℝ,
          (eLpNorm (fun x => u x - c) 2 (volume.restrict Q)).toReal ≤
            C_Q * ((eLpNorm G 2 (volume.restrict Q)).toReal +
              (eLpNorm r 2 (volume.restrict Q)).toReal) := by
  classical
  letI instWellsLocalMomentFactTwoLe : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI instWellsLocalMomentFactTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μQ : Measure (GKEK.Phase d) := volume.restrict Q
  haveI instWellsLocalMomentFinitePositionCube : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact localMomentFinitePositionCube x₀.q r_q
  haveI instWellsLocalMomentFiniteMomentumCube : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact localMomentFinitePositionCube x₀.p r_p
  let ell : ℝ := 2 * r_q
  have hell : 0 < ell := by dsimp [ell]; linarith
  let b : ContDiffBump (0 : GKEK.Pos d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let θ : GKEK.Pos d → ℝ := b.normed volume
  have hθsmooth : ContDiff ℝ ∞ θ := by
    exact ContDiffBump.contDiff_normed b
  have hθcompact : HasCompactSupport θ := ContDiffBump.hasCompactSupport_normed b
  have hθsupport : tsupport θ ⊆ Metric.ball 0 1 := by
    rw [show θ = b.normed volume by rfl, ContDiffBump.tsupport_normed_eq]
    exact Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)
  have hθunit : ∫ x, θ x ∂volume = 1 := ContDiffBump.integral_normed b
  obtain ⟨ζ, hζsmooth, hζsupport, hζglobal, Cneg, hCneg, hNeg⟩ :=
    local_moment_negative_norm hd γ hγ x₀ r_q r_p hrq hrp Ubound hUbound
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (localMomentCompactPositionCubeClosure x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport ζ)
    exact hζsupport.trans subset_closure
  have hζint : ∫ p in Qp, ζ p ∂volume = 1 := by
    calc
      ∫ p in Qp, ζ p ∂volume = ∫ p, ζ p ∂volume :=
        localMomentIntegralOfTsupportSubset (by dsimp [Qp]; measurability)
          hζsupport
      _ = 1 := hζglobal
  obtain ⟨Cvel, hCvel, hVel⟩ :=
    local_moment_velocity x₀ r_q r_p hrq hrp ζ hζsmooth hζsupport hζint
  let hnecas := bc_necas_inequality (by omega : 1 ≤ d) θ hθsmooth hθcompact hθsupport hθunit
  let ψ : GKEK.Pos d → ℝ := GKEK.Internal.Wells.bogovskiiUnitProfile θ
  let A : ℝ := GKEK.Internal.Wells.bogovskiiA ψ
  let C₂ : ℝ := GKEK.Internal.Wells.bogovskiiC2 ψ
  let Cpos : ℝ := Real.sqrt (C₂ ^ 2 + (A * ell) ^ 2) * (Real.sqrt 2 * Cneg)
  let P : ℝ := (eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp).toReal
  let C_Q : ℝ := Cvel + P * Cpos
  have hPnonneg : 0 ≤ P := by positivity
  have hCposNonneg : 0 ≤ Cpos := by
    dsimp [Cpos]
    positivity
  have hC_Q : 0 ≤ C_Q := by
    dsimp [C_Q]
    positivity
  refine ⟨C_Q, hC_Q, ?_⟩
  intro U hU_lip hUgrad ε hε hε_le u G r hu hG hWeak hr heq
  have hVelocity := hVel u G hWeak hu hG
  let a : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hgen := hNeg U hU_lip hUgrad ε hε hε_le u G hu ⟨hG, hWeak⟩ r hr heq
  have hnegative : ∀ (W : GKEK.Pos d → GKEK.Pos d)
      (DW : Fin d → Fin d → GKEK.Pos d → ℝ),
      GKEK.Internal.Wells.HasH01Closure Qq W DW →
      |∑ j : Fin d, ∫ q in Qq, a q * DW j j q ∂volume| ≤
        Cneg * ((eLpNorm G 2 μQ).toReal + (eLpNorm r 2 μQ).toReal) *
          (eLpNorm (fun q => Real.sqrt ((∑ i : Fin d, (W q i)^2) +
            ∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2)) 2 μq).toReal := by
    simpa [Qq, Qp, Q, a] using hgen
  let S : ℝ := (eLpNorm G 2 μQ).toReal + (eLpNorm r 2 μQ).toReal
  have hSnonneg : 0 ≤ S := by dsimp [S]; positivity
  have hCS : 0 ≤ Cneg * S := mul_nonneg hCneg hSnonneg
  let Qell : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < ell / 2}
  have hQell : Qq = {q | ∀ i : Fin d, |q i - x₀.q i| < ell / 2} := by
    ext q
    simp only [Qq, Set.mem_ofPred_eq]
    constructor <;> intro h i <;> simpa [ell, mul_div_cancel_left₀] using h i
  have htest := localMomentTestBounds hd x₀.q ell hell Qq hQell a hVelocity.1 Cneg S hCS
    hnegative
  have hNe := hnecas x₀.q ell hell a (by simpa only [← hQell, a] using hVelocity.1)
    (Real.sqrt 2 * Cneg * S) ((ell + 1) * Cneg * S)
    (by positivity) (by positivity)
    (by
      intro W DW hclosure
      have hclosureQ : GKEK.Internal.Wells.HasH01Closure Qq W DW := by
        simpa only [← hQell] using hclosure
      have h := (htest W DW hclosureQ).1
      simpa only [← hQell, mul_assoc, mul_left_comm, mul_comm] using h)
    (by
      intro W DW hclosure
      have hclosureQ : GKEK.Internal.Wells.HasH01Closure Qq W DW := by
        simpa only [← hQell] using hclosure
      have h := (htest W DW hclosureQ).2
      simpa only [← hQell, mul_assoc, mul_left_comm, mul_comm] using h)
  let mean : ℝ := (volume Qell).toReal⁻¹ * ∫ y in Qell, a y ∂volume
  have hposEll : (eLpNorm (fun q => a q - mean) 2 (volume.restrict Qell)).toReal ≤
      Real.sqrt (C₂ ^ 2 + (A * ell) ^ 2) * (Real.sqrt 2 * Cneg * S) := by
    dsimp [mean]
    exact hNe.1
  have hpos : (eLpNorm (fun q => a q - mean) 2 μq).toReal ≤ Cpos * S := by
    simpa only [Qell, μq, ← hQell, Cpos, mul_assoc] using hposEll
  have hAmem : MemLp a 2 μq := by
    simpa [a, Qp, Q] using hVelocity.1
  have hmeanMem : MemLp (fun _ : GKEK.Pos d => mean) 2 μq := memLp_const mean
  have hameanMem : MemLp (fun q => a q - mean) 2 μq := hAmem.sub hmeanMem
  have hconstMem : MemLp (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp := memLp_const 1
  let hforward := localMomentPhaseProductMeasurePreserving x₀ r_q r_p
  let hbackward := localMomentPhaseCubeProductMeasurePreserving x₀ r_q r_p
  let lift : GKEK.Phase d → ℝ := fun x => a x.q - mean
  have hliftMem : MemLp lift 2 μQ := by
    have hprod : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => a y.1 - mean) 2 μprod := by
      simpa [μprod] using (hameanMem.comp_fst μp)
    exact hprod.comp_measurePreserving hbackward
  have hnormMap : eLpNorm lift 2 μQ =
      eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => a y.1 - mean) 2 μprod := by
    change eLpNorm lift 2 μQ = eLpNorm (lift ∘ fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk y.1 y.2) 2 μprod
    exact (eLpNorm_comp_measurePreserving hliftMem.aestronglyMeasurable hforward).symm
  have hprodNorm := TauCeti.eLpNorm_prod_smul (p := (2 : ℝ≥0∞))
    (hameanMem.aestronglyMeasurable) (hconstMem.aestronglyMeasurable)
  have hprodNorm' : eLpNorm (fun y : GKEK.Pos d × GKEK.Pos d => a y.1 - mean) 2 μprod =
      eLpNorm (fun q => a q - mean) 2 μq * eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp := by
    convert hprodNorm using 1
    · congr 1
      funext y
      simp
  have hmeanNormFinite : eLpNorm (fun q => a q - mean) 2 μq < ⊤ :=
    hameanMem.eLpNorm_lt_top
  have honeNormFinite : eLpNorm (fun _ : GKEK.Pos d => (1 : ℝ)) 2 μp < ⊤ :=
    hconstMem.eLpNorm_lt_top
  have hliftReal : (eLpNorm lift 2 μQ).toReal ≤ P *
      (eLpNorm (fun q => a q - mean) 2 μq).toReal := by
    rw [hnormMap, hprodNorm', ENNReal.toReal_mul]
    have hsubadd : (fun q : GKEK.Pos d => a q - mean) = fun q => -mean + a q := by
      funext q
      ring
    rw [hsubadd]
    dsimp [P]
    exact le_of_eq (by ring)
  have hposFinal : (eLpNorm (fun q => a q - mean) 2 μq).toReal ≤ Cpos * S := by
    exact hpos
  have hliftReal' : (eLpNorm lift 2 μQ).toReal ≤ P * Cpos * S := by
    have := mul_le_mul_of_nonneg_left hposFinal hPnonneg
    dsimp [P] at hliftReal
    nlinarith [hliftReal]
  have hvelBoundENN : eLpNorm z 2 μQ ≤ ENNReal.ofReal Cvel * eLpNorm G 2 μQ := by
    simpa [z, a, Qp, Q] using hVelocity.2
  have hzMem : MemLp z 2 μQ := by
    have haPhase : MemLp (fun x : GKEK.Phase d => a x.q) 2 μQ := by
      exact (hAmem.comp_fst μp).comp_measurePreserving hbackward
    exact hu.sub haPhase
  have hGtop : eLpNorm G 2 μQ < ⊤ := hG.eLpNorm_lt_top
  have hvelTop : ENNReal.ofReal Cvel * eLpNorm G 2 μQ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGtop
  have hvelReal : (eLpNorm z 2 μQ).toReal ≤ Cvel * (eLpNorm G 2 μQ).toReal := by
    have h := ENNReal.toReal_mono (ne_of_lt hvelTop) hvelBoundENN
    rw [ENNReal.toReal_ofReal_mul _ _ hCvel] at h
    exact h
  let total : GKEK.Phase d → ℝ := fun x => z x + lift x
  have htotal : total = fun x => u x - mean := by
    funext x
    simp [total, z, lift]
  have htotalMem : MemLp total 2 μQ := hzMem.add hliftMem
  have htriENN : eLpNorm total 2 μQ ≤ eLpNorm z 2 μQ + eLpNorm lift 2 μQ :=
    eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsumFinite : eLpNorm z 2 μQ + eLpNorm lift 2 μQ < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hzMem.eLpNorm_lt_top, hliftMem.eLpNorm_lt_top⟩
  have htriReal : (eLpNorm total 2 μQ).toReal ≤
      (eLpNorm z 2 μQ).toReal + (eLpNorm lift 2 μQ).toReal := by
    calc
      _ ≤ (eLpNorm z 2 μQ + eLpNorm lift 2 μQ).toReal :=
        ENNReal.toReal_mono (ne_of_lt hsumFinite) htriENN
      _ = _ := ENNReal.toReal_add (ne_of_lt hzMem.eLpNorm_lt_top)
        (ne_of_lt hliftMem.eLpNorm_lt_top)
  have hGleS : (eLpNorm G 2 μQ).toReal ≤ S := by
    dsimp [S]
    exact le_add_of_nonneg_right (by positivity)
  have hfinal : (eLpNorm total 2 μQ).toReal ≤ C_Q * S := by
    dsimp [C_Q] at ⊢
    have hvelS : Cvel * (eLpNorm G 2 μQ).toReal ≤ Cvel * S :=
      mul_le_mul_of_nonneg_left hGleS hCvel
    rw [htotal] at htotalMem htriENN htriReal ⊢
    dsimp [total, z, lift] at htriReal ⊢
    have hsum := add_le_add hvelReal hliftReal'
    dsimp [S] at hsum
    nlinarith [htriReal, hsum, hvelS, hPnonneg, hCposNonneg, hSnonneg]
  refine ⟨mean, ?_⟩
  simpa [Q, μQ, htotal] using hfinal

end GKEK.Internal.Wells
