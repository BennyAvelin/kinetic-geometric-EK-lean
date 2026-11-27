/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcLemPairBoundedApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Extension of the cube moment pairing to bounded `H₀¹` fields

The pairing extension in the extension of the moment pairing to bounded H₀¹ tests. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace GKEK.Internal.Wells

private theorem bcPairPositionCube_isOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Pos d => x i) := by
    change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {x : GKEK.Pos d | |x i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  have hset : {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i - c i| < r} := by
    ext x
    simp
  rw [hset]
  exact isOpen_iInter_of_finite hi

private def bcPairDerivative {d : ℕ} (V : GKEK.Pos d → GKEK.Pos d)
    (i j : Fin d) : GKEK.Pos d → ℝ :=
  fun x => fderiv ℝ (fun y => (V y).ofLp i) x (EuclideanSpace.single j 1)

private theorem bcPairMemLpProduct_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    Integrable (fun x => f x * g x) μ := by
  apply memLp_one_iff_integrable.mp
  exact MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hf hg

private theorem bcPairIntegrableFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have hadd : Integrable (f a + fun x => ∑ i ∈ s, f i x) μ :=
        (hf a (by simp [ha])).add (ih htail)
      have heq : (fun x => f a x + ∑ i ∈ s, f i x) =
          (fun x => ∑ i ∈ insert a s, f i x) := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [← heq]
      exact hadd

private theorem bcPairIntegralFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      calc
        ∫ x, (∑ i ∈ insert a s, f i x) ∂μ =
            ∫ x, (f a x + ∑ i ∈ s, f i x) ∂μ := by
              congr 1
              funext x
              simp [Finset.sum_insert, ha]
        _ = (∫ x, f a x ∂μ) + ∫ x, (∑ i ∈ s, f i x) ∂μ :=
          integral_add (hf a (by simp [ha])) (bcPairIntegrableFinsetSum s f htail)
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem bcPairTendstoFinsetSum {ι : Type*} (s : Finset ι)
    (f : ℕ → ι → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑ i ∈ s, f n i) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Tendsto (fun n => f n i) atTop (𝓝 (g i)) :=
        fun i hi => hf i (by simp [hi])
      simpa [Finset.sum_insert, ha] using (hf a (by simp [ha])).add (ih htail)

private theorem bcPairTendstoIntegralMul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : ℕ → α → ℝ) (fLim g : α → ℝ)
    (hf : ∀ n, MemLp (f n) (2 : ℝ≥0∞) μ)
    (hfLim : MemLp fLim (2 : ℝ≥0∞) μ)
    (hg : MemLp g (2 : ℝ≥0∞) μ)
    (hconv : Tendsto (fun n => eLpNorm (f n - fLim) (2 : ℝ≥0∞) μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, g x * f n x ∂μ) atTop
      (𝓝 (∫ x, g x * fLim x ∂μ)) := by
  let u : ℕ → Lp ℝ (2 : ℝ≥0∞) μ := fun n => (hf n).toLp (f n)
  let uLim : Lp ℝ (2 : ℝ≥0∞) μ := hfLim.toLp fLim
  have hu : Tendsto u atTop (𝓝 uLim) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf fLim hfLim).2 hconv
  have hpair : Tendsto (fun n => (u n, hg.toLp g)) atTop
      (𝓝 (uLim, hg.toLp g)) := by
    simpa only [nhds_prod_eq] using hu.prodMk (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)))
  have hinner : Tendsto (fun n => ⟪u n, hg.toLp g⟫_ℝ) atTop
      (𝓝 ⟪uLim, hg.toLp g⟫_ℝ) :=
    (continuous_inner.tendsto (uLim, hg.toLp g)).comp hpair
  have hterm (n : ℕ) : ⟪u n, hg.toLp g⟫_ℝ = ∫ x, g x * f n x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf n).coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [u, hfx, hgx, mul_comm]
  have htermLim : ⟪uLim, hg.toLp g⟫_ℝ = ∫ x, g x * fLim x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hfLim.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp [uLim, hfx, hgx, mul_comm]
  simpa only [hterm, htermLim] using hinner

private theorem bcPairInner_eq_sum {d : ℕ} (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem bcPairIndicatorEqSelfOfTsupportSubset {α : Type*} [TopologicalSpace α]
    {Q : Set α} {f : α → ℝ} (h : tsupport f ⊆ Q) : Q.indicator f = f := by
  funext x
  by_cases hx : x ∈ Q
  · simp [hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (h (subset_tsupport f (by simpa [Function.mem_support] using hne)))
    simp [hx, hfx]

/-- Extends the test-function moment identity to bounded `H₀¹` fields on a cube, with the
zero-extension approximation and support clauses. The extension of the moment pairing to bounded H₀¹
tests, sourced. -/
theorem bc_pair {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (Q : Set (GKEK.Pos d)) (hQ : Q
    = {x | ∀ i : Fin d, |x i - c i| < ℓ / 2}) (a : GKEK.Pos d → ℝ) (M : Fin d → Fin d →
    GKEK.Pos d → ℝ) (N S : GKEK.Pos d → GKEK.Pos d) (ha : MemLp a 2 (volume.restrict Q)) (hM
    : ∀ i j, MemLp (M i j) 2 (volume.restrict Q)) (hN : MemLp N 2 (volume.restrict Q)) (hS :
    MemLp S 1 (volume.restrict Q)) (hpair : ∀ φ : GKEK.Pos d → GKEK.Pos d, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ Q → ∫ x in Q, a x * (∑ j : Fin d, fderiv ℝ (fun y =>
    φ y j) x (EuclideanSpace.single j 1)) ∂volume = -∑ i : Fin d, ∑ j : Fin d, ∫ x in Q, M i
    j x * fderiv ℝ (fun y => φ y j) x (EuclideanSpace.single i 1) ∂volume - ∫ x in Q, inner
    ℝ (N x) (φ x) ∂volume + ∫ x in Q, inner ℝ (S x) (φ x) ∂volume) (W : GKEK.Pos d →
    GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ) (hW_H01 :
    GKEK.Internal.Wells.HasH01Closure Q W DW) (B : ℝ) (hB : 0 ≤ B) (hW_bound : ∀ᵐ x
    ∂(volume.restrict Q), ‖W x‖ ≤ B) : (∫ x in Q, a x * (∑ j : Fin d, DW j j x) ∂volume = -∑
    i : Fin d, ∑ j : Fin d, ∫ x in Q, M i j x * DW j i x ∂volume - ∫ x in Q, inner ℝ (N x)
    (W x) ∂volume + ∫ x in Q, inner ℝ (S x) (W x) ∂volume) ∧ ∃ Wm : ℕ → GKEK.Pos d →
    GKEK.Pos d, (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧ tsupport (Wm m) ⊆ Q ∧
    ∀ x, ‖Wm m x‖ ≤ B) ∧ (∀ i, Tendsto (fun m => eLpNorm (fun x => Q.indicator (fun y => (Wm
    m y) i) x - Q.indicator (fun y => W y i) x) 2 volume) atTop (𝓝 0)) ∧ (∀ i j, Tendsto
    (fun m => eLpNorm (fun x => fderiv ℝ (fun y => (Wm m y) i) x (EuclideanSpace.single j 1)
    - Q.indicator (DW i j) x) 2 volume) atTop (𝓝 0)) ∧ (∀ᵐ x ∂volume, Tendsto (fun m => Wm m
    x) atTop (𝓝 (Q.indicator W x))) ∧ tsupport (Q.indicator W) ⊆ closure Q ∧ (∀ i, MemLp
    (Q.indicator (fun x => W x i)) 2 volume) ∧ (∀ i j, MemLp (Q.indicator (DW i j)) 2
    volume) ∧ (∀ i j φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, (Q.indicator (fun y => W
    y i) x) * fderiv ℝ φ x (EuclideanSpace.single j 1) ∂volume = -∫ x, (Q.indicator (DW i j)
    x) * φ x ∂volume)
:= by
  classical
  have hQopen : IsOpen Q := by
    rw [hQ]
    exact bcPairPositionCube_isOpen c (ℓ / 2)
  have hQmeas : MeasurableSet Q := hQopen.measurableSet
  let μ : Measure (GKEK.Pos d) := volume.restrict Q
  obtain ⟨Wm, hsequence, hvalue, hderivative, hae, hsupp, hmemW, hmemDW, hweak⟩ :=
    bc_pair_bounded_approximation c ℓ hℓ Q hQ W DW hW_H01 B hB hW_bound
  have hWcoord (i : Fin d) : MemLp (fun x => W x i) (2 : ℝ≥0∞) μ := by
    have h := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).1 (hmemW i)
    simpa [μ] using h
  have hDWcoord (i j : Fin d) : MemLp (DW i j) (2 : ℝ≥0∞) μ := by
    have h := (memLp_indicator_iff_restrict hQmeas.nullMeasurableSet).1 (hmemDW i j)
    simpa [μ] using h
  have hNcoord (i : Fin d) : MemLp (fun x => N x i) (2 : ℝ≥0∞) μ := by
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := hN.continuousLinearMap_comp L
    simpa [L, EuclideanSpace.proj, PiLp.proj_apply, μ] using h
  have hWmSmooth (m : ℕ) (i : Fin d) :
      ContDiff ℝ ∞ (fun x => Wm m x i) := by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Wm m)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hsequence m).1
  have hWmCompact (m : ℕ) (i : Fin d) : HasCompactSupport (fun x => Wm m x i) := by
    have htsupp : tsupport (fun x => Wm m x i) ⊆ tsupport (Wm m) := by
      change tsupport ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Wm m) ⊆ tsupport (Wm m)
      exact tsupport_comp_subset (map_zero _) (Wm m)
    exact IsCompact.of_isClosed_subset (hsequence m).2.1 (isClosed_tsupport _) htsupp
  have hWmCoord (m : ℕ) (i : Fin d) :
      MemLp (fun x => Wm m x i) (2 : ℝ≥0∞) μ := by
    exact ((hWmSmooth m i).continuous.memLp_of_hasCompactSupport (hWmCompact m i))
  have hWmDerivativeCont (m : ℕ) (i j : Fin d) :
      Continuous (bcPairDerivative (Wm m) i j) := by
    exact ((hWmSmooth m i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hWmDerivativeCompact (m : ℕ) (i j : Fin d) :
      HasCompactSupport (bcPairDerivative (Wm m) i j) := by
    exact HasCompactSupport.fderiv_apply ℝ (hWmCompact m i) (EuclideanSpace.single j 1)
  have hWmDerivative (m : ℕ) (i j : Fin d) :
      MemLp (bcPairDerivative (Wm m) i j) (2 : ℝ≥0∞) μ := by
    exact (hWmDerivativeCont m i j).memLp_of_hasCompactSupport (hWmDerivativeCompact m i j)
  have hconvValue (i : Fin d) :
      Tendsto (fun m => eLpNorm (fun x => Wm m x i - W x i) (2 : ℝ≥0∞) μ)
        atTop (𝓝 0) := by
    have heq (m : ℕ) :
        (fun x => Q.indicator (fun y => Wm m y i) x -
          Q.indicator (fun y => W y i) x) =
        Q.indicator (fun x => Wm m x i - W x i) := by
      funext x
      by_cases hx : x ∈ Q <;> simp [hx]
    have hnorm (m : ℕ) :
        eLpNorm (fun x => Q.indicator (fun y => Wm m y i) x -
          Q.indicator (fun y => W y i) x) (2 : ℝ≥0∞) volume =
        eLpNorm (fun x => Wm m x i - W x i) (2 : ℝ≥0∞) μ := by
      calc
        _ = eLpNorm (Q.indicator (fun x => Wm m x i - W x i))
            (2 : ℝ≥0∞) volume := by congr 1; exact heq m
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet
    simpa only [hnorm] using hvalue i
  have hderivativeSupport (m : ℕ) (i j : Fin d) :
      tsupport (bcPairDerivative (Wm m) i j) ⊆ Q := by
    have hcomponent : tsupport (fun y => Wm m y i) ⊆ tsupport (Wm m) := by
      change tsupport ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Wm m) ⊆ tsupport (Wm m)
      exact tsupport_comp_subset (map_zero _) (Wm m)
    exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans
      (hcomponent.trans (hsequence m).2.2.1)
  have hderivativeIndicator (m : ℕ) (i j : Fin d) :
      Q.indicator (bcPairDerivative (Wm m) i j) = bcPairDerivative (Wm m) i j :=
    bcPairIndicatorEqSelfOfTsupportSubset (hderivativeSupport m i j)
  have hconvDerivative (i j : Fin d) :
      Tendsto (fun m => eLpNorm (bcPairDerivative (Wm m) i j - DW i j)
        (2 : ℝ≥0∞) μ) atTop (𝓝 0) := by
    have heq (m : ℕ) :
        (fun x => bcPairDerivative (Wm m) i j x - Q.indicator (DW i j) x) =
        Q.indicator (fun x => bcPairDerivative (Wm m) i j x - DW i j x) := by
      funext x
      by_cases hx : x ∈ Q
      · simp [hx]
      · have hzero := congrFun (hderivativeIndicator m i j) x
        simp [hx] at hzero
        simp [hx, hzero]
    have hnorm (m : ℕ) :
        eLpNorm (fun x => bcPairDerivative (Wm m) i j x - Q.indicator (DW i j) x)
          (2 : ℝ≥0∞) volume =
        eLpNorm (bcPairDerivative (Wm m) i j - DW i j) (2 : ℝ≥0∞) μ := by
      calc
        _ = eLpNorm (Q.indicator (fun x => bcPairDerivative (Wm m) i j x - DW i j x))
            (2 : ℝ≥0∞) volume := by congr 1; exact heq m
        _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hQmeas.nullMeasurableSet
    have hsource := hderivative i j
    change Tendsto (fun m => eLpNorm
      (fun x => bcPairDerivative (Wm m) i j x - Q.indicator (DW i j) x)
      (2 : ℝ≥0∞) volume)
      atTop (𝓝 0) at hsource
    simpa only [hnorm] using hsource
  have hleftTerm (j : Fin d) :
      Tendsto (fun m => ∫ x, a x * bcPairDerivative (Wm m) j j x ∂μ) atTop
        (𝓝 (∫ x, a x * DW j j x ∂μ)) := by
    exact bcPairTendstoIntegralMul (fun m x => bcPairDerivative (Wm m) j j x)
      (DW j j) a (fun m => hWmDerivative m j j) (hDWcoord j j) ha
      (hconvDerivative j j)
  have hleftIntegrable (m : ℕ) (j : Fin d) :
      Integrable (fun x => a x * bcPairDerivative (Wm m) j j x) μ :=
    bcPairMemLpProduct_integrable a (bcPairDerivative (Wm m) j j) ha (hWmDerivative m j j)
  let Lseq : ℕ → ℝ := fun m =>
    ∫ x, a x * (∑ j : Fin d, bcPairDerivative (Wm m) j j x) ∂μ
  let Ltarget : ℝ := ∫ x, a x * (∑ j : Fin d, DW j j x) ∂μ
  have hLseqDecomp (m : ℕ) : Lseq m =
      ∑ j : Fin d, ∫ x, a x * bcPairDerivative (Wm m) j j x ∂μ := by
    dsimp [Lseq]
    calc
      ∫ x, a x * (∑ j : Fin d, bcPairDerivative (Wm m) j j x) ∂μ =
          ∫ x, ∑ j : Fin d, a x * bcPairDerivative (Wm m) j j x ∂μ := by
            congr 1
            funext x
            rw [Finset.mul_sum]
      _ = ∑ j : Fin d, ∫ x, a x * bcPairDerivative (Wm m) j j x ∂μ := by
        simpa using bcPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j x => a x * bcPairDerivative (Wm m) j j x)
          (fun j hj => hleftIntegrable m j)
  have hLtargetDecomp : Ltarget =
      ∑ j : Fin d, ∫ x, a x * DW j j x ∂μ := by
    dsimp [Ltarget]
    calc
      ∫ x, a x * (∑ j : Fin d, DW j j x) ∂μ =
          ∫ x, ∑ j : Fin d, a x * DW j j x ∂μ := by
            congr 1
            funext x
            rw [Finset.mul_sum]
      _ = ∑ j : Fin d, ∫ x, a x * DW j j x ∂μ := by
        simpa using bcPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j x => a x * DW j j x)
          (fun j hj => bcPairMemLpProduct_integrable a (DW j j) ha (hDWcoord j j))
  have hLsum : Tendsto
      (fun m => ∑ j : Fin d, ∫ x, a x * bcPairDerivative (Wm m) j j x ∂μ)
      atTop (𝓝 (∑ j : Fin d, ∫ x, a x * DW j j x ∂μ)) := by
    simpa using bcPairTendstoFinsetSum (Finset.univ : Finset (Fin d))
      (fun m j => ∫ x, a x * bcPairDerivative (Wm m) j j x ∂μ)
      (fun j => ∫ x, a x * DW j j x ∂μ)
      (fun j hj => hleftTerm j)
  have hLlim : Tendsto Lseq atTop (𝓝 Ltarget) := by
    simpa only [Lseq, hLseqDecomp, Ltarget, hLtargetDecomp] using hLsum
  have hMterm (i j : Fin d) :
      Tendsto (fun m => ∫ x, M i j x * bcPairDerivative (Wm m) j i x ∂μ)
        atTop (𝓝 (∫ x, M i j x * DW j i x ∂μ)) := by
    exact bcPairTendstoIntegralMul (fun m x => bcPairDerivative (Wm m) j i x)
      (DW j i) (M i j) (fun m => hWmDerivative m j i) (hDWcoord j i) (hM i j)
      (hconvDerivative j i)
  let Mseq : ℕ → ℝ := fun m =>
    ∑ i : Fin d, ∑ j : Fin d,
      ∫ x, M i j x * bcPairDerivative (Wm m) j i x ∂μ
  let Mtarget : ℝ := ∑ i : Fin d, ∑ j : Fin d,
      ∫ x, M i j x * DW j i x ∂μ
  have hMlim : Tendsto Mseq atTop (𝓝 Mtarget) := by
    have hinner (i : Fin d) :
        Tendsto (fun m => ∑ j : Fin d,
          ∫ x, M i j x * bcPairDerivative (Wm m) j i x ∂μ) atTop
          (𝓝 (∑ j : Fin d, ∫ x, M i j x * DW j i x ∂μ)) := by
      simpa using bcPairTendstoFinsetSum (Finset.univ : Finset (Fin d))
        (fun m j => ∫ x, M i j x * bcPairDerivative (Wm m) j i x ∂μ)
        (fun j => ∫ x, M i j x * DW j i x ∂μ)
        (fun j hj => hMterm i j)
    simpa [Mseq, Mtarget] using
      (bcPairTendstoFinsetSum (Finset.univ : Finset (Fin d))
        (fun m i => ∑ j : Fin d,
          ∫ x, M i j x * bcPairDerivative (Wm m) j i x ∂μ)
        (fun i => ∑ j : Fin d, ∫ x, M i j x * DW j i x ∂μ)
        (fun i hi => hinner i))
  have hNterm (i : Fin d) :
      Tendsto (fun m => ∫ x, N x i * Wm m x i ∂μ) atTop
        (𝓝 (∫ x, N x i * W x i ∂μ)) := by
    exact bcPairTendstoIntegralMul (fun m x => Wm m x i) (W · i) (N · i)
      (fun m => hWmCoord m i) (hWcoord i) (hNcoord i) (hconvValue i)
  have hNintegrable (m : ℕ) (i : Fin d) :
      Integrable (fun x => N x i * Wm m x i) μ :=
    bcPairMemLpProduct_integrable (N · i) (fun x => Wm m x i)
      (hNcoord i) (hWmCoord m i)
  have hNlimitIntegrable (i : Fin d) :
      Integrable (fun x => N x i * W x i) μ :=
    bcPairMemLpProduct_integrable (N · i) (W · i) (hNcoord i) (hWcoord i)
  let Nseq : ℕ → ℝ := fun m => ∫ x, inner ℝ (N x) (Wm m x) ∂μ
  let Ntarget : ℝ := ∫ x, inner ℝ (N x) (W x) ∂μ
  have hNseqDecomp (m : ℕ) : Nseq m =
      ∑ i : Fin d, ∫ x, N x i * Wm m x i ∂μ := by
    dsimp [Nseq]
    calc
      ∫ x, inner ℝ (N x) (Wm m x) ∂μ =
          ∫ x, ∑ i : Fin d, N x i * Wm m x i ∂μ := by
            congr 1
            funext x
            exact bcPairInner_eq_sum (N x) (Wm m x)
      _ = ∑ i : Fin d, ∫ x, N x i * Wm m x i ∂μ := by
        simpa using bcPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun i x => N x i * Wm m x i) (fun i hi => hNintegrable m i)
  have hNtargetDecomp : Ntarget =
      ∑ i : Fin d, ∫ x, N x i * W x i ∂μ := by
    dsimp [Ntarget]
    calc
      ∫ x, inner ℝ (N x) (W x) ∂μ =
          ∫ x, ∑ i : Fin d, N x i * W x i ∂μ := by
            congr 1
            funext x
            exact bcPairInner_eq_sum (N x) (W x)
      _ = ∑ i : Fin d, ∫ x, N x i * W x i ∂μ := by
        simpa using bcPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun i x => N x i * W x i) (fun i hi => hNlimitIntegrable i)
  have hNsum : Tendsto
      (fun m => ∑ i : Fin d, ∫ x, N x i * Wm m x i ∂μ) atTop
      (𝓝 (∑ i : Fin d, ∫ x, N x i * W x i ∂μ)) := by
    simpa using bcPairTendstoFinsetSum (Finset.univ : Finset (Fin d))
      (fun m i => ∫ x, N x i * Wm m x i ∂μ)
      (fun i => ∫ x, N x i * W x i ∂μ) (fun i hi => hNterm i)
  have hNlim : Tendsto Nseq atTop (𝓝 Ntarget) := by
    simpa only [Nseq, hNseqDecomp, Ntarget, hNtargetDecomp] using hNsum
  let Sseq : ℕ → ℝ := fun m => ∫ x, inner ℝ (S x) (Wm m x) ∂μ
  let Starget : ℝ := ∫ x, inner ℝ (S x) (W x) ∂μ
  have hSconv : Tendsto Sseq atTop (𝓝 Starget) := by
    have hlimQ : ∀ᵐ x ∂μ, Tendsto (fun m => Wm m x) atTop (𝓝 (W x)) := by
      apply (ae_restrict_iff' hQmeas).2
      filter_upwards [hae] with x hx
      intro hxQ
      simpa [hxQ] using hx
    have hSnorm : Integrable (fun x => ‖S x‖) μ := (memLp_one_iff_integrable.mp hS).norm
    have h := tendsto_integral_of_dominated_convergence
      (fun x => B * ‖S x‖)
      (fun m => AEStronglyMeasurable.inner hS.aestronglyMeasurable
        ((hsequence m).1.continuous.aestronglyMeasurable))
      (hSnorm.const_mul B)
      (fun m => by
        filter_upwards [] with x
        calc
          ‖inner ℝ (S x) (Wm m x)‖ ≤ ‖S x‖ * ‖Wm m x‖ := norm_inner_le_norm _ _
          _ ≤ ‖S x‖ * B := mul_le_mul_of_nonneg_left ((hsequence m).2.2.2 x)
            (norm_nonneg _)
          _ = B * ‖S x‖ := by ring)
      (by
        filter_upwards [hlimQ] with x hx
        have hpair : Tendsto (fun m => (S x, Wm m x)) atTop (𝓝 (S x, W x)) := by
          simpa only [nhds_prod_eq] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => S x) atTop (𝓝 (S x))).prodMk hx
        have hcontInner : Continuous
            (fun z : GKEK.Pos d × GKEK.Pos d => inner ℝ z.1 z.2) := continuous_inner
        have hinnerT := (hcontInner.tendsto (S x, W x)).comp hpair
        change Tendsto (fun m => inner ℝ (S x) (Wm m x)) atTop
          (𝓝 (inner ℝ (S x) (W x))) at hinnerT
        exact hinnerT)
    simpa [Sseq, Starget, μ] using h
  have hPairSeq (m : ℕ) : Lseq m = -Mseq m - Nseq m + Sseq m := by
    simpa [Lseq, Mseq, Nseq, Sseq, μ, bcPairDerivative] using
      hpair (Wm m) (hsequence m).1 (hsequence m).2.1 (hsequence m).2.2.1
  have hRightLim :
      Tendsto (fun m => -Mseq m - Nseq m + Sseq m) atTop
        (𝓝 (-Mtarget - Ntarget + Starget)) := by
    exact (hMlim.neg.sub hNlim).add hSconv
  have hLfromPair : Tendsto (fun m => -Mseq m - Nseq m + Sseq m) atTop
      (𝓝 Ltarget) := hLlim.congr' (Eventually.of_forall fun m => hPairSeq m)
  have hIdentity : Ltarget = -Mtarget - Ntarget + Starget :=
    tendsto_nhds_unique hLfromPair hRightLim
  refine ⟨?_, ?_⟩
  · simpa [Ltarget, Mtarget, Ntarget, Starget, μ] using hIdentity
  · exact ⟨Wm, hsequence, hvalue, hderivative, hae, hsupp, hmemW, hmemDW, hweak⟩

end GKEK.Internal.Wells
