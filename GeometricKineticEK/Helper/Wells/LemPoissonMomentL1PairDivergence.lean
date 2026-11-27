/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentIdentity
public import GeometricKineticEK.Helper.Wells.EqPoissonTensorBounds
public import GeometricKineticEK.Helper.Wells.LemPoissonMomentL1CenteredSign
public import GeometricKineticEK.Helper.Wells.BcLemPair
public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Extend the local Poisson moment identity to the divergence test

The extension the pair divergence step in the proof of Lemma (lem:poisson-moment-l1), sourced. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem poissonPairScaledBumpProperties {d : ℕ} (c : GKEK.Pos d) (r : ℝ) (hr : 0 < r)
    (ζstar : GKEK.Pos d → ℝ) (hsm : ContDiff ℝ ∞ ζstar)
    (hsupp : tsupport ζstar ⊆ {p : GKEK.Pos d | ∀ i, |p i| < 1 / 2})
    (hunit : ∫ p, ζstar p ∂volume = 1) :
    let ζ : GKEK.Pos d → ℝ :=
      fun p => (1 / (2 * r)) ^ d * ζstar ((1 / (2 * r)) • (p - c))
    ContDiff ℝ ∞ ζ ∧
      tsupport ζ ⊆ {p : GKEK.Pos d | ∀ i, |p i - c i| < r} ∧
      ∫ p, ζ p ∂volume = 1 := by
  dsimp
  constructor
  · fun_prop
  constructor
  · let s : ℝ := 1 / (2 * r)
    have hs : 0 < s := by dsimp [s]; positivity
    have hcomp : tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) ⊆
        (fun p => s • (p - c)) ⁻¹' tsupport ζstar :=
      tsupport_comp_subset_preimage ζstar (by fun_prop)
    have hraw : tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) ⊆
        {p : GKEK.Pos d | ∀ i, |p i - c i| < r} := by
      intro p hp
      have hv := hsupp (hcomp hp)
      simp only [Set.mem_ofPred_eq] at hv ⊢
      intro i
      have hcoord := hv i
      simp only [PiLp.smul_apply, smul_eq_mul] at hcoord
      rw [abs_mul, abs_of_pos hs] at hcoord
      have hsrel : (1 : ℝ) / 2 = s * r := by
        dsimp [s]
        field_simp
      rw [hsrel] at hcoord
      have hmul := mul_lt_mul_of_pos_left hcoord (inv_pos.mpr hs)
      simpa [mul_assoc, hs.ne'] using hmul
    have hsmul : tsupport (fun p : GKEK.Pos d =>
        s ^ d • ζstar (s • (p - c))) ⊆
        tsupport (fun p : GKEK.Pos d => ζstar (s • (p - c))) :=
      tsupport_smul_subset_right _ _
    simpa [s, smul_eq_mul] using hsmul.trans hraw
  · let s : ℝ := 1 / (2 * r)
    have hs : 0 < s := by dsimp [s]; positivity
    let f : GKEK.Pos d → ℝ := fun x => ζstar (x - s • c)
    have htrans : ∫ x, f x ∂volume = ∫ x, ζstar x ∂volume := by
      dsimp [f]
      calc
        ∫ x, ζstar (x - s • c) ∂volume =
            ∫ x, ζstar (-s • c + x) ∂volume := by
              congr 1
              funext x
              congr 1
              simp [sub_eq_add_neg, add_comm]
        _ = ∫ x, ζstar x ∂volume := integral_add_left_eq_self _ _
    have hscale := MeasureTheory.Measure.integral_comp_smul volume f s
    have hscale' : ∫ x, f (s • x) ∂volume =
        (s ^ d)⁻¹ * ∫ x, f x ∂volume := by
      simpa [f, abs_of_pos hs] using hscale
    change (∫ p, s ^ d * ζstar (s • (p - c)) ∂volume) = 1
    calc
      ∫ p, s ^ d * ζstar (s • (p - c)) ∂volume =
          s ^ d * ∫ p, ζstar (s • (p - c)) ∂volume := by
            rw [integral_const_mul]
      _ = s ^ d * ∫ p, f (s • p) ∂volume := by
        congr 2
        funext p
        simp [f, smul_sub]
      _ = s ^ d * ((s ^ d)⁻¹ * ∫ x, f x ∂volume) := by rw [hscale']
      _ = 1 := by rw [htrans, hunit]; field_simp [ne_of_gt hs]

private theorem poissonPairPositionCubeVolume {d : ℕ} (c : GKEK.Pos d) (L : ℝ)
    (hL : 0 < L) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
      ENNReal.ofReal (L ^ d) := by
  classical
  let A : Set (Fin d → ℝ) :=
    Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))
  let f : GKEK.Pos d → Fin d → ℝ := fun x => x
  have hA : MeasurableSet A := by
    change MeasurableSet (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2)))
    exact (measurableSet_pi Set.countable_univ).2
      (Or.inl fun _ _ => measurableSet_Ioo)
  have hset :
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} = f ⁻¹' A := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, f, Set.mem_pi, Set.mem_univ,
      Set.mem_Ioo]
    constructor
    · intro hx i _
      have hi := abs_lt.mp (hx i)
      constructor <;> linarith
    · intro hx i
      have hi := hx i (by trivial)
      rw [abs_lt]
      constructor <;> linarith
  have hmp : MeasurePreserving f volume volume := by
    simpa [f] using (PiLp.volume_preserving_ofLp (ι := Fin d))
  have hvolA : volume A = ENNReal.ofReal (L ^ d) := by
    change volume (Set.pi Set.univ (fun i => Set.Ioo (c i - L / 2) (c i + L / 2))) = _
    rw [Real.volume_pi_Ioo]
    have hwidth : ∀ i : Fin d, (c i + L / 2) - (c i - L / 2) = L := by
      intro i
      ring
    simp_rw [hwidth]
    simp [Finset.prod_const, ENNReal.ofReal_pow hL.le]
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < L / 2} =
        volume (f ⁻¹' A) := by rw [hset]
    _ = (volume.map f) A := (Measure.map_apply hmp.measurable hA).symm
    _ = volume A := congrArg (fun μ : Measure (Fin d → ℝ) => μ A) hmp.map_eq
    _ = ENNReal.ofReal (L ^ d) := hvolA


private theorem poissonPairPositionCubeClosureCompact {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) :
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
    simpa [ePos] using
      (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem poissonPairPositionCubeConvex {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    Convex ℝ {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  have hcoord (i : Fin d) :
      Convex ℝ {q : GKEK.Pos d | |q i - c i| < r} := by
    let I : Set ℝ := Set.Ioo (c i - r) (c i + r)
    have hI : Convex ℝ I := convex_Ioo _ _
    have heq : {q : GKEK.Pos d | |q i - c i| < r} =
        (EuclideanSpace.proj (𝕜 := ℝ) i) ⁻¹' I := by
      ext q
      simp only [I, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioo]
      simp only [EuclideanSpace.proj, PiLp.proj_apply]
      rw [abs_lt]
      constructor <;> intro h <;> constructor <;> linarith
    rw [heq]
    exact hI.linear_preimage _
  rw [show {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} =
      ⋂ i : Fin d, {q : GKEK.Pos d | |q i - c i| < r} by ext q; simp]
  exact convex_iInter hcoord

private theorem poissonPairIntegral_eq_of_tsupport_subset {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_closure hne))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem poissonPairIntegrableFinsetSum {ι α : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have htail : ∀ i ∈ s, Integrable (f i) μ := fun i hi => hf i (by simp [hi])
      have hsum : Integrable (fun x => ∑ i ∈ s, f i x) μ := ih htail
      have hadd : Integrable (f a + fun x => ∑ i ∈ s, f i x) μ :=
        (hf a (by simp [ha])).add hsum
      have heq : (fun x => f a x + ∑ i ∈ s, f i x) =
          (fun x => ∑ i ∈ insert a s, f i x) := by
        funext x
        simp [Finset.sum_insert, ha]
      rw [← heq]
      exact hadd

private theorem poissonPairIntegralFinsetSum {ι α : Type*} [MeasurableSpace α]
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
          integral_add (hf a (by simp [ha])) (poissonPairIntegrableFinsetSum s f htail)
        _ = (∫ x, f a x ∂μ) + ∑ i ∈ s, ∫ x, f i x ∂μ := by rw [ih htail]
        _ = ∑ i ∈ insert a s, ∫ x, f i x ∂μ := by simp [Finset.sum_insert, ha]

private theorem poissonPairMemLpProduct_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    Integrable (fun x => f x * g x) μ := by
  apply memLp_one_iff_integrable.mp
  exact MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hf hg

private theorem poissonPairL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : α → E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem poissonPair_eLpNorm_one_toReal_eq_integral_norm
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 1 μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp [Real.rpow_one, ENNReal.toReal_ofReal (integral_nonneg (fun x => norm_nonneg _))]

private theorem poissonPairIndicatorEqSelfOfTsupportSubset {α : Type*} [TopologicalSpace α]
    {Q : Set α} {f : α → ℝ} (h : tsupport f ⊆ Q) : Q.indicator f = f := by
  funext x
  by_cases hx : x ∈ Q
  · simp [hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (h (subset_tsupport f (by simpa [Function.mem_support] using hne)))
    simp [hx, hfx]

private theorem poissonPairInner_eq_sum {d : ℕ} (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem poissonPairVectorMomentTestIdentity {d : ℕ}
    (Qq : Set (GKEK.Pos d)) (a : GKEK.Pos d → ℝ)
    (M : Fin d → Fin d → GKEK.Pos d → ℝ)
    (N S : Fin d → GKEK.Pos d → ℝ)
    (ha : MemLp a 2 (volume.restrict Qq))
    (hMmem : ∀ i j, MemLp (M i j) 2 (volume.restrict Qq))
    (hNmem : ∀ j, MemLp (N j) 2 (volume.restrict Qq))
    (hSmem : ∀ j, MemLp (S j) 1 (volume.restrict Qq))
    [IsFiniteMeasure (volume.restrict Qq)]
    (hidentity : ∀ j : Fin d, ∀ φ : GKEK.Pos d → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Qq →
      -∫ q in Qq, a q * fderiv ℝ φ q (EuclideanSpace.single j 1) ∂volume =
        (∑ i : Fin d, ∫ q in Qq, M i j q *
          fderiv ℝ φ q (EuclideanSpace.single i 1) ∂volume) +
        ∫ q in Qq, N j q * φ q ∂volume - ∫ q in Qq, S j q * φ q ∂volume) :
    let Nv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => N j q)
    let Sv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => S j q)
    ∀ φ : GKEK.Pos d → GKEK.Pos d, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Qq →
      ∫ q in Qq, a q *
          (∑ j : Fin d, fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1))
          ∂volume =
        -∑ i : Fin d, ∑ j : Fin d,
            ∫ q in Qq, M i j q *
              fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1) ∂volume -
          ∫ q in Qq, inner ℝ (Nv q) (φ q) ∂volume +
          ∫ q in Qq, inner ℝ (Sv q) (φ q) ∂volume := by
  classical
  dsimp
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let Nv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => N j q)
  let Sv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => S j q)
  have hφcoordSmooth (φ : GKEK.Pos d → GKEK.Pos d)
      (hφsmooth : ContDiff ℝ ∞ φ) (i : Fin d) :
      ContDiff ℝ ∞ (fun q => φ q i) := by
    change ContDiff ℝ ∞ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ φ)
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφsmooth
  have hφcoordCompact (φ : GKEK.Pos d → GKEK.Pos d)
      (hφcompact : HasCompactSupport φ) (i : Fin d) :
      HasCompactSupport (fun q => φ q i) := by
    apply hφcompact.of_isClosed_subset (isClosed_tsupport _)
    change tsupport ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ φ) ⊆ tsupport φ
    exact tsupport_comp_subset (map_zero _) φ
  have hφcomponentTop (φ : GKEK.Pos d → GKEK.Pos d)
      (hφsmooth : ContDiff ℝ ∞ φ) (hφcompact : HasCompactSupport φ)
      (i : Fin d) : MemLp (fun q => φ q i) (⊤ : ℝ≥0∞) μq := by
    have hglobal : MemLp (fun q => φ q i) (⊤ : ℝ≥0∞) volume :=
      (hφcoordSmooth φ hφsmooth i).continuous.memLp_of_hasCompactSupport
        (hφcoordCompact φ hφcompact i)
    exact (hglobal.mono_measure Measure.restrict_le_self)
  have hφderivSmooth (φ : GKEK.Pos d → GKEK.Pos d)
      (hφsmooth : ContDiff ℝ ∞ φ) (i j : Fin d) :
      ContDiff ℝ ∞ (fun q => fderiv ℝ (fun y => φ y i) q
        (EuclideanSpace.single j 1)) := by
    exact ((contDiff_infty_iff_fderiv.mp (hφcoordSmooth φ hφsmooth i)).2).clm_apply
      contDiff_const
  have hφderivCompact (φ : GKEK.Pos d → GKEK.Pos d)
      (hφcompact : HasCompactSupport φ) (i j : Fin d) :
      HasCompactSupport (fun q => fderiv ℝ (fun y => φ y i) q
        (EuclideanSpace.single j 1)) := by
    exact (hφcoordCompact φ hφcompact i).fderiv_apply ℝ
      (EuclideanSpace.single j 1)
  have hφderivTop (φ : GKEK.Pos d → GKEK.Pos d)
      (hφsmooth : ContDiff ℝ ∞ φ) (hφcompact : HasCompactSupport φ)
      (i j : Fin d) :
      MemLp (fun q => fderiv ℝ (fun y => φ y i) q
        (EuclideanSpace.single j 1)) (⊤ : ℝ≥0∞) μq := by
    have hglobal : MemLp
        (fun q => fderiv ℝ (fun y => φ y i) q (EuclideanSpace.single j 1))
        (⊤ : ℝ≥0∞) volume :=
      (hφderivSmooth φ hφsmooth i j).continuous.memLp_of_hasCompactSupport
        (hφderivCompact φ hφcompact i j)
    exact (hglobal.mono_measure Measure.restrict_le_self)
  intro φ hφsmooth hφcompact hφsupport
  have hMterm (i j : Fin d) : Integrable
      (fun q => M i j q * fderiv ℝ (fun y => φ y j) q
        (EuclideanSpace.single i 1)) μq := by
    exact poissonPairMemLpProduct_integrable (M i j)
      (fun q => fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1))
      (hMmem i j)
      ((hφderivTop φ hφsmooth hφcompact j i).mono_exponent (by norm_num))
  have hNterm (j : Fin d) : Integrable (fun q => N j q * φ q j) μq := by
    exact poissonPairMemLpProduct_integrable (N j) (fun q => φ q j)
      (hNmem j)
      ((hφcomponentTop φ hφsmooth hφcompact j).mono_exponent (by norm_num))
  have hSterm (j : Fin d) : Integrable (fun q => S j q * φ q j) μq := by
    change Integrable (fun q => S j q * φ q j) (volume.restrict Qq)
    have hprod : Integrable (fun q => φ q j * S j q) (volume.restrict Qq) :=
      (memLp_one_iff_integrable.mp (hSmem j)).mul_of_top_right
        (hφcomponentTop φ hφsmooth hφcompact j)
    exact hprod.congr (Filter.Eventually.of_forall fun q => by ring)
  have hAterm (j : Fin d) : Integrable
      (fun q => a q * fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1)) μq := by
    exact poissonPairMemLpProduct_integrable a
      (fun q => fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1))
      ha ((hφderivTop φ hφsmooth hφcompact j j).mono_exponent (by norm_num))
  have hcomponent (j : Fin d) :
      ∫ q in Qq, a q * fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1)
        ∂volume =
      -(∑ i : Fin d, ∫ q in Qq, M i j q *
          fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1) ∂volume) -
        ∫ q in Qq, N j q * φ q j ∂volume +
        ∫ q in Qq, S j q * φ q j ∂volume := by
    have hφjComp : HasCompactSupport (fun q => φ q j) :=
      hφcoordCompact φ hφcompact j
    have hφjSupport : tsupport (fun q => φ q j) ⊆ Qq :=
      (show tsupport ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ φ) ⊆ tsupport φ from
        tsupport_comp_subset (map_zero _) φ).trans hφsupport
    have hid := hidentity j (fun q => φ q j)
      (hφcoordSmooth φ hφsmooth j) hφjComp hφjSupport
    linarith
  have hscalarSum :
      (∑ j : Fin d, ∫ q in Qq, a q *
        fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1) ∂volume) =
      -(∑ j : Fin d, ∑ i : Fin d,
        ∫ q in Qq, M i j q * fderiv ℝ (fun y => φ y j) q
          (EuclideanSpace.single i 1) ∂volume) -
        (∑ j : Fin d, ∫ q in Qq, N j q * φ q j ∂volume) +
        (∑ j : Fin d, ∫ q in Qq, S j q * φ q j ∂volume) := by
    calc
      _ = ∑ j : Fin d,
          (-(∑ i : Fin d, ∫ q in Qq, M i j q *
              fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1) ∂volume) -
            ∫ q in Qq, N j q * φ q j ∂volume +
            ∫ q in Qq, S j q * φ q j ∂volume) := by
              apply Finset.sum_congr rfl
              intro j hj
              exact hcomponent j
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]
  have hleftSum :
      ∫ q in Qq, a q *
        (∑ j : Fin d, fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1))
        ∂volume =
      ∑ j : Fin d, ∫ q in Qq, a q *
        fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1) ∂volume := by
    change ∫ q, a q *
        (∑ j : Fin d, fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1)) ∂μq = _
    calc
      _ = ∫ q, ∑ j : Fin d, a q *
          fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1) ∂μq := by
            congr 1
            funext q
            rw [Finset.mul_sum]
      _ = _ := by
        simpa using poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j q => a q * fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1))
          (fun j hj => hAterm j)
  have hNsum : ∫ q in Qq, inner ℝ (Nv q) (φ q) ∂volume =
      ∑ j : Fin d, ∫ q in Qq, N j q * φ q j ∂volume := by
    change ∫ q, inner ℝ (Nv q) (φ q) ∂μq = _
    calc
      _ = ∫ q, ∑ j : Fin d, N j q * φ q j ∂μq := by
        congr 1
        funext q
        simpa [Nv] using poissonPairInner_eq_sum (Nv q) (φ q)
      _ = _ := by
        simpa using poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j q => N j q * φ q j) (fun j hj => hNterm j)
  have hSsum : ∫ q in Qq, inner ℝ (Sv q) (φ q) ∂volume =
      ∑ j : Fin d, ∫ q in Qq, S j q * φ q j ∂volume := by
    change ∫ q, inner ℝ (Sv q) (φ q) ∂μq = _
    calc
      _ = ∫ q, ∑ j : Fin d, S j q * φ q j ∂μq := by
        congr 1
        funext q
        simpa [Sv] using poissonPairInner_eq_sum (Sv q) (φ q)
      _ = _ := by
        simpa using poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j q => S j q * φ q j) (fun j hj => hSterm j)
  have hswap :
      (∑ j : Fin d, ∑ i : Fin d, ∫ q in Qq, M i j q *
        fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1) ∂volume) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ q in Qq, M i j q *
        fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single i 1) ∂volume := by
    exact Finset.sum_comm
  calc
    _ = ∑ j : Fin d, ∫ q in Qq, a q *
        fderiv ℝ (fun y => φ y j) q (EuclideanSpace.single j 1) ∂volume := hleftSum
    _ = -(∑ j : Fin d, ∑ i : Fin d,
          ∫ q in Qq, M i j q * fderiv ℝ (fun y => φ y j) q
            (EuclideanSpace.single i 1) ∂volume) -
        (∑ j : Fin d, ∫ q in Qq, N j q * φ q j ∂volume) +
        (∑ j : Fin d, ∫ q in Qq, S j q * φ q j ∂volume) := hscalarSum
    _ = _ := by rw [hswap, ← hNsum, ← hSsum]

set_option linter.style.longLine false in
-- Several frozen source premises remain in the export although this proof does not need them.
set_option linter.unusedVariables false in
set_option maxHeartbeats 1200000 in
-- The frozen interface has deeply nested dependent `let` binders and eleven output clauses;
-- target elaboration alone exceeds the default 400000 heartbeat cap in the pinned compiler.
-- Completing the distribution, approximation, and three-term estimate proof also needs a larger
-- declaration budget because Lean elaborates the full dependent interface against that body.
/-- The pair divergence step in the proof of Lemma (lem:poisson-moment-l1), sourced: extend the
smooth moment identity to the bounded zero-trace divergence test and obtain the uniform local L¹
oscillation estimate. -/
theorem poisson_moment_l1_pair_divergence {d : ℕ} (hd : 0 < d) (θ : GKEK.Pos d → ℝ) (hθsmooth : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ) (hθsupport : tsupport θ ⊆ Metric.ball 0 1) (hθunit : ∫ x, θ x ∂volume = 1) (ζstar : GKEK.Pos d → ℝ) (hζsmooth : ContDiff ℝ ∞ ζstar) (hζsupport : tsupport ζstar ⊆ {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2}) (hζunit : ∫ p, ζstar p ∂volume = 1) : let ψ := GKEK.Internal.Wells.bogovskiiUnitProfile θ; let A := GKEK.Internal.Wells.bogovskiiA ψ; let C₂ := GKEK.Internal.Wells.bogovskiiC2 ψ; ∀ (forceBound γ : ℝ) (hforceBound : 0 ≤ forceBound) (hγ : 0 < γ) (x₀ : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p), let Q := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p; ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ (U : GKEK.Pos d → ℝ), LocallyLipschitz U → (∀ᵐ q ∂(volume.restrict {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}), ‖gradient U q‖ ≤ forceBound) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d), MemLp u 2 (volume.restrict Q) → MemLp G 2 (volume.restrict Q) → GKEK.HasWeakMomentumGradientOn Q u G → MemLp r 1 (volume.restrict Q) → GKEK.WeakNegativeGeneratorEquationOn .forward Q U γ ε u r → let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}; let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}; let ζ : GKEK.Pos d → ℝ := fun p => (1 / (2 * r_p)) ^ d * ζstar ((1 / (2 * r_p)) • (p - x₀.p)); let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume; let z : GKEK.Phase d → ℝ := fun x => u x - a x.q; let ζj : Fin d → GKEK.Pos d → ℝ := fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1); let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q => ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume; let N : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, inner ℝ ((ζj j p • (gradient U q + γ • p)) + ((γ * ε) • gradient (ζj j) p)) (G (GKEK.Phase.mk q p)) ∂volume; let S : Fin d → GKEK.Pos d → ℝ := fun j q => ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume; let m : ℝ := (volume Qq).toReal⁻¹ * ∫ y in Qq, a y ∂volume; let s : GKEK.Pos d → ℝ := fun q => if a q - m < 0 then -1 else if a q - m = 0 then 0 else 1; let g : GKEK.Pos d → ℝ := fun q => s q - (volume Qq).toReal⁻¹ * ∫ y in Qq, s y ∂volume; let Nv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => N j q); let Sv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => S j q); MemLp a 2 (volume.restrict Qq) ∧ (∀ i j, MemLp (M i j) 2 (volume.restrict Qq)) ∧ MemLp Nv 2 (volume.restrict Qq) ∧ MemLp Sv 1 (volume.restrict Qq) ∧ ∀ (W : GKEK.Pos d → GKEK.Pos d) (DW : Fin d → Fin d → GKEK.Pos d → ℝ), GKEK.Internal.Wells.HasH01Closure Qq W DW → (∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → -∫ q, inner ℝ (W q) (gradient φ q) ∂volume = ∫ q in Qq, g q * φ q ∂volume) → (∀ q ∉ closure Qq, W q = 0) → MemLp W (⊤ : ℝ≥0∞) (volume.restrict Qq) → (eLpNorm W (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal + (eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q)^2)) 2 (volume.restrict Qq)).toReal ≤ (A * (2 * r_q) + C₂ * (2 * r_q) ^ ((d : ℝ) / 2)) * (eLpNorm g (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal → (A * (2 * r_q) + C₂ * (2 * r_q) ^ ((d : ℝ) / 2)) * (eLpNorm g (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal ≤ 2 * (A * (2 * r_q) + C₂ * (2 * r_q) ^ ((d : ℝ) / 2)) → ∃ Wm : ℕ → GKEK.Pos d → GKEK.Pos d, (∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧ tsupport (Wm m) ⊆ Qq) ∧ (∀ (i : Fin d), Tendsto (fun m => eLpNorm (fun q => Wm m q i - W q i) 2 (volume.restrict Qq)) atTop (𝓝 0)) ∧ (∀ (i j : Fin d), Tendsto (fun m => eLpNorm (fun q => fderiv ℝ (fun q => Wm m q i) q (EuclideanSpace.single j 1) - DW i j q) 2 (volume.restrict Qq)) atTop (𝓝 0)) ∧ (∀ (m : ℕ) (q : GKEK.Pos d), ‖Wm m q‖ ≤ (eLpNorm W (⊤ : ℝ≥0∞) (volume.restrict Qq)).toReal) ∧ (∀ᵐ q ∂(volume.restrict Qq), Tendsto (fun m => Wm m q) atTop (𝓝 (W q))) ∧ ((eLpNorm (fun q => a q - m) 1 (volume.restrict Qq)).toReal = ∫ q in Qq, a q * g q ∂volume) ∧ ((∫ q in Qq, a q * g q ∂volume) = -(∑ i : Fin d, ∑ j : Fin d, ∫ q in Qq, M i j q * DW j i q ∂volume) - (∫ q in Qq, inner ℝ (Nv q) (W q) ∂volume) + (∫ q in Qq, inner ℝ (Sv q) (W q) ∂volume)) ∧ (eLpNorm (fun q => a q - m) 1 (volume.restrict Qq)).toReal ≤ C_Q * ((eLpNorm G 2 (volume.restrict Q)).toReal + (eLpNorm r 1 (volume.restrict Q)).toReal) := by
  classical
  intro ψ A C₂ forceBound γ hforceBound hγ x₀ r_q r_p hrq hrp
  have hA : 0 ≤ A := by
    dsimp [A, GKEK.Internal.Wells.bogovskiiA, ψ]
    apply mul_nonneg
    · apply mul_nonneg
      · exact ENNReal.toReal_nonneg
      · positivity
    · apply Real.sSup_nonneg
      intro x hx
      rcases hx with ⟨y, rfl⟩
      exact abs_nonneg _
  have hC₂ : 0 ≤ C₂ := by
    dsimp [C₂, GKEK.Internal.Wells.bogovskiiC2, ψ]
    exact Real.sqrt_nonneg _
  let L : ℝ := 2 * r_q
  have hL : 0 < L := by dsimp [L]; positivity
  let P : ℝ := A * L + C₂ * L ^ ((d : ℝ) / 2)
  have hP : 0 ≤ P := by
    dsimp [P]
    positivity
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  have hQqVol : volume Qq = ENNReal.ofReal (L ^ d) := by
    simpa [Qq, L] using poissonPairPositionCubeVolume x₀.q L hL
  have hQqFinite : volume Qq < ⊤ := by
    rw [hQqVol]
    exact ENNReal.ofReal_lt_top
  letI instPoissonPairQFinite : IsFiniteMeasure (volume.restrict Qq) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hQqFinite⟩
  let ζ : GKEK.Pos d → ℝ :=
    fun p => (1 / (2 * r_p)) ^ d * ζstar ((1 / (2 * r_p)) • (p - x₀.p))
  have hζprops := poissonPairScaledBumpProperties x₀.p r_p hrp ζstar
    hζsmooth hζsupport hζunit
  rcases hζprops with ⟨hζsmooth', hζsupport', hζunit'⟩
  obtain ⟨Ctensor, hCtensor, hTensor⟩ :=
    GKEK.Internal.Wells.poisson_tensor_bounds hd γ hγ x₀ r_q r_p hrq hrp ζ
      hζsmooth' hζsupport' hζunit' forceBound hforceBound
  let Vfac : ℝ := Real.sqrt (volume Qq).toReal
  let C_Q : ℝ := 1 + Ctensor * (2 * P) * (2 + Vfac)
  have hC_Q : 0 < C_Q := by
    dsimp [C_Q, Vfac]
    positivity
  refine ⟨C_Q, hC_Q, ?_⟩
  intro U hUlip hUgrad ε hε hεle u r G hu hG hSob hr heq
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let a : GKEK.Pos d → ℝ := fun q => ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume
  let z : GKEK.Phase d → ℝ := fun x => u x - a x.q
  let ζj : Fin d → GKEK.Pos d → ℝ :=
    fun j p => -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  let M : Fin d → Fin d → GKEK.Pos d → ℝ :=
    fun i j q => ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume
  let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
    ∫ p in Qp,
      inner ℝ (ζj j p • (gradient U q + γ • p) + (γ * ε) • gradient (ζj j) p)
        (G (GKEK.Phase.mk q p)) ∂volume
  let S : Fin d → GKEK.Pos d → ℝ :=
    fun j q => ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume
  let m : ℝ := (volume Qq).toReal⁻¹ * ∫ q in Qq, a q ∂volume
  let s : GKEK.Pos d → ℝ := fun q =>
    if a q - m < 0 then -1 else if a q - m = 0 then 0 else 1
  let g : GKEK.Pos d → ℝ :=
    fun q => s q - (volume Qq).toReal⁻¹ * ∫ q in Qq, s q ∂volume
  let Nv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => N j q)
  let Sv : GKEK.Pos d → GKEK.Pos d := fun q => WithLp.toLp 2 (fun j => S j q)
  have hbounds :=
    hTensor U hUlip hUgrad ε hε hεle u G hu ⟨hG, hSob⟩ r hr heq
  have hRhsGlt : ENNReal.ofReal Ctensor *
      eLpNorm G 2 (volume.restrict Q) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.eLpNorm_lt_top
  have hRhsRlt : ENNReal.ofReal Ctensor *
      eLpNorm r 1 (volume.restrict Q) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr.eLpNorm_lt_top
  rcases hbounds with ⟨hMNbound, hSbound, _⟩
  have hMNlt :
      (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 (volume.restrict Qq)) +
        ∑ j : Fin d, eLpNorm (N j) 2 (volume.restrict Qq) < ⊤ :=
    lt_of_le_of_lt hMNbound hRhsGlt
  have hMsumlt :
      (∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 (volume.restrict Qq)) < ⊤ :=
    (ENNReal.add_lt_top.mp hMNlt).1
  have hNsumlt :
      (∑ j : Fin d, eLpNorm (N j) 2 (volume.restrict Qq)) < ⊤ :=
    (ENNReal.add_lt_top.mp hMNlt).2
  have hSsumlt :
      (∑ j : Fin d, eLpNorm (S j) 1 (volume.restrict Qq)) < ⊤ :=
    lt_of_le_of_lt hSbound hRhsRlt
  have hMfinite (i j : Fin d) :
      eLpNorm (M i j) 2 (volume.restrict Qq) < ⊤ := by
    have hj := (ENNReal.sum_lt_top.mp hMsumlt) j (Finset.mem_univ j)
    exact (ENNReal.sum_lt_top.mp hj) i (Finset.mem_univ i)
  have hNfinite (j : Fin d) :
      eLpNorm (N j) 2 (volume.restrict Qq) < ⊤ :=
    (ENNReal.sum_lt_top.mp hNsumlt) j (Finset.mem_univ j)
  have hSfinite (j : Fin d) :
      eLpNorm (S j) 1 (volume.restrict Qq) < ⊤ :=
    (ENNReal.sum_lt_top.mp hSsumlt) j (Finset.mem_univ j)
  have hMmem : ∀ i j, MemLp (M i j) 2 (volume.restrict Qq) := by
    intro i j
    rw [memLp_iff]
    exact hMfinite i j
  have hNmem (j : Fin d) : MemLp (N j) 2 (volume.restrict Qq) := by
    rw [memLp_iff]
    exact hNfinite j
  have hSmem (j : Fin d) : MemLp (S j) 1 (volume.restrict Qq) := by
    rw [memLp_iff]
    exact hSfinite j
  have hNvComponents : ∀ j, MemLp (fun q => (Nv q).ofLp j) 2 (volume.restrict Qq) := by
    intro j
    change MemLp (N j) 2 (volume.restrict Qq)
    exact hNmem j
  have hNvMem : MemLp Nv 2 (volume.restrict Qq) := by
    rw [memLp_piLp_iff]
    exact hNvComponents
  have hSvComponents : ∀ j, MemLp (fun q => (Sv q).ofLp j) 1 (volume.restrict Qq) := by
    intro j
    change MemLp (S j) 1 (volume.restrict Qq)
    exact hSmem j
  have hSvMem : MemLp Sv 1 (volume.restrict Qq) := by
    rw [memLp_piLp_iff]
    exact hSvComponents
  have hQpMeas : MeasurableSet Qp := by
    dsimp [Qp]
    measurability
  have hζcompact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (poissonPairPositionCubeClosureCompact x₀.p r_p).of_isClosed_subset
      (isClosed_tsupport _)
    simpa [ζ] using hζsupport'.trans subset_closure
  have hζintegrable : Integrable ζ volume :=
    hζsmooth'.continuous.integrable_of_hasCompactSupport hζcompact
  have hζunitLocal : ∫ p in Qp, ζ p ∂volume = 1 := by
    rw [poissonPairIntegral_eq_of_tsupport_subset hQpMeas hζintegrable
      (by simpa [Qp, ζ] using hζsupport')]
    exact hζunit'
  obtain ⟨Cvel, hCvel, hvelocity⟩ :=
    GKEK.Internal.Wells.local_moment_velocity x₀ r_q r_p hrq hrp ζ
      hζsmooth' (by simpa [Qp, ζ] using hζsupport') hζunitLocal
  have ha : MemLp a 2 (volume.restrict Qq) := by
    exact (hvelocity u G hSob hu hG).1
  have hgradU_asm : AEStronglyMeasurable (gradient U) (volume.restrict Qq) :=
    (TauCeti.measurable_gradient U).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hUgrad' : GKEK.EssentiallyBoundedVectorOn volume Qq (gradient U) := by
    change MemLp (gradient U) (⊤ : ℝ≥0∞) (volume.restrict Qq)
    exact MemLp.of_bound hgradU_asm forceBound hUgrad
  have hidentity :=
    GKEK.Internal.Wells.local_moment_identity U hUlip γ ε hγ hε hεle
      x₀ r_q r_p hrq hrp hUgrad' u G hu ⟨hG, hSob⟩ r hr heq ζ hζsmooth'
      (by simpa [ζ] using hζsupport') (by simpa [ζ] using hζunit')
  refine ⟨ha, hMmem, hNvMem, hSvMem, ?_⟩
  intro W DW hW01 hdiv houtside hW hbound hbound2
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  have hQqOpen : IsOpen Qq := by
    dsimp [Qq]
    have hcoord (i : Fin d) : Continuous (fun q : GKEK.Pos d => q i) := by
      change Continuous (fun q : PiLp 2 (fun _ : Fin d => ℝ) => q.ofLp i)
      exact PiLp.continuous_apply 2 _ i
    have hi (i : Fin d) : IsOpen {q : GKEK.Pos d | |q i - x₀.q i| < r_q} :=
      isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
    rw [show {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q} =
        ⋂ i : Fin d, {q : GKEK.Pos d | |q i - x₀.q i| < r_q} by ext q; simp]
    exact isOpen_iInter_of_finite hi
  have hQqMeas : MeasurableSet Qq := hQqOpen.measurableSet
  have hWbound : ∀ᵐ q ∂μq, ‖W q‖ ≤ (eLpNorm W (⊤ : ℝ≥0∞) μq).toReal := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup W μq] with q hq
    have hq' : ‖W q‖ₑ ≤ eLpNorm W (⊤ : ℝ≥0∞) μq := by
      calc
        ‖W q‖ₑ ≤ eLpNormEssSup W μq := hq
        _ = eLpNorm W (⊤ : ℝ≥0∞) μq :=
          (eLpNorm_exponent_top hW.aestronglyMeasurable).symm
    exact ENNReal.toReal_mono hW.eLpNorm_lt_top.ne hq'
  obtain ⟨hcenterMean, hcenterBound, hcenterPair⟩ :=
    GKEK.Internal.Wells.poisson_moment_centered_sign x₀.q L hL Qq
      (by
        ext q
        simp [Qq, L])
      a ha
  have hmass : (volume Qq).toReal = L ^ d := by
    rw [hQqVol]
    exact ENNReal.toReal_ofReal (by positivity)
  have hm_center : m = (∫ q in Qq, a q ∂volume) / L ^ d := by
    dsimp [m]
    rw [hmass]
    field_simp [ne_of_gt (pow_pos hL d)]
  let c0 : ℝ := (∫ q in Qq, a q ∂volume) / L ^ d
  let centerSign : GKEK.Pos d → ℝ := fun q =>
    if 0 < a q - c0 then 1 else if a q - c0 < 0 then -1 else 0
  have hm_center' : m = c0 := by simpa [c0] using hm_center
  have hsCenter : ∀ q, s q = centerSign q := by
    intro q
    change (if a q - m < 0 then -1 else if a q - m = 0 then 0 else 1) =
      centerSign q
    rw [hm_center']
    by_cases hn : a q - c0 < 0
    · have hlt : a q < c0 := by linarith
      have hnotpos : ¬ c0 < a q := by linarith
      simp [centerSign, hn, hlt, hnotpos]
    · by_cases hz : a q - c0 = 0
      · have heq : a q = c0 := by linarith
        simp [centerSign, heq]
      · have hpos : 0 < a q - c0 :=
          lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
        have hlt : c0 < a q := by rwa [← sub_pos]
        simp [centerSign, hn, hz, hlt]
  have hsignMean : (volume Qq).toReal⁻¹ * ∫ q in Qq, s q ∂volume =
      (∫ q in Qq, centerSign q ∂volume) / L ^ d := by
    have hint : ∫ q in Qq, s q ∂volume = ∫ q in Qq, centerSign q ∂volume := by
      change ∫ q, s q ∂μq = ∫ q, centerSign q ∂μq
      exact integral_congr_ae (Filter.Eventually.of_forall hsCenter)
    rw [hmass, hint]
    simp [div_eq_mul_inv, mul_comm]
  have hgCenter : ∀ q, g q = centerSign q -
      (∫ y in Qq, centerSign y ∂volume) / L ^ d := by
    intro q
    dsimp [g]
    rw [hsCenter q, hsignMean]
  have hgBound : ∀ q, |g q| ≤ 2 := by
    intro q
    rw [hgCenter q]
    exact hcenterBound q
  let sig : ℝ → ℝ := fun y => if y < 0 then -1 else if y = 0 then 0 else 1
  have hsigMeas : Measurable sig := by
    dsimp [sig]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      measurable_const
      (Measurable.ite (measurableSet_eq (a := (0 : ℝ)))
        measurable_const measurable_const)
  have hsAEM : AEStronglyMeasurable s μq := by
    dsimp [s]
    exact hsigMeas.aestronglyMeasurable.comp_aemeasurable
      (ha.aestronglyMeasurable.sub aestronglyMeasurable_const).aemeasurable
  have hgAEM : AEStronglyMeasurable g μq := by
    dsimp [g]
    exact hsAEM.sub aestronglyMeasurable_const
  have hgMem : MemLp g (⊤ : ℝ≥0∞) μq := by
    exact MemLp.of_bound hgAEM 2
      (Filter.Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact hgBound q)
  have hcenterPair' : ∫ q in Qq, a q * g q ∂volume =
      ∫ q in Qq, |a q - m| ∂volume := by
    calc
      ∫ q in Qq, a q * g q ∂volume =
          ∫ q in Qq, a q *
            (centerSign q - (∫ y in Qq, centerSign y ∂volume) / L ^ d) ∂volume := by
              change ∫ q, a q * g q ∂μq = _
              apply integral_congr_ae
              filter_upwards with q
              rw [hgCenter q]
      _ = ∫ q in Qq, |a q - c0| ∂volume := by
          simpa [centerSign, c0] using hcenterPair
      _ = ∫ q in Qq, |a q - m| ∂volume := by
          apply integral_congr_ae
          filter_upwards with q
          rw [hm_center']
  have hcenterMem : MemLp (fun q => a q - m) 1 μq :=
    (ha.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).sub (memLp_const m)
  have hcenterL1Norm :
      (eLpNorm (fun q => a q - m) 1 μq).toReal =
        ∫ q in Qq, |a q - m| ∂volume := by
    have hnonnegAbs : 0 ≤ ∫ q in Qq, |a q - m| ∂volume :=
      integral_nonneg (fun q => abs_nonneg _)
    rw [hcenterMem.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
    change (ENNReal.ofReal ((∫ q, ‖a q - m‖ ^ (1 : ℝ) ∂μq) ^
      (1 : ℝ)⁻¹)).toReal = _
    have hpow :
        (∫ q, ‖a q - m‖ ^ (1 : ℝ) ∂μq) ^ (1 : ℝ)⁻¹ =
          ∫ q in Qq, |a q - m| ∂volume := by
      simp [Real.norm_eq_abs, μq]
    rw [hpow, ENNReal.toReal_ofReal hnonnegAbs]
  have hpair := poissonPairVectorMomentTestIdentity Qq a M N S ha hMmem hNmem hSmem hidentity
  have hLhalf : L / 2 = r_q := by dsimp [L]; ring
  have hQscale : Qq = {q | ∀ i : Fin d, |q i - x₀.q i| < L / 2} := by
    ext q
    change (∀ i : Fin d, |q i - x₀.q i| < r_q) ↔
      (∀ i : Fin d, |q i - x₀.q i| < L / 2)
    constructor
    · intro h i
      simpa only [← hLhalf] using h i
    · intro h i
      simpa only [hLhalf] using h i
  let B : ℝ := (eLpNorm W (⊤ : ℝ≥0∞) μq).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hWboundB : ∀ᵐ q ∂μq, ‖W q‖ ≤ B := by simpa [B] using hWbound
  obtain ⟨hpairW, Wm, hsequence, hvalue, hderivative, hae, hsupp,
      hmemW, hmemDW, hweak⟩ :=
    GKEK.Internal.Wells.bc_pair x₀.q L hL Qq hQscale a M Nv Sv ha hMmem hNvMem
      hSvMem hpair W DW hW01 B hB hWboundB
  have hfrontZero : volume (frontier Qq) = 0 :=
    (poissonPairPositionCubeConvex x₀.q r_q).addHaar_frontier volume
  have hfrontAE : ∀ᵐ q ∂volume, q ∉ frontier Qq := by
    rw [ae_iff]
    simpa using hfrontZero
  have hWindicatorAE : ∀ᵐ q ∂volume, Qq.indicator W q = W q := by
    filter_upwards [hfrontAE] with q hqfront
    by_cases hq : q ∈ Qq
    · simp [hq]
    · have hqclosure : q ∉ closure Qq := by
        intro hclosure
        have hqinterior : q ∈ interior Qq := by
          rw [← closure_sdiff_frontier Qq]
          exact ⟨hclosure, hqfront⟩
        exact hq (interior_subset hqinterior)
      simp [hq, houtside q hqclosure]
  have hdivIndicator (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      -∫ q, inner ℝ (Qq.indicator W q) (gradient φ q) ∂volume =
        ∫ q, Qq.indicator g q * φ q ∂volume := by
    calc
      -∫ q, inner ℝ (Qq.indicator W q) (gradient φ q) ∂volume =
          -∫ q, inner ℝ (W q) (gradient φ q) ∂volume := by
            congr 1
            apply integral_congr_ae
            filter_upwards [hWindicatorAE] with q hq
            rw [hq]
      _ = ∫ q in Qq, g q * φ q ∂volume := hdiv φ hφ hφc
      _ = ∫ q, Qq.indicator g q * φ q ∂volume := by
            rw [← integral_indicator hQqMeas]
            apply integral_congr_ae
            filter_upwards with q
            by_cases hq : q ∈ Qq <;> simp [hq]
  let divInd : GKEK.Pos d → ℝ := fun q =>
    ∑ i : Fin d, Qq.indicator (DW i i) q
  have hφMem (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) : MemLp φ 2 volume :=
    hφ.continuous.memLp_of_hasCompactSupport hφc
  have hφderivSmooth (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (i : Fin d) : ContDiff ℝ ∞ (fun q =>
        fderiv ℝ φ q (EuclideanSpace.single i 1)) := by
    exact ((contDiff_succ_iff_fderiv_apply (f := φ) (n := ∞)).mp hφ).2.2
      (EuclideanSpace.single i 1)
  have hφderivCompact (φ : GKEK.Pos d → ℝ) (hφc : HasCompactSupport φ)
      (i : Fin d) : HasCompactSupport (fun q =>
        fderiv ℝ φ q (EuclideanSpace.single i 1)) :=
    hφc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  have hφderivMem (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (i : Fin d) :
      MemLp (fun q => fderiv ℝ φ q (EuclideanSpace.single i 1)) 2 volume :=
    (hφderivSmooth φ hφ i).continuous.memLp_of_hasCompactSupport
      (hφderivCompact φ hφc i)
  have hWiGradIntegrable (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (i : Fin d) :
      Integrable (fun q => Qq.indicator (fun y => W y i) q *
        fderiv ℝ φ q (EuclideanSpace.single i 1)) volume :=
    poissonPairMemLpProduct_integrable _ _ (hmemW i) (hφderivMem φ hφ hφc i)
  have hDWphiIntegrable (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (i : Fin d) :
      Integrable (fun q => Qq.indicator (DW i i) q * φ q) volume :=
    poissonPairMemLpProduct_integrable _ _ (hmemDW i i) (hφMem φ hφ hφc)
  have hgradCoord (φ : GKEK.Pos d → ℝ) (q : GKEK.Pos d) (i : Fin d) :
      (gradient φ q) i = fderiv ℝ φ q (EuclideanSpace.single i 1) := by
    have h := inner_gradient_left (f := φ) (x := q)
      (y := EuclideanSpace.single i 1)
    rw [EuclideanSpace.inner_single_right] at h
    simpa using h
  have hindicatorCoord (q : GKEK.Pos d) (i : Fin d) :
      (Qq.indicator W q) i = Qq.indicator (fun y => W y i) q := by
    by_cases hq : q ∈ Qq <;> simp [hq]
  have hinnerCoord (φ : GKEK.Pos d → ℝ) (q : GKEK.Pos d) :
      inner ℝ (Qq.indicator W q) (gradient φ q) =
        ∑ i : Fin d, Qq.indicator (fun y => W y i) q *
          fderiv ℝ φ q (EuclideanSpace.single i 1) := by
    rw [poissonPairInner_eq_sum]
    simp_rw [hindicatorCoord, hgradCoord]
  have hinnerIntegral (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      ∫ q, inner ℝ (Qq.indicator W q) (gradient φ q) ∂volume =
        ∑ i : Fin d, ∫ q, Qq.indicator (fun y => W y i) q *
          fderiv ℝ φ q (EuclideanSpace.single i 1) ∂volume := by
    calc
      _ = ∫ q, ∑ i : Fin d, Qq.indicator (fun y => W y i) q *
          fderiv ℝ φ q (EuclideanSpace.single i 1) ∂volume := by
            apply integral_congr_ae
            filter_upwards with q
            exact hinnerCoord φ q
      _ = _ := by
        simpa using poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun i q => Qq.indicator (fun y => W y i) q *
            fderiv ℝ φ q (EuclideanSpace.single i 1))
          (fun i hi => hWiGradIntegrable φ hφ hφc i)
  have hdivIndIntegral (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      ∫ q, divInd q * φ q ∂volume =
        ∑ i : Fin d, ∫ q, Qq.indicator (DW i i) q * φ q ∂volume := by
    calc
      _ = ∫ q, ∑ i : Fin d, Qq.indicator (DW i i) q * φ q ∂volume := by
            congr 1
            funext q
            rw [Finset.sum_mul]
      _ = _ := by
            simpa using poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
              (fun i q => Qq.indicator (DW i i) q * φ q)
              (fun i hi => hDWphiIntegrable φ hφ hφc i)
  have hweakDiv (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      -∫ q, inner ℝ (Qq.indicator W q) (gradient φ q) ∂volume =
        ∫ q, divInd q * φ q ∂volume := by
    calc
      _ = -(∑ i : Fin d, ∫ q, Qq.indicator (fun y => W y i) q *
          fderiv ℝ φ q (EuclideanSpace.single i 1) ∂volume) := by rw [hinnerIntegral φ hφ hφc]
      _ = ∑ i : Fin d, ∫ q, Qq.indicator (DW i i) q * φ q ∂volume := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hweak i i φ hφ hφc]
            simp
      _ = _ := (hdivIndIntegral φ hφ hφc).symm
  have hdivIndLoc : LocallyIntegrable divInd volume := by
    apply locallyIntegrable_finsetSum (Finset.univ : Finset (Fin d))
    intro i hi
    exact (hmemDW i i).locallyIntegrable (by norm_num)
  have hgIndicatorMem : MemLp (Qq.indicator g) (⊤ : ℝ≥0∞) volume := by
    rw [memLp_indicator_iff_restrict hQqMeas.nullMeasurableSet]
    exact hgMem
  have hgIndicatorLoc : LocallyIntegrable (Qq.indicator g) volume :=
    hgIndicatorMem.locallyIntegrable le_top
  have hdivTestEq (φ : GKEK.Pos d → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) :
      ∫ q, φ q * divInd q ∂volume = ∫ q, φ q * Qq.indicator g q ∂volume := by
    calc
      _ = ∫ q, divInd q * φ q ∂volume := by
            congr 1
            funext q
            ring
      _ = -∫ q, inner ℝ (Qq.indicator W q) (gradient φ q) ∂volume :=
            (hweakDiv φ hφ hφc).symm
      _ = ∫ q, Qq.indicator g q * φ q ∂volume := hdivIndicator φ hφ hφc
      _ = _ := by
            congr 1
            funext q
            ring
  have hdivIndEq : ∀ᵐ q ∂volume, divInd q = Qq.indicator g q :=
    ae_eq_of_integral_contDiff_smul_eq hdivIndLoc hgIndicatorLoc (by
      intro φ hφ hφc
      simpa [smul_eq_mul, mul_comm] using hdivTestEq φ hφ hφc)
  have hdivAEQ : ∀ᵐ q ∂μq, (∑ i : Fin d, DW i i q) = g q := by
    apply (ae_restrict_iff' hQqMeas).2
    filter_upwards [hdivIndEq] with q hq
    intro hqQ
    simpa [divInd, hqQ] using hq
  have hdivIntegral :
      ∫ q in Qq, a q * g q ∂volume =
        ∫ q in Qq, a q * (∑ i : Fin d, DW i i q) ∂volume := by
    apply integral_congr_ae
    filter_upwards [hdivAEQ] with q hq
    exact congrArg (fun x : ℝ => a q * x) hq.symm
  have hpairing :
      ∫ q in Qq, a q * g q ∂volume =
        -(∑ i : Fin d, ∑ j : Fin d,
          ∫ q in Qq, M i j q * DW j i q ∂volume)
          - ∫ q in Qq, inner ℝ (Nv q) (W q) ∂volume
          + ∫ q in Qq, inner ℝ (Sv q) (W q) ∂volume := by
    rw [hdivIntegral]
    exact hpairW
  have hcenterIdentity :
      (eLpNorm (fun q => a q - m) 1 μq).toReal =
        ∫ q in Qq, a q * g q ∂volume := by
    calc
      _ = ∫ q in Qq, |a q - m| ∂volume := hcenterL1Norm
      _ = _ := hcenterPair'.symm
  have hsequenceQ : ∀ m, ContDiff ℝ ∞ (Wm m) ∧ HasCompactSupport (Wm m) ∧
      tsupport (Wm m) ⊆ Qq := by
    intro m
    exact ⟨(hsequence m).1, (hsequence m).2.1, (hsequence m).2.2.1⟩
  have hvalueQ (i : Fin d) : Tendsto
      (fun m => eLpNorm (fun q => Wm m q i - W q i) 2 μq) atTop (𝓝 0) := by
    have hnorm (m : ℕ) : eLpNorm
        (fun q => Qq.indicator (fun y => Wm m y i) q -
          Qq.indicator (fun y => W y i) q) 2 volume =
        eLpNorm (fun q => Wm m q i - W q i) 2 μq := by
      have heq : (fun q => Qq.indicator (fun y => Wm m y i) q -
          Qq.indicator (fun y => W y i) q) =
          Qq.indicator (fun q => Wm m q i - W q i) := by
        funext q
        by_cases hq : q ∈ Qq <;> simp [hq]
      calc
        _ = eLpNorm (Qq.indicator (fun q => Wm m q i - W q i)) 2 volume := by
          rw [heq]
        _ = _ := by
          simpa [μq] using
            (eLpNorm_indicator_eq_eLpNorm_restrict hQqMeas.nullMeasurableSet
              (f := fun q => Wm m q i - W q i) (p := (2 : ℝ≥0∞)) (μ := volume))
    simpa only [hnorm] using hvalue i
  have hcomponentSupport (m : ℕ) (i : Fin d) :
      tsupport (fun q => Wm m q i) ⊆ tsupport (Wm m) := by
    change tsupport ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ Wm m) ⊆ tsupport (Wm m)
    exact tsupport_comp_subset (map_zero _) (Wm m)
  have hderivativeSupport (m : ℕ) (i j : Fin d) :
      tsupport (fun q => fderiv ℝ (fun y => Wm m y i) q (EuclideanSpace.single j 1)) ⊆ Qq :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1)).trans
      ((hcomponentSupport m i).trans (hsequenceQ m).2.2)
  have hderivativeIndicator (m : ℕ) (i j : Fin d) :
      Qq.indicator (fun q => fderiv ℝ (fun y => Wm m y i) q
        (EuclideanSpace.single j 1)) =
      fun q => fderiv ℝ (fun y => Wm m y i) q (EuclideanSpace.single j 1) :=
    poissonPairIndicatorEqSelfOfTsupportSubset (hderivativeSupport m i j)
  have hderivativeQ (i j : Fin d) : Tendsto
      (fun m => eLpNorm
        (fun q => fderiv ℝ (fun y => Wm m y i) q (EuclideanSpace.single j 1) - DW i j q)
        2 μq) atTop (𝓝 0) := by
    have hnorm (m : ℕ) : eLpNorm
        (fun q => fderiv ℝ (fun y => Wm m y i) q (EuclideanSpace.single j 1) -
          Qq.indicator (DW i j) q) 2 volume =
        eLpNorm (fun q => fderiv ℝ (fun y => Wm m y i) q
          (EuclideanSpace.single j 1) - DW i j q) 2 μq := by
      have heq : (fun q => fderiv ℝ (fun y => Wm m y i) q (EuclideanSpace.single j 1) -
          Qq.indicator (DW i j) q) =
          Qq.indicator (fun q => fderiv ℝ (fun y => Wm m y i) q
            (EuclideanSpace.single j 1) - DW i j q) := by
        funext q
        by_cases hq : q ∈ Qq
        · simp [hq]
        · have hzero := congrFun (hderivativeIndicator m i j) q
          simp [hq] at hzero
          simp [hq, hzero]
      calc
        _ = eLpNorm (Qq.indicator (fun q => fderiv ℝ (fun y => Wm m y i) q
            (EuclideanSpace.single j 1) - DW i j q)) 2 volume := by
          rw [heq]
        _ = _ := by
          simpa [μq] using
            (eLpNorm_indicator_eq_eLpNorm_restrict hQqMeas.nullMeasurableSet
              (f := fun q => fderiv ℝ (fun y => Wm m y i) q
                (EuclideanSpace.single j 1) - DW i j q)
              (p := (2 : ℝ≥0∞)) (μ := volume))
    simpa only [hnorm] using hderivative i j
  have hvalueAEQ : ∀ᵐ q ∂μq, Tendsto (fun m => Wm m q) atTop (𝓝 (W q)) := by
    apply (ae_restrict_iff' hQqMeas).2
    filter_upwards [hae] with q hq
    intro hqQ
    simpa [hqQ] using hq
  have hsequenceBound : ∀ m q, ‖Wm m q‖ ≤ B := by
    intro m q
    exact (hsequence m).2.2.2 q
  have hW2 : MemLp W 2 μq := hW.mono_exponent (by norm_num)
  have hWcoord (i : Fin d) : MemLp (fun q => W q i) 2 μq := by
    have h := (memLp_indicator_iff_restrict hQqMeas.nullMeasurableSet).1 (hmemW i)
    simpa [μq] using h
  have hDWcoord (i j : Fin d) : MemLp (DW i j) 2 μq := by
    have h := (memLp_indicator_iff_restrict hQqMeas.nullMeasurableSet).1 (hmemDW i j)
    simpa [μq] using h
  have hW2Bound : (eLpNorm W 2 μq).toReal ≤ Vfac * B := by
    have hvol : μq Set.univ = ENNReal.ofReal (L ^ d) := by
      simp [μq, hQqVol]
    have hroot : (μq Set.univ ^ (1 / 2 : ℝ)).toReal = L ^ ((d : ℝ) / 2) := by
      rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL)]
      congr 1
      ring
    have hVfac : Vfac = L ^ ((d : ℝ) / 2) := by
      dsimp [Vfac]
      rw [hQqVol, ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL)]
      congr 1
      ring
    have hrootTop : μq Set.univ ^ (1 / 2 : ℝ) < ⊤ := by
      apply ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      rw [hvol]
      exact ENNReal.ofReal_ne_top
    have hWmulTop : eLpNorm W (⊤ : ℝ≥0∞) μq *
        μq Set.univ ^ (1 / 2 : ℝ) < ⊤ :=
      ENNReal.mul_lt_top hW.eLpNorm_lt_top hrootTop
    have hWcompare : eLpNorm W 2 μq ≤ eLpNorm W (⊤ : ℝ≥0∞) μq *
        μq Set.univ ^ (1 / 2 : ℝ) := by
      simpa [μq, Measure.restrict_apply_univ] using
        (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (2 : ℝ≥0∞)) (q := ⊤) (by norm_num) hW.aestronglyMeasurable)
    calc
      (eLpNorm W 2 μq).toReal ≤
          (eLpNorm W (⊤ : ℝ≥0∞) μq * μq Set.univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hWmulTop.ne hWcompare
      _ = B * Vfac := by
        rw [ENNReal.toReal_mul, hroot, ← hVfac]
      _ = Vfac * B := by ring
  have hVfacNonneg : 0 ≤ Vfac := Real.sqrt_nonneg _
  have hWcoordNormBound (i : Fin d) :
      (eLpNorm (fun q => W q i) 2 μq).toReal ≤ Vfac * B := by
    have hcoordNorm : eLpNorm (fun q => W q i) 2 μq ≤ eLpNorm W 2 μq :=
      eLpNorm_mono_ae (hWcoord i).aestronglyMeasurable
        (ae_of_all μq fun q => PiLp.norm_apply_le (W q) i)
    exact (ENNReal.toReal_mono hW2.eLpNorm_lt_top.ne hcoordNorm).trans hW2Bound
  let dVec : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
    WithLp.toLp 2 (fun ij : Fin d × Fin d => DW ij.2 ij.1 q)
  let dFrob : GKEK.Pos d → ℝ := fun q =>
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2)
  have hdVecMem : MemLp dVec 2 μq := by
    rw [memLp_piLp_iff]
    intro ij
    simpa [dVec] using hDWcoord ij.2 ij.1
  have hdVecNorm (q : GKEK.Pos d) : ‖dVec q‖ = dFrob q := by
    simp only [EuclideanSpace.norm_eq, dVec, Real.norm_eq_abs, sq_abs]
    congr 1
    calc
      (∑ ij : Fin d × Fin d, (DW ij.2 ij.1 q) ^ 2) =
          ∑ i : Fin d, ∑ j : Fin d, (DW i j q) ^ 2 := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      _ = _ := rfl
  have hdNormEq : eLpNorm (fun q => ‖dVec q‖) 2 μq = eLpNorm dFrob 2 μq := by
    apply eLpNorm_congr_ae
    exact ae_of_all μq hdVecNorm
  have hdcoordNorm (i j : Fin d) :
      eLpNorm (DW i j) 2 μq ≤ eLpNorm dFrob 2 μq := by
    calc
      eLpNorm (DW i j) 2 μq ≤ eLpNorm (fun q => ‖dVec q‖) 2 μq := by
        apply eLpNorm_mono_ae (hDWcoord i j).aestronglyMeasurable
        filter_upwards [] with q
        simpa [dVec] using PiLp.norm_apply_le (dVec q) (j, i)
      _ = eLpNorm dFrob 2 μq := hdNormEq
  have hdFrobFinite : eLpNorm dFrob 2 μq < ⊤ := by
    calc
      eLpNorm dFrob 2 μq = eLpNorm (fun q => ‖dVec q‖) 2 μq := hdNormEq.symm
      _ = eLpNorm dVec 2 μq := by
        rw [eLpNorm_norm dVec hdVecMem.aestronglyMeasurable]
      _ < ⊤ := hdVecMem.eLpNorm_lt_top
  have hDtopBound : (eLpNorm dFrob 2 μq).toReal ≤ 2 * P := by
    have hbound' : B + (eLpNorm dFrob 2 μq).toReal ≤
        P * (eLpNorm g (⊤ : ℝ≥0∞) μq).toReal := hbound
    have hDle : (eLpNorm dFrob 2 μq).toReal ≤
        P * (eLpNorm g (⊤ : ℝ≥0∞) μq).toReal := by
      linarith [hB, hbound']
    exact hDle.trans hbound2
  have hBbound : B ≤ 2 * P := by
    have hbound' : B + (eLpNorm dFrob 2 μq).toReal ≤
        P * (eLpNorm g (⊤ : ℝ≥0∞) μq).toReal := hbound
    have hPprod : P * (eLpNorm g (⊤ : ℝ≥0∞) μq).toReal ≤ 2 * P := hbound2
    calc
      B ≤ B + (eLpNorm dFrob 2 μq).toReal :=
        le_add_of_nonneg_right ENNReal.toReal_nonneg
      _ ≤ P * (eLpNorm g (⊤ : ℝ≥0∞) μq).toReal := hbound'
      _ ≤ 2 * P := hPprod
  let MsumE : ℝ≥0∞ := ∑ j : Fin d, ∑ i : Fin d, eLpNorm (M i j) 2 μq
  let NsumE : ℝ≥0∞ := ∑ j : Fin d, eLpNorm (N j) 2 μq
  let SsumE : ℝ≥0∞ := ∑ j : Fin d, eLpNorm (S j) 1 μq
  have hMNreal : MsumE.toReal + NsumE.toReal ≤
      Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal := by
    have hbound' : MsumE + NsumE ≤
        ENNReal.ofReal Ctensor * eLpNorm G 2 (volume.restrict Q) := hMNbound
    have h := ENNReal.toReal_mono hRhsGlt.ne hbound'
    rw [ENNReal.toReal_add hMsumlt.ne hNsumlt.ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hCtensor] at h
    exact h
  have hMsumrealEq : MsumE.toReal =
      ∑ j : Fin d, ∑ i : Fin d, (eLpNorm (M i j) 2 μq).toReal := by
    dsimp [MsumE]
    rw [ENNReal.toReal_sum (fun j hj =>
      (ENNReal.sum_lt_top.mpr (fun i hi => hMfinite i j)).ne)]
    congr 1
    funext j
    exact ENNReal.toReal_sum (fun i hi => (hMfinite i j).ne)
  have hNsumrealEq : NsumE.toReal =
      ∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal := by
    dsimp [NsumE]
    exact ENNReal.toReal_sum (fun j hj => (hNfinite j).ne)
  have hSsumrealEq : SsumE.toReal =
      ∑ j : Fin d, (eLpNorm (S j) 1 μq).toReal := by
    dsimp [SsumE]
    exact ENNReal.toReal_sum (fun j hj => (hSfinite j).ne)
  have hMsumBound :
      (∑ i : Fin d, ∑ j : Fin d, (eLpNorm (M i j) 2 μq).toReal) ≤
        Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal := by
    rw [Finset.sum_comm, ← hMsumrealEq]
    have hNnonneg : 0 ≤ NsumE.toReal := ENNReal.toReal_nonneg
    linarith [hMNreal]
  have hNsumBound :
      (∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal) ≤
        Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal := by
    rw [← hNsumrealEq]
    have hMnonneg : 0 ≤ MsumE.toReal := ENNReal.toReal_nonneg
    linarith [hMNreal]
  have hSsumBound : SsumE.toReal ≤
      Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal := by
    have hbound' : SsumE ≤ ENNReal.ofReal Ctensor * eLpNorm r 1 (volume.restrict Q) :=
      hSbound
    have h := ENNReal.toReal_mono hRhsRlt.ne hbound'
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCtensor] at h
    exact h
  have hSsumBound' :
      (∑ j : Fin d, (eLpNorm (S j) 1 μq).toReal) ≤
        Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal := by
    rw [← hSsumrealEq]
    exact hSsumBound
  have hDcoordReal (i j : Fin d) :
      (eLpNorm (DW i j) 2 μq).toReal ≤ (eLpNorm dFrob 2 μq).toReal := by
    exact ENNReal.toReal_mono hdFrobFinite.ne (hdcoordNorm i j)
  have hMterm (i j : Fin d) :
      |∫ q in Qq, M i j q * DW j i q ∂volume| ≤
        (eLpNorm (M i j) 2 μq).toReal * (eLpNorm dFrob 2 μq).toReal := by
    have hInt := poissonPairMemLpProduct_integrable (M i j) (DW j i)
      (hMmem i j) (hDWcoord j i)
    have hHolder := poissonPairL2Holder (M i j) (DW j i) (hMmem i j) (hDWcoord j i)
    have h := calc
      |∫ q, M i j q * DW j i q ∂μq| ≤
          ∫ q, |M i j q * DW j i q| ∂μq := abs_integral_le_integral_abs
      _ = ∫ q, ‖M i j q‖ * ‖DW j i q‖ ∂μq := by
        apply integral_congr_ae
        filter_upwards [] with q
        simp [Real.norm_eq_abs, abs_mul]
      _ ≤ (eLpNorm (M i j) 2 μq).toReal *
          (eLpNorm (DW j i) 2 μq).toReal := hHolder
      _ ≤ (eLpNorm (M i j) 2 μq).toReal *
          (eLpNorm dFrob 2 μq).toReal :=
            mul_le_mul_of_nonneg_left (hDcoordReal j i) ENNReal.toReal_nonneg
    simpa [μq] using h
  have hMsumAbs :
      |∑ i : Fin d, ∑ j : Fin d,
          ∫ q in Qq, M i j q * DW j i q ∂volume| ≤
        (∑ i : Fin d, ∑ j : Fin d, (eLpNorm (M i j) 2 μq).toReal) *
          (eLpNorm dFrob 2 μq).toReal := by
    calc
      _ ≤ ∑ i : Fin d, |∑ j : Fin d,
          ∫ q in Qq, M i j q * DW j i q ∂volume| := by
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          |∫ q in Qq, M i j q * DW j i q ∂volume| := by
            apply Finset.sum_le_sum
            intro i hi
            exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          (eLpNorm (M i j) 2 μq).toReal * (eLpNorm dFrob 2 μq).toReal := by
            apply Finset.sum_le_sum
            intro i hi
            apply Finset.sum_le_sum
            intro j hj
            exact hMterm i j
      _ = _ := by
        calc
          ∑ i : Fin d, ∑ j : Fin d,
              (eLpNorm (M i j) 2 μq).toReal * (eLpNorm dFrob 2 μq).toReal =
              ∑ i : Fin d, ((∑ j : Fin d, (eLpNorm (M i j) 2 μq).toReal) *
                (eLpNorm dFrob 2 μq).toReal) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  rw [← Finset.sum_mul]
          _ = (∑ i : Fin d, ∑ j : Fin d, (eLpNorm (M i j) 2 μq).toReal) *
              (eLpNorm dFrob 2 μq).toReal := by rw [← Finset.sum_mul]
  have hWcomponentAE (j : Fin d) : ∀ᵐ q ∂μq, ‖W q j‖ ≤ B := by
    filter_upwards [hWboundB] with q hq
    exact (PiLp.norm_apply_le (W q) j).trans hq
  have hNterm (j : Fin d) :
      |∫ q, N j q * W q j ∂μq| ≤
        (eLpNorm (N j) 2 μq).toReal * (Vfac * B) := by
    have hHolder := poissonPairL2Holder (N j) (fun q => W q j)
      (hNmem j) (hWcoord j)
    have hWcoordBound := hWcoordNormBound j
    calc
      |∫ q, N j q * W q j ∂μq| ≤
          ∫ q, |N j q * W q j| ∂μq := abs_integral_le_integral_abs
      _ = ∫ q, ‖N j q‖ * ‖W q j‖ ∂μq := by
        apply integral_congr_ae
        filter_upwards [] with q
        simp [Real.norm_eq_abs, abs_mul]
      _ ≤ (eLpNorm (N j) 2 μq).toReal *
          (eLpNorm (fun q => W q j) 2 μq).toReal := hHolder
      _ ≤ (eLpNorm (N j) 2 μq).toReal * (Vfac * B) :=
            mul_le_mul_of_nonneg_left hWcoordBound ENNReal.toReal_nonneg
  have hNdecomp : ∫ q, inner ℝ (Nv q) (W q) ∂μq =
      ∑ j : Fin d, ∫ q, N j q * W q j ∂μq := by
    have hinner (q : GKEK.Pos d) : inner ℝ (Nv q) (W q) =
        ∑ j : Fin d, N j q * W q j := by
      simpa [Nv] using poissonPairInner_eq_sum (Nv q) (W q)
    calc
      _ = ∫ q, ∑ j : Fin d, N j q * W q j ∂μq := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact hinner q
      _ = _ := by
        exact poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j q => N j q * W q j)
          (fun j hj => poissonPairMemLpProduct_integrable (N j) (fun q => W q j)
            (hNmem j) (hWcoord j))
  have hNsumAbs : |∫ q, inner ℝ (Nv q) (W q) ∂μq| ≤
      (∑ j : Fin d, (eLpNorm (N j) 2 μq).toReal) * (Vfac * B) := by
    calc
      _ = |∑ j : Fin d, ∫ q, N j q * W q j ∂μq| := by rw [hNdecomp]
      _ ≤ ∑ j : Fin d, |∫ q, N j q * W q j ∂μq| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d,
          (eLpNorm (N j) 2 μq).toReal * (Vfac * B) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hNterm j
      _ = _ := by rw [← Finset.sum_mul]
  have hSprodInt (j : Fin d) : Integrable (fun q => S j q * W q j) μq := by
    have hSabs : Integrable (fun q => ‖S j q‖) μq :=
      (memLp_one_iff_integrable.mp (hSmem j)).norm
    apply (hSabs.mul_const B).mono'
      ((hSmem j).aestronglyMeasurable.mul (hWcoord j).aestronglyMeasurable)
    filter_upwards [hWcomponentAE j] with q hq
    calc
      ‖S j q * W q j‖ = ‖S j q‖ * ‖W q j‖ := norm_mul _ _
      _ ≤ ‖S j q‖ * B := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
  have hSterm (j : Fin d) :
      |∫ q, S j q * W q j ∂μq| ≤ B * (eLpNorm (S j) 1 μq).toReal := by
    have hSabs : Integrable (fun q => ‖S j q‖) μq :=
      (memLp_one_iff_integrable.mp (hSmem j)).norm
    have hSone := poissonPair_eLpNorm_one_toReal_eq_integral_norm (hSmem j)
    calc
      |∫ q, S j q * W q j ∂μq| ≤
          ∫ q, |S j q * W q j| ∂μq := abs_integral_le_integral_abs
      _ = ∫ q, ‖S j q * W q j‖ ∂μq := by
        apply integral_congr_ae
        filter_upwards [] with q
        rw [Real.norm_eq_abs]
      _ ≤ ∫ q, ‖S j q‖ * B ∂μq := by
        apply integral_mono_ae (hSprodInt j).norm (hSabs.mul_const B)
        filter_upwards [hWcomponentAE j] with q hq
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = B * (eLpNorm (S j) 1 μq).toReal := by
        rw [integral_mul_const, hSone]
        ring
  have hSdecomp : ∫ q, inner ℝ (Sv q) (W q) ∂μq =
      ∑ j : Fin d, ∫ q, S j q * W q j ∂μq := by
    have hinner (q : GKEK.Pos d) : inner ℝ (Sv q) (W q) =
        ∑ j : Fin d, S j q * W q j := by
      simpa [Sv] using poissonPairInner_eq_sum (Sv q) (W q)
    calc
      _ = ∫ q, ∑ j : Fin d, S j q * W q j ∂μq := by
        apply integral_congr_ae
        filter_upwards [] with q
        exact hinner q
      _ = _ := by
        exact poissonPairIntegralFinsetSum (Finset.univ : Finset (Fin d))
          (fun j q => S j q * W q j) (fun j hj => hSprodInt j)
  have hSsumAbs : |∫ q, inner ℝ (Sv q) (W q) ∂μq| ≤
      B * (∑ j : Fin d, (eLpNorm (S j) 1 μq).toReal) := by
    calc
      _ = |∑ j : Fin d, ∫ q, S j q * W q j ∂μq| := by rw [hSdecomp]
      _ ≤ ∑ j : Fin d, |∫ q, S j q * W q j ∂μq| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin d, B * (eLpNorm (S j) 1 μq).toReal := by
        apply Finset.sum_le_sum
        intro j hj
        exact hSterm j
      _ = _ := by rw [← Finset.mul_sum]
  have hpairUpper : ∫ q in Qq, a q * g q ∂volume ≤
      Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal *
          (eLpNorm dFrob 2 μq).toReal +
        Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal * (Vfac * B) +
        B * (Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal) := by
    rw [hpairing]
    have hMAbs' := hMsumAbs.trans (mul_le_mul_of_nonneg_right hMsumBound
      ENNReal.toReal_nonneg)
    have hNAbs' := hNsumAbs.trans (mul_le_mul_of_nonneg_right hNsumBound
      (mul_nonneg (Real.sqrt_nonneg _) hB))
    have hSAbs' := hSsumAbs.trans (mul_le_mul_of_nonneg_left hSsumBound' hB)
    have hMAbs'' : |∑ i : Fin d, ∑ j : Fin d,
        ∫ q in Qq, M i j q * DW j i q ∂volume| ≤
        Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal *
          (eLpNorm dFrob 2 μq).toReal := by simpa [μq] using hMAbs'
    have hNAbs'' : |∫ q in Qq, inner ℝ (Nv q) (W q) ∂volume| ≤
        Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal * (Vfac * B) := by
      simpa [μq] using hNAbs'
    have hSAbs'' : |∫ q in Qq, inner ℝ (Sv q) (W q) ∂volume| ≤
        B * (Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal) := by
      simpa [μq] using hSAbs'
    linarith [hMAbs'', hNAbs'', hSAbs'',
      neg_le_abs (∑ i : Fin d, ∑ j : Fin d,
        ∫ q in Qq, M i j q * DW j i q ∂volume),
      neg_le_abs (∫ q in Qq, inner ℝ (Nv q) (W q) ∂volume),
      le_abs_self (∫ q in Qq, inner ℝ (Sv q) (W q) ∂volume)]
  have hGrealNonneg : 0 ≤ (eLpNorm G 2 (volume.restrict Q)).toReal :=
    ENNReal.toReal_nonneg
  have hrrealNonneg : 0 ≤ (eLpNorm r 1 (volume.restrict Q)).toReal :=
    ENNReal.toReal_nonneg
  have hroughEstimate : ∫ q in Qq, a q * g q ∂volume ≤
      Ctensor * (2 * P) * (1 + Vfac) *
          (eLpNorm G 2 (volume.restrict Q)).toReal +
        Ctensor * (2 * P) * (eLpNorm r 1 (volume.restrict Q)).toReal := by
    calc
      _ ≤ Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal *
            (eLpNorm dFrob 2 μq).toReal +
          Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal * (Vfac * B) +
          B * (Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal) := hpairUpper
      _ ≤ Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal * (2 * P) +
            Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal *
              (Vfac * (2 * P)) +
            (2 * P) * (Ctensor * (eLpNorm r 1 (volume.restrict Q)).toReal) := by
          have hGcoeff : 0 ≤ Ctensor * (eLpNorm G 2 (volume.restrict Q)).toReal :=
            mul_nonneg hCtensor hGrealNonneg
          have hVbound : Vfac * B ≤ Vfac * (2 * P) :=
            mul_le_mul_of_nonneg_left hBbound hVfacNonneg
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hDtopBound hGcoeff)
            (mul_le_mul_of_nonneg_left hVbound hGcoeff))
            (mul_le_mul_of_nonneg_right hBbound
              (mul_nonneg hCtensor hrrealNonneg))
      _ = Ctensor * (2 * P) * (1 + Vfac) *
            (eLpNorm G 2 (volume.restrict Q)).toReal +
          Ctensor * (2 * P) * (eLpNorm r 1 (volume.restrict Q)).toReal := by ring
  have hcoeffNonneg : 0 ≤ Ctensor * (2 * P) :=
    mul_nonneg hCtensor (mul_nonneg (by norm_num) hP)
  have hcoeffG : Ctensor * (2 * P) * (1 + Vfac) ≤
      Ctensor * (2 * P) * (2 + Vfac) := by
    apply mul_le_mul_of_nonneg_left _ hcoeffNonneg
    linarith
  have hcoeffR : Ctensor * (2 * P) ≤
      Ctensor * (2 * P) * (2 + Vfac) := by
    calc
      Ctensor * (2 * P) = Ctensor * (2 * P) * 1 := by ring
      _ ≤ Ctensor * (2 * P) * (2 + Vfac) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeffNonneg
  have hfinalBound : (eLpNorm (fun q => a q - m) 1 μq).toReal ≤
      C_Q * ((eLpNorm G 2 (volume.restrict Q)).toReal +
        (eLpNorm r 1 (volume.restrict Q)).toReal) := by
    calc
      _ = ∫ q in Qq, a q * g q ∂volume := hcenterIdentity
      _ ≤ Ctensor * (2 * P) * (1 + Vfac) *
            (eLpNorm G 2 (volume.restrict Q)).toReal +
          Ctensor * (2 * P) * (eLpNorm r 1 (volume.restrict Q)).toReal :=
            hroughEstimate
      _ ≤ Ctensor * (2 * P) * (2 + Vfac) *
            ((eLpNorm G 2 (volume.restrict Q)).toReal +
              (eLpNorm r 1 (volume.restrict Q)).toReal) := by
          calc
            _ ≤ Ctensor * (2 * P) * (2 + Vfac) *
                  (eLpNorm G 2 (volume.restrict Q)).toReal +
                Ctensor * (2 * P) * (2 + Vfac) *
                  (eLpNorm r 1 (volume.restrict Q)).toReal :=
                    add_le_add (mul_le_mul_of_nonneg_right hcoeffG hGrealNonneg)
                      (mul_le_mul_of_nonneg_right hcoeffR hrrealNonneg)
            _ = _ := by ring
      _ ≤ C_Q * ((eLpNorm G 2 (volume.restrict Q)).toReal +
            (eLpNorm r 1 (volume.restrict Q)).toReal) := by
          dsimp [C_Q]
          have hnormSum : 0 ≤ (eLpNorm G 2 (volume.restrict Q)).toReal +
              (eLpNorm r 1 (volume.restrict Q)).toReal :=
            add_nonneg hGrealNonneg hrrealNonneg
          calc
            _ ≤ Ctensor * (2 * P) * (2 + Vfac) *
                  ((eLpNorm G 2 (volume.restrict Q)).toReal +
                    (eLpNorm r 1 (volume.restrict Q)).toReal) +
                ((eLpNorm G 2 (volume.restrict Q)).toReal +
                  (eLpNorm r 1 (volume.restrict Q)).toReal) := by
                    exact le_add_of_nonneg_right hnormSum
            _ = _ := by ring
  refine ⟨Wm, hsequenceQ, hvalueQ, hderivativeQ, hsequenceBound,
    hvalueAEQ, hcenterIdentity, hpairing, hfinalBound⟩


end GKEK.Internal.Wells
