/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Frozen.Defs.gradP

/-!
# Momentum divergence integration by parts for local kinetic estimates
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem momentumIBP_spacetimeMomentumPartial_mul {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (z : ℝ × Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial (f * g) i z =
      f z * GKEK.spacetimeMomentumPartial g i z +
        g z * GKEK.spacetimeMomentumPartial f i z := by
  let σ : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
  have hp : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hp
  have hσ : ContDiff ℝ ∞ σ := by
    change ContDiff ℝ ∞ (fun p => (z.1, Phase.mk z.2.q p))
    exact contDiff_const.prodMk hphase
  have hf' : DifferentiableAt ℝ (f ∘ σ) z.2.p :=
    ((hf.comp hσ).differentiable (by norm_num)) z.2.p
  have hg' : DifferentiableAt ℝ (g ∘ σ) z.2.p :=
    ((hg.comp hσ).differentiable (by norm_num)) z.2.p
  change fderiv ℝ ((f * g) ∘ σ) z.2.p (EuclideanSpace.single i 1) = _
  change fderiv ℝ ((f ∘ σ) * (g ∘ σ)) z.2.p (EuclideanSpace.single i 1) = _
  rw [fderiv_mul hf' hg']
  have hz : Phase.mk z.2.q z.2.p = z.2 := by
    apply (WithLp.equiv 2 (Pos d × Pos d)).injective
    apply Prod.ext
    · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
    · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
  simp [GKEK.spacetimeMomentumPartial, Function.comp_def, σ, hz]

private theorem momentumIBP_spacetimeMomentumCoordinatePartial {d : ℕ}
    (i j : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial (fun y => y.2.p j) i z =
      if i = j then 1 else 0 := by
  unfold GKEK.spacetimeMomentumPartial
  change fderiv ℝ (fun p : Pos d => p j) z.2.p (EuclideanSpace.single i 1) = _
  rw [(PiLp.hasFDerivAt_apply (p := 2) z.2.p j).fderiv]
  simp [PiLp.proj_apply, eq_comm]

private theorem momentumIBP_spacetimeMomentumPartial_eq_gradP {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem momentumIBP_spacetimeMomentumPartial_contDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) := hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have ht : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by
    fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem momentumIBP_spacetimeMomentumPartial_zero_outside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : Pos d => (z.1, Phase.mk z.2.q p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem momentumIBP_spacetimeMomentumPartial_tsupport_subset {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := momentumIBP_spacetimeMomentumPartial_zero_outside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem momentumIBP_spacetimeMomentumPartial_hasCompactSupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hψ)
  exact (subset_tsupport _).trans (momentumIBP_spacetimeMomentumPartial_tsupport_subset ψ i)

private theorem momentumIBP_integrable_mul_smoothCompact_of_locallyMemLp {d : ℕ}
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) (φ : ℝ × Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) :
    Integrable (fun z => f z * φ z) (volume.restrict D) := by
  let K : Set (ℝ × Phase d) := tsupport φ
  have hK : IsCompact K := by simpa [K, HasCompactSupport] using hφc
  have hKD : K ⊆ D := hφD
  have hfK : MemLp f 2 (volume.restrict K) := hf K hK hKD
  have hφLp : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hφK : MemLp φ 2 (volume.restrict K) :=
    hφLp.mono_measure MeasureTheory.Measure.restrict_le_self
  have hprod : MemLp (fun z => f z * φ z) 1 (volume.restrict K) :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hfK hφK
  have hprodK : Integrable (fun z => f z * φ z) (volume.restrict K) :=
    memLp_one_iff_integrable.mp hprod
  have hprodOn : IntegrableOn (fun z => f z * φ z) K volume := hprodK
  have hprodV : Integrable (fun z => f z * φ z) volume := by
    apply hprodOn.integrable_of_forall_notMem_eq_zero
    intro z hz
    have hzφ : φ z = 0 := by
      by_contra hne
      exact hz (subset_tsupport φ (by simpa [Function.mem_support] using hne))
    simp [hzφ]
  exact hprodV.mono_measure MeasureTheory.Measure.restrict_le_self

private theorem momentumIBP_pDivergence {d : ℕ}
    {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupp : tsupport ψ ⊆ D) :
    (∫ z in D, u z *
        (inner ℝ z.2.p (GKEK.gradP ψ z) + (d : ℝ) * ψ z) ∂volume) =
      -∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume := by
  let χ : Fin d → ℝ × Phase d → ℝ := fun i => (fun z : ℝ × Phase d => z.2.p i) * ψ
  have hpVec : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hp (i : Fin d) : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p i) := by
    change ContDiff ℝ ∞
      ((fun p : Pos d => p i) ∘ fun z : ℝ × Phase d => z.2.p)
    have hcoord : ContDiff ℝ ∞ (fun p : Pos d => p i) := by fun_prop
    exact hcoord.comp hpVec
  have hχ (i : Fin d) : GKEK.IsSmoothCompactTimePhaseTest (χ i) := by
    refine ⟨(hp i).mul hψ.1, ?_⟩
    exact hψ.2.mul_left
  have hχD (i : Fin d) : tsupport (χ i) ⊆ D :=
    tsupport_mul_subset_right.trans hψsupp
  have hpartialχ (i : Fin d) (z : ℝ × Phase d) :
      GKEK.spacetimeMomentumPartial (χ i) i z =
        z.2.p i * GKEK.spacetimeMomentumPartial ψ i z + ψ z := by
    have hmul := momentumIBP_spacetimeMomentumPartial_mul
      (fun y : ℝ × Phase d => y.2.p i) ψ (hp i) hψ.1 z i
    have hcoord := momentumIBP_spacetimeMomentumCoordinatePartial i i z
    simpa [χ, hcoord] using hmul
  have huLoc : GKEK.LocallyMemLpOn volume D u := hG.2.2.1
  have hGCoordLoc (i : Fin d) :
      GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
    intro K hK hKD
    let coordL : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := (hG.2.2.2.1 K hK hKD).continuousLinearMap_comp coordL
    simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hLeftInt (i : Fin d) :
      Integrable (fun z => u z * GKEK.spacetimeMomentumPartial (χ i) i z)
        (volume.restrict D) :=
    momentumIBP_integrable_mul_smoothCompact_of_locallyMemLp D u huLoc
      (fun z => GKEK.spacetimeMomentumPartial (χ i) i z)
      (momentumIBP_spacetimeMomentumPartial_contDiff (χ i) (hχ i).1 i)
      (momentumIBP_spacetimeMomentumPartial_hasCompactSupport (χ i) (hχ i).2 i)
      ((momentumIBP_spacetimeMomentumPartial_tsupport_subset (χ i) i).trans (hχD i))
  have hRightInt (i : Fin d) :
      Integrable (fun z => G z i * χ i z) (volume.restrict D) :=
    momentumIBP_integrable_mul_smoothCompact_of_locallyMemLp D (fun z => G z i)
      (hGCoordLoc i) (χ i) (hχ i).1 (hχ i).2 (hχD i)
  have hweak (i : Fin d) :
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial (χ i) i z ∂volume =
        -∫ z in D, G z i * χ i z ∂volume :=
    hG.2.2.2.2 (χ i) (hχ i) (hχD i) i
  have hleftSum :
      (∫ z in D, u z * (inner ℝ z.2.p (GKEK.gradP ψ z) +
        (d : ℝ) * ψ z) ∂volume) =
        ∑ i : Fin d, ∫ z in D,
          u z * GKEK.spacetimeMomentumPartial (χ i) i z ∂volume := by
    calc
      _ = ∫ z in D, ∑ i : Fin d,
          u z * GKEK.spacetimeMomentumPartial (χ i) i z ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        change u z * (inner ℝ z.2.p (GKEK.gradP ψ z) +
          (d : ℝ) * ψ z) = _
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        simp_rw [hpartialχ]
        rw [← Finset.mul_sum]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fin]
        apply congrArg (fun x : ℝ => u z * x)
        apply congrArg (fun x : ℝ => x + (d : ℝ) * ψ z)
        apply Finset.sum_congr rfl
        intro i hi
        rw [← momentumIBP_spacetimeMomentumPartial_eq_gradP ψ i z]
      _ = ∑ i : Fin d, ∫ z in D,
          u z * GKEK.spacetimeMomentumPartial (χ i) i z ∂volume := by
        simpa using integral_finsetSum (μ := volume.restrict D) Finset.univ
          (fun i hi => hLeftInt i)
  have hrightSum :
      (∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume) =
        ∑ i : Fin d, ∫ z in D, G z i * χ i z ∂volume := by
    calc
      _ = ∫ z in D, ∑ i : Fin d, G z i * χ i z ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        change inner ℝ (G z) z.2.p * ψ z = _
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        rw [Finset.sum_mul]
        simp only [χ]
        apply Finset.sum_congr rfl
        intro i hi
        change (G z i * z.2.p i) * ψ z =
          G z i * (z.2.p i * ψ z)
        ring
      _ = ∑ i : Fin d, ∫ z in D, G z i * χ i z ∂volume := by
        simpa using integral_finsetSum (μ := volume.restrict D) Finset.univ
          (fun i hi => hRightInt i)
  have hsum :
      (∑ i : Fin d, ∫ z in D,
        u z * GKEK.spacetimeMomentumPartial (χ i) i z ∂volume) =
      -∑ i : Fin d, ∫ z in D, G z i * χ i z ∂volume := by
    calc
      _ = ∑ i : Fin d, -(∫ z in D, G z i * χ i z ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hweak i
      _ = _ := by rw [Finset.sum_neg_distrib]
  rw [hleftSum, hsum, hrightSum]

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); the
momentum-divergence integration-by-parts identity used in the operator substitution. -/
theorem weakMomentumGradientSpacetime_momentumDivergence_ibp {d : ℕ}
    {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    (∫ z in D, u z *
        (inner ℝ z.2.p (GKEK.gradP ψ z) + (d : ℝ) * ψ z) ∂volume) =
      -∫ z in D, inner ℝ (G z) z.2.p * ψ z ∂volume := by
  exact momentumIBP_pDivergence hG ψ hψ hψD

end GKEK.Internal.Cauchy

end
