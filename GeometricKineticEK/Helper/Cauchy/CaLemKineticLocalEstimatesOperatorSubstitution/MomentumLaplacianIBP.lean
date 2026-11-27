/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-!
# Weak momentum integration by parts for the momentum Laplacian
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem spacetimeQ_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
  change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
    (WithLp.ofLp z.2).1)
  exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)

private theorem spacetimeMomentumPartial_contDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) :=
    spacetimeQ_contDiff.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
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

private theorem spacetimeMomentumPartial_zero_outside {d : ℕ}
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

private theorem spacetimeMomentumPartial_tsupport_subset {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := spacetimeMomentumPartial_zero_outside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem spacetimeMomentumPartial_hasCompactSupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hψ)
  exact (subset_tsupport _).trans (spacetimeMomentumPartial_tsupport_subset ψ i)

private theorem spacetimeMomentumPartial_eq_gradP {d : ℕ}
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

private theorem spacetimeLapP_eq_sum_secondPartial {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × Phase d) :
    GKEK.lapP ψ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) := by
    have hp : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hp
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hψ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z =
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    change fderiv ℝ
        (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) = _
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem integrable_mul_smoothCompact_of_locallyMemLp {d : ℕ}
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

private theorem weakMomentumGradientSpacetime_lapP_IBP {d : ℕ}
    {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupp : tsupport ψ ⊆ D) :
    ∫ z in D, u z * GKEK.lapP ψ z ∂volume =
      -∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
  let φi : Fin d → ℝ × Phase d → ℝ := fun i z =>
    GKEK.spacetimeMomentumPartial ψ i z
  let sec : Fin d → ℝ × Phase d → ℝ := fun i z =>
    GKEK.spacetimeMomentumPartial (φi i) i z
  have hφi (i : Fin d) : GKEK.IsSmoothCompactTimePhaseTest (φi i) := by
    refine ⟨spacetimeMomentumPartial_contDiff ψ hψ.1 i,
      spacetimeMomentumPartial_hasCompactSupport ψ hψ.2 i⟩
  have hφiD (i : Fin d) : tsupport (φi i) ⊆ D :=
    (spacetimeMomentumPartial_tsupport_subset ψ i).trans hψsupp
  have hsecSmooth (i : Fin d) : ContDiff ℝ ∞ (sec i) :=
    spacetimeMomentumPartial_contDiff (φi i) (hφi i).1 i
  have hsecCompact (i : Fin d) : HasCompactSupport (sec i) :=
    spacetimeMomentumPartial_hasCompactSupport (φi i) (hφi i).2 i
  have hsecD (i : Fin d) : tsupport (sec i) ⊆ D :=
    (spacetimeMomentumPartial_tsupport_subset (φi i) i).trans (hφiD i)
  have huSecInt (i : Fin d) :
      Integrable (fun z => u z * sec i z) (volume.restrict D) :=
    integrable_mul_smoothCompact_of_locallyMemLp D u hG.2.2.1 (sec i)
      (hsecSmooth i) (hsecCompact i) (hsecD i)
  have hGCoordLoc (i : Fin d) :
      GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
    intro K hK hKD
    let coordL : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := (hG.2.2.2.1 K hK hKD).continuousLinearMap_comp coordL
    simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hGradInt (i : Fin d) :
      Integrable (fun z => G z i * φi i z) (volume.restrict D) :=
    integrable_mul_smoothCompact_of_locallyMemLp D (fun z => G z i)
      (hGCoordLoc i) (φi i) (hφi i).1 (hφi i).2 (hφiD i)
  have hweak (i : Fin d) :
      ∫ z in D, u z * sec i z ∂volume =
        -∫ z in D, G z i * φi i z ∂volume := by
    simpa [sec, φi] using hG.2.2.2.2 (φi i) (hφi i) (hφiD i) i
  have hleftSum :
      ∫ z in D, u z * GKEK.lapP ψ z ∂volume =
        ∑ i : Fin d, ∫ z in D, u z * sec i z ∂volume := by
    calc
      _ = ∫ z in D, ∑ i : Fin d, u z * sec i z ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        change u z * GKEK.lapP ψ z = _
        rw [spacetimeLapP_eq_sum_secondPartial ψ hψ.1 z]
        simp only [sec, φi, Finset.mul_sum]
      _ = ∑ i : Fin d, ∫ z in D, u z * sec i z ∂volume := by
        simpa using integral_finsetSum (μ := volume.restrict D) Finset.univ
          (fun i hi => huSecInt i)
  have hrightSum :
      ∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume =
        ∑ i : Fin d, ∫ z in D, G z i * φi i z ∂volume := by
    calc
      _ = ∫ z in D, ∑ i : Fin d, G z i * φi i z ∂volume := by
        apply setIntegral_congr_fun hG.1.measurableSet
        intro z hz
        change inner ℝ (G z) (GKEK.gradP ψ z) = _
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← spacetimeMomentumPartial_eq_gradP ψ i z]
      _ = ∑ i : Fin d, ∫ z in D, G z i * φi i z ∂volume := by
        simpa using integral_finsetSum (μ := volume.restrict D) Finset.univ
          (fun i hi => hGradInt i)
  have hsum :
      (∑ i : Fin d, ∫ z in D, u z * sec i z ∂volume) =
        -∑ i : Fin d, ∫ z in D, G z i * φi i z ∂volume := by
    calc
      _ = ∑ i : Fin d, -(∫ z in D, G z i * φi i z ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hweak i
      _ = _ := by rw [Finset.sum_neg_distrib]
  rw [hleftSum, hsum, hrightSum]

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); the weak
momentum-gradient identity pairs the momentum Laplacian of a smooth compact test with the negative
momentum-gradient pairing (see also the test-derivative identity). -/
theorem weakMomentumGradientSpacetime_lapP_ibp {d : ℕ}
    {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    (∫ z in D, u z * GKEK.lapP ψ z ∂volume) =
      -∫ z in D, inner ℝ (G z) (GKEK.gradP ψ z) ∂volume := by
  exact weakMomentumGradientSpacetime_lapP_IBP hG ψ hψ hψD

end GKEK.Internal.Cauchy

end
