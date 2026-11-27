/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyMomentumCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyParabolicPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeightedEstimates

/-!
# Weighted momentum force pairing and absorption bound
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem kfeePartialContDiff (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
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
  have ht : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d =>
        (z.1.1, Phase.mk z.1.2.q z.2)) := ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem kfeePartialZeroOutsideTsupport (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) (i : Fin d) (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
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

private theorem kfeePartialTsupportSubset (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := kfeePartialZeroOutsideTsupport ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem kfeePartialMul (f g : ℝ × Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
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

private theorem kfeeIntegrableMulTest (D : Set (ℝ × Phase d))
    (f ψ : ℝ × Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) (hψc : Continuous ψ)
    (hψK : HasCompactSupport ψ) (hψD : tsupport ψ ⊆ D) :
    Integrable (fun z => f z * ψ z) (volume.restrict D) := by
  let K := tsupport ψ
  have hK : IsCompact K := by simpa [K, tsupport] using hψK.closure
  have hKD : K ⊆ D := hψD
  have hfK : MemLp f 2 (volume.restrict K) := hf K hK hKD
  have hψ : MemLp ψ 2 volume := hψc.memLp_of_hasCompactSupport hψK
  have hψlocal : MemLp ψ 2 (volume.restrict K) :=
    hψ.mono_measure MeasureTheory.Measure.restrict_le_self
  have hprod : MemLp (fun z => f z * ψ z) 1 (volume.restrict K) :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hfK hψlocal
  have hprodK : Integrable (fun z => f z * ψ z) (volume.restrict K) :=
    memLp_one_iff_integrable.mp hprod
  have hprodOn : IntegrableOn (fun z => f z * ψ z) K volume := hprodK
  have hprodV : Integrable (fun z => f z * ψ z) volume := by
    apply hprodOn.integrable_of_forall_notMem_eq_zero
    intro z hz
    have hzψ : ψ z = 0 := by
      by_contra hne
      apply hz
      exact subset_tsupport _ (by simpa [Function.mem_support] using hne)
    simp [hzψ]
  exact hprodV.mono_measure MeasureTheory.Measure.restrict_le_self

private theorem kfeePartialHasCompactSupport (ψ : ℝ × Phase d → ℝ)
    (hψc : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hψc)
  exact (subset_tsupport _).trans (kfeePartialTsupportSubset ψ i)

private theorem kfeeLocallyMemLpCoord (D : Set (ℝ × Phase d))
    (G : ℝ × Phase d → Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  have hGlocal := hG K hK hKD
  let coordL : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := hGlocal.continuousLinearMap_comp coordL
  simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

/-- Smooth-factor momentum product rule used in equation (ca:eq:kinetic-force-energy-error). This is
the test-function part of the weighted weak-gradient calculation. -/
theorem kineticForceEnergyError_smoothMultiplierWeakProduct
    (D : Set (ℝ × Phase d)) (a : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D a G)
    (χ φ : ℝ × Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφD : tsupport φ ⊆ D) (i : Fin d) :
    ∫ z in D, χ z * a z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
      -∫ z in D,
        (χ z * G z i + a z * GKEK.spacetimeMomentumPartial χ i z) * φ z ∂volume := by
  have hχφ : GKEK.IsSmoothCompactTimePhaseTest (χ * φ) := by
    exact ⟨hχ.mul hφ.1, hφ.2.mul_left⟩
  have hχφD : tsupport (χ * φ) ⊆ D :=
    (tsupport_mul_subset_right).trans hφD
  have hcross : GKEK.IsSmoothCompactTimePhaseTest
      (fun z => GKEK.spacetimeMomentumPartial χ i z * φ z) := by
    exact ⟨(kfeePartialContDiff χ hχ i).mul hφ.1,
      hφ.2.mul_left⟩
  have hcrossD :
      tsupport (fun z => GKEK.spacetimeMomentumPartial χ i z * φ z) ⊆ D := by
    exact (tsupport_mul_subset_right).trans hφD
  have hGcoord := kfeeLocallyMemLpCoord D G hweak.2.2.2.1 i
  have hIderiv := kfeeIntegrableMulTest D a
    (fun z => GKEK.spacetimeMomentumPartial (χ * φ) i z)
    hweak.2.2.1 (kfeePartialContDiff (χ * φ) hχφ.1 i).continuous
    (kfeePartialHasCompactSupport (χ * φ) hχφ.2 i)
    ((kfeePartialTsupportSubset (χ * φ) i).trans hχφD)
  have hIcross := kfeeIntegrableMulTest D a
    (fun z => GKEK.spacetimeMomentumPartial χ i z * φ z)
    hweak.2.2.1 hcross.1.continuous hcross.2 hcrossD
  have hIG := kfeeIntegrableMulTest D (fun z => G z i) (χ * φ)
    hGcoord hχφ.1.continuous hχφ.2 hχφD
  have hweakχφ := hweak.2.2.2.2 (χ * φ) hχφ hχφD i
  calc
    ∫ z in D, χ z * a z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in D, a z *
          (χ z * GKEK.spacetimeMomentumPartial φ i z) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            ring
    _ = (∫ z in D, a z * GKEK.spacetimeMomentumPartial (χ * φ) i z ∂volume) -
        ∫ z in D, a z *
          (GKEK.spacetimeMomentumPartial χ i z * φ z) ∂volume := by
            rw [← integral_sub hIderiv hIcross]
            apply integral_congr_ae
            filter_upwards with z
            rw [kfeePartialMul χ φ hχ hφ.1 z i]
            ring
    _ = -(∫ z in D, G z i * (χ z * φ z) ∂volume) -
        ∫ z in D, a z *
          (GKEK.spacetimeMomentumPartial χ i z * φ z) ∂volume := by
            have hweakχφ' :
                ∫ z in D, a z * GKEK.spacetimeMomentumPartial (χ * φ) i z ∂volume =
                  -∫ z in D, G z i * (χ z * φ z) ∂volume := by
              simpa only [Pi.mul_apply] using hweakχφ
            rw [hweakχφ']
    _ = -∫ z in D,
        (χ z * G z i + a z * GKEK.spacetimeMomentumPartial χ i z) * φ z
        ∂volume := by
            have hsum :
                ∫ z in D,
                  (χ z * G z i + a z * GKEK.spacetimeMomentumPartial χ i z) * φ z
                    ∂volume =
                  (∫ z in D, G z i * (χ z * φ z) ∂volume) +
                    ∫ z in D, a z *
                      (GKEK.spacetimeMomentumPartial χ i z * φ z) ∂volume := by
              calc
                ∫ z in D,
                    (χ z * G z i + a z * GKEK.spacetimeMomentumPartial χ i z) * φ z
                    ∂volume =
                    ∫ z in D,
                      (G z i * (χ z * φ z) +
                        a z * (GKEK.spacetimeMomentumPartial χ i z * φ z))
                      ∂volume := by
                        apply integral_congr_ae
                        filter_upwards with z
                        ring
                _ = (∫ z in D, G z i * (χ z * φ z) ∂volume) +
                    ∫ z in D, a z *
                      (GKEK.spacetimeMomentumPartial χ i z * φ z) ∂volume :=
                      integral_add hIG hIcross
            rw [hsum]
            ring


end GKEK.Internal.Cauchy

namespace GKEK.Internal.Cauchy

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option linter.unusedVariables false in
/-- Equation (ca:eq:kinetic-force-energy-error); weighted force pairing and absorption. -/
theorem kineticForceEnergyError
    {d : ℕ} (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (χ : ℝ × Phase d → ℝ) (hχ : GKEK.IsSmoothCompactTimePhaseTest χ)
    (K' : Set (ℝ × Phase d)) (hK' : IsCompact K') (hχK' : tsupport χ ⊆ K')
    (Mρ : ℝ) (hMρ : 0 ≤ Mρ) :
        (∃ C : ℝ, 0 ≤ C ∧ ∀ U : Pos d → ℝ, ∀ D' : Set (ℝ × Phase d), IsOpen D' → K' ⊆ D' →
        LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D')) U → ∀ φ : Phase d → ℝ,
        IsPhaseMollifier φ → ∀ δ : {δ : ℝ // 0 < δ}, (∀ z ∈ K',
        Metric.closedBall z.2 δ.1 ⊆ {x | (z.1,x) ∈ D'}) → ∀ (a : ℝ × Phase d → ℝ)
        (G : ℝ × Phase d → Pos d) (w : ℝ × Phase d → ℝ), LocallyMemLpOn (volume.prod volume)
        D' w → (∀ z ∈ K', GKEK.gibbsDensity U ε z.2 ≤ Mρ) →
        EssentiallyBoundedOn (volume.prod volume) K' a →
        GKEK.HasWeakMomentumGradientSpacetimeOn D' a G →
        MemLp G 2 ((volume.prod volume).restrict K') →
        let Fδ : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2;
        MemLp Fδ 2 ((volume.prod volume).restrict K') ∧ MemLp (momentumDivergence Fδ)
        2 ((volume.prod volume).restrict K') ∧ (∀ᵐ t ∂volume, ∀ x : Phase d, (t,x) ∈ K' → ∀ i,
        ContDiffAt ℝ ∞ (fun p : Pos d => Fδ (t,Phase.mk x.q p) i) x.p) ∧ ∃ Q : ℝ × Phase d →
        Pos d, GKEK.HasWeakMomentumGradientSpacetimeOn D' (fun z => χ z * a z *
        GKEK.gibbsDensity U ε z.2) Q ∧ (∀ᵐ z ∂((volume.prod volume).restrict K'), Q z = (χ z *
        GKEK.gibbsDensity U ε z.2) • G z + (a z * GKEK.gibbsDensity U ε z.2) • GKEK.gradP χ z -
        (ε⁻¹ * χ z * a z * GKEK.gibbsDensity U ε z.2) • z.2.p) ∧
        MemLp Q 2 ((volume.prod volume).restrict K') ∧ ∫ z in K', χ z * a z *
        GKEK.gibbsDensity U ε z.2 * momentumDivergence Fδ z ∂(volume.prod volume) = -∫ z in K',
        inner ℝ (Fδ z) (Q z) ∂(volume.prod volume) ∧ |∫ z in K', inner ℝ (Fδ z) (Q z)
        ∂(volume.prod volume)| ≤ C * (eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal *
        ((eLpNorm a ⊤ ((volume.prod volume).restrict K')).toReal +
        (eLpNorm G 2 ((volume.prod volume).restrict K')).toReal) ∧ (∀ hχnonneg : ∀ z, 0 ≤ χ z,
        |∫ z in K', inner ℝ (Fδ z) (Q z) ∂(volume.prod volume)| ≤ (γ * ε / 2) * ∫ z in K', χ z *
        GKEK.gibbsDensity U ε z.2 * ‖G z‖ ^ 2 ∂(volume.prod volume) + C *
        ((eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal ^ 2 +
        (eLpNorm a ⊤ ((volume.prod volume).restrict K')).toReal *
        (eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal))) ∧ (∀ χ₀ : Phase d → ℝ,
        GKEK.IsPhaseTest χ₀ → ∀ K₀ : Set (Phase d), IsCompact K₀ → tsupport χ₀ ⊆ K₀ → ∀ Mρ₀ : ℝ,
        0 ≤ Mρ₀ → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ U₀ : Pos d → ℝ, ∀ D₀ : Set (Phase d), IsOpen D₀ → K₀ ⊆ D₀ →
        LocallyLipschitzOn (GKEK.projQ D₀) U₀ → ∀ φ₀ : Phase d → ℝ, IsPhaseMollifier φ₀ →
        ∀ δ₀ : {δ : ℝ // 0 < δ}, (∀ x ∈ K₀, Metric.closedBall x δ₀.1 ⊆ D₀) → ∀ (a₀ : Phase d → ℝ)
        (G₀ : Phase d → Pos d) (w₀ : Phase d → ℝ), LocallyMemLpOn volume D₀ w₀ → (∀ x ∈ K₀,
        GKEK.gibbsDensity U₀ ε x ≤ Mρ₀) → EssentiallyBoundedOn volume K₀ a₀ →
        HasWeakMomentumGradientOn D₀ a₀ G₀ → MemLp G₀ 2 (volume.restrict K₀) →
        let F₀ : Phase d → Pos d := fun x => forceCommutator U₀ φ₀ δ₀ (fun z => w₀ z.2) 0 x;
        MemLp F₀ 2 (volume.restrict K₀) ∧
        MemLp (fun x => momentumDivergence (fun z : ℝ × Phase d => F₀ z.2) (0,x))
        2 (volume.restrict K₀) ∧ (∀ x ∈ K₀, ∀ i,
        ContDiffAt ℝ ∞ (fun p : Pos d => F₀ (Phase.mk x.q p) i) x.p) ∧ ∃ Q₀ : Phase d → Pos d,
        HasWeakMomentumGradientOn D₀ (fun x => χ₀ x * a₀ x * GKEK.gibbsDensity U₀ ε x) Q₀ ∧
        (∀ᵐ x ∂(volume.restrict K₀), Q₀ x = (χ₀ x * GKEK.gibbsDensity U₀ ε x) • G₀ x + (a₀ x *
        GKEK.gibbsDensity U₀ ε x) • GKEK.gradP (fun z => χ₀ z.2) (0,x) - (ε⁻¹ * χ₀ x * a₀ x *
        GKEK.gibbsDensity U₀ ε x) • x.p) ∧ MemLp Q₀ 2 (volume.restrict K₀) ∧ ∫ x in K₀, χ₀ x *
        a₀ x * GKEK.gibbsDensity U₀ ε x * momentumDivergence (fun z : ℝ × Phase d => F₀ z.2) (0,x)
        ∂volume = -∫ x in K₀, inner ℝ (F₀ x) (Q₀ x) ∂volume ∧ |∫ x in K₀, inner ℝ (F₀ x) (Q₀ x)
        ∂volume| ≤ C₀ * (eLpNorm F₀ 2 (volume.restrict K₀)).toReal *
        ((eLpNorm a₀ ⊤ (volume.restrict K₀)).toReal + (eLpNorm G₀ 2 (volume.restrict K₀)).toReal)
        ∧ (∀ hχ₀nonneg : (∀ x : Phase d, 0 ≤ χ₀ x), |∫ x in K₀, inner ℝ (F₀ x) (Q₀ x) ∂volume| ≤
        (γ * ε / 2) * ∫ x in K₀, χ₀ x * GKEK.gibbsDensity U₀ ε x * ‖G₀ x‖ ^ 2 ∂volume + C₀ *
        ((eLpNorm F₀ 2 (volume.restrict K₀)).toReal ^ 2 +
        (eLpNorm a₀ ⊤ (volume.restrict K₀)).toReal * (eLpNorm F₀ 2 (volume.restrict K₀)).toReal)))
    := by
  classical
  have hχCont : Continuous χ := hχ.1.continuous
  have hgradχCont : Continuous (GKEK.gradP χ) :=
    (forceEnergyMomentumCutoff χ hχ.1).1
  have hphaseMomentumCont : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hmomentumCont : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    hphaseMomentumCont.comp continuous_snd
  obtain ⟨C, hC, hweighted⟩ :=
    forceEnergyWeightedEstimates (μ := volume.prod volume) K' hK' γ ε hγ hε χ hχCont
      (GKEK.gradP χ) (fun z : ℝ × Phase d => z.2.p) hgradχCont hmomentumCont Mρ hMρ
  refine ⟨⟨C, hC, ?_⟩, ?_⟩
  · intro U D' hD' hK'D' hU φ hφ δ hguard a G w hw hρBound ha hweak hG
    let ρ : ℝ × Phase d → ℝ := fun z => GKEK.gibbsDensity U ε z.2
    let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z * ρ z) • G z + (a z * ρ z) • GKEK.gradP χ z -
        (ε⁻¹ * χ z * a z * ρ z) • z.2.p
    have hpair := forceEnergyParabolicPairing U ε hε D' hD' hU χ hχ.1 K' hK'
      hχK' φ hφ δ hguard a G w hweak hw
    rcases hpair with ⟨hρmeas, hF, hdiv, hFsmooth, hQweak, hQ, hint⟩
    have hρbounds : ∀ᵐ z ∂((volume.prod volume).restrict K'),
        0 ≤ ρ z ∧ ρ z ≤ Mρ := by
      filter_upwards [ae_restrict_mem hK'.measurableSet] with z hz
      refine ⟨?_, hρBound z hz⟩
      dsimp [ρ, GKEK.gibbsDensity]
      exact le_of_lt (Real.exp_pos _)
    have ha' : MemLp a ⊤ ((volume.prod volume).restrict K') := ha
    have hest := hweighted ρ a G F hρmeas hρbounds ha' hG hF
    refine ⟨hF, hdiv, ?_, ⟨Q, hQweak, ?_, hQ, hint, ?_, ?_⟩⟩
    · simpa [F] using hFsmooth
    · filter_upwards with z
      rfl
    · simpa [ρ, F, Q] using hest.1
    · intro hχnonneg
      simpa [ρ, F, Q] using hest.2 hχnonneg
  · intro χ₀ hχ₀ K₀ hK₀ hχ₀K₀ Mρ₀ hMρ₀
    have hχ₀Cont : Continuous χ₀ := hχ₀.1.continuous
    let χlift : ℝ × Phase d → ℝ := fun z => χ₀ z.2
    have hχlift : ContDiff ℝ ∞ χlift := hχ₀.1.comp (by fun_prop)
    have hgradLiftCont : Continuous (GKEK.gradP χlift) :=
      (forceEnergyMomentumCutoff χlift hχlift).1
    let B : Phase d → Pos d := fun x => GKEK.gradP χlift (0, x)
    have hBCont : Continuous B := by
      exact hgradLiftCont.comp (continuous_const.prodMk continuous_id)
    let P : Phase d → Pos d := fun x => x.p
    have hmomentum₀Cont : Continuous P := by fun_prop
    obtain ⟨C₀, hC₀, hweighted₀⟩ :=
      forceEnergyWeightedEstimates (μ := volume) K₀ hK₀ γ ε hγ hε χ₀ hχ₀Cont B P
        hBCont hmomentum₀Cont Mρ₀ hMρ₀
    refine ⟨C₀, hC₀, ?_⟩
    intro U₀ D₀ hD₀ hK₀D₀ hU₀ φ₀ hφ₀ δ₀ hguard₀ a₀ G₀ w₀ hw₀ hρBound₀ ha₀ hweak₀ hG₀
    let ρ₀ : Phase d → ℝ := fun x => GKEK.gibbsDensity U₀ ε x
    let F₀ : Phase d → Pos d := fun x => forceCommutator U₀ φ₀ δ₀
      (fun z => w₀ z.2) 0 x
    let Q₀ : Phase d → Pos d := fun x =>
      (χ₀ x * ρ₀ x) • G₀ x + (a₀ x * ρ₀ x) • B x -
        (ε⁻¹ * χ₀ x * a₀ x * ρ₀ x) • x.p
    have hpair₀ := forceEnergyStationaryPairing U₀ ε hε D₀ hD₀ hU₀ χ₀ hχ₀.1
      K₀ hK₀ hχ₀K₀ φ₀ hφ₀ δ₀ hguard₀ a₀ G₀ w₀ hweak₀ hw₀
    rcases hpair₀ with ⟨hρ₀meas, hF₀, hdiv₀, hFsmooth₀, hQ₀weak, hQ₀, hint₀⟩
    have hρ₀bounds : ∀ᵐ x ∂(volume.restrict K₀),
        0 ≤ ρ₀ x ∧ ρ₀ x ≤ Mρ₀ := by
      filter_upwards [ae_restrict_mem hK₀.measurableSet] with x hx
      refine ⟨?_, hρBound₀ x hx⟩
      dsimp [ρ₀, GKEK.gibbsDensity]
      exact le_of_lt (Real.exp_pos _)
    have ha₀' : MemLp a₀ ⊤ (volume.restrict K₀) := ha₀
    have hest₀ := hweighted₀ ρ₀ a₀ G₀ F₀ hρ₀meas hρ₀bounds ha₀' hG₀ hF₀
    refine ⟨hF₀, hdiv₀, ?_, ⟨Q₀, hQ₀weak, ?_, hQ₀, hint₀, ?_, ?_⟩⟩
    · simpa [F₀] using hFsmooth₀
    · filter_upwards with x
      dsimp [Q₀, B, ρ₀]
    · simpa [ρ₀, F₀, Q₀, B] using hest₀.1
    · intro hχ₀nonneg
      simpa [ρ₀, F₀, Q₀, B] using hest₀.2 hχ₀nonneg

end GKEK.Internal.Cauchy
