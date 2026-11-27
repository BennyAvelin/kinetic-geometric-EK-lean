/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.AdjointFluxConversion
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-!
# The ordinary-pairing limit for admissible truncations
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/- The operator bound and support statements are those of
`weightedTestsEquivalenceParabolicOperatorData`; the compact support lets us turn the local
`L²` control of the positive part into the `L¹` majorant needed for dominated convergence. -/
private theorem kineticTruncation_ordinaryPairing_limit_integral
    {d : ℕ} {D : Set (ℝ × Phase d)} (V : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hV : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) V)
    (u : ℝ × Phase d → ℝ) (C : ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict D))
    (H : ℝ × Phase d → Pos d)
    (hH : HasWeakMomentumGradientSpacetimeOn D (fun z => max (u z - C) 0) H)
    (β : ℕ → ℝ → ℝ) (hβ : ∀ n, Continuous (β n))
    (herr : ∀ n t, |β n t - max (t - C) 0| ≤ 1 / ((n : ℝ) + 1))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    Tendsto
      (fun n => OrdinaryParabolicTestPairing .adjoint D V γ ε
        (fun z => β n (u z)) ψ)
      atTop
      (𝓝 (OrdinaryParabolicTestPairing .adjoint D V γ ε
        (fun z => max (u z - C) 0) ψ)) := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  let w : ℝ × Phase d → ℝ := fun z => max (u z - C) 0
  let O : ℝ × Phase d → ℝ := fun z =>
    -dT ψ z - spacetimeLebesgueAdjointFor .adjoint V γ ε ψ z
  let μ : Measure (ℝ × Phase d) := volume.restrict D
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKD : K ⊆ D := by
    simpa [K] using hψD
  have hμK : μ.restrict K = volume.restrict K := by
    exact Measure.restrict_restrict_of_subset hKD
  have hOdata :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
      V γ ε hγ hε D hH.1 hV .adjoint ψ hψ hψD
  rcases hOdata with ⟨_, hOmeas, _, hOsupport, C₀, hC₀, hObounds⟩
  have hOsupport' : tsupport O ⊆ K := by
    simpa [O, K] using hOsupport
  have hOzero : ∀ z, z ∉ K → O z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hzO
    exact hz (hOsupport' hzO)
  have hOboundK : ∀ᵐ z ∂(volume.restrict K), ‖O z‖ ≤ C₀ := by
    have h := hObounds.mono (fun z hz => hz.2)
    simpa [O, K, Measure.volume_eq_prod] using h
  have hμKfinite : (volume.restrict K) Set.univ ≠ (∞ : ℝ≥0∞) := by
    simpa using hK.measure_ne_top
  have hwmem : MemLp w (2 : ℝ≥0∞) (volume.restrict K) := by
    exact hH.2.2.1 K hK hKD
  have hwmemOne : MemLp w 1 (volume.restrict K) :=
    hwmem.mono_exponent_of_measure_support_ne_top
      (s := Set.univ) (by
        intro z hz
        exact (hz (Set.mem_univ z)).elim)
      hμKfinite (by norm_num)
  have hwint : Integrable w (volume.restrict K) :=
    memLp_one_iff_integrable.mp hwmemOne
  have hOmeasK : AEStronglyMeasurable O (volume.restrict K) :=
    hOmeas.aestronglyMeasurable.restrict
  have hOmemTop : MemLp O ⊤ (volume.restrict K) :=
    memLp_top_of_bound hOmeasK C₀ hOboundK
  have hOmemOne : MemLp O 1 (volume.restrict K) :=
    hOmemTop.mono_exponent_of_measure_support_ne_top
      (s := Set.univ) (by
        intro z hz
        exact (hz (Set.mem_univ z)).elim)
      hμKfinite (by norm_num)
  have hOintK : Integrable O (volume.restrict K) :=
    memLp_one_iff_integrable.mp hOmemOne
  have hwOintK : Integrable (fun z => w z * O z) (volume.restrict K) :=
    hwint.mul_bdd hOmeasK hOboundK
  have hOintOnK : IntegrableOn O K μ := by
    change Integrable O (μ.restrict K)
    rw [hμK]
    exact hOintK
  have hOint : Integrable O μ :=
    hOintOnK.integrable_of_forall_notMem_eq_zero hOzero
  have hwOintOnK : IntegrableOn (fun z => w z * O z) K μ := by
    change Integrable (fun z => w z * O z) (μ.restrict K)
    rw [hμK]
    exact hwOintK
  have hwOint : Integrable (fun z => w z * O z) μ :=
    hwOintOnK.integrable_of_forall_notMem_eq_zero (by
      intro z hz
      simp [hOzero z hz])
  let bound : ℝ × Phase d → ℝ := fun z => ‖O z‖ + ‖w z * O z‖
  have hboundInt : Integrable bound μ := by
    dsimp [bound]
    exact hOint.norm.add hwOint.norm
  have hFnmeas (n : ℕ) :
      AEStronglyMeasurable (fun z => β n (u z) * O z) μ := by
    exact ((hβ n).comp_aestronglyMeasurable hu).mul
      hOmeas.aestronglyMeasurable
  have hpointwiseLimit (z : ℝ × Phase d) :
      Tendsto (fun n => β n (u z) * O z) atTop (𝓝 (w z * O z)) := by
    have hβlimit : Tendsto (fun n => β n (u z)) atTop (𝓝 (w z)) := by
      apply (tendsto_iff_norm_sub_tendsto_zero).2
      have habs : Tendsto (fun n => |β n (u z) - w z|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
          tendsto_one_div_add_atTop_nhds_zero_nat
          (fun n => abs_nonneg _)
          (fun n => ?_)
        simpa [w] using herr n (u z)
      simpa [Real.norm_eq_abs] using habs
    exact hβlimit.mul_const (O z)
  have hdom (n : ℕ) :
      ∀ᵐ z ∂μ, ‖β n (u z) * O z‖ ≤ bound z := by
    filter_upwards [] with z
    have herr' : |β n (u z) - w z| ≤ 1 / ((n : ℝ) + 1) := by
      simpa [w] using herr n (u z)
    have hrec : 1 / ((n : ℝ) + 1) ≤ 1 := by
      have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2 (by simp [hden])
    have heq : β n (u z) * O z = w z * O z + (β n (u z) - w z) * O z := by
      ring
    rw [heq]
    calc
      ‖w z * O z + (β n (u z) - w z) * O z‖ ≤
          ‖w z * O z‖ + ‖(β n (u z) - w z) * O z‖ := norm_add_le _ _
      _ = ‖w z * O z‖ + |β n (u z) - w z| * ‖O z‖ := by
          simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ ‖w z * O z‖ + (1 / ((n : ℝ) + 1)) * ‖O z‖ := by
          gcongr
        _ ≤ ‖w z * O z‖ + 1 * ‖O z‖ := by
          gcongr
      _ = bound z := by
        dsimp [bound]
        ring
  have hpairEq (n : ℕ) :
      OrdinaryParabolicTestPairing .adjoint D V γ ε
          (fun z => β n (u z)) ψ =
        ∫ z, β n (u z) * O z ∂μ := by
    simp [OrdinaryParabolicTestPairing, O, μ, Measure.volume_eq_prod]
  have hpairEqLimit :
      OrdinaryParabolicTestPairing .adjoint D V γ ε w ψ =
        ∫ z, w z * O z ∂μ := by
    simp [OrdinaryParabolicTestPairing, O, μ, Measure.volume_eq_prod]
  have hintegrals := tendsto_integral_of_dominated_convergence
    (μ := μ) bound (fun n => hFnmeas n) hboundInt hdom
    (Filter.Eventually.of_forall hpointwiseLimit)
  have hpairSeq :
      Tendsto
        (fun n => OrdinaryParabolicTestPairing .adjoint D V γ ε
          (fun z => β n (u z)) ψ)
        atTop
        (𝓝 (OrdinaryParabolicTestPairing .adjoint D V γ ε w ψ)) := by
    have hseq :
        (fun n => OrdinaryParabolicTestPairing .adjoint D V γ ε
          (fun z => β n (u z)) ψ) =
        (fun n => ∫ z, β n (u z) * O z ∂μ) := by
      funext n
      exact hpairEq n
    rw [hseq, hpairEqLimit]
    exact hintegrals
  exact hpairSeq

/-! The limit of the ordinary pairings is converted to the kinetic flux inequality by the
already checked adjoint pairing conversion. -/

/-- The admissible truncations step in the proof of Lemma (ca:lem:kinetic-local-estimates); passes
the ordinary adjoint inequalities for smooth truncations to the kinetic flux inequality for the
positive part. -/
theorem kineticTruncation_flux_le_of_smoothOrdinaryPairings {d : ℕ}
    {D : Set (ℝ × Phase d)} (V : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hV : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) V)
    (u : ℝ × Phase d → ℝ) (C : ℝ) (H : ℝ × Phase d → Pos d)
    (hu : AEStronglyMeasurable u (volume.restrict D))
    (hH : HasWeakMomentumGradientSpacetimeOn D (fun z => max (u z - C) 0) H)
    (β : ℕ → ℝ → ℝ) (hβ : ∀ n, Continuous (β n))
    (herr : ∀ n t, |β n t - max (t - C) 0| ≤ 1 / ((n : ℝ) + 1))
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D)
    (hineq : ∀ n,
      OrdinaryParabolicTestPairing .adjoint D V γ ε (fun z => β n (u z)) ψ ≤ 0) :
    -∫ z in D, max (u z - C) 0 * kineticTransport ψ z ∂volume ≤
      -(∫ z in D,
        inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) (H z))
          (gradP ψ z) ∂volume) +
      ∫ z in D, inner ℝ (gradient V z.2.q - γ • z.2.p) (H z) * ψ z ∂volume := by
  let w : ℝ × Phase d → ℝ := fun z => max (u z - C) 0
  have hpairs := kineticTruncation_ordinaryPairing_limit_integral
    V γ ε hγ hε hV u C hu H hH β hβ herr ψ hψ hψD
  have hOrdinary :
      OrdinaryParabolicTestPairing .adjoint D V γ ε w ψ ≤ 0 :=
    le_of_tendsto hpairs (Filter.Eventually.of_forall hineq)
  have hconversion :=
    GKEK.Internal.Cauchy.ordinaryParabolicPairing_adjoint_flux_conversions
      V γ ε hγ hε hV w (fun _ => 0) H
      (locallyIntegrableOn_zero (μ := volume) (s := D)) hH
  have hflux := (hconversion.2 .subsolution ψ hψ hψD).mp (by
    simpa [GKEK.DistributionInequalityKind.Holds] using hOrdinary)
  simpa [w, GKEK.DistributionInequalityKind.Holds, ContinuousLinearMap.id_apply,
    real_inner_smul_left, integral_const_mul] using hflux

end GKEK.Internal.Cauchy

end
