/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.BilinearLimit
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData

/-!
# Vanishing of the localized stationary force error
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private noncomputable def localPairingForceErrorInnerBilinear {d : ℕ} :
    Pos d →L[ℝ] Pos d →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun (x y : Pos d) => inner (𝕜 := ℝ) x y)
      (by intro x y z; simp [inner_add_left])
      (by intro c x y; simp [inner_smul_left])
      (by intro x y z; simp [inner_add_right])
      (by intro c x y; simp [inner_smul_right])).mkContinuous₂ 1
    (by
      intro x y
      simpa only [LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply, one_mul] using
        norm_inner_le_norm (𝕜 := ℝ) x y)

private theorem localPairingForceError_gibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp hham)

private theorem localPairingForceError_integralGibbsDensity {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) :
    (∫ x, f x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := by
      rw [GKEK.gibbsDensity]
      exact le_of_lt (Real.exp_pos _)
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal • f x = _
    rw [ENNReal.toReal_ofReal hρ]
    simp [GKEK.gibbsDensity, smul_eq_mul]
  · exact (localPairingForceError_gibbsDensityContinuous U ε hLip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private theorem localPairingForceError_memLpTopRestrict {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    [SecondCountableTopology β]
    (μ : Measure α) (K : Set α) (hK : IsCompact K) (f : α → β)
    (hf : Measurable f) (C : ℝ) (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) :
    MemLp f ∞ (μ.restrict K) := by
  have hfμ : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hfRestrict : AEStronglyMeasurable f (μ.restrict K) :=
    hfμ.mono_measure Measure.restrict_le_self
  apply memLp_top_of_bound (μ := μ.restrict K) (f := f) hfRestrict C
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  exact hbound x hx

/-- A step in the proof of equation (ca:eq:local-pairing); the weighted force-divergence pairing
vanishes by stationary force pairing and strong local (L^2) convergence. -/
theorem localPairing_forceError_tendsto {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {s : ℝ // 0 < s})
    (v : Phase d → ℝ) (hv : LocallyMemLpOn volume Set.univ v)
    (hF : Tendsto
      (fun n => eLpNorm
        (fun x => forceCommutator U φ (δ n) (fun z => v z.2) 0 x)
        2 (volume.restrict (tsupport χ))) atTop (𝓝 0))
    (a : ℕ → Phase d → ℝ) (A : ℕ → Phase d → Pos d)
    (hweak : ∀ n, HasWeakMomentumGradientOn Set.univ (a n) (A n))
    (a₀ : Phase d → ℝ) (A₀ : Phase d → Pos d)
    (ha₀ : MemLp a₀ 2 (volume.restrict (tsupport χ)))
    (hA₀ : MemLp A₀ 2 (volume.restrict (tsupport χ)))
    (ha : Tendsto
      (fun n => eLpNorm (fun x => a n x - a₀ x) 2 (volume.restrict (tsupport χ)))
      atTop (𝓝 0))
    (hA : Tendsto
      (fun n => eLpNorm (fun x => A n x - A₀ x) 2 (volume.restrict (tsupport χ)))
      atTop (𝓝 0)) :
    let D : ℕ → Phase d → ℝ := fun n x =>
      momentumDivergence
        (fun z => forceCommutator U φ (δ n) (fun y => v y.2) 0 z.2) (0, x)
    Tendsto (fun n => ∫ x, χ x * a n x * D n x ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (Phase d) := volume.restrict K
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let F : ℕ → Phase d → Pos d := fun n x =>
    forceCommutator U φ (δ n) (fun z => v z.2) 0 x
  let D : ℕ → Phase d → ℝ := fun n x =>
    momentumDivergence (fun z => F n z.2) (0, x)
  let P : Phase d → Pos d := fun x => GKEK.gradP (fun z => χ z.2) (0, x)
  let C : Phase d → Pos d := fun x =>
    ρ x • P x - (ε⁻¹ * χ x * ρ x) • x.p
  let Q : ℕ → Phase d → Pos d := fun n x =>
    (χ x * ρ x) • A n x + (a n x * ρ x) • P x -
      (ε⁻¹ * χ x * a n x * ρ x) • x.p
  let B₁ : Phase d → Pos d →L[ℝ] Pos d →L[ℝ] ℝ := fun x =>
    (χ x * ρ x) • localPairingForceErrorInnerBilinear
  let B₂ : Phase d → Pos d →L[ℝ] ℝ →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.mul ℝ ℝ).comp (localPairingForceErrorInnerBilinear (C x))
  have hK : IsCompact K := by
    change IsCompact (tsupport χ)
    exact hχ.2.isCompact
  have hρcont : Continuous ρ := by
    exact localPairingForceError_gibbsDensityContinuous U ε hLip
  have hχcont : Continuous χ := hχ.1.continuous
  have hdiff := kineticCauchyPhaseDifferentialData χ hχ
  have hPcont : Continuous P := by
    simpa only [P] using hdiff.2.1.1
  have hpcont : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hCcont : Continuous C := by
    dsimp [C]
    have hscalar : Continuous (fun x : Phase d => ε⁻¹ * χ x * ρ x) :=
      ((continuous_const : Continuous (fun _ : Phase d => ε⁻¹)).mul hχcont).mul hρcont
    exact (hρcont.smul hPcont).sub (hscalar.smul hpcont)
  have hB₁cont : Continuous B₁ := by
    dsimp [B₁]
    exact (hχcont.mul hρcont).smul continuous_const
  have hB₂cont : Continuous B₂ := by
    dsimp [B₂]
    exact
      ((ContinuousLinearMap.compL ℝ (Pos d) ℝ (ℝ →L[ℝ] ℝ))
        (ContinuousLinearMap.mul ℝ ℝ)).continuous.comp
        (localPairingForceErrorInnerBilinear.continuous.comp hCcont)
  have hcoeffcont : Continuous (fun x => χ x * ρ x) := hχcont.mul hρcont
  obtain ⟨Mχρ, hMχρ⟩ := hK.exists_bound_of_continuousOn hcoeffcont.continuousOn
  have hB₁bound (x : Phase d) (hx : x ∈ K) :
      ‖B₁ x‖ ≤ max Mχρ 0 * ‖localPairingForceErrorInnerBilinear (d := d)‖ := by
    change ‖(χ x * ρ x) • localPairingForceErrorInnerBilinear (d := d)‖ ≤ _
    exact (ContinuousLinearMap.opNorm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_right
        ((hMχρ x hx).trans (le_max_left _ _)) (norm_nonneg _))
  obtain ⟨MC, hMC⟩ := hK.exists_bound_of_continuousOn hCcont.continuousOn
  have hB₂bound (x : Phase d) (hx : x ∈ K) :
      ‖B₂ x‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
        (‖localPairingForceErrorInnerBilinear (d := d)‖ * max MC 0) := by
    calc
      ‖B₂ x‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          ‖localPairingForceErrorInnerBilinear (d := d) (C x)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ *
          (‖localPairingForceErrorInnerBilinear (d := d)‖ * max MC 0) :=
        mul_le_mul_of_nonneg_left
          ((localPairingForceErrorInnerBilinear (d := d)).le_opNorm (C x) |>.trans
            (mul_le_mul_of_nonneg_left
              ((hMC x hx).trans (le_max_left _ _)) (norm_nonneg _)))
          (norm_nonneg (ContinuousLinearMap.mul ℝ ℝ))
  have hB₁ : MemLp B₁ ∞ μK := by
    exact localPairingForceError_memLpTopRestrict volume K hK B₁
      hB₁cont.measurable (max Mχρ 0 * ‖localPairingForceErrorInnerBilinear (d := d)‖)
      hB₁bound
  have hB₂ : MemLp B₂ ∞ μK := by
    exact localPairingForceError_memLpTopRestrict volume K hK B₂
      hB₂cont.measurable
      (‖ContinuousLinearMap.mul ℝ ℝ‖ *
        (‖localPairingForceErrorInnerBilinear (d := d)‖ * max MC 0)) hB₂bound
  have hUproj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    simp only [GKEK.projQ, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, rfl⟩
  have hU : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    rw [hUproj]
    exact locallyLipschitzOn_univ.mpr hLip
  have hstat (n : ℕ) :=
    forceEnergyStationaryPairing U ε hε Set.univ isOpen_univ hU χ hχ.1 K hK
      (by intro x hx; exact hx) φ hφ (δ n)
      (by intro x hx y hy; exact mem_univ y)
      (a n) (A n) v (hweak n) hv
  have hFmem : ∀ n, MemLp (F n) 2 μK := by
    intro n
    exact (hstat n).2.1
  have haSeq : ∀ n, MemLp (a n) 2 μK := by
    intro n
    exact (hweak n).2.2.1 K hK (by intro x hx; exact mem_univ x)
  have hASeq : ∀ n, MemLp (A n) 2 μK := by
    intro n
    exact (hweak n).2.2.2.1 K hK (by intro x hx; exact mem_univ x)
  have hforceConv : Tendsto
      (fun n => eLpNorm (fun x => F n x - (0 : Pos d)) 2 μK) atTop (𝓝 0) := by
    simpa [F, K, μK] using hF
  have hbil₁ := localPairing_tendsto_integral_bilinear μK B₁ hB₁
    F (fun _ => 0) ⟨hFmem, by simp, hforceConv⟩ A A₀
      ⟨hASeq, hA₀, hA⟩
  have hbil₂ := localPairing_tendsto_integral_bilinear μK B₂ hB₂
    F (fun _ => 0) ⟨hFmem, by simp, hforceConv⟩ a a₀
      ⟨haSeq, ha₀, ha⟩
  have hbil₁zero : Tendsto
      (fun n => ∫ x, B₁ x (F n x) (A n x) ∂μK) atTop (𝓝 0) := by
    simpa [B₁] using hbil₁.2.2
  have hbil₂zero : Tendsto
      (fun n => ∫ x, B₂ x (F n x) (a n x) ∂μK) atTop (𝓝 0) := by
    simpa [B₂] using hbil₂.2.2
  have hpair (n : ℕ) :
      (∫ x in K, χ x * a n x * ρ x * D n x ∂volume) =
        -(∫ x in K, inner ℝ (F n x) (Q n x) ∂volume) := by
    simpa [K, ρ, F, D, Q] using (hstat n).2.2.2.2.2.2
  have hqdecomp (n : ℕ) (x : Phase d) :
      Q n x = (χ x * ρ x) • A n x + a n x • C x := by
    dsimp [Q, C]
    rw [smul_sub, smul_smul, smul_smul]
    have hcoef : a n x * (ε⁻¹ * χ x * ρ x) =
        ε⁻¹ * χ x * a n x * ρ x := by ring
    rw [hcoef]
    abel
  have hpairSplit (n : ℕ) :
      (∫ x in K, inner ℝ (F n x) (Q n x) ∂volume) =
        (∫ x, B₁ x (F n x) (A n x) ∂μK) +
          (∫ x, B₂ x (F n x) (a n x) ∂μK) := by
    change (∫ x, inner ℝ (F n x) (Q n x) ∂μK) = _
    rw [← integral_add (hbil₁.1 n) (hbil₂.1 n)]
    apply integral_congr_ae
    filter_upwards with x
    rw [hqdecomp]
    calc
      inner ℝ (F n x) ((χ x * ρ x) • A n x + a n x • C x) =
          (χ x * ρ x) * inner ℝ (F n x) (A n x) +
            a n x * inner ℝ (F n x) (C x) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = B₁ x (F n x) (A n x) + B₂ x (F n x) (a n x) := by
        simp [B₁, B₂, localPairingForceErrorInnerBilinear,
          ContinuousLinearMap.comp_apply,
          real_inner_comm, mul_comm]
  have hweighted (n : ℕ) :
      (∫ x, χ x * a n x * D n x ∂GKEK.gibbs U ε) =
        ∫ x in K, χ x * a n x * ρ x * D n x ∂volume := by
    rw [localPairingForceError_integralGibbsDensity U ε hLip]
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]
      ring
    · have hχx : χ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
      simp [Set.indicator_of_notMem, hx, hχx]
  have hsum : Tendsto
      (fun n =>
        (∫ x, B₁ x (F n x) (A n x) ∂μK) +
          (∫ x, B₂ x (F n x) (a n x) ∂μK)) atTop (𝓝 (0 + 0)) :=
    hbil₁zero.add hbil₂zero
  have htargetEq : (fun n => ∫ x, χ x * a n x * D n x ∂GKEK.gibbs U ε) =
      fun n => -((∫ x, B₁ x (F n x) (A n x) ∂μK) +
        (∫ x, B₂ x (F n x) (a n x) ∂μK)) := by
    funext n
    rw [hweighted n, hpair n, hpairSplit n]
  change Tendsto (fun n => ∫ x, χ x * a n x * D n x ∂GKEK.gibbs U ε)
    atTop (𝓝 0)
  rw [htargetEq]
  simpa using hsum.neg

end GKEK.Internal.Cauchy

end
