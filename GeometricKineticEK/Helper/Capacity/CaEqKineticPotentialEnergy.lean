/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqKineticLocalizedEnergy
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Global kinetic energy for a signed measure source
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Capacity

private def kineticPotentialEnergyCutoffProfile (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - 1)

private theorem kineticPotentialEnergyCutoffProfileData :
    ContDiff ℝ ∞ kineticPotentialEnergyCutoffProfile ∧
    Antitone kineticPotentialEnergyCutoffProfile ∧
    (∀ s, 0 ≤ s → 0 ≤ kineticPotentialEnergyCutoffProfile s ∧
      kineticPotentialEnergyCutoffProfile s ≤ 1) ∧
    (∀ s, s ∈ Icc (0 : ℝ) 1 → kineticPotentialEnergyCutoffProfile s = 1) ∧
    (∀ s, 2 ≤ s → kineticPotentialEnergyCutoffProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.smoothTransition (s - 1))
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))
  · intro a b hab
    simp only [kineticPotentialEnergyCutoffProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    constructor
    · dsimp [kineticPotentialEnergyCutoffProfile]
      linarith [Real.smoothTransition.le_one (s - 1)]
    · dsimp [kineticPotentialEnergyCutoffProfile]
      linarith [Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    have hs' : s - 1 ≤ 0 := by linarith [hs.2]
    simp [kineticPotentialEnergyCutoffProfile,
      Real.smoothTransition.zero_of_nonpos hs']
  · intro s hs
    have hs' : 1 ≤ s - 1 := by linarith
    simp [kineticPotentialEnergyCutoffProfile,
      Real.smoothTransition.one_of_one_le hs']

private theorem kineticPotentialEnergyIntegralEqSetIntegralOfZeroOff
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    {f : α → ℝ} (hf : ∀ x ∉ K, f x = 0) :
    ∫ x, f x ∂μ = ∫ x in K, f x ∂μ := by
  rw [← MeasureTheory.setIntegral_univ]
  exact MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K) (fun x hx => hf x hx.2)

private theorem kineticPotentialEnergyGibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hUlip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  fun_prop

private theorem kineticPotentialEnergyIntegralGibbsToVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    ∫ x, f x ∂GKEK.gibbs U ε =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρcont := kineticPotentialEnergyGibbsDensityContinuous U ε hUlip
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change ∫ x, f x ∂(volume.withDensity fun x =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop f]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal * f x =
    Real.exp (-GKEK.ham U x / ε) * f x
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]

private theorem kineticPotentialEnergyIntegrableGibbsIffDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) :
    Integrable f (GKEK.gibbs U ε) ↔
      Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume := by
  have hρcont := kineticPotentialEnergyGibbsDensityContinuous U ε hUlip
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change Integrable f (volume.withDensity fun x =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ↔ _
  rw [integrable_withDensity_iff hρmeas hρtop]
  have heq : (fun x : GKEK.Phase d =>
      f x * (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal) =
      fun x => GKEK.gibbsDensity U ε x * f x := by
    funext x
    change f x * (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal =
      Real.exp (-GKEK.ham U x / ε) * f x
    rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    ring
  rw [heq]

private theorem kineticPotentialEnergyGradQCongrOfEventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradQ (fun z => f z.2) (0, x) =
      GKEK.gradQ (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) x.q := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun q : GKEK.Pos d => e.symm (q, x.p)) x.q
    fun_prop
  have hmap : Tendsto (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
      (𝓝 x.q) (𝓝 x) := by
    have hself : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    simpa [hself] using hc.tendsto
  have hslice : (fun q : GKEK.Pos d => f (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      (fun q => g (GKEK.Phase.mk q x.p)) := hmap.eventually h
  change gradient (fun q => f (GKEK.Phase.mk q x.p)) x.q =
    gradient (fun q => g (GKEK.Phase.mk q x.p)) x.q
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem kineticPotentialEnergyGradPCongrOfEventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradP (fun z => f z.2) (0, x) =
      GKEK.gradP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun p : GKEK.Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
      (𝓝 x.p) (𝓝 x) := by
    have hself : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    simpa [hself] using hc.tendsto
  have hslice : (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (GKEK.Phase.mk x.q p)) := hmap.eventually h
  change gradient (fun p => f (GKEK.Phase.mk x.q p)) x.p =
    gradient (fun p => g (GKEK.Phase.mk x.q p)) x.p
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem kineticPotentialEnergyLapPCongrOfEventuallyEq {d : ℕ}
    {f g : GKEK.Phase d → ℝ} {x : GKEK.Phase d}
    (h : f =ᶠ[𝓝 x] g) :
    GKEK.lapP (fun z => f z.2) (0, x) =
      GKEK.lapP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContinuousAt (fun p : GKEK.Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
      (𝓝 x.p) (𝓝 x) := by
    have hself : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    simpa [hself] using hc.tendsto
  have hslice : (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (GKEK.Phase.mk x.q p)) := hmap.eventually h
  have hsecond := (hslice.iteratedFDeriv ℝ 2).self_of_nhds
  rw [GKEK.lapP, GKEK.lapP, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv, hsecond]

private theorem kineticPotentialEnergyAdjOpCongrOfEventuallyEq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) {f g : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.adjOp U γ ε (fun z => f z.2) (0, x) =
      GKEK.adjOp U γ ε (fun z => g z.2) (0, x) := by
  simp only [GKEK.adjOp,
    kineticPotentialEnergyGradQCongrOfEventuallyEq h,
    kineticPotentialEnergyGradPCongrOfEventuallyEq h,
    kineticPotentialEnergyLapPCongrOfEventuallyEq h]

private theorem kineticPotentialEnergyAdjOpZeroOfNotMemTsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) {χ : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (notMem_tsupport_iff_eventuallyEq).mp hx
  rw [kineticPotentialEnergyAdjOpCongrOfEventuallyEq U γ ε hχ]
  simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

set_option linter.style.haveILetI false in
private theorem kineticPotentialEnergySignedPairingUniformLimit {d : ℕ}
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (u : GKEK.Phase d → ℝ) (hUcont : Continuous u)
    (hbounded : ∃ C, ∀ x, |u x| ≤ C)
    (χseq : ℕ → GKEK.Phase d → ℝ) (χ : GKEK.Phase d → ℝ)
    (hχseqcont : ∀ j, Continuous (χseq j))
    (hχbound : (∀ j x, |χseq j x| ≤ 1) ∧ ∀ x, |χ x| ≤ 1)
    (hχconv : ∀ x, Tendsto (fun j => χseq j x) atTop (𝓝 (χ x))) :
    Tendsto (fun j => GKEK.signedRadonPairing σ (fun x => χseq j x * u x))
      atTop (𝓝 (GKEK.signedRadonPairing σ (fun x => χ x * u x))) := by
  classical
  obtain ⟨C, hCbound⟩ := hbounded
  have hC : 0 ≤ C := by
    have h := hCbound (0 : GKEK.Phase d)
    exact le_trans (abs_nonneg _) h
  have hfinite := GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top σ hσ
  letI cPotentialEnergyPositiveSourceFinite : IsFiniteMeasure σ.positive :=
    ⟨hfinite.1⟩
  letI cPotentialEnergyNegativeSourceFinite : IsFiniteMeasure σ.negative :=
    ⟨hfinite.2⟩
  let fseq : ℕ → {x : GKEK.Phase d // x ∈ Set.univ} → ℝ :=
    fun j x => χseq j x.1 * u x.1
  let f : {x : GKEK.Phase d // x ∈ Set.univ} → ℝ :=
    fun x => χ x.1 * u x.1
  have hcont (j : ℕ) : Continuous (fseq j) := by
    exact ((hχseqcont j).comp continuous_subtype_val).mul
      (hUcont.comp continuous_subtype_val)
  have hboundSeq (j : ℕ) (x : {x : GKEK.Phase d // x ∈ Set.univ}) :
      ‖fseq j x‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |χseq j x.1| * |u x.1| ≤ 1 * C :=
        mul_le_mul (hχbound.1 j x.1) (hCbound x.1) (abs_nonneg _) (by linarith)
      _ = C := one_mul C
  have hbound (x : {x : GKEK.Phase d // x ∈ Set.univ}) : ‖f x‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |χ x.1| * |u x.1| ≤ 1 * C :=
        mul_le_mul (hχbound.2 x.1) (hCbound x.1) (abs_nonneg _) (by linarith)
      _ = C := one_mul C
  have hpoint (x : {x : GKEK.Phase d // x ∈ Set.univ}) :
      Tendsto (fun j => fseq j x) atTop (𝓝 (f x)) := by
    exact (hχconv x.1).mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => u x.1) atTop (𝓝 (u x.1)))
  have hpos : Tendsto (fun j => ∫ x, fseq j x ∂σ.positive) atTop
      (𝓝 (∫ x, f x ∂σ.positive)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun _ => C)
    · exact fun j => (hcont j).measurable.aestronglyMeasurable
    · exact integrable_const C
    · intro j
      filter_upwards with x
      simpa only [Real.norm_eq_abs] using hboundSeq j x
    · filter_upwards with x
      exact hpoint x
  have hneg : Tendsto (fun j => ∫ x, fseq j x ∂σ.negative) atTop
      (𝓝 (∫ x, f x ∂σ.negative)) := by
    apply tendsto_integral_of_dominated_convergence (bound := fun _ => C)
    · exact fun j => (hcont j).measurable.aestronglyMeasurable
    · exact integrable_const C
    · intro j
      filter_upwards with x
      simpa only [Real.norm_eq_abs] using hboundSeq j x
    · filter_upwards with x
      exact hpoint x
  have hpair : Tendsto
      (fun j => (∫ x, fseq j x ∂σ.positive) - (∫ x, fseq j x ∂σ.negative))
      atTop (𝓝 ((∫ x, f x ∂σ.positive) - (∫ x, f x ∂σ.negative))) := hpos.sub hneg
  simpa [GKEK.signedRadonPairing, fseq, f] using hpair

private theorem kineticPotentialEnergySmoothedPotentialNonneg {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (ϑ : GKEK.Pos d → ℝ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (j : ℕ) (q : GKEK.Pos d) :
    0 ≤ GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q := by
  rw [GKEK.Internal.Cauchy.smoothedPotential]
  exact integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)

private theorem kineticPotentialEnergySublevelCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b)
    (hLower : ∀ q, a * ‖q‖ ^ 2 - b ≤ U q)
    (R : ℝ) (hR : 0 < R) (hhamcont : Continuous (GKEK.ham U)) :
    IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} := by
  let S : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ 2 * R}
  have hclosed : IsClosed S := by
    exact isClosed_le hhamcont continuous_const
  have hbounded : S ⊆ Metric.closedBall (0 : GKEK.Phase d)
      (Real.sqrt ((2 * R + b) / a + 4 * R)) := by
    intro x hx
    have hq : ‖x.q‖ ^ 2 ≤ (2 * R + b) / a := by
      rw [le_div_iff₀ ha]
      have hl := hLower x.q
      change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
      nlinarith [sq_nonneg ‖x.p‖]
    have hp : ‖x.p‖ ^ 2 ≤ 4 * R := by
      have hU := hU0 x.q
      change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
      nlinarith [sq_nonneg ‖x.p‖]
    have hnormsq : ‖x‖ ^ 2 ≤ (2 * R + b) / a + 4 * R := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (show ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (2 * R + b) / a + 4 * R by linarith)
    have hrad0 : 0 ≤ (2 * R + b) / a + 4 * R := by positivity
    have hrad : ‖x‖ ≤ Real.sqrt ((2 * R + b) / a + 4 * R) := by
      apply (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).1
      rw [Real.sq_sqrt hrad0]
      exact hnormsq
    simpa [Metric.mem_closedBall, dist_eq_norm] using hrad
  have hSbounded : Bornology.IsBounded S :=
    (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Phase d)).2
      ⟨Real.sqrt ((2 * R + b) / a + 4 * R), hbounded⟩
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hSbounded⟩

private theorem kineticPotentialEnergyBoundedSetIntegral {α : Type*}
    [MeasurableSpace α] {μ : Measure α} (K : Set α)
    (C : ℝ) (hC : 0 ≤ C) (f g : α → ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : Integrable g μ)
    (hfb : ∀ x, |f x| ≤ C) :
    |∫ x in K, f x * g x ∂μ| ≤ C * ∫ x, |g x| ∂μ := by
  let μK := μ.restrict K
  have hμKle : μK ≤ μ := Measure.restrict_le_self
  have hgK : Integrable g μK := hg.mono_measure hμKle
  have hfg : Integrable (fun x => f x * g x) μK := by
    exact hgK.bdd_mul (c := C) (hf.mono_measure hμKle)
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hfb x)
  have hCg : Integrable (fun x => C * |g x|) μK :=
    (hg.abs.mono_measure hμKle).const_mul C
  calc
    |∫ x in K, f x * g x ∂μ| = ‖∫ x, f x * g x ∂μK‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x * g x‖ ∂μK := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C * |g x| ∂μK := by
      apply integral_mono_ae hfg.norm hCg
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hfb x) (abs_nonneg _)
    _ = C * ∫ x, |g x| ∂μK := by rw [integral_const_mul]
    _ ≤ C * ∫ x, |g x| ∂μ := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply integral_mono_measure Measure.restrict_le_self
      · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      · exact hg.abs

set_option linter.style.haveILetI false in
/-- Global kinetic energy identity, equation (ca:eq:kinetic-potential-energy). -/
theorem kineticPotentialEnergy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (hcontinuous : Continuous u)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      GKEK.kineticEnergy U γ ε G = GKEK.signedRadonPairing σ u := by
  classical
  obtain ⟨c, hc, C, hC, hconfLower⟩ := hUconf
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconfLower⟩
  obtain ⟨G, hGweak, hGlocal, hLocalIdentity⟩ :=
    kineticLocalizedEnergy hd U hUlip hU0 ⟨c, hc, C, hC, hconfLower⟩ γ ε hγ hε u σ hσ
      hbounded hcontinuous heq
  obtain ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩ :=
    kineticPotentialEnergyCutoffProfileData
  let χ₀ : ℝ → ℝ := kineticPotentialEnergyCutoffProfile
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hρbound (x : GKEK.Phase d) : 0 < GKEK.gibbsDensity U ε x ∧
      GKEK.gibbsDensity U ε x ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hexp : -(GKEK.ham U x) / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
    change 0 < Real.exp (-(GKEK.ham U x) / ε) ∧
      Real.exp (-(GKEK.ham U x) / ε) ≤ 1
    exact ⟨Real.exp_pos _, (Real.exp_le_one_iff).2 hexp⟩
  have hμle : μ ≤ volume := by
    change volume.withDensity (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤ volume
    have hdensity : ∀ᵐ x ∂volume,
        ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≤ 1 := by
      filter_upwards with x
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hρbound x).2
    calc
      volume.withDensity (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) ≤
          volume.withDensity (fun _ => (1 : ℝ≥0∞)) :=
        withDensity_mono hdensity
      _ = volume := by simp
  let b : ContDiffBump (0 : GKEK.Pos d) := default
  let ϑ : GKEK.Pos d → ℝ := b.normed volume
  have hϑsmooth : ContDiff ℝ ∞ ϑ := by
    simpa [ϑ] using b.contDiff_normed (μ := volume)
  have hϑcompact : HasCompactSupport ϑ := by
    simpa [ϑ] using b.hasCompactSupport_normed (μ := volume)
  have hϑnonneg : ∀ q, 0 ≤ ϑ q := by
    intro q
    exact b.nonneg_normed (μ := volume) q
  have hϑsymm : ∀ q, ϑ (-q) = ϑ q := by
    intro q
    exact b.normed_neg (μ := volume) q
  have hϑmass : ∫ q, ϑ q ∂volume = 1 := by
    exact b.integral_normed (μ := volume)
  have happrox := GKEK.Internal.Cauchy.kineticCutoffApproximation hd U γ ε hγ hε
    hUlip hU0 hconf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  let Uj : ℕ → GKEK.Pos d → ℝ := fun j =>
    GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : ℝ → GKEK.Phase d → ℝ := fun R x =>
    GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℝ → ℕ → GKEK.Phase d → ℝ := fun R j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  let Gsq : GKEK.Phase d → ℝ := fun x => ‖G x‖ ^ 2
  let opR : ℝ → GKEK.Phase d → ℝ := fun R x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x
  have hhamcont : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hq).add (((continuous_pow 2).comp
      (continuous_norm.comp hp)).div_const 2)
  have hχRcont (R : ℝ) : Continuous (χR R) := by
    change Continuous (fun x => χ₀ (GKEK.ham U x / R))
    exact hχsmooth.continuous.comp (hhamcont.div_const R)
  have hprofile := GKEK.Internal.Cauchy.kineticCutoffApproximationProfileLimits
    U hU0 χ₀ hχmono hχone
  have hcutoffBounds := GKEK.Internal.Cauchy.kineticCutoffBounds
    hd γ ε hγ hε χ₀ hχsmooth hχmono hχrange hχone hχzero
  obtain ⟨Ccut, hCcut, hcutoffBounds⟩ := hcutoffBounds
  have hresidual : Tendsto (fun R => ∫ x, |opR R x| ∂μ) atTop (𝓝 0) := by
    simpa [opR, μ] using (hcutoffBounds U hUlip hU0 hconf 1 (by norm_num)).2.2.2
  have hRseq : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt B
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hprofileSeq (x : GKEK.Phase d) :
      Tendsto (fun n : ℕ => χR ((n : ℝ) + 1) x) atTop (𝓝 1) := by
    exact (hprofile.2 x).comp hRseq
  have hsourceSeq0 : Tendsto
      (fun n : ℕ => GKEK.signedRadonPairing σ
        (fun x => χR ((n : ℝ) + 1) x * u x)) atTop
      (𝓝 (GKEK.signedRadonPairing σ (fun x => 1 * u x))) :=
    kineticPotentialEnergySignedPairingUniformLimit σ hσ u hcontinuous hbounded
      (fun n x => χR ((n : ℝ) + 1) x) (fun _ => 1)
      (fun n => hχRcont _)
      (by
        constructor
        · intro n x
          have hham : 0 ≤ GKEK.ham U x := by
            rw [GKEK.ham]
            exact add_nonneg (hU0 x.q) (by positivity)
          have hr : 0 < (n : ℝ) + 1 := by positivity
          have hχ := hχrange _ (div_nonneg hham hr.le)
          change |χ₀ (GKEK.ham U x / ((n : ℝ) + 1))| ≤ 1
          rw [abs_of_nonneg hχ.1]
          exact hχ.2
        · intro x
          simp)
      (fun x => by simpa [χR] using hprofileSeq x)
  have hsourceSeq : Tendsto
      (fun n : ℕ => GKEK.signedRadonPairing σ
        (fun x => χR ((n : ℝ) + 1) x * u x)) atTop
      (𝓝 (GKEK.signedRadonPairing σ u)) := by
    simpa only [one_mul] using hsourceSeq0
  have hcutoffIdentity (R : ℝ) (hR : 1 ≤ R) :
      Integrable (fun x => χR R x * Gsq x) μ ∧
      ∃ K, IsCompact K ∧ tsupport (χR R) ⊆ K ∧
      γ * ε * ∫ x, χR R x * Gsq x ∂μ =
        GKEK.signedRadonPairing σ (fun x => χR R x * u x) +
          (1 / 2) * ∫ x in K, u x ^ 2 * opR R x ∂μ := by
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
    obtain ⟨K, hK, hKU, hKj, hvalue, huniform, _hgrad, _hzero, _hformula,
      _hL2, _hpair, _hprofileApprox⟩ := by
      simpa [χR, χRj, Uj, χ₀] using happrox R hRpos
    have hKjSupport : ∀ j, tsupport (χRj R j) ⊆ K := by
      intro j
      exact (hKj j).1
    have hKU' : tsupport (χR R) ⊆ K := by simpa [χR, χ₀] using hKU
    have hAdmissible := GKEK.Internal.Cauchy.kineticCutoffBoundsAdmissibleTest
      hd U γ ε hγ hε hUlip hU0 hconf χ₀ hχsmooth hχmono hχrange hχone hχzero
      ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R hRpos K hK hKjSupport hKU'
    let σ0 : GKEK.SignedRadonMeasureOn K :=
      ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
        Measure.MutuallySingular.zero_left⟩
    have hAdmissibleAfterSigma := hAdmissible.2 σ0
    have hAdmissibleAfterSecondSigma := hAdmissibleAfterSigma.2 σ0
    have hAdmissibleAfterCoordinate := hAdmissibleAfterSecondSigma ⟨0, by omega⟩
    let Cu : ℝ := Classical.choose hbounded
    have hCubound : ∀ x, |u x| ≤ Cu := Classical.choose_spec hbounded
    have hCu : 0 ≤ Cu := le_trans (abs_nonneg _) (hCubound 0)
    have hu2intK : IntegrableOn (fun x : GKEK.Phase d => u x ^ 2) K volume := by
      refine IntegrableOn.of_bound hK.measure_lt_top ?_ (Cu ^ 2) ?_
      · exact (hcontinuous.pow 2).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (u x))]
        have hprod : 0 ≤ (Cu - |u x|) * (Cu + |u x|) :=
          mul_nonneg (sub_nonneg.mpr (hCubound x))
            (add_nonneg hCu (abs_nonneg _))
        nlinarith [sq_abs (u x), hCubound x, hprod]
    have hu2loc : LocallyIntegrableOn (fun x : GKEK.Phase d => u x ^ 2) K volume :=
      hu2intK.locallyIntegrableOn
    have hoperatorSeq : Tendsto
        (fun j => ∫ x in K, u x ^ 2 *
          GKEK.adjOp U γ ε (fun z => χRj R j z.2) (0, x) ∂μ) atTop
        (𝓝 (∫ x in K, u x ^ 2 * opR R x ∂μ)) := by
      simpa [χRj, Uj, opR, χ₀] using
        (hAdmissibleAfterCoordinate.2.2 (fun x => u x ^ 2) hu2loc).2.2
    have hGsqVol : Integrable Gsq (volume.restrict K) := by
      have hGmem := hGlocal K hK
      simpa [Gsq] using
        (memLp_two_iff_integrable_sq_norm hGmem.aestronglyMeasurable).1 hGmem
    have hGsqMu : Integrable Gsq (μ.restrict K) :=
      hGsqVol.mono_measure (Measure.restrict_mono_measure hμle K)
    have hGsqNonneg (x : GKEK.Phase d) : 0 ≤ Gsq x := by
      exact sq_nonneg _
    have hχjcont (j : ℕ) : Continuous (χRj R j) := by
      exact ((hKj j).2).1.continuous
    have hχjbound (j : ℕ) (x : GKEK.Phase d) : 0 ≤ χRj R j x ∧
        χRj R j x ≤ 1 := by
      have hUj : ∀ q, 0 ≤ Uj j q := by
        intro q
        exact kineticPotentialEnergySmoothedPotentialNonneg U hU0 ϑ hϑnonneg j q
      have hham : 0 ≤ GKEK.ham (Uj j) x := by
        rw [GKEK.ham]
        exact add_nonneg (hUj x.q) (by positivity)
      have harg := div_nonneg hham hRpos.le
      have hrange := hχrange _ harg
      change 0 ≤ χ₀ (GKEK.ham (Uj j) x / R) ∧
        χ₀ (GKEK.ham (Uj j) x / R) ≤ 1
      exact hrange
    have hχRbound (x : GKEK.Phase d) : 0 ≤ χR R x ∧ χR R x ≤ 1 := by
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      exact hχrange _ (div_nonneg hham hRpos.le)
    have hχjpoint (x : GKEK.Phase d) :
        Tendsto (fun j => χRj R j x) atTop (𝓝 (χR R x)) := by
      apply Metric.tendsto_nhds.2
      intro δ hδ
      filter_upwards [huniform δ hδ] with j hj
      simpa [Real.dist_eq, χRj, χR, χ₀, Uj] using hj x
    have henergySeq : Tendsto
        (fun j => ∫ x in K, χRj R j x * Gsq x ∂μ) atTop
        (𝓝 (∫ x in K, χR R x * Gsq x ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (bound := Gsq)
      · intro j
        exact (hχjcont j).aestronglyMeasurable.mul hGsqMu.aestronglyMeasurable
      · exact hGsqMu
      · intro j
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχjbound j x).1 (hGsqNonneg x))]
        calc
          χRj R j x * Gsq x ≤ 1 * Gsq x :=
            mul_le_mul_of_nonneg_right (hχjbound j x).2 (hGsqNonneg x)
          _ = Gsq x := one_mul _
      · filter_upwards with x
        exact (hχjpoint x).mul_const (Gsq x)
    have henergySeqFull : Tendsto
        (fun j => ∫ x, χRj R j x * Gsq x ∂μ) atTop
        (𝓝 (∫ x, χR R x * Gsq x ∂μ)) := by
      have hzero (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
          χRj R j x * Gsq x = 0 := by
        have hx' : x ∉ tsupport (χRj R j) := fun hs => hx (hKjSupport j hs)
        have hnot : x ∉ Function.support (χRj R j) := fun hs => hx' (subset_tsupport _ hs)
        have hz : χRj R j x = 0 := by simpa [Function.support] using hnot
        simp [hz]
      have hzeroLimit (x : GKEK.Phase d) (hx : x ∉ K) : χR R x * Gsq x = 0 := by
        have hx' : x ∉ tsupport (χR R) := fun hs => hx (hKU' hs)
        have hnot : x ∉ Function.support (χR R) := fun hs => hx' (subset_tsupport _ hs)
        have hz : χR R x = 0 := by simpa [Function.support] using hnot
        simp [hz]
      have heqj (j : ℕ) := kineticPotentialEnergyIntegralEqSetIntegralOfZeroOff
        (μ := μ) (K := K) (hzero j)
      have heqLimit := kineticPotentialEnergyIntegralEqSetIntegralOfZeroOff
        (μ := μ) (K := K) hzeroLimit
      simpa only [heqj, heqLimit] using henergySeq
    have hsourceSeq' : Tendsto
        (fun j => GKEK.signedRadonPairing σ (fun x => χRj R j x * u x)) atTop
        (𝓝 (GKEK.signedRadonPairing σ (fun x => χR R x * u x))) :=
      kineticPotentialEnergySignedPairingUniformLimit σ hσ u hcontinuous hbounded
        (fun j x => χRj R j x) (χR R) hχjcont
        (by
          constructor
          · intro j x
            rw [abs_of_nonneg (hχjbound j x).1]
            exact (hχjbound j x).2
          · intro x
            rw [abs_of_nonneg (hχRbound x).1]
            exact (hχRbound x).2)
        hχjpoint
    have hoperatorSeqFull : Tendsto
        (fun j => ∫ x, u x ^ 2 * GKEK.adjOp U γ ε
          (fun z => χRj R j z.2) (0, x) ∂μ) atTop
        (𝓝 (∫ x in K, u x ^ 2 * opR R x ∂μ)) := by
      have hzero (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
          u x ^ 2 * GKEK.adjOp U γ ε (fun z => χRj R j z.2) (0, x) = 0 := by
        have hx' : x ∉ tsupport (χRj R j) := fun hs => hx (hKjSupport j hs)
        rw [kineticPotentialEnergyAdjOpZeroOfNotMemTsupport U γ ε hx']
        simp
      have heqj (j : ℕ) := kineticPotentialEnergyIntegralEqSetIntegralOfZeroOff
        (μ := μ) (K := K) (hzero j)
      apply hoperatorSeq.congr'
      filter_upwards with j
      exact (heqj j).symm
    have hidentity (j : ℕ) :
        γ * ε * ∫ x, χRj R j x * Gsq x ∂μ =
          GKEK.signedRadonPairing σ (fun x => χRj R j x * u x) +
            (1 / 2) * ∫ x in K, u x ^ 2 * GKEK.adjOp U γ ε
              (fun z => χRj R j z.2) (0, x) ∂μ := by
      have hnonneg (x : GKEK.Phase d) : 0 ≤ χRj R j x := (hχjbound j x).1
      have hid := hLocalIdentity (χRj R j) ((hKj j).2) hnonneg
      have hzero (x : GKEK.Phase d) (hx : x ∉ K) :
          u x ^ 2 * GKEK.adjOp U γ ε (fun z => χRj R j z.2) (0, x) = 0 := by
        have hx' : x ∉ tsupport (χRj R j) := fun hs => hx (hKjSupport j hs)
        rw [kineticPotentialEnergyAdjOpZeroOfNotMemTsupport U γ ε hx']
        simp
      have hset := kineticPotentialEnergyIntegralEqSetIntegralOfZeroOff
        (μ := μ) (K := K) hzero
      rw [hset] at hid
      simpa [Gsq] using hid
    have hleft : Tendsto
        (fun j => γ * ε * ∫ x, χRj R j x * Gsq x ∂μ) atTop
        (𝓝 (γ * ε * ∫ x, χR R x * Gsq x ∂μ)) := by
      have hcoef : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε)) :=
        tendsto_const_nhds
      simpa [mul_assoc] using hcoef.mul henergySeqFull
    have hright : Tendsto
        (fun j => GKEK.signedRadonPairing σ (fun x => χRj R j x * u x) +
          (1 / 2) * ∫ x in K, u x ^ 2 * GKEK.adjOp U γ ε
            (fun z => χRj R j z.2) (0, x) ∂μ) atTop
        (𝓝 (GKEK.signedRadonPairing σ (fun x => χR R x * u x) +
          (1 / 2) * ∫ x in K, u x ^ 2 * opR R x ∂μ)) := by
      simpa using hsourceSeq'.add (tendsto_const_nhds.mul hoperatorSeq)
    have heq := tendsto_nhds_unique
      (hleft.congr' (Filter.Eventually.of_forall hidentity)) hright
    have hχRintK : Integrable (fun x => χR R x * Gsq x) (μ.restrict K) := by
      apply hGsqMu.bdd_mul
      · exact (hχRcont R).aestronglyMeasurable
      · filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (hχRbound x).1]
        exact hχRbound x |>.2
    have hχRsupport : Function.support (fun x => χR R x * Gsq x) ⊆ K := by
      intro x hx
      by_contra hxK
      have hx' : x ∉ tsupport (χR R) := fun hs => hxK (hKU' hs)
      have hnot : x ∉ Function.support (χR R) := fun hs => hx' (subset_tsupport _ hs)
      have hz : χR R x = 0 := by simpa [Function.support] using hnot
      simp [Function.support, hz] at hx
    have hχRint : Integrable (fun x => χR R x * Gsq x) μ :=
      (integrableOn_iff_integrable_of_support_subset hχRsupport).mp hχRintK
    exact ⟨hχRint, K, hK, hKU', heq⟩
  have hOpIntegrable (R : ℝ) (hR : 1 ≤ R) : Integrable (opR R) μ := by
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let S : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ 2 * R}
    have hScompact := kineticPotentialEnergySublevelCompact U hU0 c C hc hC
      hconfLower R hRpos hhamcont
    have hOpFirst : Continuous (deriv χ₀) := hχsmooth.continuous_deriv (by norm_num)
    have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) := hχsmooth.deriv'
    have hOpSecond : Continuous (deriv (deriv χ₀)) :=
      hχsmooth'.continuous_deriv (by norm_num)
    have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hpsqcont : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) :=
      (continuous_norm.comp hpcont).pow 2
    have hscont : Continuous (fun x : GKEK.Phase d => GKEK.ham U x / R) :=
      hhamcont.div_const R
    have hopcont : Continuous (opR R) := by
      change Continuous (fun x => γ * deriv χ₀ (GKEK.ham U x / R) *
        ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (GKEK.ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
      fun_prop
    have hpoint (x : GKEK.Phase d) : |opR R x| ≤
        Ccut * {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}.indicator
          (fun _ => (1 : ℝ)) x := by
      simpa [opR] using (hcutoffBounds U hUlip hU0 hconf R hR).2.1 x
    have hzero (x : GKEK.Phase d) (hx : x ∉ S) : opR R x = 0 := by
      have hnot : ¬ (R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R) := by
        intro hs
        exact hx hs.2
      have hzeroAbs : |opR R x| ≤ 0 := by
        simpa [Set.indicator, hnot] using hpoint x
      exact abs_eq_zero.mp (le_antisymm hzeroAbs (abs_nonneg _))
    have hsupport : Function.support (opR R) ⊆ S := by
      intro x hx
      by_contra hnot
      have hzero' := hzero x hnot
      have hx' : opR R x ≠ 0 := by
        simpa [Function.support] using hx
      exact hx' hzero'
    have hμStop : μ S < ⊤ := by
      exact (Measure.le_iff'.1 hμle S).trans_lt hScompact.measure_lt_top
    have hopOn : IntegrableOn (opR R) S μ := by
      refine IntegrableOn.of_bound hμStop hopcont.measurable.aestronglyMeasurable
        Ccut ?_
      exact Filter.Eventually.of_forall fun x => by
        have hind : {x | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}.indicator
            (fun _ => (1 : ℝ)) x ≤ 1 := by
          by_cases hx : R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R
          · simp [Set.indicator, hx]
          · simp [Set.indicator, hx]
        simpa only [Real.norm_eq_abs] using (hpoint x).trans
          (mul_le_mul_of_nonneg_left hind hCcut)
          |>.trans_eq (by rw [mul_one])
    exact (integrableOn_iff_integrable_of_support_subset hsupport).mp hopOn
  let Cu : ℝ := Classical.choose hbounded
  have hCubound : ∀ x, |u x| ≤ Cu := Classical.choose_spec hbounded
  have hCu : 0 ≤ Cu := le_trans (abs_nonneg _) (hCubound 0)
  have hUsqbound (x : GKEK.Phase d) : |u x ^ 2| ≤ Cu ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg (u x))]
    have hprod : 0 ≤ (Cu - |u x|) * (Cu + |u x|) :=
      mul_nonneg (sub_nonneg.mpr (hCubound x)) (add_nonneg hCu (abs_nonneg _))
    nlinarith [sq_abs (u x), hCubound x, hprod]
  have hUsqAEM : AEStronglyMeasurable (fun x : GKEK.Phase d => u x ^ 2) μ :=
    (hcontinuous.pow 2).aestronglyMeasurable
  let radius (n : ℕ) : ℝ := (n : ℝ) + 1
  let cutoffEnergy (n : ℕ) : ℝ :=
    ∫ x, χR (radius n) x * Gsq x ∂μ
  let cutoffSource (n : ℕ) : ℝ :=
    GKEK.signedRadonPairing σ (fun x => χR (radius n) x * u x)
  let cutoffError (n : ℕ) : ℝ :=
    γ * ε * cutoffEnergy n - cutoffSource n
  have hresidualSeq : Tendsto (fun n => ∫ x, |opR (radius n) x| ∂μ)
      atTop (𝓝 0) := by
    convert hresidual.comp hRseq using 1
    rfl
  have hcutoffErrorBound (n : ℕ) : |cutoffError n| ≤
      (Cu ^ 2 / 2) * ∫ x, |opR (radius n) x| ∂μ := by
    have hn : 1 ≤ radius n := by simp [radius]
    rcases hcutoffIdentity (radius n) hn with ⟨_hInt, K, hK, hKU, hid⟩
    have hopInt := hOpIntegrable (radius n) hn
    have hsetBound := kineticPotentialEnergyBoundedSetIntegral K (Cu ^ 2)
      (sq_nonneg Cu) (fun x : GKEK.Phase d => u x ^ 2) (opR (radius n))
      hUsqAEM hopInt hUsqbound
    have herrorEq : cutoffError n =
        (1 / 2) * ∫ x in K, u x ^ 2 * opR (radius n) x ∂μ := by
      dsimp [cutoffError, cutoffEnergy, cutoffSource, radius]
      rw [hid]
      ring
    rw [herrorEq, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    calc
      (1 / 2 : ℝ) * |∫ x in K, u x ^ 2 * opR (radius n) x ∂μ| ≤
          (1 / 2 : ℝ) * (Cu ^ 2 * ∫ x, |opR (radius n) x| ∂μ) :=
        mul_le_mul_of_nonneg_left hsetBound (by norm_num)
      _ = (Cu ^ 2 / 2) * ∫ x, |opR (radius n) x| ∂μ := by ring
  have herrorSmall : Tendsto (fun n => cutoffError n) atTop (𝓝 0) := by
    have hmajor : Tendsto
        (fun n => (Cu ^ 2 / 2) * ∫ x, |opR (radius n) x| ∂μ) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => Cu ^ 2 / 2) atTop (𝓝 (Cu ^ 2 / 2))).mul
          hresidualSeq
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [Metric.tendsto_nhds.1 hmajor δ hδ] with n hn
    have hmajorNonneg : 0 ≤ (Cu ^ 2 / 2) * ∫ x, |opR (radius n) x| ∂μ :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
        (integral_nonneg fun x => abs_nonneg _)
    have hn' : (Cu ^ 2 / 2) * ∫ x, |opR (radius n) x| ∂μ < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hmajorNonneg] using hn
    simpa only [Real.dist_eq, sub_zero] using (hcutoffErrorBound n).trans_lt hn'
  have hcutoffEnergySeq : Tendsto (fun n => γ * ε * cutoffEnergy n) atTop
      (𝓝 (GKEK.signedRadonPairing σ u)) := by
    have hsum := hsourceSeq.add herrorSmall
    have hrel (n : ℕ) : γ * ε * cutoffEnergy n = cutoffSource n + cutoffError n := by
      simp [cutoffError]
    simpa only [cutoffSource, add_zero] using hsum.congr'
      (Filter.Eventually.of_forall fun n => (hrel n).symm)
  let cutoffIntegrand (n : ℕ) : GKEK.Phase d → ℝ :=
    fun x => χR (radius n) x * Gsq x
  let cutoffENN (n : ℕ) : GKEK.Phase d → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (cutoffIntegrand n x)
  have hGVolAEM : AEStronglyMeasurable G volume := by
    simpa using hGweak.2.1
  have hGmuAEM : AEStronglyMeasurable G μ := hGVolAEM.mono_measure hμle
  have hGsqAEM : AEStronglyMeasurable Gsq μ := by
    have hsqAEM : AEMeasurable (fun x : GKEK.Phase d => ‖G x‖ ^ 2) μ := by
      change AEMeasurable ((fun y : ℝ => y ^ 2) ∘ (fun x => ‖G x‖)) μ
      exact (continuous_id.pow 2).measurable.comp_aemeasurable hGmuAEM.norm.aemeasurable
    simpa [Gsq] using hsqAEM.aestronglyMeasurable
  have hGsqNonneg (x : GKEK.Phase d) : 0 ≤ Gsq x := sq_nonneg _
  have hχRnBound (n : ℕ) (x : GKEK.Phase d) :
      0 ≤ χR (radius n) x ∧ χR (radius n) x ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hRpos : 0 < radius n := by dsimp [radius]; positivity
    exact hχrange _ (div_nonneg hham hRpos.le)
  have hCutoffIntegrable (n : ℕ) :
      Integrable (cutoffIntegrand n) μ := by
    have hn : 1 ≤ radius n := by simp [radius]
    simpa [cutoffIntegrand] using (hcutoffIdentity (radius n) hn).1
  have hcutoffENNmeas (n : ℕ) : AEMeasurable (cutoffENN n) μ := by
    have hmeas : AEStronglyMeasurable (cutoffIntegrand n) μ := by
      exact (hχRcont _).aestronglyMeasurable.mul hGsqAEM
    exact ENNReal.measurable_ofReal.comp_aemeasurable hmeas.aemeasurable
  have hcutoffENNmono : ∀ᵐ x ∂μ, Monotone (fun n => cutoffENN n x) := by
    filter_upwards with x
    intro n m hnm
    apply ENNReal.ofReal_le_ofReal
    have hRle : radius n ≤ radius m := by
      dsimp [radius]
      exact_mod_cast Nat.add_le_add_right hnm 1
    have hnpos : 0 < radius n := by dsimp [radius]; positivity
    have hmpos : 0 < radius m := by dsimp [radius]; positivity
    have hχmonoAt := hprofile.1 x (Set.mem_Ioi.mpr hnpos)
      (Set.mem_Ioi.mpr hmpos) hRle
    exact mul_le_mul_of_nonneg_right hχmonoAt (hGsqNonneg x)
  have hcutoffENNlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => cutoffENN n x) atTop (𝓝 (ENNReal.ofReal (Gsq x))) := by
    filter_upwards with x
    have hreal : Tendsto (fun n => cutoffIntegrand n x) atTop (𝓝 (Gsq x)) := by
      simpa only [cutoffIntegrand, radius, one_mul] using
        (hprofileSeq x).mul_const (Gsq x)
    change Tendsto (fun n => ENNReal.ofReal (cutoffIntegrand n x)) atTop
      (𝓝 (ENNReal.ofReal (Gsq x)))
    convert (ENNReal.continuous_ofReal.tendsto (Gsq x)).comp hreal using 1
    rfl
  have hmonotoneConvergence := lintegral_tendsto_of_tendsto_of_monotone
    hcutoffENNmeas hcutoffENNmono hcutoffENNlim
  have hcutoffENNintegral (n : ℕ) :
      ∫⁻ x, cutoffENN n x ∂μ = ENNReal.ofReal (cutoffEnergy n) := by
    symm
    apply ofReal_integral_eq_lintegral_ofReal (hCutoffIntegrable n)
    filter_upwards with x
    exact mul_nonneg (hχRnBound n x).1 (hGsqNonneg x)
  have henergyIntegralSeq : Tendsto
      (fun n => ENNReal.ofReal (cutoffEnergy n)) atTop
      (𝓝 (ENNReal.ofReal (GKEK.signedRadonPairing σ u / (γ * ε)))) := by
    have hden : γ * ε ≠ 0 := ne_of_gt (mul_pos hγ hε)
    have hseq : Tendsto (fun n => cutoffEnergy n) atTop
        (𝓝 (GKEK.signedRadonPairing σ u / (γ * ε))) := by
      have h := hcutoffEnergySeq.div_const (γ * ε)
      simpa [cutoffEnergy, hden] using h
    exact (ENNReal.continuous_ofReal.tendsto _).comp hseq
  have hcutoffENNintegralSeq : Tendsto
      (fun n => ∫⁻ x, cutoffENN n x ∂μ) atTop
      (𝓝 (ENNReal.ofReal (GKEK.signedRadonPairing σ u / (γ * ε)))) := by
    exact henergyIntegralSeq.congr' (Filter.Eventually.of_forall fun n =>
      (hcutoffENNintegral n).symm)
  have hGsqLIntegralFinite :
      (∫⁻ x, ENNReal.ofReal (Gsq x) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have heq := tendsto_nhds_unique hmonotoneConvergence hcutoffENNintegralSeq
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have hGsqIntegrable : Integrable Gsq μ := by
    exact (lintegral_ofReal_ne_top_iff_integrable hGsqAEM
      (Filter.Eventually.of_forall hGsqNonneg)).1 hGsqLIntegralFinite
  have hGmem : MemLp G (2 : ℝ≥0∞) μ := by
    apply (memLp_two_iff_integrable_sq_norm hGmuAEM).2
    simpa [Gsq] using hGsqIntegrable
  have hglobalEnergySeq : Tendsto (fun n => cutoffEnergy n) atTop
      (𝓝 (∫ x, Gsq x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (bound := Gsq)
    · intro n
      exact (hχRcont _).aestronglyMeasurable.mul hGsqAEM
    · exact hGsqIntegrable
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hχRnBound n x).1 (hGsqNonneg x))]
      calc
        χR (radius n) x * Gsq x ≤ 1 * Gsq x :=
          mul_le_mul_of_nonneg_right (hχRnBound n x).2 (hGsqNonneg x)
        _ = Gsq x := one_mul _
    · filter_upwards with x
      simpa only [radius, one_mul] using (hprofileSeq x).mul_const (Gsq x)
  have hglobalEnergy : γ * ε * ∫ x, Gsq x ∂μ = GKEK.signedRadonPairing σ u := by
    have hglobal := (tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε)
      atTop (𝓝 (γ * ε))).mul hglobalEnergySeq
    have huniq := tendsto_nhds_unique hglobal hcutoffEnergySeq
    linarith
  refine ⟨G, hGweak, ?_, ?_⟩
  · simpa [μ] using hGmem
  · simpa [GKEK.kineticEnergy, Gsq, μ] using hglobalEnergy

end GKEK.Internal.Capacity
