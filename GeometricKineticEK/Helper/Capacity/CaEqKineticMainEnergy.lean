/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
import GeometricKineticEK.Helper.Capacity.CaEqKineticEquilibrium
import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityPointwiseTerminalInteriors
import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularity
import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergy
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz

/-! # Global and exterior Dirichlet energy

Equation (ca:eq:kinetic-main-energy). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

private noncomputable def kineticMainEnergyMomentumEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem kineticMainEnergyMomentumEmbedding_apply {d : ℕ}
    (p : GKEK.Pos d) :
    kineticMainEnergyMomentumEmbedding p = GKEK.Phase.mk 0 p := by
  simp [kineticMainEnergyMomentumEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem kineticMainEnergyMomentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      kineticMainEnergyMomentumEmbedding p := by
  have h := (kineticMainEnergyMomentumEmbedding (d := d)).hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [kineticMainEnergyMomentumEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem kineticMainEnergyPhaseMomentumPartialEqFDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hE := kineticMainEnergyMomentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (φ ∘ fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    _ = fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hpoint]

private theorem kineticMainEnergyPhaseMomentumPartialIntegralZero {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ∫ x, GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hderivCont : Continuous (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
    have h := hφ.1.continuous_fderiv_apply (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)
    exact h.comp (continuous_id.prodMk continuous_const)
  have hderivCompact : HasCompactSupport (fun x : GKEK.Phase d => fderiv ℝ φ x v) :=
    hφ.2.fderiv_apply ℝ v
  have hderivInt : Integrable (fun x : GKEK.Phase d => fderiv ℝ φ x v) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivCompact
  have hφInt : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hφdiff : Differentiable ℝ φ := hφ.1.differentiable (by norm_num)
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : GKEK.Phase d => (1 : ℝ)) (g := φ) (v := v)
    (by simp)
    (by simpa using hderivInt)
    (by simpa using hφInt)
    (by intro x hx; exact differentiableAt_const _)
    (by intro x hx; exact hφdiff.differentiableAt)
  have hpartEq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x v := by
    funext x
    exact kineticMainEnergyPhaseMomentumPartialEqFDeriv φ i x
      hφdiff.differentiableAt
  rw [hpartEq]
  simpa [v, fderiv_const] using hIBP

set_option linter.style.haveILetI false in
private theorem kineticMainEnergyCoordinateLocallyIntegrable {d : ℕ}
    {D : Set (GKEK.Phase d)} {u : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D u G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) D volume := by
  rw [locallyIntegrableOn_iff hG.1.isLocallyClosed]
  intro K hKD hK
  have hKfinite : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  letI instCapacityMainEnergyFiniteRestrict : IsFiniteMeasure (volume.restrict K) := hKfinite
  have hKmem := hG.2.2.2.1 K hK hKD
  have hKcoord : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x))
      2 (volume.restrict K)
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem kineticMainEnergyWeakGradientZeroOnOpen {d : ℕ}
    {D : Set (GKEK.Phase d)} (hD : IsOpen D)
    {u : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) (c : ℝ)
    (hconst : ∀ x ∈ D, u x = c) :
    ∀ᵐ x ∂volume, x ∈ D → G x = 0 := by
  have hzeroCoord (i : Fin d) : ∀ᵐ x ∂volume, x ∈ D → G x i = 0 := by
    have hcoordLoc := kineticMainEnergyCoordinateLocallyIntegrable hG i
    have hloc : LocallyIntegrableOn (fun x => G x i) D volume :=
      hcoordLoc.mono_set (subset_univ D)
    have hzero := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro φ hφ hφcompact hφsupport
      let hφtest : GKEK.IsPhaseTest φ := ⟨hφ, hφcompact⟩
      have hpartSupport : tsupport (GKEK.phaseMomentumPartial φ i) ⊆ tsupport φ := by
        have hEq : GKEK.phaseMomentumPartial φ i =
            fun x => fderiv ℝ φ x
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
          funext x
          exact kineticMainEnergyPhaseMomentumPartialEqFDeriv φ i x
            ((hφ.differentiable (by norm_num)).differentiableAt)
        rw [hEq]
        exact tsupport_fderiv_apply_subset ℝ _
      have hleft : ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
        have hfun : (fun x => u x * GKEK.phaseMomentumPartial φ i x) =
            fun x => c * GKEK.phaseMomentumPartial φ i x := by
          funext x
          by_cases hx : x ∈ D
          · simp [hconst x hx]
          · have hpart : GKEK.phaseMomentumPartial φ i x = 0 := by
              by_contra hne
              exact hx (hφsupport (hpartSupport
                (subset_tsupport _ (Function.mem_support.mpr hne))))
            simp [hpart]
        rw [hfun, integral_const_mul, kineticMainEnergyPhaseMomentumPartialIntegralZero φ
          hφtest i]
        ring
      have htest := hG.2.2.2.2 φ hφtest (subset_univ _) i
      have hGφ : ∫ x, G x i * φ x ∂volume = 0 := by
        have htest' : ∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
            -∫ x, G x i * φ x ∂volume := by simpa using htest
        linarith
      calc
        ∫ x, φ x • G x i ∂volume = ∫ x, φ x * G x i ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          simp [smul_eq_mul]
        _ = ∫ x, G x i * φ x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          ring
        _ = 0 := hGφ)
    exact hzero
  have hzeroAll : ∀ᵐ x ∂volume, ∀ i, x ∈ D → G x i = 0 := ae_all_iff.2 hzeroCoord
  filter_upwards [hzeroAll] with x hx hDx
  ext i
  exact hx i hDx

private theorem kineticMainEnergy_gibbsSetIntegral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (D : Set (GKEK.Phase d)) (hD : MeasurableSet D)
    (f : GKEK.Phase d → ℝ) :
    ∫ x in D, f x ∂GKEK.gibbs U ε =
      ∫ x in D, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    have hρ : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hρ).measurable
  change ∫ x in D, f x ∂(volume.withDensity
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρmeas.aemeasurable.restrict
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f hD]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (le_of_lt (by
    simp [GKEK.gibbsDensity, Real.exp_pos]))]

private theorem kineticMainEnergyIntegralOne {d : ℕ}
    (ν : Measure (GKEK.Phase d)) [IsFiniteMeasure ν]
    (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0)
    (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 1) :
    ∫ x, f x ∂ν = (ν S).toReal := by
  have hae : f =ᵐ[ν] fun _ => (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
    exact hf x (by simpa using hx)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one,
    measureReal_def, measure_congr (ae_eq_univ.mpr hS)]

private theorem kineticMainEnergyIntegralZero {d : ℕ}
    (ν : Measure (GKEK.Phase d)) (S : Set (GKEK.Phase d))
    (hS : ν Sᶜ = 0) (f : GKEK.Phase d → ℝ)
    (hf : ∀ x ∈ S, f x = 0) : ∫ x, f x ∂ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
  exact hf x (by simpa using hx)

set_option linter.style.haveILetI false in
/-- Equation (ca:eq:kinetic-main-energy). For the forward equilibrium family on disjoint tilted
ellipsoid terminals, the boundary capacity mass equals its global Gibbs Dirichlet energy, which also
equals the exterior Lebesgue energy. -/
theorem kineticMainEnergy {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (qa qb : GKEK.Pos d) (lam : ℝ)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hqab : qa ≠ qb) (hdisj : Disjoint A B) :
    ∃ (hk : {r : ℝ // 0 < r} →
        {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
      (h : GKEK.Phase d → ℝ) (μA μB : Measure (GKEK.Phase d))
      (G : GKEK.Phase d → GKEK.Pos d),
      (∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) ∧
      (∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
        (fun x => k.1 * A.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x)) ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧
      IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧
      μA (frontier A)ᶜ = 0 ∧ μB (frontier B)ᶜ = 0 ∧
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
          ∫ x, φ x ∂μA - ∫ x, φ x ∂μB) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μA) =
        GKEK.kineticEnergy U γ ε G ∧
      GKEK.kineticEnergy U γ ε G =
        γ * ε * ∫ x in (A ∪ B)ᶜ,
          ‖G x‖ ^ 2 * GKEK.gibbsDensity U ε x ∂volume := by
  classical
  have hAcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    obtain ⟨⟨θ, r, hθ, hr, hAeq⟩, -⟩ := hA
    rw [hAeq]
    exact tiltedEllipsoidDomainClosure hd qa θ r hθ hr
  have hBcl : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    obtain ⟨⟨θ, r, hθ, hr, hBeq⟩, -⟩ := hB
    rw [hBeq]
    exact tiltedEllipsoidDomainClosure hd qb θ r hθ hr
  let A' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨A, hAcl⟩
  let B' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨B, hBcl⟩
  have hAclosed : IsClosed A := by
    obtain ⟨Ω, -, hAeq⟩ := A'.2
    change A = closure Ω at hAeq
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B := by
    obtain ⟨Ω, -, hBeq⟩ := B'.2
    change B = closure Ω at hBeq
    rw [hBeq]
    exact isClosed_closure
  have hAcompact : IsCompact A := by
    obtain ⟨Ω, hΩ, hAeq⟩ := A'.2
    change A = closure Ω at hAeq
    rw [hAeq]
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ.1.closure⟩
  have hBcompact : IsCompact B := by
    obtain ⟨Ω, hΩ, hBeq⟩ := B'.2
    change B = closure Ω at hBeq
    rw [hBeq]
    exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hΩ.1.closure⟩
  have hAB' : Disjoint A'.1 B'.1 := hdisj
  obtain ⟨hk, hkStar, Gk, GStarK, h, hStar, G₀, GStar, μA, μB, ηA, ηB,
      hstationary, hgrad, hpoint, hL2, hL2Star, hrange, hmemh, hmemhStar,
      hG₀, hGStar, hG₀mem, hGStarmem, hAeA, hAeB, hAeAStar, hAeBStar,
      ⟨Cε, hCε, henergyBound⟩, ⟨M, hM, hmassBound⟩,
      hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      hcarryA, hcarryB, hcarryηA, hcarryηB,
      hcontA, hcontB, hcontηA, hcontηB, hpair, hpairStar,
      hfrontA, hfrontB, hfrontηA, hfrontηB⟩ :=
    kineticEquilibrium hd U hUlip hU0 hUconf γ ε hγ hε A' B' hAB'
  obtain ⟨hkC, hC, hpointC, hstationC, hrangeC, hcontC, -, -⟩ :=
    kineticContinuity hd U hUlip hU0 hUconf γ ε hγ hε qa qb lam A B hA hB hqab hdisj
  have hIdent := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A' B' hAB' .forward hk hkC h hC
    (fun k => (hstationary k).1) hstationC
    (fun x => (hpoint x).1) hpointC
  have hhEq : h = hC := funext hIdent.2
  have hhcont : Continuous h := by rw [hhEq]; exact hcontC
  have hpenaltyBound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k : {r : ℝ // 0 < r}, 0 < k.1 →
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ C₀ := by
    refine ⟨Cε, hCε, fun k _ => ?_⟩
    have henergyNonneg : 0 ≤ GKEK.kineticEnergy U γ ε (Gk k) := by
      rw [GKEK.kineticEnergy]
      apply mul_nonneg (mul_nonneg hγ.le hε.le)
      exact integral_nonneg fun _ => by positivity
    have hE := (henergyBound k).1
    change GKEK.kineticEnergy U γ ε (Gk k) +
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε at hE
    linarith
  obtain ⟨-, hfrontAreg, hfrontBreg⟩ := kineticRegularity hd U hUlip hU0 hUconf
    γ ε hγ hε qa qb lam A' B' hA hB hAB' (fun k => (hk k).1)
    (fun k => (hstationary k).1)
    (fun k x => ⟨((hk k).2 x).1, ((hk k).2 x).2⟩)
    hpenaltyBound h (fun x => (hpoint x).1) hL2
  have htermBounds := kineticWeakCapacityPointwiseTerminalInteriors hd U hUlip hU0 hUconf
    γ ε Cε hγ hε hCε A' B' hAB' (fun k => (hk k).1) (fun k => (hkStar k).1)
    Gk GStarK hgrad hstationary
    (fun k x => ⟨((hk k).2 x).1, ((hk k).2 x).2,
      ((hkStar k).2 x).1, ((hkStar k).2 x).2⟩) henergyBound
  have hJinf : Tendsto (fun k : {r : ℝ // 0 < r} => k.1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    let a : {r : ℝ // 0 < r} := ⟨max (b + 1) 1, by positivity⟩
    filter_upwards [Filter.eventually_ge_atTop a] with k hk
    change max (b + 1) 1 ≤ k.1 at hk
    exact le_trans (le_add_of_nonneg_right (by norm_num))
      (le_trans (le_max_left _ _) hk)
  have hroot : Tendsto (fun k : {r : ℝ // 0 < r} => Real.sqrt (Cε / k.1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : {r : ℝ // 0 < r} => k.1⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hJinf
    have harg : Tendsto (fun k : {r : ℝ // 0 < r} => Cε / k.1) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul Cε
    simpa [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp harg)
  have htermA : ∀ x ∈ interior A, h x = 1 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := htermBounds.1 {x} isCompact_singleton (by simpa using hx)
    have hupper : Tendsto (fun k : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / k.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun k : {r : ℝ // 0 < r} => |1 - (hk k).1 x|)
        atTop (𝓝 0) := squeeze_zero (fun k => abs_nonneg _)
          (fun k => (hbound k x (by simp)).1) hupper
    have hlim : Tendsto (fun k : {r : ℝ // 0 < r} => |1 - (hk k).1 x|)
        atTop (𝓝 |1 - h x|) :=
      continuous_abs.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hpoint x).1)
    have habs : |1 - h x| = 0 := tendsto_nhds_unique hlim herr
    have := abs_eq_zero.mp habs
    linarith
  have htermB : ∀ x ∈ interior B, h x = 0 := by
    intro x hx
    obtain ⟨Cx, hCx, hbound⟩ := htermBounds.2 {x} isCompact_singleton (by simpa using hx)
    have hupper : Tendsto (fun k : {r : ℝ // 0 < r} => Cx * Real.sqrt (Cε / k.1))
        atTop (𝓝 0) := by simpa using hroot.const_mul Cx
    have herr : Tendsto (fun k : {r : ℝ // 0 < r} => |(hk k).1 x|)
        atTop (𝓝 0) := squeeze_zero (fun k => abs_nonneg _)
          (fun k => (hbound k x (by simp)).1) hupper
    have hlim : Tendsto (fun k : {r : ℝ // 0 < r} => |(hk k).1 x|)
        atTop (𝓝 |h x|) := continuous_abs.continuousAt.tendsto.comp (hpoint x).1
    have habs : |h x| = 0 := tendsto_nhds_unique hlim herr
    exact abs_eq_zero.mp habs
  have hfrontAenergy : ∀ x ∈ frontier A, h x = 1 := fun x hx => (hfrontAreg x hx).1
  have hfrontBenergy : ∀ x ∈ frontier B, h x = 0 := fun x hx => (hfrontBreg x hx).1
  have hfrontAcompact : IsCompact (frontier A) :=
    hAcompact.of_isClosed_subset isClosed_frontier hAclosed.frontier_subset
  have hfrontBcompact : IsCompact (frontier B) :=
    hBcompact.of_isClosed_subset isClosed_frontier hBclosed.frontier_subset
  letI instCapacityMainEnergyMeasureAFinite : IsFiniteMeasure μA := hfiniteA
  letI instCapacityMainEnergyMeasureBFinite : IsFiniteMeasure μB := hfiniteB
  let e : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} ≃ₜ GKEK.Phase d :=
    Homeomorph.Set.univ _
  let eInv := e.symm
  let frontierUnion : Set (GKEK.Phase d) := frontier A ∪ frontier B
  let sourceCompact : Set {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
    eInv '' frontierUnion
  have hsourceCompact : IsCompact sourceCompact := by
    exact (hfrontAcompact.union hfrontBcompact).image eInv.continuous
  have hfrontDisjoint : Disjoint (frontier A) (frontier B) :=
    hdisj.mono hAclosed.frontier_subset hBclosed.frontier_subset
  have hfrontAsub : frontier A ⊆ (frontier B)ᶜ := by
    intro x hx
    exact Set.disjoint_left.mp hfrontDisjoint hx
  have hBfrontA : μB (frontier A) = 0 := measure_mono_null hfrontAsub hfrontB
  have hμsing : μA ⟂ₘ μB := by
    refine ⟨(frontier A)ᶜ, isClosed_frontier.measurableSet.compl, hfrontA, ?_⟩
    simpa using hBfrontA
  have hmapA : (μA.map eInv) sourceCompactᶜ = 0 := by
    rw [Measure.map_apply eInv.measurable hsourceCompact.isClosed.measurableSet.compl]
    have hpre : eInv ⁻¹' sourceCompact = frontierUnion := by
      exact Set.preimage_image_eq _ eInv.injective
    rw [Set.preimage_compl, hpre]
    exact measure_mono_null (by
      intro x hx
      have hx' : x ∉ frontier A ∧ x ∉ frontier B := by
        simpa [frontierUnion] using hx
      exact hx'.1) hfrontA
  have hmapB : (μB.map eInv) sourceCompactᶜ = 0 := by
    rw [Measure.map_apply eInv.measurable hsourceCompact.isClosed.measurableSet.compl]
    have hpre : eInv ⁻¹' sourceCompact = frontierUnion := by
      exact Set.preimage_image_eq _ eInv.injective
    rw [Set.preimage_compl, hpre]
    exact measure_mono_null (by
      intro x hx
      have hx' : x ∉ frontier A ∧ x ∉ frontier B := by
        simpa [frontierUnion] using hx
      exact hx'.2) hfrontB
  have hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn
      ({ positive := μA.map eInv
         negative := μB.map eInv
         positive_regular := (inferInstance : Measure.Regular μA).map eInv
         negative_regular := (inferInstance : Measure.Regular μB).map eInv
         mutuallySingular := eInv.measurableEmbedding.mutuallySingular_map hμsing } :
        GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d))) := by
    exact ⟨sourceCompact, hsourceCompact, hmapA, hmapB⟩
  let σ : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)) :=
    { positive := μA.map eInv
      negative := μB.map eInv
      positive_regular := (inferInstance : Measure.Regular μA).map eInv
      negative_regular := (inferInstance : Measure.Regular μB).map eInv
      mutuallySingular := eInv.measurableEmbedding.mutuallySingular_map hμsing }
  have hmapIntegralA (f : GKEK.Phase d → ℝ) :
      ∫ x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))},
        f x.1 ∂μA.map eInv = ∫ x, f x ∂μA := by
    rw [eInv.measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards with x
    simp [eInv, e]
  have hmapIntegralB (f : GKEK.Phase d → ℝ) :
      ∫ x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))},
        f x.1 ∂μB.map eInv = ∫ x, f x ∂μB := by
    rw [eInv.measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards with x
    simp [eInv, e]
  have hsource : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε h σ := by
    refine ⟨isOpen_univ, hhcont.locallyIntegrable.locallyIntegrableOn _, ?_⟩
    intro φ hφ hφsupport
    rw [hpair φ hφ, GKEK.signedRadonPairing, hmapIntegralA, hmapIntegralB]
  obtain ⟨G, hG, hGmem, hGenergy, -⟩ :=
    kineticEnergy hd U hUlip hU0 hUconf γ ε hγ hε h σ hσ
      ⟨1, fun x => by
        have hx := hrange x
        rw [abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2.1]⟩⟩
      hhcont hsource
  have hμAone : ∫ x, h x ∂μA = (μA (frontier A)).toReal :=
    kineticMainEnergyIntegralOne μA (frontier A) hfrontA h hfrontAenergy
  have hμBzero : ∫ x, h x ∂μB = 0 :=
    kineticMainEnergyIntegralZero μB (frontier B) hfrontB h hfrontBenergy
  have hsourceMass : GKEK.signedRadonPairing σ h = (μA (frontier A)).toReal := by
    change (∫ x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))},
        h x.1 ∂μA.map eInv) -
      (∫ x : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))},
        h x.1 ∂μB.map eInv) = _
    rw [hmapIntegralA, hmapIntegralB, hμAone, hμBzero]
    simp
  have hmassEnergy : ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A μA) = GKEK.kineticEnergy U γ ε G := by
    change (μA (frontier A)).toReal = GKEK.kineticEnergy U γ ε G
    rw [← hsourceMass, ← hGenergy]
  have hGibbsAC : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hGzeroA : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A → G x = 0 :=
    hGibbsAC.ae_le (kineticMainEnergyWeakGradientZeroOnOpen isOpen_interior hG 1 htermA)
  have hGzeroB : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B → G x = 0 :=
    hGibbsAC.ae_le (kineticMainEnergyWeakGradientZeroOnOpen isOpen_interior hG 0 htermB)
  obtain ⟨_, _, hboundaryA, hboundaryB, _, _, _, _⟩ :=
    kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf γ ε hγ hε A B hAcl hBcl
  have hADecomp : ∀ x, x ∈ A → x ∈ interior A ∨ x ∈ frontier A := by
    intro x hx
    by_cases hxi : x ∈ interior A
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  have hBDecomp : ∀ x, x ∈ B → x ∈ interior B ∨ x ∈ frontier B := by
    intro x hx
    by_cases hxi : x ∈ interior B
    · exact Or.inl hxi
    · exact Or.inr ⟨subset_closure hx, hxi⟩
  let C : Set (GKEK.Phase d) := A ∪ B
  have hCmeas : MeasurableSet C := hAclosed.measurableSet.union hBclosed.measurableSet
  have hGzeroC : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ C → ‖G x‖ ^ 2 = 0 := by
    filter_upwards [hGzeroA, hGzeroB,
      measure_eq_zero_iff_ae_notMem.mp hboundaryA,
      measure_eq_zero_iff_ae_notMem.mp hboundaryB] with x hGA hGB hnotA hnotB hx
    change x ∈ A ∨ x ∈ B at hx
    rcases hx with hxA | hxB
    · rcases hADecomp x hxA with hxi | hxfront
      · simp [hGA hxi]
      · exact False.elim (hnotA hxfront)
    · rcases hBDecomp x hxB with hxi | hxfront
      · simp [hGB hxi]
      · exact False.elim (hnotB hxfront)
  have hnormMem : MemLp (fun x => ‖G x‖) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hGmem.norm
  have hnormSqInt : Integrable (fun x => ‖G x‖ ^ 2) (GKEK.gibbs U ε) := hnormMem.integrable_sq
  have hCzero : ∫ x in C, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε = 0 := by
    apply integral_eq_zero_of_ae
    have hzeroRestrict : ∀ᵐ x ∂(GKEK.gibbs U ε).restrict C, ‖G x‖ ^ 2 = 0 :=
      (ae_restrict_iff' hCmeas).2 hGzeroC
    exact hzeroRestrict
  have htotalEnergy : ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
      ∫ x in Cᶜ, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε := by
    have hsplit := integral_add_compl hCmeas hnormSqInt
    simpa [hCzero] using hsplit.symm
  have hExterior : GKEK.kineticEnergy U γ ε G =
      γ * ε * ∫ x in Cᶜ, ‖G x‖ ^ 2 * GKEK.gibbsDensity U ε x ∂volume := by
    change γ * ε * ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε = _
    rw [htotalEnergy,
      kineticMainEnergy_gibbsSetIntegral U ε hUlip Cᶜ hCmeas.compl]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    ring
  exact ⟨hk, h, μA, μB, G,
    fun x => (hpoint x).1,
    fun k => (hstationary k).1,
    fun x => ⟨(hrange x).1, (hrange x).2.1⟩,
    hfiniteA, hfiniteB, hfrontA, hfrontB, hpair, hG, hGmem, hmassEnergy, hExterior⟩

end GKEK.Internal.Capacity

end
