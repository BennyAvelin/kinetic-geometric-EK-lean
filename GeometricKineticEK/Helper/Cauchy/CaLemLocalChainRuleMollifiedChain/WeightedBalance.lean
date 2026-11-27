/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.WeightedForceIbp
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity

/-! # Weighted balance for the mollified local chain rule -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainMollifiedWeightedBalanceValueContinuous {d : ℕ}
    (v : ℝ × Phase d → ℝ)
    (hJets : ∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2)) :
    Continuous v := by
  have h0 := hJets 0 (by norm_num)
  have h0' : Continuous (fun z : ℝ × Phase d =>
      (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm (v z)) := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using h0
  have hcomp := (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).continuous.comp h0'
  have heq : (fun z : ℝ × Phase d =>
      (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ)
        ((continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm (v z))) = v := by
    funext z
    exact (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).apply_symm_apply (v z)
  exact heq ▸ hcomp

set_option linter.style.haveILetI false in
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): integrate the
mollified equation against the compactly supported Gibbs-weighted chain test and move the force
divergence onto that test. -/
theorem localChainMollifiedWeightedBalance {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKI : K ⊆ I ×ˢ phaseδInterior D δ.1)
    (v B : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ 2 (fun x : Phase d => v (t,x)))
    (hJets : ∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2))
    (hB : MemLp B 2 (volume.restrict K))
    (hS : MemLp (fun z => spacetimePhaseMollify φ δ s z.1 z.2 -
      commutator u direction γ φ δ z.1 z.2) 2 (volume.restrict K))
    (hF : MemLp (fun z => forceCommutator U φ δ u z.1 z.2) 2 (volume.restrict K))
    (hDiv : MemLp (momentumDivergence
      (fun z => forceCommutator U φ δ u z.1 z.2)) 2 (volume.restrict K))
    (hEq : ∀ᵐ z ∂(volume.restrict K),
      B z = (if direction = .forward then generator U γ ε else adjOp U γ ε) v z +
        spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) z)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    (∫ z in K, (ψ z * deriv β (v z)) * B z ∂(volume.prod (gibbs U ε))) -
        (∫ z in K, (ψ z * deriv β (v z)) *
          (if direction = .forward then generator U γ ε else adjOp U γ ε) v z
          ∂(volume.prod (gibbs U ε))) =
      (∫ z in K, (ψ z * deriv β (v z)) *
          (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)
          ∂(volume.prod (gibbs U ε))) -
        (if direction = .forward then 1 else -1) *
          ∫ z in K, inner ℝ (forceCommutator U φ δ u z.1 z.2)
            (gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z)
            ∂(volume.prod volume) := by
  classical
  have _hγpos : 0 < γ := hγ
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μL : Measure (ℝ × Phase d) := volume
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  let a : ℝ × Phase d → ℝ := fun z => ψ z * deriv β (v z)
  let b : ℝ × Phase d → ℝ := fun z => gibbsDensity U ε z.2
  let w : ℝ × Phase d → ℝ := fun z => a z * b z
  let src : ℝ × Phase d → ℝ := fun z =>
    spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2
  let divF : ℝ × Phase d → ℝ := fun z =>
    momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z
  let op : ℝ × Phase d → ℝ := fun z =>
    (if direction = .forward then generator U γ ε else adjOp U γ ε) v z
  let σ : ℝ := if direction = .forward then 1 else -1
  have hP : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  have hPD : Prod.snd '' K ⊆ D := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hInterior : phaseδInterior D δ.1 ⊆ D := by
      intro y hy
      apply hy
      simp [Metric.mem_closedBall, dist_self, δ.2.le]
    exact hInterior (hKI hz).2
  have hUcont : ContinuousOn U (GKEK.projQ D) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hUloc.restrict.continuous
  have hUonP : ContinuousOn U (Phase.q '' (Prod.snd '' K)) := by
    apply hUcont.mono
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    exact ⟨x, hPD hx, rfl⟩
  have hProduct := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε (Prod.snd '' K) hUonP (Prod.snd '' K) hP subset_rfl volume
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ (Prod.snd '' K)
  have hKS : K ⊆ S := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  have hMeasureS : μG.restrict S = (μL.restrict S).withDensity ρ := by
    simpa [μG, μL, ρ, S, Measure.volume_eq_prod] using hProduct.2
  have hMeasureK : μG.restrict K = (μL.restrict K).withDensity ρ := by
    calc
      μG.restrict K = (μG.restrict S).restrict K := by
        symm
        exact Measure.restrict_restrict_of_subset hKS
      _ = ((μL.restrict S).withDensity ρ).restrict K := by rw [hMeasureS]
      _ = ((μL.restrict S).restrict K).withDensity ρ :=
        MeasureTheory.restrict_withDensity' K ρ
      _ = (μL.restrict K).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hKS]
  have hρKprod : AEMeasurable ρ ((volume.prod volume).restrict K) := by
    change AEMeasurable
      (fun z : ℝ × Phase d => ENNReal.ofReal (gibbsDensity U ε z.2)) _
    apply hProduct.1.mono_measure
    exact Measure.restrict_mono_set (volume.prod volume) hKS
  have hρmeas : AEMeasurable ρ (μL.restrict K) := by
    simpa [μL, Measure.volume_eq_prod] using hρKprod
  have hρtop : ∀ᵐ z ∂(μL.restrict K), ρ z < ⊤ := by
    filter_upwards [] with z
    exact ENNReal.ofReal_lt_top
  have hρto (z : ℝ × Phase d) : (ρ z).toReal = b z := by
    change (ENNReal.ofReal (gibbsDensity U ε z.2)).toReal = _
    exact ENNReal.toReal_ofReal (by
      simpa [gibbsDensity] using (Real.exp_pos (-GKEK.ham U z.2 / ε)).le)
  have hvcont : Continuous v := localChainMollifiedWeightedBalanceValueContinuous v hJets
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβderivCont : Continuous (deriv β) := hβderiv.continuous
  have haCont : ContinuousOn a K := by
    dsimp [a]
    exact (hψ.1.continuous.mul (hβderivCont.comp hvcont)).continuousOn
  have hUphase : ContinuousOn (fun x : Phase d => U x.q) (Prod.snd '' K) := by
    apply hUonP.comp (WithLp.continuous_fst 2 (Pos d) (Pos d)).continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hnormp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) (Prod.snd '' K) :=
    ((hnormp.pow 2).div_const 2).continuousOn
  have hham : ContinuousOn (GKEK.ham U) (Prod.snd '' K) := by
    convert hUphase.add hkinetic using 1
    ext x
    rfl
  have hρP : ContinuousOn (fun x : Phase d => gibbsDensity U ε x) (Prod.snd '' K) := by
    change ContinuousOn (fun x : Phase d => Real.exp (-GKEK.ham U x / ε)) _
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hbK : ContinuousOn b K := by
    apply hρP.comp continuous_snd.continuousOn
    intro z hz
    exact ⟨z, hz, rfl⟩
  have hwCont : ContinuousOn w K := by
    dsimp [w]
    exact haCont.mul hbK
  letI localChainMollifiedWeightedBalanceFiniteK : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  letI localChainMollifiedWeightedBalanceHolderTriple : ENNReal.HolderTriple ⊤ 2 2 := by
    exact (ENNReal.HolderTriple.instInfty 2).symm
  have hwMem : MemLp w ⊤ μK := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hwCont
    apply MemLp.of_bound (hwCont.aestronglyMeasurable hK.measurableSet) C
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have hsrc : MemLp src 2 μK := by simpa [src] using hS
  have hdiv : MemLp divF 2 μK := by simpa [divF] using hDiv
  have hSignDiv : MemLp (fun z => σ * divF z) 2 μK := by
    by_cases hdir : direction = .forward
    · simpa [σ, hdir] using hdiv
    · have hneg : MemLp (fun z => -divF z) 2 μK := by
        convert hdiv.neg using 1
      simpa [σ, hdir] using hneg
  have hOpAe : op =ᵐ[μK] fun z => B z - src z - σ * divF z := by
    filter_upwards [hEq] with z hz
    have hz' : B z = op z + src z + σ * divF z := by
      dsimp [op, src, divF, σ]
      linear_combination hz
    rw [hz']
    ring
  have hOpMem : MemLp op 2 μK := by
    apply (memLp_congr_ae hOpAe).2
    exact (hB.sub hsrc).sub hSignDiv
  have hWBmem : MemLp (fun z => w z * B z) 2 μK :=
    MemLp.mul (hpqr := localChainMollifiedWeightedBalanceHolderTriple) hwMem hB
  have hWsrcmem : MemLp (fun z => w z * src z) 2 μK :=
    MemLp.mul (hpqr := localChainMollifiedWeightedBalanceHolderTriple) hwMem hsrc
  have hWdivmem : MemLp (fun z => w z * divF z) 2 μK :=
    MemLp.mul (hpqr := localChainMollifiedWeightedBalanceHolderTriple) hwMem hdiv
  have hWOpmem : MemLp (fun z => w z * op z) 2 μK :=
    MemLp.mul (hpqr := localChainMollifiedWeightedBalanceHolderTriple) hwMem hOpMem
  have hWBint : Integrable (fun z => w z * B z) μK := hWBmem.integrable (by norm_num)
  have hWsrcint : Integrable (fun z => w z * src z) μK := hWsrcmem.integrable (by norm_num)
  have hWdivint : Integrable (fun z => w z * divF z) μK := hWdivmem.integrable (by norm_num)
  have hWOint : Integrable (fun z => w z * op z) μK := hWOpmem.integrable (by norm_num)
  have hWeightedIntegrable (f : ℝ × Phase d → ℝ) (hf : MemLp f 2 μK) :
      Integrable (fun z => a z * f z) (μG.restrict K) := by
    have hWfmem : MemLp (fun z => w z * f z) 2 μK :=
      MemLp.mul (hpqr := localChainMollifiedWeightedBalanceHolderTriple) hwMem hf
    rw [hMeasureK]
    apply (integrable_withDensity_iff_integrable_smul₀' hρmeas hρtop).2
    have heq : (fun z => (ρ z).toReal • (a z * f z)) = fun z => w z * f z := by
      funext z
      rw [hρto z]
      simp only [smul_eq_mul]
      dsimp [w]
      ring
    rw [heq]
    exact hWfmem.integrable (by norm_num)
  have hIntB := hWeightedIntegrable B hB
  have hIntSrc := hWeightedIntegrable src hsrc
  have hIntDiv := hWeightedIntegrable divF hdiv
  have hIntOp := hWeightedIntegrable op hOpMem
  have hToGibbs (f : ℝ × Phase d → ℝ) :
      (∫ z in K, a z * f z ∂μG) = ∫ z in K, w z * f z ∂μL := by
    rw [hMeasureK, integral_withDensity_eq_integral_toReal_smul₀ hρmeas hρtop]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [smul_eq_mul]
    rw [hρto z]
    dsimp [w]
    ring
  have hEqWeighted : (fun z => w z * B z - w z * op z) =ᵐ[μL.restrict K]
      fun z => w z * src z + σ * (w z * divF z) := by
    filter_upwards [hEq] with z hz
    have hz' : B z = op z + src z + σ * divF z := by
      dsimp [op, src, divF, σ]
      linear_combination hz
    rw [hz']
    ring
  have hForceIBP := localChainMollifiedWeightedForceIBP U ε hε I D hI hD hUloc
    φ hφ δ u hu K hK hKI v (fun t => (hv t).of_le (by norm_num))
    (fun k hk => hJets k (by omega)) hF hDiv β hβ ψ hψ hψK
  calc
    (∫ z in K, a z * B z ∂μG) - ∫ z in K, a z * op z ∂μG =
        (∫ z in K, w z * B z ∂μL) - ∫ z in K, w z * op z ∂μL := by
          rw [hToGibbs B, hToGibbs op]
    _ = ∫ z in K, (w z * B z - w z * op z) ∂μL := by
          rw [integral_sub hWBint hWOint]
    _ = ∫ z in K, (w z * src z + σ * (w z * divF z)) ∂μL :=
          integral_congr_ae hEqWeighted
    _ = (∫ z in K, w z * src z ∂μL) + σ * (∫ z in K, w z * divF z ∂μL) := by
          rw [integral_add hWsrcint (hWdivint.const_mul σ), integral_const_mul]
    _ = (∫ z in K, a z * src z ∂μG) + σ * (∫ z in K, a z * divF z ∂μG) := by
          rw [← hToGibbs src, ← hToGibbs divF]
    _ = (∫ z in K, a z * src z ∂μG) - σ *
        ∫ z in K, inner ℝ (forceCommutator U φ δ u z.1 z.2)
          (gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z)
          ∂(volume.prod volume) := by
          rw [hForceIBP]
          ring

end GKEK.Internal.Cauchy

end
