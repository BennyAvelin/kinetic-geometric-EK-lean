/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemPdeAbsorptionDecayVanishingConstant
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesAdmissibleTruncations
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticUniformTransfer

/-! # Compact-uniform decay for absorbed kinetic evolutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity
private theorem pdeAbsorptionLocalUniform_zeroWeakGradient {d : ℕ} {D : Set (ℝ × GKEK.Phase d)}
    (hD : IsOpen D) : GKEK.HasWeakMomentumGradientSpacetimeOn D (fun _ => 0) (fun _ => 0) := by
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    exact MemLp.zero
  · intro K hK hKD
    exact MemLp.zero
  · intro ψ hψ hψD i
    simp
private theorem pdeAbsorptionLocalUniform_zeroComparison {d : ℕ} (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (γ : ℝ) (κ : GKEK.Phase d → ℝ) (hT : 0 < T)
    (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.IsKineticCauchySubsolution .forward U γ ε T (fun _ => 0)
      (fun _ => 0) κ (fun _ _ => 0) := by
  refine ⟨?_, ?_⟩
  · refine ⟨hT, ⟨?_, ?_, hκ, hκnonneg⟩, ?_, ?_, ?_, ?_⟩
    · simp [GKEK.EssentiallyBoundedOn]
    · simp [GKEK.EssentiallyBoundedOn]
    · change MemLp (Function.uncurry (fun (_ : ℝ) (_ : GKEK.Phase d) => (0 : ℝ))) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero
    · exact ⟨fun _ => 0, MemLp.zero, MemLp.zero,
        pdeAbsorptionLocalUniform_zeroWeakGradient (isOpen_Ioo.prod isOpen_univ)⟩
    · constructor
      · intro t ht
        exact MemLp.zero
      · intro t ht
        simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
          (𝓝[Icc 0 T] t) (𝓝 0))
    · simp
  · intro ψ hψ hψD hψnonneg
    simp
private theorem pdeAbsorptionLocalUniform_aeNonnegative {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v) :
    ∀ t, 0 < t → ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ v t x := by
  intro t ht
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let hu := hstrip T hT
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x
  rcases hu.data with ⟨_, hdata⟩
  rcases hdata with ⟨_, _, hκbound, hκnonneg⟩
  have hzero := pdeAbsorptionLocalUniform_zeroComparison U ε T γ κ hT hκbound hκnonneg
  have hzeroSub : GKEK.IsKineticCauchySubsolution .forward U γ ε T
      (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0) := by
    simpa [κ] using hzero
  have hvSuper : GKEK.IsKineticCauchySupersolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ v := by
    refine ⟨⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
      ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩, ?_⟩
    intro ψ hψ hψsupport hψnonneg
    have hterminal : Disjoint (tsupport ψ) ({T} ×ˢ Set.univ) := by
      apply Set.disjoint_left.mpr
      intro z hz hzt
      have hzI := hψsupport hz
      have htI := mem_Ioo.mp hzI.1
      have hztime : z.1 = T := by simpa using hzt.1
      rw [hztime] at htI
      exact (lt_irrefl T) htI.2
    have hEq := hu.weak ψ ⟨hψ, hterminal⟩
    have htrace : ∀ x, ψ (0, x) = 0 := by
      intro x
      by_contra hne
      have hsupp : (0, x) ∈ Function.support ψ := Function.mem_support.mpr hne
      have hts : (0, x) ∈ tsupport ψ := subset_tsupport ψ hsupp
      exact (not_lt_of_ge (le_rfl : (0 : ℝ) ≤ 0)) ((mem_Ioo.mp (hψsupport hts).1).1)
    have hEq' : ∫ s in Ioo 0 T, ∫ x,
        v s x * (-GKEK.dT ψ (s,x) - GKEK.gibbsAdjointTestOperator .forward U γ ε ψ (s,x)
          + κ x * ψ (s,x)) ∂GKEK.gibbs U ε ∂volume = 0 := by
      simpa [htrace, κ] using hEq
    rw [hEq']
    simp
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  have hcomparison :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hLip).2.2.2.1
      T hT hU0 hconf .forward κ (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0)
      (fun _ _ => 0) v hzeroSub hvSuper (by simp) (by simp)
  have h0T : t ∈ Icc 0 T := by
    refine ⟨le_of_lt ht, ?_⟩
    dsimp [T]
    linarith
  exact hcomparison t h0T
private theorem pdeAbsorptionLocalUniform_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem pdeAbsorptionLocalUniform_pointwiseNonnegative {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hae : ∀ t, 0 < t → ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ v t x) :
    ∀ t, 0 < t → ∀ x, 0 ≤ v t x := by
  intro t ht x
  have hLebGibbs :=
    pdeAbsorptionLocalUniform_volumeAbsolutelyContinuousGibbs U ε hLip
  have hAE : ∀ᵐ y ∂volume, 0 ≤ v t y := (hae t ht).filter_mono hLebGibbs.ae_le
  have hslice : Continuous (fun y : GKEK.Phase d => v t y) := by
    have hmap : MapsTo (fun y : GKEK.Phase d => (t,y)) Set.univ
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro y _
      exact ⟨ht, Set.mem_univ _⟩
    have hcont' := hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    have hcont'' : ContinuousOn (fun y : GKEK.Phase d => v t y) Set.univ := by
      convert hcont' using 1
      funext y
      rfl
    exact continuousOn_univ.mp hcont''
  by_contra hnot
  have hxneg : v t x < 0 := lt_of_not_ge hnot
  let N : Set (GKEK.Phase d) := {y | v t y < 0}
  have hNopen : IsOpen N := by
    dsimp [N]
    exact isOpen_lt hslice continuous_const
  have hNpos : 0 < volume N := by
    apply IsOpen.measure_pos volume hNopen
    exact ⟨x, hxneg⟩
  have hNzero : volume N = 0 := by
    have hzero : volume {y | ¬ 0 ≤ v t y} = 0 := ae_iff.mp hAE
    have hset : N = {y | ¬ 0 ≤ v t y} := by
      ext y
      simp [N, not_le]
    rw [hset]
    exact hzero
  exact (not_lt_of_ge (le_of_eq hNzero)) hNpos

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniformLocallyIntegrableOfLocallyMemLp
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : ℝ × GKEK.Phase d → β)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instCapacityPdeAbsorptionZeroDissipationFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem pdeAbsorptionLocalUniformCoordinateLocallyMemLp
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem pdeAbsorptionLocalUniformPartialEqLineDeriv
    {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    lineDeriv ℝ φ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1 (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ 1 slice := hφ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by norm_num)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) : z + t • direction =
      (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => φ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg φ (hpath t)
    · simp
  change deriv (fun t : ℝ => φ
      (z + t • (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) 0 = _
  have hline' : deriv (fun t : ℝ => φ
      (z + t • (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))) 0 =
        fderiv ℝ slice z.2.p e := by
    simpa [direction] using hline.deriv
  rw [hline']
  rfl

private theorem pdeAbsorptionLocalUniformPartialZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (_hψ : ContDiff ℝ 1 ψ)
    (i : Fin d) {z : ℝ × GKEK.Phase d} (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : Continuous (fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p)) := by
    change Continuous (fun p : GKEK.Pos d =>
      (z.1, WithLp.toLp 2 (z.2.q, p)))
    exact continuous_const.prodMk <|
      (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
        (continuous_const.prodMk continuous_id)
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpull := tsupport_comp_subset_preimage ψ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem pdeAbsorptionLocalUniformWeakMomentumLine
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := pdeAbsorptionLocalUniformLocallyIntegrableOfLocallyMemLp
    D hD u hu
  have hGCoordMem := pdeAbsorptionLocalUniformCoordinateLocallyMemLp D G hG i
  have hGCoordLoc := pdeAbsorptionLocalUniformLocallyIntegrableOfLocallyMemLp
    D hD (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))).2
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : GKEK.IsSmoothCompactTimePhaseTest
      (ψ : ℝ × GKEK.Phase d → ℝ) := ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 ψ hψ ψ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hpart := pdeAbsorptionLocalUniformPartialEqLineDeriv
          (ψ : ℝ × GKEK.Phase d → ℝ) (ψ.contDiff.of_le (by norm_num)) i z
        change lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z
        rw [hpart]
        ring
      _ = -∫ z in D, G z i * ψ z ∂volume := hid
      _ = -∫ z in D, ψ z * G z i ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        ring
  calc
    ∫ z, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
        ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
      symm
      exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        ψ (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, ψ z • (G z i) ∂volume := by
      simpa only [smul_eq_mul] using hid'
    _ = -∫ z, ψ z • (G z i) ∂volume := by
      apply congrArg Neg.neg
      exact TauCeti.setIntegral_smul_eq_integral_smul
        (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) ψ

private theorem pdeAbsorptionLocalUniformWeakGradientAeEq
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ)
    (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG₁ : GKEK.LocallyMemLpOn volume D G₁)
    (hG₂ : GKEK.LocallyMemLpOn volume D G₂)
    (hweak₁ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₁)
    (hweak₂ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcoord : ∀ i : Fin d,
      (fun z => G₁ z i) =ᵐ[volume.restrict D] (fun z => G₂ z i) := by
    intro i
    exact (pdeAbsorptionLocalUniformWeakMomentumLine D hD u G₁
      hu hG₁ hweak₁ i).ae_eq
      (pdeAbsorptionLocalUniformWeakMomentumLine D hD u G₂
        hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem pdeAbsorptionLocalUniformRestrictWeakGradient {d : ℕ}
    (D₁ D₂ : Set (ℝ × GKEK.Phase d)) (hD₁ : IsOpen D₁)
    (hsub : D₁ ⊆ D₂) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D₂ u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D₁ u G := by
  rcases hweak with ⟨_, hGmeas, huLoc, hGLoc, hIBP⟩
  refine ⟨hD₁, ?_, ?_, ?_, ?_⟩
  · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hsub)
  · intro K hK hKD
    exact huLoc K hK (fun z hz => hsub (hKD hz))
  · intro K hK hKD
    exact hGLoc K hK (fun z hz => hsub (hKD hz))
  · intro ψ hψ hψD i
    have hpartialZero (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 := by
      have hnot : z ∉ tsupport ψ := fun hp => hz (hψD hp)
      let f : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
      have hmap : Continuous (fun p : GKEK.Pos d =>
          (z.1, GKEK.Phase.mk z.2.q p)) := by
        change Continuous (fun p : GKEK.Pos d =>
          (z.1, WithLp.toLp 2 (z.2.q, p)))
        exact continuous_const.prodMk <|
          (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
            (continuous_const.prodMk continuous_id)
      have hslice : z.2.p ∉ tsupport f := by
        intro hp
        have hpull := tsupport_comp_subset_preimage ψ hmap hp
        have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
          apply WithLp.ofLp_injective
          rfl
        exact hnot (by simpa [f, hmk] using hpull)
      change fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = 0
      rw [fderiv_of_notMem_tsupport ℝ hslice]
      simp
    have hpartialSupport : ∀ z ∉ D₁,
        GKEK.spacetimeMomentumPartial ψ i z = 0 := hpartialZero
    have hpartialZero₂ (z : ℝ × GKEK.Phase d) (hz : z ∉ D₂) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 :=
      hpartialZero z (fun hz₁ => hz (hsub hz₁))
    have hleft₁ :
        (∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₁)
        (fun z hz => by simp [hpartialZero z hz])
    have hleft₂ :
        (∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₂)
        (fun z hz => by simp [hpartialZero₂ z hz])
    have hψZero (z : ℝ × GKEK.Phase d) (hz : z ∉ D₁) : ψ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hts => hz (hψD hts))
    have hψZero₂ (z : ℝ × GKEK.Phase d) (hz : z ∉ D₂) : ψ z = 0 :=
      hψZero z (fun hz₁ => hz (hsub hz₁))
    have hright₁ :
        (∫ z in D₁, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₁)
        (fun z hz => by simp [hψZero z hz])
    have hright₂ :
        (∫ z in D₂, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := D₂)
        (fun z hz => by simp [hψZero₂ z hz])
    have hleft :
        (∫ z in D₁, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z in D₂, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
      hleft₁.trans hleft₂.symm
    have hright :
        (∫ z in D₁, G z i * ψ z ∂volume) =
          ∫ z in D₂, G z i * ψ z ∂volume := hright₁.trans hright₂.symm
    rw [hleft, hright]
    exact hIBP ψ hψ (hψD.trans hsub) i

private theorem pdeAbsorptionLocalUniformGlobalGradientRepresentative {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (u : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ u) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d, Measurable G ∧
      (∀ T, 0 < T → ∀ N : ℕ, N = Nat.ceil T →
        G =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
          Classical.choose ((hstrip ((N : ℝ) + 1) (by positivity)).graph)) ∧
      ∀ n : ℕ, G =ᵐ[volume.restrict
        (Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ)]
          Classical.choose ((hstrip ((n : ℝ) + 1)
            (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).graph) := by
  classical
  let stripSolution (n : ℕ) := hstrip ((n : ℝ) + 1) (by positivity)
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let stripGradient (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    Classical.choose (stripSolution n).graph
  have hstripGraph (n : ℕ) :
      MemLp (stripGradient n) (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 ((n : ℝ) + 1))).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn (stripDomain n)
          (Function.uncurry u) (stripGradient n) := by
    rcases Classical.choose_spec (stripSolution n).graph with
      ⟨_, hG, hweak⟩
    exact ⟨hG, hweak⟩
  let stripGradientMeas (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    AEStronglyMeasurable.mk (stripGradient n) (hstripGraph n).2.2.1
  have hstripGradientMeas (n : ℕ) : Measurable (stripGradientMeas n) :=
    (hstripGraph n).2.2.1.measurable_mk
  let rep (n : ℕ) : ℝ × GKEK.Phase d → GKEK.Pos d :=
    (stripDomain n).piecewise (stripGradientMeas n) 0
  have hrepMeas (n : ℕ) : Measurable (rep n) := by
    apply Measurable.piecewise (s := stripDomain n)
      (f := stripGradientMeas n) (g := fun _ => (0 : GKEK.Pos d))
    · simpa [stripDomain] using
        (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet
          (Set.Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    · exact hstripGradientMeas n
    · exact measurable_const
  let pickTime : ℝ × GKEK.Phase d → ℕ := fun z => Nat.ceil (max z.1 0)
  have hpickMeas : Measurable pickTime :=
    Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hpredMeas (n : ℕ) : MeasurableSet {z : ℝ × GKEK.Phase d | n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hpickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z := ⟨pickTime z, rfl⟩
  let globalGradient : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => rep (Nat.find (cover z)) z
  have hglobalMeas : Measurable globalGradient := by
    simpa [globalGradient] using Measurable.find hrepMeas hpredMeas cover
  have hfindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have hrepEqGradient (n : ℕ) :
      rep n =ᵐ[volume.restrict (stripDomain n)] stripGradient n := by
    have hae := ((hstripGraph n).2.2.1).ae_eq_mk.symm
    filter_upwards [hae, ae_restrict_mem
      (measurableSet_Ioo.prod MeasurableSet.univ)] with z hmeas hz
    simp [rep, stripDomain, hz, stripGradientMeas, hmeas]
  have hcompat (n N : ℕ) (hnN : n ≤ N) :
      rep n =ᵐ[volume.restrict (stripDomain n)] rep N := by
    have hsub : stripDomain n ⊆ stripDomain N := by
      intro z hz
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2
        (by exact_mod_cast Nat.add_le_add_right hnN 1)⟩, Set.mem_univ _⟩
    have hweakN := pdeAbsorptionLocalUniformRestrictWeakGradient
      (stripDomain n) (stripDomain N)
      (isOpen_Ioo.prod isOpen_univ) hsub (Function.uncurry u)
      (stripGradient N) (hstripGraph N).2
    have hgradEq := pdeAbsorptionLocalUniformWeakGradientAeEq
      (stripDomain n) (isOpen_Ioo.prod isOpen_univ) (Function.uncurry u)
      (stripGradient n) (stripGradient N)
      (by
        intro K hK hKD
        exact (hstripGraph n).2.2.2.1 K hK hKD)
      (hstripGraph n).2.2.2.2.1 (hweakN.2.2.2.1)
      (hstripGraph n).2 (hweakN)
    have hleft := hrepEqGradient n
    have hright := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    filter_upwards [hleft, hgradEq, hright] with z h₁ h₂ h₃
    exact h₁.trans (h₂.trans h₃.symm)
  have hglobalEq (T : ℝ) (hT : 0 < T) (N : ℕ) (hN : N = Nat.ceil T) :
      globalGradient =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)] rep N := by
    let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
    let E (n : ℕ) : Set (ℝ × GKEK.Phase d) := D ∩ {z | pickTime z = n}
    have hDmeas : MeasurableSet D := measurableSet_Ioo.prod MeasurableSet.univ
    have hEmeas (n : ℕ) : MeasurableSet (E n) := by
      have hp : MeasurableSet {z : ℝ × GKEK.Phase d | pickTime z = n} := by
        simpa [eq_comm] using hpredMeas n
      exact hDmeas.inter hp
    have hEsub (n : ℕ) (z : ℝ × GKEK.Phase d) (hz : z ∈ E n) :
        z ∈ stripDomain n := by
      rcases hz with ⟨⟨⟨ht, _⟩, _⟩, hpick⟩
      have hn : n = Nat.ceil z.1 := by
        dsimp [pickTime] at hpick
        rw [max_eq_left ht.le] at hpick
        exact hpick.symm
      rw [hn]
      change z.1 ∈ Set.Ioo 0 ((Nat.ceil z.1 : ℝ) + 1) ∧ z.2 ∈ Set.univ
      constructor
      · refine ⟨ht, ?_⟩
        have hceil : z.1 ≤ (Nat.ceil z.1 : ℝ) := Nat.le_ceil z.1
        linarith
      · exact Set.mem_univ _
    have hNbound (z : ℝ × GKEK.Phase d) (hz : z ∈ D) : pickTime z ≤ N := by
      have ⟨ht0, htT⟩ := hz.1
      dsimp [pickTime]
      rw [max_eq_left ht0.le, hN]
      exact Nat.ceil_mono htT.le
    have hpiece (n : ℕ) :
        ∀ᵐ z ∂volume.restrict D, z ∈ E n → rep n z = rep N z := by
      by_cases hnN : n ≤ N
      · have hsub : E n ⊆ stripDomain n := fun z hz => hEsub n z hz
        have hcompatE : rep n =ᵐ[volume.restrict (E n)] rep N :=
          (Measure.absolutelyContinuous_of_le
            (Measure.restrict_mono_set volume hsub)).ae_eq (hcompat n N hnN)
        have hImp := (ae_restrict_iff' (μ := volume) (s := E n)
          (p := fun z => rep n z = rep N z) (hEmeas n)).1 hcompatE
        have hImpD := hImp.filter_mono (ae_restrict_le (μ := volume) (s := D))
        filter_upwards [hImpD] with z hzImp
        exact hzImp
      · have hEempty : E n = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hpick : pickTime z = n := hz.2
          exact hnN (by rw [← hpick]; exact hNbound z hz.1)
        simp [hEempty]
    have hall : ∀ᵐ z ∂volume.restrict D, ∀ n, z ∈ E n → rep n z = rep N z :=
      ae_all_iff.2 hpiece
    filter_upwards [hall, ae_restrict_mem hDmeas] with z hz hzD
    have hsel : z ∈ E (pickTime z) := by simp [E, D, hzD]
    have hselected : globalGradient z = rep (pickTime z) z := by
      change rep (Nat.find (cover z)) z = rep (pickTime z) z
      rw [hfindIndex]
    rw [hselected]
    exact hz (pickTime z) hsel
  refine ⟨globalGradient, hglobalMeas, ?_, ?_⟩
  · intro T hT N hN
    have hsub : Set.Ioo 0 T ×ˢ Set.univ ⊆ stripDomain N := by
      intro z hz
      have hTN : T ≤ (N : ℝ) + 1 := by
        rw [hN]
        have hceil : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
        linarith
      exact ⟨⟨hz.1.1, lt_of_lt_of_le hz.1.2 hTN⟩, Set.mem_univ _⟩
    have hrepN := (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq (hrepEqGradient N)
    exact (hglobalEq T hT N hN).trans hrepN
  · intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hceil : n + 1 = Nat.ceil T := by
      dsimp [T]
      rw [Nat.ceil_add_one (Nat.cast_nonneg n)]
      simp
    have hglobal := hglobalEq T hT (n + 1) hceil
    have hcompat' := hcompat n (n + 1) (by omega)
    have hrep := hrepEqGradient n
    filter_upwards [hglobal, hcompat', hrep] with z hg hc hr
    change globalGradient z = stripGradient n z
    exact hg.trans (hc.symm.trans hr)


private theorem pdeAbsorptionLocalUniformGlobalGradientFields {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε j : ℝ)
    (A B : Set (GKEK.Phase d)) (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) v) :
    ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d, Measurable G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) G ∧
      (∀ n : ℕ, G =ᵐ[volume.restrict
        (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))]
          Classical.choose ((hstrip ((n : ℝ) + 1) (by positivity)).graph)) := by
  classical
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  obtain ⟨G, hGmeas, _hGrepT, hGrepStrip⟩ :=
    pdeAbsorptionLocalUniformGlobalGradientRepresentative U γ ε κ v hstrip
  let D : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  have hD : IsOpen D := isOpen_Ioi.prod isOpen_univ
  have hUloc : GKEK.LocallyMemLpOn volume D (Function.uncurry v) := by
    intro K hK hKD
    let times := Prod.fst '' K
    have htimes : IsCompact times := hK.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let N := Nat.ceil (max M 0)
    have hKN : K ⊆ Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      have hzD := hKD hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      have hMN : M ≤ (N : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
      exact ⟨⟨hzD.1, lt_of_le_of_lt (hzM.trans hMN) (by linarith)⟩,
        Set.mem_univ _⟩
    let sol := hstrip ((N : ℝ) + 1) (by positivity)
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ) (Function.uncurry v) H := by
      exact (Classical.choose_spec sol.graph).2.2
    exact hweak.2.2.1 K hK hKN
  have hGloc : GKEK.LocallyMemLpOn volume D G := by
    intro K hK hKD
    let times := Prod.fst '' K
    have htimes : IsCompact times := hK.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let N := Nat.ceil (max M 0)
    have hKN : K ⊆ Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ := by
      intro z hz
      have hzD := hKD hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      have hMN : M ≤ (N : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
      exact ⟨⟨hzD.1, lt_of_le_of_lt (hzM.trans hMN) (by linarith)⟩,
        Set.mem_univ _⟩
    let sol := hstrip ((N : ℝ) + 1) (by positivity)
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 ((N : ℝ) + 1) ×ˢ Set.univ) (Function.uncurry v) H := by
      exact (Classical.choose_spec sol.graph).2.2
    have hGae : G =ᵐ[volume.restrict K] H := by
      exact (Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono_set volume hKN)).ae_eq (hGrepStrip N)
    exact (memLp_congr_ae hGae).2 (hweak.2.2.2.1 K hK hKN)
  have hGmeasD : AEStronglyMeasurable G (volume.restrict D) :=
    hGmeas.aestronglyMeasurable.mono_measure (Measure.restrict_le_self)
  have hGweak : GKEK.HasWeakMomentumGradientSpacetimeOn D
      (Function.uncurry v) G := by
    refine ⟨hD, hGmeasD, hUloc, hGloc, ?_⟩
    intro ψ hψ hψD i
    let times := Prod.fst '' tsupport ψ
    have htimes : IsCompact times := hψ.2.image continuous_fst
    obtain ⟨M, hM⟩ := htimes.bddAbove
    let T := max 1 (M + 1)
    have hT : 0 < T := by dsimp [T]; positivity
    have hsupport : ∀ z ∈ tsupport ψ, z.1 < T := by
      intro z hz
      have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
      dsimp [T]
      linarith [le_max_right (1 : ℝ) (M + 1)]
    let N := Nat.ceil T
    let S := (N : ℝ) + 1
    have hS : 0 < S := by dsimp [S]; positivity
    let sol := hstrip S hS
    let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
    have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 S ×ˢ Set.univ) (Function.uncurry v) H := by
      exact (Classical.choose_spec sol.graph).2.2
    have hpsiS : tsupport ψ ⊆ Ioo 0 S ×ˢ Set.univ := by
      intro z hz
      have hzD := hψD hz
      exact ⟨⟨hzD.1, lt_of_lt_of_le (hsupport z hz) (by
        have hTN : T ≤ (N : ℝ) := Nat.le_ceil T
        dsimp [S]
        linarith)⟩, Set.mem_univ _⟩
    have hgradAE : G =ᵐ[volume.restrict (Ioo 0 S ×ˢ Set.univ)] H := by
      simpa [S, N] using hGrepStrip N
    have hpartialZero (z : ℝ × GKEK.Phase d) (hz : z ∉ Ioo 0 S ×ˢ Set.univ) :
        GKEK.spacetimeMomentumPartial ψ i z = 0 :=
      pdeAbsorptionLocalUniformPartialZeroOff ψ
        (hψ.1.of_le (by norm_num)) i
        (fun hts => hz ⟨(hpsiS hts).1, Set.mem_univ _⟩)
    have hpsiZero (z : ℝ × GKEK.Phase d) (hz : z ∉ Ioo 0 S ×ˢ Set.univ) :
        ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hts => hz (hpsiS hts))
    have hleftD :
        (∫ z in D, Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      intro z hz
      have hzS : z ∉ Ioo 0 S ×ˢ Set.univ := fun hzs =>
        hz ⟨hzs.1.1, Set.mem_univ _⟩
      exact mul_eq_zero_of_right _ (hpartialZero z hzS)
    have hleftS :
        (∫ z in Ioo 0 S ×ˢ Set.univ,
          Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z, Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 S ×ˢ Set.univ)
      intro z hz
      exact mul_eq_zero_of_right _ (hpartialZero z hz)
    have hrightD :
        (∫ z in D, G z i * ψ z ∂volume) = ∫ z, G z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
      intro z hz
      have hzS : z ∉ Ioo 0 S ×ˢ Set.univ := fun hzs =>
        hz ⟨hzs.1.1, Set.mem_univ _⟩
      simp [hpsiZero z hzS]
    have hrightS :
        (∫ z in Ioo 0 S ×ˢ Set.univ, G z i * ψ z ∂volume) =
          ∫ z, G z i * ψ z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioo 0 S ×ˢ Set.univ)
      intro z hz
      simp [hpsiZero z hz]
    have hGreplace :
        (∫ z in Ioo 0 S ×ˢ Set.univ, G z i * ψ z ∂volume) =
          ∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hgradAE] with z hz
      rw [hz]
    calc
      (∫ z in D, Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
          ∫ z in Ioo 0 S ×ˢ Set.univ,
            Function.uncurry v z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
        hleftD.trans hleftS.symm
      _ = -∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume :=
        hweak.2.2.2.2 ψ hψ hpsiS i
      _ = -∫ z in D, G z i * ψ z ∂volume := by
        have hR :
            (∫ z in D, G z i * ψ z ∂volume) =
              ∫ z in Ioo 0 S ×ˢ Set.univ, H z i * ψ z ∂volume :=
          hrightD.trans (hrightS.symm.trans hGreplace)
        exact congrArg Neg.neg hR.symm
  exact ⟨G, hGmeas, hGweak, hGrepStrip⟩

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniform_ordinaryCauchy
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (A B : Set (GKEK.Phase d)) (v : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) v) :
    GKEK.OrdinaryKineticCauchyWeakForm .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) v ∧
    LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d =>
        j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
          Function.uncurry v z)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod (GKEK.gibbs U ε)) ∧
    LocallyIntegrableOn (Function.uncurry v)
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod (GKEK.gibbs U ε)) := by
  let S : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ Set.univ
  let ν : Measure (ℝ × GKEK.Phase d) := volume.prod (GKEK.gibbs U ε)
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  haveI hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
        hd U ε hε hLip hU0 hconf).1
  have hGibbsLe : GKEK.gibbs U ε ≤ (volume : Measure (GKEK.Phase d)) := by
    rw [GKEK.gibbs]
    calc
      volume.withDensity (fun x => ENNReal.ofReal
          (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
          apply withDensity_mono
          filter_upwards [] with x
          apply ENNReal.ofReal_le_one.mpr
          rw [Real.exp_le_one_iff]
          have hham : 0 ≤ GKEK.ham U x := by
            rw [GKEK.ham]
            exact add_nonneg (hU0 x.q) (by positivity)
          have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
          have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
          rw [hneg]
          linarith
      _ = volume := by
        change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hνLe : ν ≤ (volume : Measure (ℝ × GKEK.Phase d)) := by
    change (volume : Measure ℝ).prod (GKEK.gibbs U ε) ≤
      (volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d))
    exact Measure.prod_mono le_rfl hGibbsLe
  have hSprod : (volume.restrict (Icc 0 T)).prod (GKEK.gibbs U ε) = ν.restrict S := by
    simpa [ν, S] using
      (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := GKEK.gibbs U ε) (Icc 0 T) Set.univ)
  haveI htimeFinite : IsFiniteMeasure (volume.restrict (Icc 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  haveI hνFinite : IsFiniteMeasure (ν.restrict S) := by
    rw [← hSprod]
    infer_instance
  have hνSLe : ν.restrict S ≤ (volume : Measure (ℝ × GKEK.Phase d)).restrict S :=
    Measure.restrict_mono_measure hνLe S
  have hboundV : MemLp (Function.uncurry v) ⊤
      ((volume : Measure (ℝ × GKEK.Phase d)).restrict S) := by
    simpa [S, GKEK.EssentiallyBoundedOn, Measure.volume_eq_prod] using hsol.bounded
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator
      (isOpen_interior.union isOpen_interior).measurableSet)
  have hκbound : ∀ x, ‖κ x‖ ≤ |j| := by
    intro x
    dsimp [κ]
    by_cases hx : x ∈ interior A ∪ interior B <;> simp [hx]
  have hVAE := ae_le_lpNorm_exponent_top hboundV
  have hVAEν : ∀ᵐ z ∂ν.restrict S,
      ‖Function.uncurry v z‖ ≤ lpNorm (Function.uncurry v) ⊤
        ((volume : Measure (ℝ × GKEK.Phase d)).restrict S) :=
    hVAE.filter_mono (ae_mono hνSLe)
  have hVsm : AEStronglyMeasurable (Function.uncurry v) (ν.restrict S) :=
    hboundV.aestronglyMeasurable.mono_measure hνSLe
  have hVν : MemLp (Function.uncurry v) ⊤ (ν.restrict S) :=
    MemLp.of_bound hVsm _ hVAEν
  have hκsm : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => κ z.2)
      (ν.restrict S) :=
    (hκmeas.comp measurable_snd).aestronglyMeasurable.mono_measure hνSLe
  have hκAE : ∀ᵐ z ∂ν.restrict S,
      ‖κ z.2‖ ≤ |j| := by
    filter_upwards with z
    exact hκbound z.2
  have hκν : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ (ν.restrict S) :=
    MemLp.of_bound hκsm |j| hκAE
  have hκuν : MemLp
      (fun z : ℝ × GKEK.Phase d => κ z.2 * Function.uncurry v z) ⊤
      (ν.restrict S) := hκν.mul hVν
  have hUloc : LocallyIntegrableOn (Function.uncurry v) S ν :=
    (show IntegrableOn (Function.uncurry v) S ν from
      hVν.integrable (by norm_num)).locallyIntegrableOn
  have hκuloc : LocallyIntegrableOn
      (fun z : ℝ × GKEK.Phase d => κ z.2 * Function.uncurry v z) S ν :=
    (show IntegrableOn
        (fun z : ℝ × GKEK.Phase d => κ z.2 * Function.uncurry v z) S ν from
      hκuν.integrable (by norm_num)).locallyIntegrableOn
  have hfloc : LocallyIntegrableOn (fun _ : GKEK.Phase d => (1 : ℝ)) Set.univ
      (GKEK.gibbs U ε) := by
    exact (integrableOn_univ.mpr (integrable_const (1 : ℝ))).locallyIntegrableOn
  have hgloc : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) S ν := by
    exact integrableOn_zero.locallyIntegrableOn
  have hequiv := (GKEK.Internal.Cauchy.weightedTestsEquivalence U γ ε hγ hε).2.2.1
    T hT hLip .forward (fun _ => 1) (fun _ => 0) κ v hfloc hgloc hκuloc hUloc
  have hweak : GKEK.KineticCauchyWeakForm .forward U γ ε T
      (fun _ => 1) (fun _ => 0) κ v := by
    simpa [κ] using hsol.weak
  exact ⟨hequiv.mp hweak, hκuloc, hUloc⟩

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniform_finiteStripParabolicEquation
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε T j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (A B : Set (GKEK.Phase d)) (v : ℝ → GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) v)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
        (Function.uncurry v) ψ =
      ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        -(j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
          Function.uncurry v z) * ψ z ∂(volume.prod volume) := by
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  obtain ⟨hordinary, hκuloc, hUloc⟩ :=
    pdeAbsorptionLocalUniform_ordinaryCauchy hd U hLip hU0 hUconf
      γ ε T j hγ hε hT A B v hsol
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  letI instLocalUniformGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
        hd U ε hε hLip hU0 hconf).1
  have hfloc : LocallyIntegrableOn (fun _ : GKEK.Phase d => (1 : ℝ))
      Set.univ (GKEK.gibbs U ε) := by
    exact (integrableOn_univ.mpr (integrable_const (1 : ℝ))).locallyIntegrableOn
  have hgloc : LocallyIntegrableOn (fun _ : ℝ × GKEK.Phase d => (0 : ℝ))
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (volume.prod (GKEK.gibbs U ε)) := by
    exact integrableOn_zero.locallyIntegrableOn
  have hterminal : Disjoint (tsupport ψ) ({T} ×ˢ Set.univ) := by
    apply Set.disjoint_left.mpr
    intro z hz hzt
    have hzI := hψsupport hz
    rcases hzI with ⟨⟨_, hhi⟩, _⟩
    have hztime : z.1 = T := by simpa using hzt.1
    rw [hztime] at hhi
    exact (lt_irrefl T) hhi
  have htrace : ∀ x, ψ (0, x) = 0 := by
    intro x
    by_contra hne
    have hsupp : (0, x) ∈ Function.support ψ := Function.mem_support.mpr hne
    have hts : (0, x) ∈ tsupport ψ := subset_tsupport ψ hsupp
    exact (not_lt_of_ge (le_rfl : (0 : ℝ) ≤ 0)) (hψsupport hts).1.1
  have hordinaryZero :
      (∫ t in Ioo 0 T, ∫ x,
        v t x * (-GKEK.dT ψ (t, x) -
          GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂volume ∂volume) = 0 := by
    have h := hordinary ψ ⟨hψ, hterminal⟩
    simpa [κ, htrace] using h
  have hsplit :=
    GKEK.Internal.Cauchy.weightedTestsEquivalenceStripResidualDecomposition
      U γ ε T hγ hε hT hLip .forward (fun _ => 1)
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) κ v
      hfloc hgloc hκuloc hUloc ψ hψ
  have hparZero :
      GKEK.OrdinaryParabolicTestPairing .forward
          (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
          (Function.uncurry v) ψ +
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
          (κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume) = 0 := by
    have hOzero :
        (∫ t in Ioo 0 T, ∫ x, v t x *
          (-GKEK.dT ψ (t,x) - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ (t,x) +
            κ x * ψ (t,x)) ∂volume ∂volume) -
          ((∫ t in Ioo 0 T, ∫ x, (0 : ℝ) * ψ (t,x) ∂volume ∂volume) +
            ∫ x, (1 : ℝ) * ψ (0,x) ∂volume) = 0 := by
      simpa [htrace] using hordinaryZero
    have h := hsplit.2.symm.trans hOzero
    simpa [GKEK.OrdinaryParabolicTestPairing, κ, Function.uncurry, htrace] using h
  calc
    GKEK.OrdinaryParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
        (Function.uncurry v) ψ =
        GKEK.OrdinaryParabolicTestPairing .forward
          (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
          (Function.uncurry v) ψ +
          ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            (κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume) -
          ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
            (κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume) := by ring
    _ = -(∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
          (κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume)) := by
      rw [hparZero]
      ring
    _ = ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
          -(κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume) := by
      rw [← integral_neg]
      congr 1
      funext z
      ring
    _ = _ := by rfl

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniform_weightedL2ToLocalLebesgue
    {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  have hKmeas : MeasurableSet K := hK.measurableSet
  obtain ⟨a, b, ha, _, hρ⟩ :=
    GKEK.Internal.Cauchy.gibbsDensityLocalBounds U ε hε hLip K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hpoint : (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    have hmr : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx).1
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ =
      (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hKmeas]
  rw [hrestrict] at hwith'
  have hspace : volume.restrict K ≤ c • (GKEK.gibbs U ε).restrict K := by
    simpa [c] using hwith'
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  letI instLocalUniformGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hprod : μt.prod (volume.restrict K) ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
    calc
      μt.prod (volume.restrict K) ≤ μt.prod (c • (GKEK.gibbs U ε).restrict K) :=
        Measure.prod_mono le_rfl hspace
      _ = c • (μt.prod ((GKEK.gibbs U ε).restrict K)) := Measure.prod_smul_right c
      _ = c • ((μt.prod (GKEK.gibbs U ε)).restrict (Set.univ ×ˢ K)) := by
        rw [← Measure.prod_restrict (μ := μt) (ν := GKEK.gibbs U ε) Set.univ K]
        simp
      _ ≤ c • (μt.prod (GKEK.gibbs U ε)) := by
        gcongr
        exact Measure.restrict_le_self
  exact (hf.smul_measure hc).mono_measure (by simpa [μt] using hprod)

private def pdeAbsorptionLocalUniformQFlipLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem pdeAbsorptionLocalUniformQFlipLinIso_apply {d : ℕ}
    (x : GKEK.Phase d) :
    pdeAbsorptionLocalUniformQFlipLinIso d x =
      GKEK.Internal.Cauchy.configurationReflection x := by
  unfold pdeAbsorptionLocalUniformQFlipLinIso
    GKEK.Internal.Cauchy.configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem pdeAbsorptionLocalUniformQFlipInvolutive {d : ℕ}
    (z : ℝ × GKEK.Phase d) :
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
        (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z) = z := by
  change (z.1, GKEK.Internal.Cauchy.configurationReflection
    (GKEK.Internal.Cauchy.configurationReflection z.2)) = z
  apply Prod.ext
  · rfl
  · change WithLp.toLp 2 (-(-z.2.q), z.2.p) = z.2
    rw [← WithLp.toLp_ofLp 2 z.2]
    congr 1
    ext <;> simp [GKEK.Phase.q, GKEK.Phase.p]

private theorem pdeAbsorptionLocalUniformQFlipContinuous (d : ℕ) :
    Continuous (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
      ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  exact Continuous.prodMk continuous_fst
    (((pdeAbsorptionLocalUniformQFlipLinIso d).continuous.congr
      (fun x => pdeAbsorptionLocalUniformQFlipLinIso_apply x)).comp continuous_snd)

private theorem pdeAbsorptionLocalUniformQFlipContDiff (d : ℕ) :
    ContDiff ℝ ∞ (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
      ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
    (z.1, GKEK.Internal.Cauchy.configurationReflection z.2))
  exact contDiff_fst.prodMk
    ((pdeAbsorptionLocalUniformQFlipLinIso d).contDiff.comp contDiff_snd)

private noncomputable def pdeAbsorptionLocalUniformQFlipHomeomorph (d : ℕ) :
    (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
  { toFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
    invFun := GKEK.Internal.Cauchy.spacetimeConfigurationReflection
    left_inv := pdeAbsorptionLocalUniformQFlipInvolutive
    right_inv := pdeAbsorptionLocalUniformQFlipInvolutive
    continuous_toFun := pdeAbsorptionLocalUniformQFlipContinuous d
    continuous_invFun := pdeAbsorptionLocalUniformQFlipContinuous d }

private theorem pdeAbsorptionLocalUniformQFlipMeasurePreserving (d : ℕ) :
    MeasurePreserving (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
      ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  have hphase : MeasurePreserving
      (GKEK.Internal.Cauchy.configurationReflection : GKEK.Phase d → GKEK.Phase d)
      volume volume := by
    have h := LinearIsometryEquiv.measurePreserving
      (pdeAbsorptionLocalUniformQFlipLinIso d)
    convert h using 1
    exact funext fun x => pdeAbsorptionLocalUniformQFlipLinIso_apply x
  have hprod := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ)) hphase
  convert hprod using 1
  funext z
  rfl

private theorem pdeAbsorptionLocalUniformQFlipImagePreimage {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) :
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D =
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection ⁻¹' D := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Set.mem_preimage, pdeAbsorptionLocalUniformQFlipInvolutive] using hw
  · intro hz
    exact ⟨GKEK.Internal.Cauchy.spacetimeConfigurationReflection z, hz,
      pdeAbsorptionLocalUniformQFlipInvolutive z⟩

private theorem pdeAbsorptionLocalUniformQFlipMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (D : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → E)
    (hf : MemLp f p (volume.restrict D)) :
    MemLp (fun z => f (GKEK.Internal.Cauchy.spacetimeConfigurationReflection z)) p
      (volume.restrict (GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D)) := by
  let hequiv : (ℝ × GKEK.Phase d) ≃ᵐ (ℝ × GKEK.Phase d) :=
    MeasurableEquiv.ofInvolutive
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
      pdeAbsorptionLocalUniformQFlipInvolutive
      (pdeAbsorptionLocalUniformQFlipContinuous d).measurable
  have hequivFun : (hequiv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) =
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection := by
    funext z
    simpa only [hequiv] using MeasurableEquiv.ofInvolutive_apply
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection
      pdeAbsorptionLocalUniformQFlipInvolutive
      (pdeAbsorptionLocalUniformQFlipContinuous d).measurable z
  have hf' : MemLp f p ((volume.prod volume).restrict D) := by
    simpa only [Measure.volume_eq_prod] using hf
  have hpres0 := pdeAbsorptionLocalUniformQFlipMeasurePreserving d
  have hEmbed : MeasurableEmbedding
      (GKEK.Internal.Cauchy.spacetimeConfigurationReflection :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) :=
    hequivFun ▸ hequiv.measurableEmbedding
  have hpres := hpres0.restrict_preimage_emb hEmbed D
  have hpres' : MeasurePreserving GKEK.Internal.Cauchy.spacetimeConfigurationReflection
      ((volume.prod volume).restrict
        (GKEK.Internal.Cauchy.spacetimeConfigurationReflection '' D))
      ((volume.prod volume).restrict D) := by
    rw [pdeAbsorptionLocalUniformQFlipImagePreimage]
    exact hpres
  have hresult := hf'.comp_measurePreserving hpres'
  simpa only [Measure.volume_eq_prod, Function.comp_def] using hresult

private theorem pdeAbsorptionLocalUniform_absorptionCoefficientData
    {d : ℕ} (j : ℝ) (A B : Set (GKEK.Phase d)) :
    Measurable (fun x : GKEK.Phase d =>
      j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) ∧
    (∀ x, ‖j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x‖ ≤ |j|) := by
  constructor
  · exact measurable_const.mul (measurable_const.indicator
      (isOpen_interior.union isOpen_interior).measurableSet)
  · intro x
    by_cases hx : x ∈ interior A ∪ interior B <;> simp [hx]

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniform_absorptionSourceLocallyIntegrable
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (j : ℝ) (A B : Set (GKEK.Phase d)) (v : ℝ × GKEK.Phase d → ℝ)
    (hv : GKEK.LocallyMemLpOn volume D v) :
    LocallyIntegrableOn
      (fun z => j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 * v z)
      D volume := by
  have hκdata := pdeAbsorptionLocalUniform_absorptionCoefficientData j A B
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  haveI instLocalUniformFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hvK : MemLp v 2 (volume.restrict K) := hv K hK hKD
  have hvInt : Integrable v (volume.restrict K) := hvK.integrable (by norm_num)
  have hκmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => κ z.2)
      (volume.restrict K) :=
    (hκdata.1.comp measurable_snd).aestronglyMeasurable
  have hκbound : ∀ᵐ z ∂volume.restrict K, ‖κ z.2‖ ≤ |j| :=
    Eventually.of_forall (fun z => hκdata.2 z.2)
  have hmul := hvInt.mul_bdd hκmeas hκbound
  have hsource : Integrable (fun z => κ z.2 * v z) (volume.restrict K) := by
    convert hmul using 1
    funext z
    ring
  exact hsource

private theorem pdeAbsorptionLocalUniform_cylinderPhaseBound
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (z : ℝ × GKEK.Phase d) (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
  have htime : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2.1]
  have hq : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    calc
      ‖z.2.q - z₀.2.q‖ =
          ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
            (z.1 - z₀.1) • z₀.2.p‖ := by congr 1; module
      _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
          ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hz.2.2.1.le
          (mul_le_mul_of_nonneg_right htime (norm_nonneg z₀.2.p))
  have hp : ‖z.2.p - z₀.2.p‖ ≤ r := hz.2.2.2.le
  have hnormsq : ‖z.2 - z₀.2‖ ^ 2 =
      ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 (z.2 - z₀.2))
  have hqnonneg : 0 ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by positivity
  have hR : 0 ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by positivity
  have hRpos : 0 < r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by positivity
  have hqSq := mul_le_mul hq hq (norm_nonneg _) hqnonneg
  have hpSq := mul_le_mul hp hp (norm_nonneg _) hr.le
  have hsum : ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 ≤
      (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 := by
    nlinarith [mul_nonneg hqnonneg hr.le]
  by_contra h
  have hlt : r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r < ‖z.2 - z₀.2‖ := lt_of_not_ge h
  have hn : 0 < ‖z.2 - z₀.2‖ := lt_trans hRpos hlt
  have hsq : (r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r) ^ 2 < ‖z.2 - z₀.2‖ ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hn hRpos)]
  rw [hnormsq] at hsq
  exact (not_lt_of_ge hsum) hsq

private theorem pdeAbsorptionLocalUniform_memLpOnCylinder
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε T r : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (hz₀T : z₀.1 ≤ T)
    (hKpositive : GKEK.kineticCylinder r hr z₀ ⊆
      Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp G 2 (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
  let R : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let Kx : Set (GKEK.Phase d) := Metric.closedBall z₀.2 R
  have hKx : IsCompact Kx := isCompact_closedBall _ _
  have htime : volume.restrict (Icc (0 : ℝ) T) = volume.restrict (Ioo 0 T) := by
    exact Measure.restrict_congr_set
      (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hIccK : MemLp G 2
      ((volume.restrict (Icc 0 T)).prod (volume.restrict Kx)) := by
    rw [show (volume.restrict (Icc 0 T)).prod (volume.restrict Kx) =
        (volume.restrict (Ioo 0 T)).prod (volume.restrict Kx) by rw [htime]]
    exact pdeAbsorptionLocalUniform_weightedL2ToLocalLebesgue
      U ε T hε hLip Kx hKx G hG
  have hsub : GKEK.kineticCylinder r hr z₀ ⊆ Icc 0 T ×ˢ Kx := by
    intro z hz
    have hzpos := hKpositive hz
    refine ⟨⟨le_of_lt hzpos.1, le_trans hz.2.1 hz₀T⟩, ?_⟩
    change ‖z.2 - z₀.2‖ ≤ R
    simpa [R] using pdeAbsorptionLocalUniform_cylinderPhaseBound r hr z₀ z hz
  have hprod : (volume.restrict (Icc 0 T)).prod (volume.restrict Kx) =
      volume.restrict (Icc 0 T ×ˢ Kx) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hprod] at hIccK
  exact hIccK.mono_measure (Measure.restrict_mono_set volume hsub)

private theorem pdeAbsorptionLocalUniform_openCylinderOpen
    {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have htlo : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have hthi : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by
    dsimp [Fp]
    exact hpphase.sub continuous_const
  have hq : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hp : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htlo.inter (hthi.inter (hq.inter hp))

private theorem pdeAbsorptionLocalUniform_weakSubsolutionCongrAE
    {d : ℕ} (D : Set (ℝ × GKEK.Phase d))
    (A : (ℝ × GKEK.Phase d) → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S : ℝ × GKEK.Phase d → ℝ)
    (u w : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] w)
    (hsub : GKEK.WeakSubsolutionWithGradient D A B S w G) :
    GKEK.WeakSubsolutionWithGradient D A B S u G := by
  rcases hsub with ⟨hweak, hineq⟩
  rcases hweak with ⟨hD, hGmeas, hwloc, hGloc, hIBP⟩
  have hweak' : GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
    refine ⟨hD, hGmeas, ?_, hGloc, ?_⟩
    · intro K hK hKD
      have hEqK : u =ᵐ[volume.restrict K] w :=
        (Measure.absolutelyContinuous_of_le
          (Measure.restrict_mono_set volume hKD)).ae_eq hEq
      exact (memLp_congr_ae hEqK).2 (hwloc K hK hKD)
    · intro ψ hψ hψD i
      have hleft :
          (∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume) =
            ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hEq] with z hz
        rw [hz]
      exact hleft.trans (hIBP ψ hψ hψD i)
  refine ⟨hweak', ?_⟩
  intro ψ hψ hψD hψnonneg
  have hleft :
      (∫ z in D, u z * GKEK.kineticTransport ψ z ∂volume) =
        ∫ z in D, w z * GKEK.kineticTransport ψ z ∂volume := by
    apply integral_congr_ae
    filter_upwards [hEq] with z hz
    rw [hz]
  rw [hleft]
  exact hineq ψ hψ hψD hψnonneg

private theorem pdeAbsorptionLocalUniform_parabolicEquationOnPositiveTime
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => 1) x) v)
    (ψ : ℝ × GKEK.Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
        (Function.uncurry v) ψ =
      ∫ z in Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)),
        -(j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
          Function.uncurry v z) * ψ z ∂(volume.prod volume) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  have hDopen : IsOpen D := by
    simpa [D] using (isOpen_Ioi.prod isOpen_univ)
  let times := Prod.fst '' tsupport ψ
  have htimes : IsCompact times := hψ.2.image continuous_fst
  obtain ⟨M, hM⟩ := htimes.bddAbove
  let T : ℝ := max 1 (M + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hψS : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    intro z hz
    have hzD := hψD hz
    have hzM : z.1 ≤ M := hM ⟨z, hz, rfl⟩
    refine ⟨⟨hzD.1, ?_⟩, Set.mem_univ _⟩
    dsimp [T]
    linarith [le_max_right (1 : ℝ) (M + 1)]
  have hpairS := pdeAbsorptionLocalUniform_finiteStripParabolicEquation
    hd U hLip hU0 hUconf γ ε T j hγ hε hT A B v (hstrip T hT)
    ψ hψ hψS
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn
      (GKEK.Phase.q '' Prod.snd '' D) U := hLipAll.mono (Set.subset_univ _)
  let Oψ : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT ψ z - GKEK.spacetimeLebesgueAdjointFor .forward U γ ε ψ z
  have hOdata := GKEK.Internal.Cauchy.weightedTestsEquivalenceParabolicOperatorData
    U γ ε hγ hε D hDopen hLipD GKEK.KineticOperatorDirection.forward ψ hψ hψD
  have hOsupport : tsupport Oψ ⊆ tsupport ψ := by
    simpa [Oψ] using hOdata.2.2.2.1
  have hOzero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) : Oψ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (hOsupport h))
  have hsourceZero (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
      (-(j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
        Function.uncurry v z) * ψ z) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (f := ψ) hz]
    simp
  have hleftD :
      (∫ z in D, Function.uncurry v z * Oψ z ∂(volume.prod volume)) =
        ∫ z, Function.uncurry v z * Oψ z ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun h => hz (hψD h)
    simp [hOzero z hzψ]
  have hleftS :
      (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        Function.uncurry v z * Oψ z ∂(volume.prod volume)) =
        ∫ z, Function.uncurry v z * Oψ z ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun h => hz (hψS h)
    simp [hOzero z hzψ]
  have hrightD :
      (∫ z in D, -(j * (interior A ∪ interior B).indicator
        (fun _ => (1 : ℝ)) z.2 * Function.uncurry v z) * ψ z
        ∂(volume.prod volume)) =
        ∫ z, -(j * (interior A ∪ interior B).indicator
          (fun _ => (1 : ℝ)) z.2 * Function.uncurry v z) * ψ z
          ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact hsourceZero z (fun h => hz (hψD h))
  have hrightS :
      (∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        -(j * (interior A ∪ interior B).indicator
          (fun _ => (1 : ℝ)) z.2 * Function.uncurry v z) * ψ z
          ∂(volume.prod volume)) =
        ∫ z, -(j * (interior A ∪ interior B).indicator
          (fun _ => (1 : ℝ)) z.2 * Function.uncurry v z) * ψ z
          ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact hsourceZero z (fun h => hz (hψS h))
  calc
    GKEK.OrdinaryParabolicTestPairing .forward D U γ ε (Function.uncurry v) ψ =
        ∫ z in D, Function.uncurry v z * Oψ z ∂(volume.prod volume) := rfl
    _ = ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        Function.uncurry v z * Oψ z ∂(volume.prod volume) := hleftD.trans hleftS.symm
    _ = ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        -(j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
          Function.uncurry v z) * ψ z ∂(volume.prod volume) := hpairS
    _ = ∫ z in D, -(j * (interior A ∪ interior B).indicator
        (fun _ => (1 : ℝ)) z.2 * Function.uncurry v z) * ψ z
        ∂(volume.prod volume) := hrightS.trans hrightD.symm
    _ = _ := rfl


set_option linter.style.haveILetI false in
private theorem pdeAbsorptionLocalUniform_truncationInput
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : Set (GKEK.Phase d)) (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) v)
    (hpoint : ∀ t, 0 < t → ∀ x, 0 ≤ v t x)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) G)
    (hGrep : ∀ n : ℕ, G =ᵐ[volume.restrict
      (Ioo 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d)))]
        Classical.choose ((hstrip ((n : ℝ) + 1) (by positivity)).graph))
    (hpair : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      GKEK.OrdinaryParabolicTestPairing .forward
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
          (Function.uncurry v) ψ =
        ∫ z in Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)),
          -(j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) z.2 *
            Function.uncurry v z) * ψ z ∂(volume.prod volume)) :
    ∀ r : ℝ, ∀ hr : 0 < r, ∀ z₀ : ℝ × GKEK.Phase d,
      GKEK.kineticCylinder r hr z₀ ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε
        (fun z => -gradient U (-z.2.q) - γ • z.2.p)
        (fun z => v z.1 (GKEK.Internal.Cauchy.configurationReflection z.2)) := by
  classical
  intro r hr z₀ hKpositive
  let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
  let K : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let O : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr z₀
  let D : Set (ℝ × GKEK.Phase d) := Rq ⁻¹' O
  let D₀ : Set (ℝ × GKEK.Phase d) := Ioi 0 ×ˢ Set.univ
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x
  let s : ℝ × GKEK.Phase d → ℝ := fun z => -(κ z.2 * Function.uncurry v z)
  let u : ℝ × GKEK.Phase d → ℝ := fun z => v z.1
    (GKEK.Internal.Cauchy.configurationReflection z.2)
  let Gr : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G (Rq z)
  have hOopen : IsOpen O := by
    simpa [O] using pdeAbsorptionLocalUniform_openCylinderOpen r hr z₀
  have hDopen : IsOpen D := by
    dsimp [D, Rq]
    exact hOopen.preimage (pdeAbsorptionLocalUniformQFlipContinuous d)
  have hRinvolutive (z : ℝ × GKEK.Phase d) : Rq (Rq z) = z :=
    pdeAbsorptionLocalUniformQFlipInvolutive z
  have hRinjective : Function.Injective Rq := by
    intro x y hxy
    have h := congrArg Rq hxy
    simpa only [hRinvolutive] using h
  have hpreimageImage : Rq ⁻¹' (Rq '' D) = D :=
    Set.preimage_image_eq D hRinjective
  have hRimage : Rq '' D = O := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      refine ⟨Rq z, ?_, hRinvolutive z⟩
      change Rq (Rq z) ∈ O
      simpa only [hRinvolutive z] using hz
  have hOsubsetK : O ⊆ K := by
    intro z hz
    dsimp [O, K, GKEK.kineticOpenCylinder, GKEK.kineticCylinder] at hz ⊢
    exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hDsubset : D ⊆ D₀ := by
    intro z hz
    change Rq z ∈ O at hz
    have hzK : Rq z ∈ K := hOsubsetK hz
    have hzpos := hKpositive hzK
    exact ⟨by simpa [Rq, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hzpos.1,
      Set.mem_univ _⟩
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipD : LocallyLipschitzOn (GKEK.Phase.q '' (Prod.snd '' D)) U :=
    hLipAll.mono (Set.subset_univ _)
  have hLipD₀ : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' D₀)) U := hLipAll.mono (Set.subset_univ _)
  have hvloc : LocallyIntegrableOn (Function.uncurry v) D₀ volume :=
    pdeAbsorptionLocalUniformLocallyIntegrableOfLocallyMemLp D₀
      (isOpen_Ioi.prod isOpen_univ) (Function.uncurry v) hG.2.2.1
  have hsLoc0 : LocallyIntegrableOn
      (fun z => κ z.2 * Function.uncurry v z) D₀ volume :=
    pdeAbsorptionLocalUniform_absorptionSourceLocallyIntegrable D₀
      (isOpen_Ioi.prod isOpen_univ) j A B (Function.uncurry v) hG.2.2.1
  have hsLoc : LocallyIntegrableOn s D₀ volume := by
    exact hsLoc0.neg
  have hpairD₀ : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D₀ →
      GKEK.OrdinaryParabolicTestPairing .forward D₀ U γ ε
          (Function.uncurry v) ψ = ∫ z in D₀, s z * ψ z ∂(volume.prod volume) := by
    intro ψ hψ hψD
    simpa [D₀, s, κ, Function.uncurry] using hpair ψ hψ hψD
  have hrestrict := GKEK.Internal.Cauchy.local_chain_restrict_parabolic_data
    U γ ε hγ hε .forward D₀ D hDopen hDsubset hLipD₀
    (Function.uncurry v) s G hpairD₀ hG
  have hvlocD : LocallyIntegrableOn (Function.uncurry v) D volume :=
    pdeAbsorptionLocalUniformLocallyIntegrableOfLocallyMemLp D hDopen
      (Function.uncurry v) hrestrict.2.2.2.1
  have hsLocD : LocallyIntegrableOn s D volume := hsLoc.mono_set hDsubset
  let operatorSubstitution :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution U γ ε hγ hε
  have hconvert := operatorSubstitution.2.2.2.2.2.1 D hDopen hLipD
    (Function.uncurry v) s G hvlocD hsLocD hrestrict.2
  have hweakEq : GKEK.KineticLocalWeakEquation O γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => -κ (Rq z).2 * u z) u Gr := by
    have hparRef : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ Rq '' D →
        GKEK.OrdinaryParabolicTestPairing .forward D U γ ε (Function.uncurry v)
            (fun z => ψ (Rq z)) =
          ∫ z in D, s z * ψ (Rq z) ∂(volume.prod volume) := by
      intro ψ hψ hψD
      have hψsmooth : GKEK.IsSmoothCompactTimePhaseTest (fun z => ψ (Rq z)) := by
        change GKEK.IsTest (fun z => ψ (Rq z))
        rcases hψ with ⟨hsm, hcompact⟩
        refine ⟨hsm.comp (pdeAbsorptionLocalUniformQFlipContDiff d), ?_⟩
        change HasCompactSupport (fun z => ψ (pdeAbsorptionLocalUniformQFlipHomeomorph d z))
        exact hcompact.comp_homeomorph (pdeAbsorptionLocalUniformQFlipHomeomorph d)
      have hψsupport : tsupport (fun z => ψ (Rq z)) ⊆ D := by
        have hts : tsupport (fun z => ψ (Rq z)) = Rq ⁻¹' tsupport ψ := by
          have hcomp : (fun z : ℝ × GKEK.Phase d => ψ (Rq z)) =
              ψ ∘ (pdeAbsorptionLocalUniformQFlipHomeomorph d) := by
            funext z
            rfl
          rw [hcomp]
          simpa [Rq, pdeAbsorptionLocalUniformQFlipHomeomorph] using
            (tsupport_comp_eq_preimage ψ (pdeAbsorptionLocalUniformQFlipHomeomorph d))
        rw [hts]
        exact (Set.preimage_mono hψD).trans_eq hpreimageImage
      exact hrestrict.1 (fun z => ψ (Rq z)) hψsmooth hψsupport
    have hEq := hconvert.1.mp hparRef
    have hreflectionFunction :
        (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) = Rq := by
      funext z
      rfl
    have himage :
        (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) '' D = O := by
      rw [hreflectionFunction]
      exact hRimage
    rw [himage] at hEq
    simpa [u, Gr, κ, s, Rq, Function.uncurry, neg_mul,
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection,
      GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hEq
  let n : ℕ := Nat.ceil (z₀.1 + 1)
  let S : ℝ := (n : ℝ) + 1
  have hS : 0 < S := by dsimp [S, n]; positivity
  let sol := hstrip S hS
  let H : ℝ × GKEK.Phase d → GKEK.Pos d := Classical.choose sol.graph
  let z₀ref : GKEK.Phase d := GKEK.Internal.Cauchy.configurationReflection z₀.2
  let R : ℝ := r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r
  let Kx : Set (GKEK.Phase d) := Metric.closedBall z₀ref R
  have hKxcompact : IsCompact Kx := isCompact_closedBall _ _
  have hKrefbox : Rq '' K ⊆ Ioo 0 S ×ˢ Kx := by
    intro z hz
    rcases hz with ⟨w, hw, rfl⟩
    have hwpos := hKpositive hw
    have hwq := pdeAbsorptionLocalUniform_cylinderPhaseBound r hr z₀ w hw
    have hwq' : ‖GKEK.Internal.Cauchy.configurationReflection w.2 - z₀ref‖ ≤ R := by
      calc
        ‖GKEK.Internal.Cauchy.configurationReflection w.2 - z₀ref‖ =
            ‖pdeAbsorptionLocalUniformQFlipLinIso d w.2 -
              pdeAbsorptionLocalUniformQFlipLinIso d z₀.2‖ := by
                congr 1
        _ = ‖w.2 - z₀.2‖ := by
          rw [← (pdeAbsorptionLocalUniformQFlipLinIso d).map_sub]
          exact (pdeAbsorptionLocalUniformQFlipLinIso d).norm_map _
        _ ≤ R := hwq
    refine ⟨⟨by simpa [Rq, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hwpos.1,
      ?_⟩, ?_⟩
    · have hn : z₀.1 + 1 ≤ (n : ℝ) := Nat.le_ceil _
      have hwt : w.1 < S := by dsimp [S]; linarith [hw.2.1]
      simpa [Rq, GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hwt
    · exact Metric.mem_closedBall.mpr (by
        simpa [dist_eq_norm, Kx, z₀ref, R, Rq,
          GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using hwq')
  have hHweighted : MemLp H 2 ((volume.restrict (Ioo 0 S)).prod (GKEK.gibbs U ε)) := by
    exact (Classical.choose_spec sol.graph).2.1
  have hHbox := pdeAbsorptionLocalUniform_weightedL2ToLocalLebesgue
    U ε S hε hLip Kx hKxcompact H hHweighted
  have hHbox' : MemLp H 2 (volume.restrict (Ioo 0 S ×ˢ Kx)) := by
    have hprod : (volume.restrict (Ioo 0 S)).prod (volume.restrict Kx) =
        volume.restrict (Ioo 0 S ×ˢ Kx) := by
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    rw [← hprod]
    exact hHbox
  have hHref : MemLp H 2 (volume.restrict (Rq '' K)) :=
    hHbox'.mono_measure (Measure.restrict_mono_set volume hKrefbox)
  have hGrefEq : G =ᵐ[volume.restrict (Rq '' K)] H := by
    have hstripEq := hGrep n
    have hsub : Rq '' K ⊆ Ioo 0 S ×ˢ Set.univ := by
      intro z hz
      rcases hKrefbox hz with ⟨ht, _⟩
      exact ⟨ht, Set.mem_univ _⟩
    exact (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume hsub)).ae_eq hstripEq
  have hGsource : MemLp G 2 (volume.restrict (Rq '' K)) :=
    (memLp_congr_ae hGrefEq).2 hHref
  have hGref : MemLp Gr 2 (volume.restrict K) := by
    have hreflect := pdeAbsorptionLocalUniformQFlipMemLp (Rq '' K) G hGsource
    have hdouble : Rq '' (Rq '' K) = K := by
      ext z
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        simpa only [hRinvolutive] using hx
      · intro hz
        exact ⟨Rq z, ⟨z, hz, rfl⟩, pdeAbsorptionLocalUniformQFlipInvolutive z⟩
    simpa [Gr, Rq, hdouble] using hreflect
  have hBoundSlab : GKEK.EssentiallyBoundedOn volume
      (Icc 0 (max (z₀.1 + 1) 1) ×ˢ Set.univ) u := by
    let T := max (z₀.1 + 1) 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hsol : GKEK.IsKineticCauchySolution .forward U γ ε T
        (fun _ => 1) (fun _ => 0) κ v := by
      simpa [κ] using hstrip T hT
    have hbounded := hsol.bounded
    have href := pdeAbsorptionLocalUniformQFlipMemLp
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) (Function.uncurry v) hbounded
    have hsame : Rq '' (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) =
        Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw.1, Set.mem_univ _⟩
      · rintro ⟨ht, _⟩
        exact ⟨Rq z, ⟨ht, Set.mem_univ _⟩, pdeAbsorptionLocalUniformQFlipInvolutive z⟩
    change MemLp u ⊤ (volume.restrict (Icc 0 (max (z₀.1 + 1) 1) ×ˢ Set.univ))
    simpa [u, Rq, Function.uncurry, hsame, T,
      GKEK.Internal.Cauchy.spacetimeConfigurationReflection] using href
  have hKslab : K ⊆ Icc 0 (max (z₀.1 + 1) 1) ×ˢ Set.univ := by
    intro z hz
    have hzpos := hKpositive hz
    have hzt : z.1 ≤ z₀.1 := hz.2.1
    refine ⟨⟨le_of_lt hzpos.1, ?_⟩, Set.mem_univ _⟩
    exact hzt.trans (le_trans (by linarith) (le_max_left _ _))
  have huBound : GKEK.EssentiallyBoundedOn volume K u :=
    hBoundSlab.mono_measure (Measure.restrict_mono_set volume hKslab)
  have hqphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  have hpphase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp
      ((WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hqphase.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by dsimp [Fp]; exact hpphase.sub continuous_const
  have hKmeas : MeasurableSet K := by
    have htimeLo : MeasurableSet {z : ℝ × GKEK.Phase d | z₀.1-r^2 < z.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have htimeHi : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ z₀.1} :=
      (isClosed_le continuous_fst continuous_const).measurableSet
    have hq : MeasurableSet {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r^3} :=
      (isOpen_lt (continuous_norm.comp hFq) continuous_const).measurableSet
    have hp : MeasurableSet {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
      (isOpen_lt (continuous_norm.comp hFp) continuous_const).measurableSet
    have hset : K = {z : ℝ × GKEK.Phase d |
      z₀.1-r^2 < z.1 ∧ z.1 ≤ z₀.1 ∧ ‖Fq z‖ < r^3 ∧ ‖Fp z‖ < r} := by
      ext z
      rfl
    rw [hset]
    exact htimeLo.inter (htimeHi.inter (hq.inter hp))
  have hunonneg : ∀ᵐ z ∂volume.restrict K, 0 ≤ u z := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [] with z hz
    exact hpoint z.1 (hKpositive hz).1
      (GKEK.Internal.Cauchy.configurationReflection z.2)
  have hBform : (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p) =
      (fun z : ℝ × GKEK.Phase d => if GKEK.KineticOperatorDirection.forward = .forward then
        -gradient U (-z.2.q) - γ • z.2.p else gradient U z.2.q - γ • z.2.p) := by
    funext z
    simp
  have hUloc : LocallyLipschitzOn
      (GKEK.Phase.q '' (GKEK.Internal.Cauchy.configurationReflection '' (Prod.snd '' O))) U :=
    hLipAll.mono (Set.subset_univ _)
  have hLipAllProjected : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U :=
    hLipAll.mono (Set.subset_univ _)
  have hDrift :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLipAllProjected
  let Kbox : Set (ℝ × GKEK.Phase d) :=
    Icc (z₀.1-r^2) z₀.1 ×ˢ Metric.closedBall (0 : GKEK.Phase d) (R + ‖z₀.2‖)
  have hKboxCompact : IsCompact Kbox := by
    dsimp [Kbox]
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKboxSub : K ⊆ Kbox := by
    intro z hz
    have hzK := hz
    rcases hz with ⟨htlo, hthi, hq, hp⟩
    refine ⟨⟨le_of_lt htlo, hthi⟩, ?_⟩
    apply Metric.mem_closedBall.mpr
    have hphase := pdeAbsorptionLocalUniform_cylinderPhaseBound r hr z₀ z hzK
    have hnorm : ‖z.2‖ ≤ ‖z.2-z₀.2‖ + ‖z₀.2‖ := by
      calc ‖z.2‖ = ‖(z.2-z₀.2)+z₀.2‖ := by congr 1; abel
        _ ≤ ‖z.2-z₀.2‖ + ‖z₀.2‖ := norm_add_le _ _
    simpa [dist_eq_norm] using hnorm.trans (add_le_add_left hphase _)
  have hBbox : GKEK.EssentiallyBoundedVectorOn volume Kbox
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) :=
    hDrift.1 Kbox hKboxCompact (by
      intro z hz
      exact ⟨Rq z, Set.mem_univ _, pdeAbsorptionLocalUniformQFlipInvolutive z⟩)
  have hB : GKEK.EssentiallyBoundedVectorOn volume K
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) :=
    hBbox.mono_measure (Measure.restrict_mono_set volume hKboxSub)
  have hKfinite : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hKboxSub) hKboxCompact.measure_lt_top
  haveI pdeAbsorptionLocalUniform_instKFiniteCylinder :
      IsFiniteMeasure (volume.restrict K) := hKfinite
  have hc : GKEK.EssentiallyBoundedOn volume K (fun z => κ (Rq z).2) := by
    change MemLp (fun z => κ (Rq z).2) ⊤ (volume.restrict K)
    have hmκ := (pdeAbsorptionLocalUniform_absorptionCoefficientData j A B).1.comp
      (measurable_snd.comp (pdeAbsorptionLocalUniformQFlipContinuous d).measurable)
    exact MemLp.of_bound
      hmκ.aestronglyMeasurable.restrict
      |j| (Filter.Eventually.of_forall fun z =>
        (pdeAbsorptionLocalUniform_absorptionCoefficientData j A B).2 (Rq z).2)
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    dsimp [κ]
    by_cases hx : x ∈ interior A ∪ interior B
    · simpa [hx] using hj.le
    · simp [hx]
  have hcnonneg : ∀ᵐ z ∂volume.restrict K, 0 ≤ κ (Rq z).2 :=
    Filter.Eventually.of_forall (fun z => hκnonneg (Rq z).2)
  obtain ⟨hpositivePart, hlevels⟩ :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesAdmissibleTruncations
      r hr z₀ U γ ε hγ hε .forward
      (fun z => -gradient U (-z.2.q) - γ • z.2.p) hBform hUloc hB
  have htruncResult := hpositivePart (fun z => κ (Rq z).2) u Gr hweakEq hc hcnonneg
      hunonneg huBound hGref
  rcases htruncResult.1 with ⟨Gpos, hposSub, hposMem, _hposRep⟩
  have hlevels := htruncResult.2
  have huAE : u =ᵐ[volume.restrict O] (fun z => max (u z) 0) := by
    apply (ae_restrict_iff' hOopen.measurableSet).2
    filter_upwards [] with z hz
    have hzK : z ∈ K := hOsubsetK hz
    exact (max_eq_left (hpoint z.1 (hKpositive hzK).1
      (GKEK.Internal.Cauchy.configurationReflection z.2))).symm
  have hsubU := pdeAbsorptionLocalUniform_weakSubsolutionCongrAE
    O (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d))
    (fun z => -gradient U (-z.2.q) - γ • z.2.p) (fun _ => (0 : ℝ))
    u (fun z => max (u z) 0) Gpos huAE hposSub
  refine ⟨?_, ⟨Gpos, ?_, huBound, hposMem, hB, ?_⟩⟩
  · simpa [K] using hunonneg
  · simpa [O, u, GKEK.Internal.Cauchy.configurationReflection] using hsubU
  · intro C hC
    rcases hlevels C hC with ⟨GC, hGC, hGCmem, _⟩
    exact ⟨GC, by simpa [O, u, GKEK.Internal.Cauchy.configurationReflection] using hGC,
      hGCmem⟩

/-- The local uniform decay step in the proof of Lemma (ca:lem:pde-absorption-decay): positive-time
continuity, admissible truncations, and the kinetic upper transfer turn Gibbs `L²` decay into
uniform decay on every compact phase set. -/
theorem pdeAbsorptionLocalUniformDecay {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1) (v : ℝ → GKEK.Phase d → ℝ)
    (hstrip : ∀ T, 0 < T → GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => 1) (fun _ => 0)
      (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hdecay : Tendsto (fun t => ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) :
    ∀ K, IsCompact K → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in atTop, ∀ x ∈ K, |v t x| < δ := by
  classical
  intro K hK δ hδ
  have hae := pdeAbsorptionLocalUniform_aeNonnegative hd U hUlip hUnonneg hUconf
    γ ε j hγ hε A B v hstrip
  have hpoint := pdeAbsorptionLocalUniform_pointwiseNonnegative U ε hUlip v hcont hae
  have hpointTransfer : ∀ t x, 0 < t → 0 ≤ Function.uncurry v (t, x) := by
    intro t x ht
    exact hpoint t ht x
  obtain ⟨G, _hGmeas, hG, hGrep⟩ :=
    pdeAbsorptionLocalUniformGlobalGradientFields U γ ε j A.1 B.1 v hstrip
  have hpair := pdeAbsorptionLocalUniform_parabolicEquationOnPositiveTime
    hd U hUlip hUnonneg hUconf γ ε j hγ hε A.1 B.1 v hstrip
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hUlip
  have hLipAllProjected : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U :=
    hLipAll.mono (Set.subset_univ _)
  have hDrift :=
    GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLipAllProjected
  let Rq : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    GKEK.Internal.Cauchy.spacetimeConfigurationReflection
  have hRinvolutive (z : ℝ × GKEK.Phase d) : Rq (Rq z) = z :=
    pdeAbsorptionLocalUniformQFlipInvolutive z
  have hBbounded : ∀ K₀ : Set (ℝ × GKEK.Phase d), IsCompact K₀ →
      K₀ ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      GKEK.EssentiallyBoundedVectorOn volume K₀
        (fun z => -gradient U (-z.2.q) - γ • z.2.p) := by
    intro K₀ hK₀ hK₀D
    exact hDrift.1 K₀ hK₀ (by
      intro z hz
      exact ⟨Rq z, Set.mem_univ _, hRinvolutive z⟩)
  have hphysical : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)) →
      (∀ z, 0 ≤ ψ z) →
      GKEK.OrdinaryParabolicTestPairing .forward
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
        (Function.uncurry v) ψ ≤ 0 := by
    intro ψ hψ hψD hψnonneg
    let κ : GKEK.Phase d → ℝ := fun x =>
      j * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
    have hκnonneg : ∀ x, 0 ≤ κ x := by
      intro x
      dsimp [κ]
      by_cases hx : x ∈ interior A.1 ∪ interior B.1
      · simpa [hx] using hj.le
      · simp [hx]
    have hsource : ∀ᵐ z ∂volume.restrict
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))),
        -(κ z.2 * Function.uncurry v z) * ψ z ≤ 0 := by
      filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet]
        with z hz
      have hv := hpoint z.1 hz.1 z.2
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (hκnonneg z.2) hv)) (hψnonneg z)
    calc
      GKEK.OrdinaryParabolicTestPairing .forward
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) U γ ε
          (Function.uncurry v) ψ =
        ∫ z in Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)),
          -(κ z.2 * Function.uncurry v z) * ψ z ∂(volume.prod volume) := by
            simpa [κ, Function.uncurry] using hpair ψ hψ hψD
      _ ≤ 0 := integral_nonpos_of_ae hsource
  have htrunc := pdeAbsorptionLocalUniform_truncationInput
    U hUlip γ ε j hγ hε hj A.1 B.1 v hstrip hpoint G hG hGrep hpair
  obtain ⟨K', hK'compact, hKK', τ, C, hτ, hC, htransfer⟩ :=
    GKEK.Internal.Cauchy.kineticUniformTransfer hd U γ ε 0 hγ hε hUlip .forward
      (Function.uncurry v) G K hK hcont hpointTransfer hG hBbounded hphysical htrunc
  let lam : ℝ := δ / (2 * C)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hlamSq : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have henergyEventually : ∀ᶠ t in atTop, (∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε) < lam ^ 2 :=
    hdecay.eventually (isOpen_Iio.mem_nhds hlamSq)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 henergyEventually
  have hsliceNorm : ∀ t, 0 < t → S ≤ t →
      eLpNorm (v t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) < ENNReal.ofReal lam := by
    intro t ht hSt
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hsol := hstrip T hT
    have htIcc : t ∈ Icc 0 T := by
      refine ⟨le_of_lt ht, ?_⟩
      dsimp [T]
      linarith
    have hmem := hsol.slice_L2 t htIcc
    have hformula := hmem.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    have hnormIntegral : (∫ x, ‖v t x‖ ^ (2 : ℝ) ∂GKEK.gibbs U ε) =
        ∫ x, (v t x) ^ 2 ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by simp [Real.norm_eq_abs, sq_abs]
    have hE := hS t hSt
    have hnonneg : 0 ≤ ∫ x, ‖v t x‖ ^ (2 : ℝ) ∂GKEK.gibbs U ε :=
      integral_nonneg fun x => by positivity
    have hroot : Real.sqrt (∫ x, ‖v t x‖ ^ (2 : ℝ) ∂GKEK.gibbs U ε) < lam := by
      have hroot' := Real.sqrt_lt_sqrt hnonneg (by simpa [hnormIntegral] using hE)
      simpa [Real.sqrt_sq_eq_abs, abs_of_pos hlam] using hroot'
    have hformula' : eLpNorm (v t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) =
        ENNReal.ofReal (Real.sqrt (∫ x, ‖v t x‖ ^ (2 : ℝ) ∂GKEK.gibbs U ε)) := by
      simpa [Real.sqrt_eq_rpow, one_div] using hformula
    rw [hformula']
    exact (ENNReal.ofReal_lt_ofReal_iff hlam).2 hroot
  have hsliceRestricted : ∀ t, 0 < t → S ≤ t →
      eLpNorm (v t) (2 : ℝ≥0∞) ((GKEK.gibbs U ε).restrict K') ≤ ENNReal.ofReal lam := by
    intro t ht hSt
    exact (MeasureTheory.eLpNorm_mono_measure (v t) Measure.restrict_le_self).trans
      (le_of_lt (hsliceNorm t ht hSt))
  let threshold := max (S + τ) (τ + 1)
  have hevent : ∀ᶠ T in atTop,
      0 + τ < T ∧ S ≤ T - τ := by
    apply Filter.eventually_atTop.2
    refine ⟨threshold + 1, ?_⟩
    intro T hT
    have hTmax : max (S + τ) (τ + 1) + 1 ≤ T := by
      simpa [threshold] using hT
    constructor
    · have hτ1 : τ + 1 ≤ max (S + τ) (τ + 1) := le_max_right _ _
      linarith
    · have hSτ : S + τ ≤ max (S + τ) (τ + 1) := le_max_left _ _
      linarith
  filter_upwards [hevent] with T hT
  rcases hT with ⟨hTτ, hTS⟩
  let supNorm : ℝ≥0∞ := ⨆ t ∈ Ici (T - τ),
    eLpNorm (v t) (2 : ℝ≥0∞) ((GKEK.gibbs U ε).restrict K')
  have hSup : supNorm ≤ ENNReal.ofReal lam := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hbase : 0 < T - τ := by linarith
    exact hsliceRestricted t (lt_of_lt_of_le hbase ht) (le_trans hTS ht)
  have hSupTop : supNorm < ⊤ := lt_of_le_of_lt hSup ENNReal.ofReal_lt_top
  have hSupReal : supNorm.toReal ≤ lam := by
    calc
      supNorm.toReal ≤ (ENNReal.ofReal lam).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hSup
      _ = lam := ENNReal.toReal_ofReal hlam.le
  intro x hx
  have htransferX := htransfer T hTτ (by simpa [supNorm] using hSupTop) x hx
  have hupper : v T x ≤ δ / 2 := by
    have hCmul : C * supNorm.toReal ≤ C * lam := mul_le_mul_of_nonneg_left hSupReal hC.le
    have hvalue : C * lam = δ / 2 := by dsimp [lam]; field_simp
    rw [Function.uncurry] at htransferX
    calc
      v T x ≤ C * supNorm.toReal := htransferX
      _ ≤ C * lam := hCmul
      _ = δ / 2 := hvalue
  have hnonnegT : 0 ≤ v T x := hpoint T (lt_trans hτ (by linarith)) x
  have habs : |v T x| < δ := by
    rw [abs_of_nonneg hnonnegT]
    exact lt_of_le_of_lt hupper (by linarith)
  exact habs

end GKEK.Internal.Capacity

end
