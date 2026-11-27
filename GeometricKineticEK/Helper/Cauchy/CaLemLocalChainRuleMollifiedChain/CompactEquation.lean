/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.SpatialKernelEquation
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CutoffKernels
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra

/-!
# The compactly localized equation for the mollified chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem localChainMollifiedSpatialDifferentialCongr {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d)
    (hfg : (fun y : Phase d => f (t, y)) =ᶠ[𝓝 x]
      fun y => g (t, y)) :
    GKEK.gradQ f (t, x) = GKEK.gradQ g (t, x) ∧
      GKEK.gradP f (t, x) = GKEK.gradP g (t, x) ∧
      GKEK.lapP f (t, x) = GKEK.lapP g (t, x) := by
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hq : (fun q : Pos d => f (t, Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      fun q => g (t, Phase.mk q x.p) := by
    have hcont : Continuous (fun q : Pos d => Phase.mk q x.p) := by
      change Continuous (fun q => WithLp.toLp 2 (q, x.p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_id.prodMk continuous_const)
    have hmap : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
      rw [← hcenter]
      exact hcont.continuousAt.tendsto
    exact hfg.comp_tendsto hmap
  have hp : (fun p : Pos d => f (t, Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      fun p => g (t, Phase.mk x.q p) := by
    have hcont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
      change Continuous (fun p => WithLp.toLp 2 (x.q, p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_const.prodMk continuous_id)
    have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
      rw [← hcenter]
      exact hcont.continuousAt.tendsto
    exact hfg.comp_tendsto hmap
  constructor
  · change gradient (fun q : Pos d => f (t, Phase.mk q x.p)) x.q = _
    exact hq.gradient_eq
  constructor
  · change gradient (fun p : Pos d => f (t, Phase.mk x.q p)) x.p = _
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem localChainMollifiedSpatialOperatorCongr {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (f g : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d)
    (hfg : (fun y : Phase d => f (t, y)) =ᶠ[𝓝 x]
      fun y => g (t, y)) :
    (if direction = .forward then GKEK.generator U γ ε
      else GKEK.adjOp U γ ε) f (t, x) =
    (if direction = .forward then GKEK.generator U γ ε
      else GKEK.adjOp U γ ε) g (t, x) := by
  obtain ⟨hq, hp, hlap⟩ := localChainMollifiedSpatialDifferentialCongr f g t x hfg
  cases direction <;> simp [GKEK.generator, GKEK.adjOp, hq, hp, hlap]

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the arbitrary cutoffs
that are locally one on `K` yield the mollified equation there, almost everywhere. -/
theorem localChainMollifiedCompactEquation {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (K : Set (ℝ × Phase d)) (hKI : K ⊆ I ×ˢ phaseδInterior D δ.1)
    (α : ℝ → ℝ) (χ : Phase d → ℝ)
    (hCut : ∀ z ∈ K,
      (∀ᶠ t in 𝓝 z.1, α t = 1) ∧ (∀ᶠ x in 𝓝 z.2, χ x = 1))
    (v B : ℝ × Phase d → ℝ)
    (hRaw : ∀ᵐ t ∂volume, ∀ x,
      v (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
      B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
        α t * (spacetimePhaseMollify φ δ s t x +
          ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))) :
    (∀ᵐ z ∂(volume.restrict K),
      v z = spacetimePhaseMollify φ δ u z.1 z.2) ∧
    (∀ᵐ z ∂(volume.restrict K),
      B z = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) v z + spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) z) := by
  classical
  let Good : ℝ → Prop := fun t =>
    LocallyIntegrableOn (fun y => u (t, y)) D volume ∧
      ∀ x, v (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
        B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
          α t * (spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))
  have hGoodTime : ∀ᵐ t ∂(volume.restrict I), Good t := by
    filter_upwards [ae_restrict_of_ae hRaw,
      aeLocallyIntegrableOnTimeSlice I D hI hD u hu] with t hRawT hLoc
    exact ⟨hLoc, hRawT⟩
  have hGoodProduct : ∀ᵐ z ∂((volume.restrict I).prod volume), Good z.1 :=
    (Measure.quasiMeasurePreserving_fst (α := ℝ) (β := Phase d)
      (μ := volume.restrict I) (ν := volume)).ae hGoodTime
  let Aα : Set ℝ := interior {t | α t = 1}
  let Aχ : Set (Phase d) := interior {x | χ x = 1}
  let O : Set (ℝ × Phase d) :=
    (I ∩ Aα) ×ˢ (phaseδInterior D δ.1 ∩ Aχ)
  have hOopen : IsOpen O := by
    exact (hI.inter isOpen_interior).prod
      ((phaseδInterior_geometry D hD δ).1.inter isOpen_interior)
  have hKO : K ⊆ O := by
    intro z hz
    rcases hKI hz with ⟨htI, hxInterior⟩
    rcases hCut z hz with ⟨hαnear, hχnear⟩
    have htα : z.1 ∈ Aα := by
      apply (mem_interior_iff_mem_nhds).2
      exact hαnear
    have hxχ : z.2 ∈ Aχ := by
      apply (mem_interior_iff_mem_nhds).2
      exact hχnear
    exact ⟨⟨htI, htα⟩, ⟨hxInterior, hxχ⟩⟩
  have hOsubsetI : O ⊆ I ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨⟨ht, _⟩, _⟩
    exact ⟨ht, Set.mem_univ _⟩
  have hProdRestrict : (volume.restrict I).prod volume =
      (volume.prod volume).restrict (I ×ˢ (Set.univ : Set (Phase d))) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hGoodI : ∀ᵐ z ∂((volume.prod volume).restrict
      (I ×ˢ (Set.univ : Set (Phase d)))), Good z.1 := by
    rw [← hProdRestrict]
    exact hGoodProduct
  have hOmeasure : (volume.prod volume).restrict O ≤
      (volume.prod volume).restrict (I ×ˢ (Set.univ : Set (Phase d))) :=
    Measure.restrict_mono_set _ hOsubsetI
  have hGoodO : ∀ᵐ z ∂((volume.prod volume).restrict O), Good z.1 :=
    ae_mono hOmeasure hGoodI
  have hAt (t : ℝ) (x : Phase d) (hxInterior : x ∈ phaseδInterior D δ.1)
      (hαnear : ∀ᶠ t' in 𝓝 t, α t' = 1)
      (hχnear : ∀ᶠ x' in 𝓝 x, χ x' = 1)
      (hLoc : LocallyIntegrableOn (fun y => u (t, y)) D volume)
      (hRawT : ∀ x, v (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x ∧
        B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
          α t * (spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))) :
      v (t, x) = spacetimePhaseMollify φ δ u t x ∧
      B (t, x) = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) v (t, x) + spacetimePhaseMollify φ δ s t x -
        commutator u direction γ φ δ t x +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) (t, x) := by
    have hαeq : α =ᶠ[𝓝 t] fun _ : ℝ => 1 := by
      filter_upwards [hαnear] with t' ht'
      exact ht'
    have hα : α t = 1 := hαeq.self_of_nhds
    have hαderiv : deriv α t = 0 := by
      have hd := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hαeq
      simpa using hd.deriv
    have hχeq : χ =ᶠ[𝓝 x] fun _ : Phase d => 1 := by
      filter_upwards [hχnear] with x' hx'
      exact hx'
    have hχ : χ x = 1 := hχeq.self_of_nhds
    have hslice : (fun y : Phase d => v (t, y)) =ᶠ[𝓝 x]
        fun y => spacetimePhaseMollify φ δ u t y := by
      filter_upwards [hχnear] with y hy
      calc
        v (t, y) = α t * χ y * spacetimePhaseMollify φ δ u t y := (hRawT y).1
        _ = spacetimePhaseMollify φ δ u t y := by simp [hα, hy]
    have hOperator := localChainMollifiedSpatialOperatorCongr U γ ε direction
      v (fun z => spacetimePhaseMollify φ δ u z.1 z.2) t x hslice
    have hKernel := localChainAdjointKernelEquation U γ ε hγ hε direction D hD
      hUloc φ hφ δ (fun y => u (t, y)) hLoc
    have hKernelX := hKernel x hxInterior
    have hOperatorLift :
        (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε)
            (fun z => phaseMollify φ δ (fun y => u (t, y)) z.2) (0, x) =
        (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε)
            (fun z => spacetimePhaseMollify φ δ u z.1 z.2) (t, x) := by
      have hTime :
          (if direction = .forward then GKEK.generator U γ ε
            else GKEK.adjOp U γ ε)
              (fun z => phaseMollify φ δ (fun y => u (t, y)) z.2) (0, x) =
          (if direction = .forward then GKEK.generator U γ ε
            else GKEK.adjOp U γ ε)
              (fun z => phaseMollify φ δ (fun y => u (t, y)) z.2) (t, x) := by
        cases direction <;> rfl
      have hSlice : (fun y : Phase d =>
          phaseMollify φ δ (fun y => u (t, y)) y) =ᶠ[𝓝 x]
          fun y => spacetimePhaseMollify φ δ u t y := by
        filter_upwards [] with y
        rfl
      rw [hTime]
      exact localChainMollifiedSpatialOperatorCongr U γ ε direction
        (fun z => phaseMollify φ δ (fun y => u (t, y)) z.2)
        (fun z => spacetimePhaseMollify φ δ u z.1 z.2) t x hSlice
    have hcomm :
        commutator (fun z : ℝ × Phase d => u (t, z.2)) direction γ φ δ 0 x =
          commutator u direction γ φ δ t x := by
      rfl
    let F₀ : ℝ × Phase d → Pos d := fun z =>
      forceCommutator U φ δ (fun y => u (t, y.2)) 0 z.2
    let F₁ : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ u z.1 z.2
    have hforceSlice : (fun y : Phase d => F₀ (0, y)) = fun y => F₁ (t, y) := by
      funext y
      rfl
    have hdiv : momentumDivergence F₀ (0, x) = momentumDivergence F₁ (t, x) := by
      unfold momentumDivergence
      apply Finset.sum_congr rfl
      intro i hi
      rw [show (fun y : Phase d => F₀ (0, y) i) =
          (fun y : Phase d => F₁ (t, y) i) from by
            funext y
            exact congrArg (fun F : Pos d => F i) (congrFun hforceSlice y)]
    have hBsimp : B (t, x) = spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume := by
      calc
        B (t, x) = χ x * (deriv α t * spacetimePhaseMollify φ δ u t x +
            α t * (spacetimePhaseMollify φ δ s t x +
              ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
                (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume)) := (hRawT x).2
        _ = _ := by simp [hα, hαderiv, hχ]
    refine ⟨?_, ?_⟩
    · calc
        v (t, x) = α t * χ x * spacetimePhaseMollify φ δ u t x := (hRawT x).1
        _ = spacetimePhaseMollify φ δ u t x := by simp [hα, hχ]
    · calc
        B (t, x) = spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume := hBsimp
        _ = (if direction = .forward then GKEK.generator U γ ε
              else GKEK.adjOp U γ ε) v (t, x) + spacetimePhaseMollify φ δ s t x -
            commutator u direction γ φ δ t x +
            (if direction = .forward then 1 else -1) *
              momentumDivergence F₁ (t, x) := by
          rw [hKernelX, hOperatorLift, hcomm, hdiv]
          rw [← hOperator]
          ring
  have hResultO : ∀ᵐ z ∂((volume.prod volume).restrict O),
      (v z = spacetimePhaseMollify φ δ u z.1 z.2) ∧
      (B z = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) v z + spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) z) := by
    filter_upwards [ae_restrict_mem hOopen.measurableSet, hGoodO] with z hz hGood
    rcases z with ⟨t, x⟩
    rcases hz with ⟨⟨ht, htα⟩, ⟨hxInterior, hxχ⟩⟩
    have hαnear : ∀ᶠ t' in 𝓝 t, α t' = 1 := by
      change {t' | α t' = 1} ∈ 𝓝 t
      exact (mem_interior_iff_mem_nhds).mp htα
    have hχnear : ∀ᶠ x' in 𝓝 x, χ x' = 1 := by
      change {x' | χ x' = 1} ∈ 𝓝 x
      exact (mem_interior_iff_mem_nhds).mp hxχ
    exact hAt t x hxInterior hαnear hχnear hGood.1 hGood.2
  have hKmeasure : (volume.prod volume).restrict K ≤
      (volume.prod volume).restrict O := Measure.restrict_mono_set _ hKO
  have hResult : ∀ᵐ z ∂(volume.restrict K),
      (v z = spacetimePhaseMollify φ δ u z.1 z.2) ∧
      (B z = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) v z + spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2) z) :=
    ae_mono hKmeasure hResultO
  exact ⟨hResult.mono fun z hz => hz.1, hResult.mono fun z hz => hz.2⟩

end GKEK.Internal.Cauchy

end
