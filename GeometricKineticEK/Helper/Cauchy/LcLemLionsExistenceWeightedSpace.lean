/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# The weighted Lions graph space
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem phaseProjectionContinuous {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2) := continuous_snd

private theorem lionsPartialContDiff {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.2.q) :=
    hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem lionsPartialZeroOutsideTsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) := by fun_prop
  have hphasecont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair |>.continuous
  have hslicecont : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphasecont
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) φ hslicecont hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  have hfd := fderiv_of_notMem_tsupport (𝕜 := ℝ) hslice
  rw [hfd]
  simp

private theorem lionsPartialTsupportSubset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ
  apply closure_minimal
  · intro z hz
    by_contra hzφ
    have hzero := lionsPartialZeroOutsideTsupport φ z i hzφ
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := φ)

private theorem lionsPartialContinuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
  (lionsPartialContDiff φ hφ i).continuous

private theorem lionsPartialCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hφ)
  exact (subset_tsupport _).trans (lionsPartialTsupportSubset φ i)

private theorem lionsSpacetimeBaseMeasure (T : ℝ) (d : ℕ) :
    (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (GKEK.Phase d)) =
      volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
  rw [← MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d)]

private theorem lionsGibbsSpacetimeWithDensity {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (hLip : LocallyLipschitz U) :
    (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) =
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))).withDensity
        (fun z : ℝ × GKEK.Phase d =>
          ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)) := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp ((hham.neg.div_const ε))
  have hρm : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  have hρm' : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    simpa [GKEK.gibbsDensity] using hρm
  rw [GKEK.gibbs, MeasureTheory.prod_withDensity_right hρm']
  rw [lionsSpacetimeBaseMeasure]
  rfl

private theorem lionsCompactGibbsVolumeBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ volume.restrict K ≤
      c • ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let rhoENN : GKEK.Phase d → ENNReal := fun x => ENNReal.ofReal (ρ x)
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  have hρcont : Continuous ρ := by
    have hham : Continuous (GKEK.ham U) := by
      have hU : Continuous U := hLip.continuous
      have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
          (WithLp.ofLp x).1)
        fun_prop
      have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
        change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
          (WithLp.ofLp x).2)
        fun_prop
      unfold GKEK.ham
      fun_prop
    dsimp [ρ]
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρpos (x : GKEK.Phase d) : 0 < ρ x := by
    dsimp [ρ]
    exact Real.exp_pos _
  have hKp : IsCompact (K.image Prod.snd) := hK.image phaseProjectionContinuous
  obtain ⟨a, ha, hρlower⟩ := hKp.exists_forall_le' hρcont.continuousOn (fun x _ => hρpos x)
  have hρlowerK (z : ℝ × GKEK.Phase d) (hz : z ∈ K) : a ≤ ρ z.2 :=
    hρlower z.2 ⟨z, hz, rfl⟩
  have hνdensity : ν = (volume.restrict D).withDensity (fun z => rhoENN z.2) := by
    simpa [ν, D, rhoENN, ρ] using lionsGibbsSpacetimeWithDensity U ε T hLip
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hleft : (volume.restrict D).withDensity (K.indicator fun _ => (1 : ENNReal)) =
      volume.restrict K := by
    calc
      (volume.restrict D).withDensity (K.indicator fun _ => (1 : ENNReal)) =
          (volume.restrict D).restrict K :=
        MeasureTheory.withDensity_indicator_one hKmeas
      _ = volume.restrict K := by
        rw [MeasureTheory.Measure.restrict_restrict hKmeas]
        rw [Set.inter_eq_left.mpr hKD]
  have hpoint : ∀ z : ℝ × GKEK.Phase d,
      K.indicator (fun _ => (1 : ENNReal)) z ≤ ENNReal.ofReal a⁻¹ * rhoENN z.2 := by
    intro z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
      have hreal : 1 ≤ a⁻¹ * ρ z.2 := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ z.2 := mul_le_mul_of_nonneg_left (hρlowerK z hz)
            (inv_nonneg.mpr ha.le)
      have hnonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hz]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal a⁻¹ • ν := by
    calc
      volume.restrict K =
          (volume.restrict D).withDensity (K.indicator fun _ => (1 : ENNReal)) := hleft.symm
      _ ≤
          (volume.restrict D).withDensity (fun z => ENNReal.ofReal a⁻¹ * rhoENN z.2) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • (volume.restrict D).withDensity (fun z => rhoENN z.2) := by
        change (volume.restrict D).withDensity
            (ENNReal.ofReal a⁻¹ • fun z => rhoENN z.2) = _
        exact MeasureTheory.withDensity_smul (ENNReal.ofReal a⁻¹) (by fun_prop)
      _ = ENNReal.ofReal a⁻¹ • ν := by rw [hνdensity]
  exact ⟨ENNReal.ofReal a⁻¹, by simp, hmeasure⟩

private abbrev lionsWeightedTestIndex {d : ℕ} (D : Set (ℝ × GKEK.Phase d)) :=
  {φ : ℝ × GKEK.Phase d → ℝ // GKEK.IsSmoothCompactTimePhaseTest φ ∧ tsupport φ ⊆ D}

private noncomputable def lionsWeakTestFunctional {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (idx : lionsWeightedTestIndex (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (i : Fin d) :
    WithLp 2 (Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) ×
      Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) →L[ℝ] ℝ := by
  let μ := (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let D := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let φ := idx.1
  let K := tsupport φ
  have hK : IsCompact K := by
    simpa [K, tsupport] using idx.2.1.2.closure
  have hKD : K ⊆ D := idx.2.2
  let bound := lionsCompactGibbsVolumeBound U ε T hLip K hK hKD
  let c : ENNReal := Classical.choose bound
  have hc : c ≠ (⊤ : ENNReal) := (Classical.choose_spec bound).1
  have hbound : volume.restrict K ≤ c • μ := (Classical.choose_spec bound).2
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    Lp.LpToLpOfMeasureLeSMul hc hbound
  let coordL : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  let coordLp : Lp (GKEK.Pos d) 2 μ →L[ℝ] Lp ℝ 2 μ :=
    coordL.compLpL (2 : ℝ≥0∞) μ
  have hφcont : Continuous φ := idx.2.1.1.continuous
  have hφmemV : MemLp φ 2 volume := hφcont.memLp_of_hasCompactSupport idx.2.1.2
  have hφmem : MemLp φ 2 (volume.restrict K) :=
    hφmemV.mono_measure MeasureTheory.Measure.restrict_le_self
  have hpartialC : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
    lionsPartialContinuous φ idx.2.1.1 i
  have hpartialK : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
    lionsPartialCompactSupport φ idx.2.1.2 i
  have hpartialMemV : MemLp (fun z => GKEK.spacetimeMomentumPartial φ i z) 2 volume :=
    hpartialC.memLp_of_hasCompactSupport hpartialK
  have hpartialMem : MemLp (fun z => GKEK.spacetimeMomentumPartial φ i z) 2
      (volume.restrict K) :=
    hpartialMemV.mono_measure MeasureTheory.Measure.restrict_le_self
  let φLp : Lp ℝ 2 (volume.restrict K) := hφmem.toLp φ
  let partialLp : Lp ℝ 2 (volume.restrict K) :=
    hpartialMem.toLp (fun z => GKEK.spacetimeMomentumPartial φ i z)
  exact (innerSL ℝ partialLp).comp (J.comp (WithLp.fstL 2 ℝ _ _)) +
    (innerSL ℝ φLp).comp (J.comp (coordLp.comp (WithLp.sndL 2 ℝ _ _)))

private def lionsWeightedKernelSubmodule {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (hLip : LocallyLipschitz U) :
    Submodule ℝ (WithLp 2 (Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) ×
      Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))) where
  carrier := {x | ∀ j : lionsWeightedTestIndex
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) × Fin d,
      lionsWeakTestFunctional U ε T hLip j.1 j.2 x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy j
    simp [map_add, hx j, hy j]
  smul_mem' := by
    intro c x hx j
    simp [map_smul, hx j]

private theorem lionsWeightedKernelClosed {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε T : ℝ) (hLip : LocallyLipschitz U) :
    IsClosed (lionsWeightedKernelSubmodule U ε T hLip : Set
      (WithLp 2 (Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) ×
        Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))))) := by
  change IsClosed {x | ∀ j : lionsWeightedTestIndex
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) × Fin d,
      lionsWeakTestFunctional U ε T hLip j.1 j.2 x = 0}
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  exact isClosed_singleton.preimage (lionsWeakTestFunctional U ε T hLip j.1 j.2).continuous

private theorem lionsSetIntegral_eq_full_of_tsupport_subset {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (ψ f : ℝ × GKEK.Phase d → ℝ)
    (hD : MeasurableSet D) (hψD : tsupport ψ ⊆ D) :
    ∫ z in D, f z * ψ z ∂volume = ∫ z, f z * ψ z ∂volume := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · simp [Set.indicator_of_mem, hz]
  · have hψ : ψ z = 0 := by
      by_contra hne
      exact hz (hψD (subset_tsupport _ (by simpa [Function.mem_support] using hne)))
    simp [Set.indicator_of_notMem, hz, hψ]

private theorem lionsLpLocalPairing {d : ℕ}
    (μ : Measure (ℝ × GKEK.Phase d)) (K : Set (ℝ × GKEK.Phase d))
    (c : ENNReal) (hc : c ≠ (⊤ : ENNReal))
    (hle : volume.restrict K ≤ c • μ) (f : Lp ℝ 2 μ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : MemLp ψ 2 (volume.restrict K)) :
    inner ℝ (hψ.toLp ψ) (Lp.LpToLpOfMeasureLeSMul hc hle f) =
      ∫ z, (f : ℝ × GKEK.Phase d → ℝ) z * ψ z ∂(volume.restrict K) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_LpToLpOfMeasureLeSMul hc hle f, hψ.coeFn_toLp] with z hf hψf
  rw [hf, hψf]
  simp [mul_comm]

private theorem lionsWeakTestFunctional_toLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (idx : lionsWeightedTestIndex (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (i : Fin d) (a : Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (b : Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    lionsWeakTestFunctional U ε T hLip idx i (WithLp.toLp 2 (a, b)) =
      (∫ z in Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        (a : ℝ × GKEK.Phase d → ℝ) z *
          GKEK.spacetimeMomentumPartial idx.1 i z ∂volume) +
      ∫ z in Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)),
        (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i * idx.1 z ∂volume := by
  let μ := (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let D := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let φ := idx.1
  let K := tsupport φ
  have hK : IsCompact K := by
    simpa [K, tsupport] using idx.2.1.2.closure
  have hKD : K ⊆ D := idx.2.2
  let bound := lionsCompactGibbsVolumeBound U ε T hLip K hK hKD
  let c : ENNReal := Classical.choose bound
  have hc : c ≠ (⊤ : ENNReal) := (Classical.choose_spec bound).1
  have hbound : volume.restrict K ≤ c • μ := (Classical.choose_spec bound).2
  let J : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (volume.restrict K) :=
    Lp.LpToLpOfMeasureLeSMul hc hbound
  let coordL : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  let coordLp : Lp (GKEK.Pos d) 2 μ →L[ℝ] Lp ℝ 2 μ :=
    coordL.compLpL (2 : ℝ≥0∞) μ
  have hφcont : Continuous φ := idx.2.1.1.continuous
  have hφmemV : MemLp φ 2 volume := hφcont.memLp_of_hasCompactSupport idx.2.1.2
  have hφmem : MemLp φ 2 (volume.restrict K) :=
    hφmemV.mono_measure MeasureTheory.Measure.restrict_le_self
  have hpartialC : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
    lionsPartialContinuous φ idx.2.1.1 i
  have hpartialK : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) :=
    lionsPartialCompactSupport φ idx.2.1.2 i
  have hpartialMemV : MemLp (fun z => GKEK.spacetimeMomentumPartial φ i z) 2 volume :=
    hpartialC.memLp_of_hasCompactSupport hpartialK
  have hpartialMem : MemLp (fun z => GKEK.spacetimeMomentumPartial φ i z) 2
      (volume.restrict K) :=
    hpartialMemV.mono_measure MeasureTheory.Measure.restrict_le_self
  have hp := lionsLpLocalPairing μ K c hc hbound a
    (fun z => GKEK.spacetimeMomentumPartial φ i z) hpartialMem
  have hg := lionsLpLocalPairing μ K c hc hbound (coordLp b) φ hφmem
  simp only [lionsWeakTestFunctional, add_apply,
    ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  rw [hp, hg]
  have hpartialD : tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ D :=
    (lionsPartialTsupportSubset φ i).trans hKD
  rw [lionsSetIntegral_eq_full_of_tsupport_subset K _ _ hK.measurableSet
      (by simpa [K, φ] using lionsPartialTsupportSubset idx.1 i)]
  rw [lionsSetIntegral_eq_full_of_tsupport_subset K φ _ hK.measurableSet
      (by change tsupport φ ⊆ tsupport φ; exact Set.Subset.rfl)]
  rw [lionsSetIntegral_eq_full_of_tsupport_subset D _ _
      (by simpa [D] using (isOpen_Ioo.prod isOpen_univ).measurableSet)
      hpartialD]
  rw [lionsSetIntegral_eq_full_of_tsupport_subset D φ _
      (by simpa [D] using (isOpen_Ioo.prod isOpen_univ).measurableSet) hKD]
  have hcoord := coordL.coeFn_compLp b
  have hcoordK : (coordLp b : ℝ × GKEK.Phase d → ℝ) =ᵐ[volume.restrict K]
      fun z => (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i :=
    (MeasureTheory.Measure.absolutelyContinuous_of_le_smul hbound).ae_eq hcoord
  have hcoordInt : (∫ z, (coordLp b : ℝ × GKEK.Phase d → ℝ) z * φ z ∂volume) =
      ∫ z, (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i * φ z ∂volume := by
    have hcoordSet : (∫ z in K, (coordLp b : ℝ × GKEK.Phase d → ℝ) z * φ z ∂volume) =
        ∫ z in K, (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcoordK] with z hz
      simp [hz]
    calc
      ∫ z, (coordLp b : ℝ × GKEK.Phase d → ℝ) z * φ z ∂volume =
          ∫ z in K, (coordLp b : ℝ × GKEK.Phase d → ℝ) z * φ z ∂volume :=
        (lionsSetIntegral_eq_full_of_tsupport_subset K φ _ hK.measurableSet
          (by change tsupport φ ⊆ tsupport φ; exact Set.Subset.rfl)).symm
      _ = ∫ z in K, (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i * φ z ∂volume := hcoordSet
      _ = ∫ z, (b : ℝ × GKEK.Phase d → GKEK.Pos d) z i * φ z ∂volume :=
        lionsSetIntegral_eq_full_of_tsupport_subset K φ _ hK.measurableSet
          (by change tsupport φ ⊆ tsupport φ; exact Set.Subset.rfl)
  rw [hcoordInt]

private theorem lionsVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) ≪
      (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let w : ℝ × GKEK.Phase d → ENNReal := fun z => ENNReal.ofReal (ρ z.2)
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hρ : Continuous ρ := by
    dsimp [ρ]
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp
    (hρ.comp continuous_snd).measurable
  have hwpos (z : ℝ × GKEK.Phase d) : w z ≠ 0 := by
    dsimp [w, ρ, GKEK.gibbsDensity]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  rw [lionsGibbsSpacetimeWithDensity U ε T hLip]
  exact MeasureTheory.withDensity_absolutelyContinuous' hw.aemeasurable
    (ae_of_all _ hwpos)

private theorem lionsWeightedKernel_toLp_iff_weak {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (_hε : 0 < ε) (hLip : LocallyLipschitz U)
    (a : Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (b : Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    WithLp.toLp 2 (a, b) ∈ lionsWeightedKernelSubmodule U ε T hLip ↔
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (a : ℝ × GKEK.Phase d → ℝ) (b : ℝ × GKEK.Phase d → GKEK.Pos d) := by
  let μ := (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let D := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hac := lionsVolumeAbsolutelyContinuousGibbs U ε T hLip
  constructor
  · intro hx
    have hDopen : IsOpen D := by
      dsimp [D]
      exact isOpen_Ioo.prod isOpen_univ
    have ha : MemLp (a : ℝ × GKEK.Phase d → ℝ) 2 μ := Lp.memLp a
    have hb : MemLp (b : ℝ × GKEK.Phase d → GKEK.Pos d) 2 μ := Lp.memLp b
    have hbmeas : AEStronglyMeasurable (b : ℝ × GKEK.Phase d → GKEK.Pos d)
        (volume.restrict D) := hb.aestronglyMeasurable.mono_ac hac
    refine ⟨hDopen, hbmeas, ?_, ?_, ?_⟩
    · intro K hK hKD
      rcases lionsCompactGibbsVolumeBound U ε T hLip K hK hKD with ⟨c, hc, hle⟩
      exact ha.of_measure_le_smul hc hle
    · intro K hK hKD
      rcases lionsCompactGibbsVolumeBound U ε T hLip K hK hKD with ⟨c, hc, hle⟩
      exact hb.of_measure_le_smul hc hle
    · intro φ hφ hφD i
      let idx : lionsWeightedTestIndex D := ⟨φ, hφ, hφD⟩
      have hzero := hx (idx, i)
      rw [lionsWeakTestFunctional_toLp U ε T hLip idx i a b] at hzero
      linarith
  · intro hweak
    rintro ⟨idx, i⟩
    have hidentity := hweak.2.2.2.2 idx.1 idx.2.1 idx.2.2 i
    rw [lionsWeakTestFunctional_toLp U ε T hLip idx i a b]
    linarith

private theorem lionsAeqRestrictCompact {d : ℕ}
    (D K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (f g : ℝ × GKEK.Phase d → ℝ)
    (hfg : f =ᵐ[volume.restrict D] g) : f =ᵐ[volume.restrict K] g := by
  have hmeas := hK.measurableSet
  have hEq : (volume.restrict D).restrict K = volume.restrict K := by
    rw [MeasureTheory.Measure.restrict_restrict hmeas]
    rw [Set.inter_eq_left.mpr hKD]
  exact hEq ▸ ae_restrict_of_ae hfg

private theorem lionsAeqRestrictCompactVector {d : ℕ}
    (D K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (f g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hfg : f =ᵐ[volume.restrict D] g) : f =ᵐ[volume.restrict K] g := by
  have hmeas := hK.measurableSet
  have hEq : (volume.restrict D).restrict K = volume.restrict K := by
    rw [MeasureTheory.Measure.restrict_restrict hmeas]
    rw [Set.inter_eq_left.mpr hKD]
  exact hEq ▸ ae_restrict_of_ae hfg

private theorem lionsWeakMomentumGradientSpacetimeOn_congr_ae {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G H : ℝ × GKEK.Phase d → GKEK.Pos d)
    (huv : u =ᵐ[volume.restrict D] v)
    (hGH : G =ᵐ[volume.restrict D] H) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G ↔
      GKEK.HasWeakMomentumGradientSpacetimeOn D v H := by
  constructor
  · rintro ⟨hD, hGmeas, huloc, hGloc, hweak⟩
    refine ⟨hD, hGmeas.congr hGH, ?_, ?_, ?_⟩
    · intro K hK hKD
      exact (memLp_congr_ae (lionsAeqRestrictCompact D K hK hKD u v huv)).mp
        (huloc K hK hKD)
    · intro K hK hKD
      exact (memLp_congr_ae (lionsAeqRestrictCompactVector D K hK hKD G H hGH)).mp
        (hGloc K hK hKD)
    · intro φ hφ hφD i
      have hleft : (fun z => u z * GKEK.spacetimeMomentumPartial φ i z) =ᵐ[
          volume.restrict D] fun z => v z * GKEK.spacetimeMomentumPartial φ i z := by
        filter_upwards [huv] with z hz
        rw [hz]
      have hright : (fun z => G z i * φ z) =ᵐ[volume.restrict D]
          fun z => H z i * φ z := by
        filter_upwards [hGH] with z hz
        rw [hz]
      calc
        ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
            ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume :=
          integral_congr_ae hleft.symm
        _ = -∫ z in D, G z i * φ z ∂volume := hweak φ hφ hφD i
        _ = -∫ z in D, H z i * φ z ∂volume := by rw [integral_congr_ae hright]
  · rintro ⟨hD, hHmeas, hvloc, hHloc, hweak⟩
    refine ⟨hD, hHmeas.congr hGH.symm, ?_, ?_, ?_⟩
    · intro K hK hKD
      exact (memLp_congr_ae (lionsAeqRestrictCompact D K hK hKD v u huv.symm)).mp
        (hvloc K hK hKD)
    · intro K hK hKD
      exact (memLp_congr_ae (lionsAeqRestrictCompactVector D K hK hKD H G hGH.symm)).mp
        (hHloc K hK hKD)
    · intro φ hφ hφD i
      have hleft : (fun z => v z * GKEK.spacetimeMomentumPartial φ i z) =ᵐ[
          volume.restrict D] fun z => u z * GKEK.spacetimeMomentumPartial φ i z := by
        filter_upwards [huv] with z hz
        rw [hz]
      have hright : (fun z => H z i * φ z) =ᵐ[volume.restrict D]
          fun z => G z i * φ z := by
        filter_upwards [hGH] with z hz
        rw [hz]
      calc
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
            ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume :=
          integral_congr_ae hleft.symm
        _ = -∫ z in D, H z i * φ z ∂volume := hweak φ hφ hφD i
        _ = -∫ z in D, G z i * φ z ∂volume := by rw [integral_congr_ae hright]

private theorem lionsLp_eq_toLp_self {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure α} (f : Lp E p μ) :
    f = (Lp.memLp f).toLp (f : α → E) := by
  apply Lp.ext_iff.mpr
  exact (Lp.memLp f).coeFn_toLp.symm

private theorem lionsWeightedKernel_mem_iff_witness {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (a : Lp ℝ 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (b : Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    WithLp.toLp 2 (a, b) ∈ lionsWeightedKernelSubmodule U ε T hLip ↔
      ∃ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
          (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
          (hG : MemLp G 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))),
        a = hu.toLp ∧ b = hG.toLp ∧
          GKEK.HasWeakMomentumGradientSpacetimeOn
            (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G := by
  let μ := (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let D := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hac := lionsVolumeAbsolutelyContinuousGibbs U ε T hLip
  constructor
  · intro hx
    have hweak := (lionsWeightedKernel_toLp_iff_weak U ε T hε hLip a b).mp hx
    refine ⟨(a : ℝ × GKEK.Phase d → ℝ), (b : ℝ × GKEK.Phase d → GKEK.Pos d),
      Lp.memLp a, Lp.memLp b, ?_, ?_, hweak⟩
    · exact lionsLp_eq_toLp_self a
    · exact lionsLp_eq_toLp_self b
  · rintro ⟨u, G, hu, hG, ha, hGb, hweak⟩
    have huμ : (a : ℝ × GKEK.Phase d → ℝ) =ᵐ[μ] u :=
      (Lp.ext_iff.mp ha).trans hu.coeFn_toLp
    have hGμ : (b : ℝ × GKEK.Phase d → GKEK.Pos d) =ᵐ[μ] G :=
      (Lp.ext_iff.mp hGb).trans hG.coeFn_toLp
    have huD := hac.ae_eq huμ
    have hGD := hac.ae_eq hGμ
    have hweak' :=
      (lionsWeakMomentumGradientSpacetimeOn_congr_ae D u (a : _) G (b : _)
        huD.symm hGD.symm).mp hweak
    exact (lionsWeightedKernel_toLp_iff_weak U ε T hε hLip a b).2 hweak'

private theorem lionsWeightedKernel_witness_iff_weak {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hG : MemLp G 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    WithLp.toLp 2 (hu.toLp, hG.toLp) ∈ lionsWeightedKernelSubmodule U ε T hLip ↔
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G := by
  let D := Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hac := lionsVolumeAbsolutelyContinuousGibbs U ε T hLip
  have huD : (hu.toLp : ℝ × GKEK.Phase d → ℝ) =ᵐ[volume.restrict D] u :=
    hac.ae_eq hu.coeFn_toLp
  have hGD : (hG.toLp : ℝ × GKEK.Phase d → GKEK.Pos d) =ᵐ[volume.restrict D] G :=
    hac.ae_eq hG.coeFn_toLp
  exact (lionsWeightedKernel_toLp_iff_weak U ε T hε hLip hu.toLp hG.toLp).trans
    (lionsWeakMomentumGradientSpacetimeOn_congr_ae D
      (hu.toLp : ℝ × GKEK.Phase d → ℝ) u
      (hG.toLp : ℝ × GKEK.Phase d → GKEK.Pos d) G huD hGD)

/-- Weighted `L²` controls local unweighted `L²` on compact subsets of the open time strip (the
weighted space step in the proof of the whole-space weak existence theorem in L²). -/
theorem lionsWeightedL2ControlsLocalL2 {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (_hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    MemLp f 2 (volume.restrict K) := by
  rcases lionsCompactGibbsVolumeBound U ε T hLip K hK hKD with ⟨c, hc, hle⟩
  exact hf.of_measure_le_smul hc hle

/-- Compact unweighted `L²` norms are bounded by a fixed multiple of the global weighted norm (the
weighted space step in the proof of the whole-space weak existence theorem in L²). -/
theorem lionsWeightedL2NormBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (_hε : 0 < ε) (hLip : LocallyLipschitz U)
    (K : Set (ℝ × GKEK.Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (f : ℝ × GKEK.Phase d → ℝ) :
    ∃ c : ENNReal, c ≠ ⊤ ∧ volume.restrict K ≤
      c • ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) ∧
      eLpNorm f 2 (volume.restrict K) ≤
        c ^ (1 / (2 : ENNReal)).toReal •
          eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  rcases lionsCompactGibbsVolumeBound U ε T hLip K hK hKD with ⟨c, hc, hle⟩
  exact ⟨c, hc, hle, eLpNorm_le_of_measure_le_smul hle⟩


/-- The Hilbert inner product on the `L²` product pair splits into its two component inner products
(the weighted space step in the proof of the whole-space weak existence theorem in L²). -/
theorem lionsPairInnerIdentity {d : ℕ} {μ : Measure (ℝ × GKEK.Phase d)}
    (a₁ a₂ : Lp ℝ 2 μ) (b₁ b₂ : Lp (GKEK.Pos d) 2 μ) :
    inner ℝ (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)) =
      inner ℝ a₁ a₂ + inner ℝ b₁ b₂ := by
  simp [WithLp.prod_inner_apply]

/-- The squared product `L²` norm is the sum of the squared component norms (the weighted space step
in the proof of the whole-space weak existence theorem in L²). -/
theorem lionsPairNormIdentity {d : ℕ} {μ : Measure (ℝ × GKEK.Phase d)}
    (a : Lp ℝ 2 μ) (b : Lp (GKEK.Pos d) 2 μ) :
    ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- The weighted Lions graph is a closed Hilbert subspace, with its exact function/gradient
characterizations (the weighted space step in the proof of the whole-space weak existence theorem in
L²). -/
theorem lionsGraphClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (_hT : 0 < T)
    (hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U) :
    let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
    let H₀ := WithLp 2 (Lp ℝ 2 μ × Lp (GKEK.Pos d) 2 μ)
    ∃ H : Submodule ℝ H₀,
      IsClosed (H : Set H₀) ∧ CompleteSpace H ∧
      (∀ (a₁ a₂ : Lp ℝ 2 μ) (b₁ b₂ : Lp (GKEK.Pos d) 2 μ),
        inner ℝ (WithLp.toLp 2 (a₁, b₁)) (WithLp.toLp 2 (a₂, b₂)) =
          inner ℝ a₁ a₂ + inner ℝ b₁ b₂) ∧
      (∀ (a : Lp ℝ 2 μ) (b : Lp (GKEK.Pos d) 2 μ),
        ‖WithLp.toLp 2 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
      (∀ (a : Lp ℝ 2 μ) (b : Lp (GKEK.Pos d) 2 μ),
        WithLp.toLp 2 (a, b) ∈ H ↔
          ∃ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hu : MemLp u 2 μ) (hG : MemLp G 2 μ),
            a = hu.toLp ∧ b = hG.toLp ∧
              GKEK.HasWeakMomentumGradientSpacetimeOn
                (Ioo 0 T ×ˢ Set.univ) u G) ∧
      (∀ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
          (hu : MemLp u 2 μ) (hG : MemLp G 2 μ),
        WithLp.toLp 2 (hu.toLp, hG.toLp) ∈ H ↔
          GKEK.HasWeakMomentumGradientSpacetimeOn
            (Ioo 0 T ×ˢ Set.univ) u G) ∧
      (∀ u : ℝ → GKEK.Phase d → ℝ,
        GKEK.KineticCauchyGraphSpace U ε T u ↔
          ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
            ∃ hu : MemLp (Function.uncurry u) 2 μ,
            ∃ hG : MemLp G 2 μ,
              GKEK.HasWeakMomentumGradientSpacetimeOn
                (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G ∧
              WithLp.toLp 2 (hu.toLp, hG.toLp) ∈ H) := by
  dsimp only
  let H := lionsWeightedKernelSubmodule U ε T hLip
  have hclosed := lionsWeightedKernelClosed U ε T hLip
  have hcomplete : CompleteSpace H := hclosed.completeSpace_coe
  refine ⟨H, hclosed, hcomplete, ?_, ?_, ?_, ?_, ?_⟩
  · intro a₁ a₂ b₁ b₂
    exact lionsPairInnerIdentity a₁ a₂ b₁ b₂
  · intro a b
    exact lionsPairNormIdentity a b
  · intro a b
    exact lionsWeightedKernel_mem_iff_witness U ε T hε hLip a b
  · intro u G hu hG
    exact lionsWeightedKernel_witness_iff_weak U ε T hε hLip u G hu hG
  · intro u
    rw [GKEK.KineticCauchyGraphSpace]
    constructor
    · rintro ⟨G, hu, hG, hweak⟩
      refine ⟨G, hu, hG, hweak, ?_⟩
      exact (lionsWeightedKernel_witness_iff_weak U ε T hε hLip
        (Function.uncurry u) G hu hG).2 hweak
    · rintro ⟨G, hu, hG, hweak, hmem⟩
      exact ⟨G, hu, hG, hweak⟩

end GKEK.Internal.Cauchy

end
