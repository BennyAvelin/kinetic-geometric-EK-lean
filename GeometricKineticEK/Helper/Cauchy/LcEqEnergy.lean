/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemChain
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Almost-everywhere Lions energy identity -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cauchy

private theorem lionsEnergyGibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono (μ := (volume : Measure (Phase d)))
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem lionsEnergyGibbsFinite {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  have hmass :=
    (kineticDivergenceFiniteWeight (d := d) hd U ε hε hLip hU0 hConf).1
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass

private theorem lionsEnergyMomentumPartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, F] using hpartial

private theorem lionsEnergyMomentumPartialZeroOutside {d : ℕ}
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
      apply Prod.ext <;>
        simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem lionsEnergyMomentumPartialTsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := lionsEnergyMomentumPartialZeroOutside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private def lionsEnergyPositionPartial {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) : ℝ :=
  fderiv ℝ (fun q : Pos d => ψ (z.1, Phase.mk q z.2.p))
    z.2.q (EuclideanSpace.single i 1)

private theorem lionsEnergyPositionPartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (lionsEnergyPositionPartial ψ i) := by
  let F : (ℝ × Phase d) → Pos d → ℝ := fun z q =>
    ψ (z.1, Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hleft : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => w.2) := by fun_prop
  have hright : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => w.1.2.p) := hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => (w.2, w.1.2.p)) :=
    hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => Phase.mk w.2 w.1.2.p) := by
    change ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (w.2, w.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have htime : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => w.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun w : (ℝ × Phase d) × Pos d => (w.1.1, Phase.mk w.2 w.1.2.p)) :=
    htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hψ.comp hmap
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hpartial : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (F z) z.2.q (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hq contDiff_const (by simp)
  change ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
    fderiv ℝ (fun q : Pos d => ψ (z.1, Phase.mk q z.2.p))
      z.2.q (EuclideanSpace.single i 1))
  exact hpartial

private theorem lionsEnergyPositionPartialZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : lionsEnergyPositionPartial ψ i z = 0 := by
  let f : Pos d → ℝ := fun q => ψ (z.1, Phase.mk q z.2.p)
  have hcont : Continuous (fun q : Pos d => (z.1, Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpull : z.2.q ∈ (fun q : Pos d =>
        (z.1, Phase.mk q z.2.p)) ⁻¹' tsupport ψ :=
      tsupport_comp_subset_preimage ψ hcont hq
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hmk] using hpull)
  change fderiv ℝ f z.2.q (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem lionsEnergyGradientCoordinate {d : ℕ} (f : Pos d → ℝ)
    (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsEnergyGradPSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradP ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × Phase d => GKEK.spacetimeMomentumPartial ψ i z) =
      fun z => GKEK.gradP ψ z i := by
    funext z
    exact lionsEnergyGradientCoordinate
      (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p i
  rw [← heq]
  exact lionsEnergyMomentumPartialContDiff ψ hψ i

private theorem lionsEnergyGradQSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.gradQ ψ) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have heq : (fun z : ℝ × Phase d => lionsEnergyPositionPartial ψ i z) =
      fun z => GKEK.gradQ ψ z i := by
    funext z
    exact lionsEnergyGradientCoordinate
      (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q i
  rw [← heq]
  exact lionsEnergyPositionPartialContDiff ψ hψ i

private theorem lionsEnergyGradPZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gradP ψ z = 0 := by
  ext i
  have heq : GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i :=
    lionsEnergyGradientCoordinate
      (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p i
  rw [← heq]
  exact lionsEnergyMomentumPartialZeroOutside ψ z i hz

private theorem lionsEnergyGradQZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gradQ ψ z = 0 := by
  ext i
  have heq : lionsEnergyPositionPartial ψ i z = GKEK.gradQ ψ z i :=
    lionsEnergyGradientCoordinate
      (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q i
  rw [← heq]
  exact lionsEnergyPositionPartialZeroOutside ψ z i hz

private theorem lionsEnergyPhaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (Phase.q : Phase d → Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)

private theorem lionsEnergyGradientNormBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ K, DifferentiableAt ℝ U x.q → ‖gradient U x.q‖ ≤ C := by
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (LipschitzWith.continuous (lionsEnergyPhaseQLipschitz (d := d)))
  obtain ⟨δ, hδ, _⟩ := hQcompact.exists_cthickening_subset_open isOpen_univ
    (by intro q hq; trivial)
  let Qext : Set (Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    exact Metric.mem_thickening_iff.mpr ⟨x.q, hqx, by simpa using hδ⟩
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  intro hdiff
  have hderiv := hdiff.hasFDerivAt.le_of_lipschitzOn
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsEnergyPotentialDifferentiableAe {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) :
    ∀ᵐ x : Phase d ∂volume, DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : Pos d ∂(volume : Measure (Pos d)),
      DifferentiableAt ℝ U q := by
    exact (hLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ).mono (fun q hq => hq (Set.mem_univ q))
  let P : Pos d × Pos d → Prop := fun z => DifferentiableAt ℝ U z.1
  have hPmeas : MeasurableSet {z : Pos d × Pos d | P z} := by
    exact (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hprod : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [hq] with q hq
    exact Filter.Eventually.of_forall fun _ => hq
  have hmp : MeasurePreserving
      (WithLp.ofLp : Phase d → Pos d × Pos d) volume (volume.prod volume) := by
    have h := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
    refine ⟨h.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : Phase d → Pos d × Pos d) = volume := h.map_eq
      _ = volume.prod volume := Measure.volume_eq_prod (Pos d) (Pos d)
  have hphase : ∀ᵐ x : Phase d ∂volume,
      DifferentiableAt ℝ U (WithLp.ofLp x).1 :=
    hmp.quasiMeasurePreserving.ae hprod
  filter_upwards [hphase] with x hx
  simpa [Phase.q] using hx

private theorem lionsEnergyNormBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ 0, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  simpa [dist_zero_right] using le_trans hdist (le_max_left R 0)

private theorem lionsEnergyMeasurableGradient {d : ℕ} (U : Pos d → ℝ) :
    Measurable (fun x : Phase d => gradient U x.q) := by
  change Measurable (fun x : Phase d =>
    (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable)

private theorem lionsEnergyLapPSum {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) :
    GKEK.lapP ψ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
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

private theorem lionsEnergyLapPSmooth {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.lapP ψ) := by
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) fun i hi =>
      lionsEnergyMomentumPartialContDiff
        (fun y => GKEK.spacetimeMomentumPartial ψ i y)
        (lionsEnergyMomentumPartialContDiff ψ hψ i) i)
  rw [show GKEK.lapP ψ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial ψ i y) i z from by
        funext z
        exact lionsEnergyLapPSum ψ hψ z]
  exact hsum

private theorem lionsEnergyLapPZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) : GKEK.lapP ψ z = 0 := by
  rw [lionsEnergyLapPSum ψ hψ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply lionsEnergyMomentumPartialZeroOutside
  intro hm
  exact hz ((lionsEnergyMomentumPartialTsupport ψ i) hm)

private theorem lionsEnergyTimePartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hψ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem lionsEnergyTimePartialZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  let f : ℝ → ℝ := fun t => ψ (t, z.2)
  have hline : Continuous (fun t : ℝ => (t, z.2)) :=
    continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpull := tsupport_comp_subset_preimage
      (f := fun t : ℝ => (t, z.2)) ψ hline ht
    exact hz (by simpa [f] using hpull)
  have hfd : fderiv ℝ f z.1 = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change deriv f z.1 = 0
  rw [← fderiv_apply_one_eq_deriv, hfd]
  simp

set_option linter.style.haveILetI false in
private theorem lionsEnergyTestOperatorMemLp {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (κ : Phase d → ℝ)
    (hκ : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsFiniteStripCauchyTest T ψ) :
    MemLp (fun z : ℝ × Phase d =>
      -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z)
      (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI instCauchyEnergyTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    lionsEnergyGibbsFinite hd U ε hε hLip hU0 hConf
  letI instCauchyEnergyStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let K : Set (ℝ × Phase d) := tsupport ψ
  let Kp : Set (Phase d) := Prod.snd '' K
  let P : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z) +
      γ * inner ℝ z.2.p (GKEK.gradP ψ z) - γ * ε * GKEK.lapP ψ z
  let D : ℝ × Phase d → ℝ := fun z =>
    -inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)
  have hK : IsCompact K := hψ.1.2
  have hKp : IsCompact Kp := hK.image continuous_snd
  have hgradPCont : Continuous (GKEK.gradP ψ) :=
    (lionsEnergyGradPSmooth ψ hψ.1.1).continuous
  have hgradQCont : Continuous (GKEK.gradQ ψ) :=
    (lionsEnergyGradQSmooth ψ hψ.1.1).continuous
  have hlapCont : Continuous (GKEK.lapP ψ) :=
    (lionsEnergyLapPSmooth ψ hψ.1.1).continuous
  have hdtCont : Continuous (GKEK.dT ψ) :=
    (lionsEnergyTimePartialContDiff ψ hψ.1.1).continuous
  have hspaceCont : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2) := by
    fun_prop
  have hpCont : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.contDiff_ofLp.snd.comp hspaceCont).continuous
  have hInnerQ : Continuous (fun z : ℝ × Phase d =>
      inner ℝ z.2.p (GKEK.gradQ ψ z)) :=
    continuous_inner.comp (hpCont.prodMk hgradQCont)
  have hInnerP : Continuous (fun z : ℝ × Phase d =>
      inner ℝ z.2.p (GKEK.gradP ψ z)) :=
    continuous_inner.comp (hpCont.prodMk hgradPCont)
  have hPCont : Continuous P := by
    change Continuous (fun z : ℝ × Phase d =>
      -GKEK.dT ψ z + inner ℝ z.2.p (GKEK.gradQ ψ z) +
        γ * inner ℝ z.2.p (GKEK.gradP ψ z) - γ * ε * GKEK.lapP ψ z)
    exact (hdtCont.neg.add hInnerQ).add (continuous_const.mul hInnerP) |>.sub
      (continuous_const.mul hlapCont)
  have hPzero (z : ℝ × Phase d) (hz : z ∉ K) : P z = 0 := by
    simp [P, lionsEnergyTimePartialZeroOutside ψ z hz,
      lionsEnergyGradQZeroOutside ψ z hz, lionsEnergyGradPZeroOutside ψ z hz,
      lionsEnergyLapPZeroOutside ψ hψ.1.1 z hz]
  obtain ⟨CP, hCP, hPboundK⟩ :=
    lionsEnergyNormBoundOnCompact hK P hPCont
  have hPbound (z : ℝ × Phase d) : ‖P z‖ ≤ CP := by
    by_cases hz : z ∈ K
    · exact hPboundK z hz
    · rw [hPzero z hz]
      simpa using hCP
  have hPMem : MemLp P (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hPCont.aestronglyMeasurable CP
      (ae_of_all _ hPbound)
  obtain ⟨CU, hCU, hgradUbound⟩ :=
    lionsEnergyGradientNormBoundOnCompact U hLip hKp
  obtain ⟨CPg, hCPg, hgradPboundK⟩ :=
    lionsEnergyNormBoundOnCompact hK (GKEK.gradP ψ) hgradPCont
  have hgradPbound (z : ℝ × Phase d) : ‖GKEK.gradP ψ z‖ ≤ CPg := by
    by_cases hz : z ∈ K
    · exact hgradPboundK z hz
    · rw [lionsEnergyGradPZeroOutside ψ z hz]
      simpa using hCPg
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsEnergyGibbsLeVolume U ε hε hU0
  have hdiffPhase : ∀ᵐ x : Phase d ∂volume,
      DifferentiableAt ℝ U x.q := lionsEnergyPotentialDifferentiableAe U hLip
  have hdiffGibbs : ∀ᵐ x : Phase d ∂GKEK.gibbs U ε,
      DifferentiableAt ℝ U x.q :=
    hdiffPhase.filter_mono (ae_mono hGibbsLe)
  have hdiffμ : ∀ᵐ z : ℝ × Phase d ∂μ,
      DifferentiableAt ℝ U z.2.q := by
    have hDiffSetMeas : MeasurableSet
        {z : ℝ × Phase d | DifferentiableAt ℝ U z.2.q} := by
      exact (measurableSet_of_differentiableAt ℝ U).preimage
        ((WithLp.continuous_fst 2 (Pos d) (Pos d)).comp continuous_snd).measurable
    have hprod : ∀ᵐ z : ℝ × Phase d
        ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
          DifferentiableAt ℝ U z.2.q := by
      rw [Measure.ae_prod_iff_ae_ae hDiffSetMeas]
      exact Filter.Eventually.of_forall fun _ => hdiffGibbs
    simpa [μ] using hprod
  have hDmeas : Measurable D := by
    dsimp [D]
    exact (((lionsEnergyMeasurableGradient U).comp measurable_snd).inner
      hgradPCont.measurable).neg
  have hDbound (z : ℝ × Phase d)
      (hdiff : DifferentiableAt ℝ U z.2.q) : ‖D z‖ ≤ CU * CPg := by
    by_cases hz : z ∈ K
    · have hU := hgradUbound z.2 ⟨z, hz, rfl⟩ hdiff
      calc
        ‖D z‖ = ‖inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)‖ := by simp [D]
        _ ≤ ‖gradient U z.2.q‖ * ‖GKEK.gradP ψ z‖ := norm_inner_le_norm _ _
        _ ≤ CU * CPg := mul_le_mul hU (hgradPbound z) (norm_nonneg _) hCU
    · rw [show D z = 0 by simp [D, lionsEnergyGradPZeroOutside ψ z hz]]
      simpa using mul_nonneg hCU hCPg
  have hDMem : MemLp D (⊤ : ℝ≥0∞) μ :=
    MemLp.of_bound hDmeas.aestronglyMeasurable (CU * CPg)
      (by filter_upwards [hdiffμ] with z hdiff; exact hDbound z hdiff)
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hψμ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
    hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
  have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ := hψμ.mono_exponent (by norm_num)
  have hκψ2 : MemLp (fun z : ℝ × Phase d => κ z.2 * ψ z)
      (2 : ℝ≥0∞) μ := hκμ.mul hψ2
  have hPD2 : MemLp (fun z : ℝ × Phase d => P z + D z)
      (2 : ℝ≥0∞) μ := (hPMem.add hDMem).mono_exponent (by norm_num)
  have hEq : (fun z : ℝ × Phase d =>
      -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z) =
      fun z => P z + D z + κ z.2 * ψ z := by
    funext z
    simp [P, D, GKEK.adjOp, inner_sub_left, inner_smul_left]
    ring
  rw [hEq]
  change MemLp ((fun z : ℝ × Phase d => P z + D z) +
    (fun z : ℝ × Phase d => κ z.2 * ψ z)) (2 : ℝ≥0∞) μ
  exact hPD2.add hκψ2

set_option linter.style.haveILetI false in
private theorem lionsEnergyAbsorbedWeakForm {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (_hγ : 0 < γ)
    (hε : 0 < ε) (_hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    MemLp (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2)
        (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.LionsWeakFormR U γ ε T f
        (fun z : ℝ × Phase d => g z - κ z.2 * u z.1 z.2) u := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  letI instCauchyEnergyTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    lionsEnergyGibbsFinite hd U ε hε hLip hU0 hConf
  letI instCauchyEnergyStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsEnergyGibbsLeVolume U ε hε hU0
  have hνeq : ν = volume.restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [ν]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hfvol : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hfgibbs : MemLp f (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfvol.mono_measure hGibbsLe
  have hf2 : MemLp f (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfgibbs.mono_exponent (by norm_num)
  have hgν : MemLp g (⊤ : ℝ≥0∞) ν := by
    rw [hνeq]
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.1
  have hgμ : MemLp g (⊤ : ℝ≥0∞) μ := hgν.mono_measure hμν
  have hg2 : MemLp g (2 : ℝ≥0∞) μ := hgμ.mono_exponent (by norm_num)
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hu2 : MemLp (Function.uncurry u) (2 : ℝ≥0∞) μ := hgraph.choose_spec.1
  have hκu2 : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (2 : ℝ≥0∞) μ := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u)
      (2 : ℝ≥0∞) μ
    exact hκμ.mul hu2
  have hr2 : MemLp r (2 : ℝ≥0∞) μ := by
    change MemLp (g - fun z : ℝ × Phase d => κ z.2 * u z.1 z.2)
      (2 : ℝ≥0∞) μ
    exact hg2.sub hκu2
  refine ⟨?_, ?_⟩
  · simpa [μ, r] using hr2
  · intro ψ hψ
    have hK : IsCompact (tsupport ψ) := hψ.1.2
    let A : ℝ × Phase d → ℝ := fun z =>
      -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z
    let Kψ : ℝ × Phase d → ℝ := fun z => κ z.2 * ψ z
    have hfull := lionsEnergyTestOperatorMemLp hd U γ ε T hε hLip hU0 hConf
      κ hdata.2.2.1 ψ hψ
    have hψμ : MemLp ψ (⊤ : ℝ≥0∞) μ :=
      hψ.1.1.continuous.memLp_of_hasCompactSupport hψ.1.2
    have hψ2 : MemLp ψ (2 : ℝ≥0∞) μ := hψμ.mono_exponent (by norm_num)
    have hκψ2 : MemLp Kψ (2 : ℝ≥0∞) μ := by
      change MemLp ((fun z : ℝ × Phase d => κ z.2) * ψ)
        (2 : ℝ≥0∞) μ
      exact hκμ.mul hψ2
    have hA2 : MemLp A (2 : ℝ≥0∞) μ := by
      have hA2' : MemLp ((fun z : ℝ × Phase d =>
          -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z) - Kψ)
          (2 : ℝ≥0∞) μ := by
        simpa [μ] using hfull.sub hκψ2
      have hAeq : ((fun z : ℝ × Phase d =>
          -GKEK.dT ψ z - GKEK.adjOp U γ ε ψ z + κ z.2 * ψ z) - Kψ) = A := by
        funext z
        simp [A, Kψ]
      rw [hAeq] at hA2'
      exact hA2'
    have hUA : Integrable (fun z : ℝ × Phase d =>
        Function.uncurry u z * A z) μ := hu2.integrable_mul hA2
    have hUK : Integrable (fun z : ℝ × Phase d =>
        Function.uncurry u z * Kψ z) μ := hu2.integrable_mul hκψ2
    have hgψ : Integrable (fun z : ℝ × Phase d => g z * ψ z) μ :=
      hg2.integrable_mul hψ2
    have hrψ : Integrable (fun z : ℝ × Phase d => r z * ψ z) μ :=
      hr2.integrable_mul hψ2
    let χ : Phase d → ℝ := fun x => ψ (0, x)
    have hχsmooth : ContDiff ℝ ∞ χ := hψ.1.1.comp (by fun_prop)
    have hχsupport : tsupport χ ⊆ Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull : x ∈ (fun x : Phase d => (0, x)) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ (by fun_prop) hx
      exact ⟨(0, x), hpull, rfl⟩
    have hχcompact : IsCompact (tsupport χ) :=
      (hK.image continuous_snd).of_isClosed_subset
        (isClosed_tsupport (f := χ)) hχsupport
    have hχInf : MemLp χ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
      hχsmooth.continuous.memLp_of_hasCompactSupport hχcompact
    have hχ2 : MemLp χ (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
      hχInf.mono_exponent (by norm_num)
    have hfχ : Integrable (fun x : Phase d => f x * χ x) (GKEK.gibbs U ε) :=
      hf2.integrable_mul hχ2
    have hUAiter :
        (∫ t in Ioo 0 T, ∫ x, u t x * A (t, x) ∂GKEK.gibbs U ε ∂volume) =
          ∫ z, Function.uncurry u z * A z ∂μ := by
      symm
      simpa [μ, A, Function.uncurry] using integral_prod
        (fun z : ℝ × Phase d => Function.uncurry u z * A z) hUA
    have hUKiter :
        (∫ t in Ioo 0 T, ∫ x, u t x * Kψ (t, x) ∂GKEK.gibbs U ε ∂volume) =
          ∫ z, Function.uncurry u z * Kψ z ∂μ := by
      symm
      simpa [μ, Kψ, Function.uncurry] using integral_prod
        (fun z : ℝ × Phase d => Function.uncurry u z * Kψ z) hUK
    have hgψiter :
        (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) = ∫ z, g z * ψ z ∂μ := by
      symm
      simpa [μ] using integral_prod
        (fun z : ℝ × Phase d => g z * ψ z) hgψ
    have hrψiter :
        (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) = ∫ z, r z * ψ z ∂μ := by
      symm
      simpa [μ] using integral_prod
        (fun z : ℝ × Phase d => r z * ψ z) hrψ
    have hrawIter :
        (∫ t in Ioo 0 T, ∫ x,
          u t x * (A (t, x) + Kψ (t, x))
            ∂GKEK.gibbs U ε ∂volume) =
          ∫ z, (Function.uncurry u z * A z + Function.uncurry u z * Kψ z) ∂μ := by
      have hprod := integral_prod
        (fun z : ℝ × Phase d =>
          Function.uncurry u z * A z + Function.uncurry u z * Kψ z)
        (hUA.add hUK)
      simpa [μ, A, Kψ, Function.uncurry, mul_add] using hprod.symm
    have hraw :
        (∫ t in Ioo 0 T, ∫ x,
          u t x * (A (t, x) + Kψ (t, x))
            ∂GKEK.gibbs U ε ∂volume) =
        (∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, f x * χ x ∂GKEK.gibbs U ε := by
      simpa [GKEK.LionsWeakForm, GKEK.KineticCauchyWeakForm,
        GKEK.gibbsAdjointTestOperator, GKEK.adjOp, A, Kψ, χ] using hweak ψ hψ
    have hweakProd :
        (∫ z, (Function.uncurry u z * A z +
          Function.uncurry u z * Kψ z) ∂μ) =
          (∫ z, g z * ψ z ∂μ) + ∫ x, f x * χ x ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ t in Ioo 0 T, ∫ x,
            u t x * (A (t, x) + Kψ (t, x))
              ∂GKEK.gibbs U ε ∂volume := hrawIter.symm
        _ = _ := hraw
        _ = _ := by rw [hgψiter]
    have hrProd :
        (∫ z, r z * ψ z ∂μ) =
          (∫ z, g z * ψ z ∂μ) -
            ∫ z, Function.uncurry u z * Kψ z ∂μ := by
      calc
        _ = ∫ z, (g z * ψ z - Function.uncurry u z * Kψ z) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp [r, Kψ, Function.uncurry]
          ring
        _ = _ := integral_sub hgψ hUK
    have htargetProd :
        (∫ z, Function.uncurry u z * A z ∂μ) =
          (∫ z, r z * ψ z ∂μ) + ∫ x, f x * χ x ∂GKEK.gibbs U ε := by
      calc
        _ = (∫ z, (Function.uncurry u z * A z +
            Function.uncurry u z * Kψ z) ∂μ) -
              ∫ z, Function.uncurry u z * Kψ z ∂μ := by
          rw [integral_add hUA hUK]
          ring
        _ = ((∫ z, g z * ψ z ∂μ) +
            ∫ x, f x * χ x ∂GKEK.gibbs U ε) -
              ∫ z, Function.uncurry u z * Kψ z ∂μ := by rw [hweakProd]
        _ = (∫ z, r z * ψ z ∂μ) +
            ∫ x, f x * χ x ∂GKEK.gibbs U ε := by
          linarith [hrProd]
    have htargetIter :
        (∫ t in Ioo 0 T, ∫ x, u t x * A (t, x)
          ∂GKEK.gibbs U ε ∂volume) =
          (∫ t in Ioo 0 T, ∫ x, r (t, x) * ψ (t, x)
            ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
      rw [hUAiter, htargetProd, hrψiter]
    simpa [GKEK.LionsWeakFormR, GKEK.KineticCauchyWeakForm,
      GKEK.gibbsAdjointTestOperator, GKEK.adjOp, A, r] using htargetIter

set_option linter.style.haveILetI false in
/-- The almost-everywhere Cauchy energy identity: the almost-everywhere Lions energy identity. -/
theorem lionsEnergyIdentity {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∃ G : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
        (Function.uncurry u) G ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t,
              (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
          (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t,
              ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  let β : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x ^ 2
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI instCauchyEnergyTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    lionsEnergyGibbsFinite hd U ε hε hLip hU0 hConf
  letI instCauchyEnergyStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsEnergyGibbsLeVolume U ε hε hU0
  have hνeq :
      (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
        volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hμν :
      μ ≤ (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) := by
    dsimp [μ]
    exact Measure.prod_mono le_rfl hGibbsLe
  have hfvol : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hfgibbs : MemLp f (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfvol.mono_measure hGibbsLe
  have hf2 : MemLp f (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hfgibbs.mono_exponent (by norm_num)
  have hgν : MemLp g (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))) := by
    rw [hνeq]
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.1
  have hg2 : MemLp g (2 : ℝ≥0∞) μ :=
    (hgν.mono_measure hμν).mono_exponent (by norm_num)
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  have hu2 : MemLp (Function.uncurry u) (2 : ℝ≥0∞) μ := by
    simpa [μ] using hgraph.choose_spec.1
  have hAbs := lionsEnergyAbsorbedWeakForm hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hgraph hweak
  have hr2 : MemLp r (2 : ℝ≥0∞) μ := by
    simpa [μ, r] using hAbs.1
  have hweakR : GKEK.LionsWeakFormR U γ ε T f r u := by
    simpa [r] using hAbs.2
  have hβsmooth : ContDiff ℝ 2 β := by
    dsimp [β]
    fun_prop
  have hβ0 : β 0 = 0 := by simp [β]
  have hβ'0 : deriv β 0 = 0 := by simp [β]
  have hβderiv : ∀ x, deriv β x = x := by
    intro x
    simp [β]
  have hβsecond : ∀ x, deriv (deriv β) x = 1 := by
    intro x
    simp [β]
  have hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1 := by
    intro x
    rw [hβsecond x]
    norm_num
  rcases lionsChainLemma hd U γ ε T hγ hε hT hLip hU0 hConf u r f hf2 hr2
      hgraph hweakR β hβsmooth hβ0 hβ'0 hβ'' with
    ⟨G, hG, hGmem, _hInts, hChain⟩
  refine ⟨G, hG, ?_⟩
  filter_upwards [hChain, ae_restrict_mem measurableSet_Ioo] with t htChain ht
  let J : Set ℝ := Ioo 0 t
  let μt : Measure (ℝ × Phase d) :=
    (volume.restrict J).prod (GKEK.gibbs U ε)
  have hJsub : J ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, lt_trans hs.2 ht.2⟩
  have htimeSub : volume.restrict J ≤ volume.restrict (Ioo 0 T) :=
    Measure.restrict_mono_set volume hJsub
  have hμtSub : μt ≤ μ := by
    dsimp [μt, μ]
    exact Measure.prod_mono htimeSub le_rfl
  have hκu2 : MemLp (fun z : ℝ × Phase d => κ z.2 * Function.uncurry u z)
      (2 : ℝ≥0∞) μ := by
    change MemLp ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u)
      (2 : ℝ≥0∞) μ
    exact hκμ.mul hu2
  have hGnorm : MemLp (fun z : ℝ × Phase d => ‖G z‖)
      (2 : ℝ≥0∞) μ := hGmem.norm
  have hGsq : Integrable (fun z : ℝ × Phase d => ‖G z‖ ^ 2) μ := by
    have hmul := hGnorm.integrable_mul hGnorm
    have heq : (fun z : ℝ × Phase d => ‖G z‖ ^ 2) =
        fun z => ‖G z‖ * ‖G z‖ := by
      funext z
      ring
    rw [heq]
    exact hmul
  have hKsq : Integrable
      (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2) μ := by
    have hmul := hu2.integrable_mul hκu2
    have heq : (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2) =
        fun z => Function.uncurry u z * (κ z.2 * Function.uncurry u z) := by
      funext z
      ring
    rw [heq]
    exact hmul
  have hUr : Integrable (fun z : ℝ × Phase d => Function.uncurry u z * r z) μ :=
    hu2.integrable_mul hr2
  have hGu : Integrable (fun z : ℝ × Phase d => g z * Function.uncurry u z) μ :=
    hg2.integrable_mul hu2
  let Fg : ℝ × Phase d → ℝ := fun z => ‖G z‖ ^ 2
  let Fκ : ℝ × Phase d → ℝ :=
    fun z => κ z.2 * (Function.uncurry u z) ^ 2
  let Fur : ℝ × Phase d → ℝ := fun z => Function.uncurry u z * r z
  let Fgu : ℝ × Phase d → ℝ := fun z => g z * Function.uncurry u z
  have hFgPrefix : Integrable Fg μt := by
    change Integrable (fun z : ℝ × Phase d => ‖G z‖ ^ 2) μt
    exact hGsq.mono_measure hμtSub
  have hFκPrefix : Integrable Fκ μt := by
    change Integrable
      (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2) μt
    exact hKsq.mono_measure hμtSub
  have hFurPrefix : Integrable Fur μt := by
    change Integrable (fun z : ℝ × Phase d => Function.uncurry u z * r z) μt
    exact hUr.mono_measure hμtSub
  have hFguPrefix : Integrable Fgu μt := by
    change Integrable (fun z : ℝ × Phase d => g z * Function.uncurry u z) μt
    exact hGu.mono_measure hμtSub
  have hsourcePrefix :
      (∫ z, Fκ z ∂μt) + ∫ z, Fur z ∂μt = ∫ z, Fgu z ∂μt := by
    calc
      _ = ∫ z, (Fκ z + Fur z) ∂μt :=
        (integral_add hFκPrefix hFurPrefix).symm
      _ = ∫ z, Fgu z ∂μt := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [Fκ, Fur, Fgu, r, Function.uncurry]
        ring
  let ha : ℝ := γ * ε
  have hFsumPrefix : Integrable (fun z : ℝ × Phase d => ha * Fg z + Fκ z) μt :=
    (hFgPrefix.const_mul ha).add hFκPrefix
  have hinnerDiss :
      (∫ s in J, (ha * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
          ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume) =
        ha * ∫ s in J, ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume +
          ∫ s in J, ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε ∂volume := by
    have hslice :
        ∀ᵐ s ∂volume.restrict J,
          ∫ x, ha * Fg (s, x) + Fκ (s, x) ∂GKEK.gibbs U ε =
            ha * ∫ x, Fg (s, x) ∂GKEK.gibbs U ε +
              ∫ x, Fκ (s, x) ∂GKEK.gibbs U ε := by
      filter_upwards [hFgPrefix.prod_right_ae, hFκPrefix.prod_right_ae]
        with s hGs hKs
      rw [integral_add (hGs.const_mul ha) hKs]
      simp only [integral_const_mul]
    have hslice' :
        ∀ᵐ s ∂volume.restrict J,
          ha * ∫ x, Fg (s, x) ∂GKEK.gibbs U ε +
              ∫ x, Fκ (s, x) ∂GKEK.gibbs U ε =
            ∫ x, ha * Fg (s, x) + Fκ (s, x) ∂GKEK.gibbs U ε :=
      hslice.mono fun _ hs => hs.symm
    calc
      _ = ∫ s in J, ∫ x, ha * Fg (s, x) + Fκ (s, x)
            ∂GKEK.gibbs U ε ∂volume := integral_congr_ae hslice'
      _ = ∫ z, (ha * Fg z + Fκ z) ∂μt :=
        (integral_prod _ hFsumPrefix).symm
      _ = ha * ∫ z, Fg z ∂μt + ∫ z, Fκ z ∂μt := by
        rw [integral_add (hFgPrefix.const_mul ha) hFκPrefix, integral_const_mul]
      _ = _ := by
        rw [integral_prod Fg hFgPrefix, integral_prod Fκ hFκPrefix]
        rfl
  have hsourceIter :
      (∫ s in J, ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε ∂volume) +
          ∫ s in J, ∫ x, u s x * r (s, x) ∂GKEK.gibbs U ε ∂volume =
        ∫ s in J, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
    have hκiter :
        (∫ z, Fκ z ∂μt) =
          ∫ s in J, ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε ∂volume := by
      simpa [μt, J, Fκ, Function.uncurry] using integral_prod Fκ hFκPrefix
    have huriter :
        (∫ z, Fur z ∂μt) =
          ∫ s in J, ∫ x, u s x * r (s, x) ∂GKEK.gibbs U ε ∂volume := by
      simpa [μt, J, Fur, Function.uncurry] using integral_prod Fur hFurPrefix
    have hguIter :
        (∫ z, Fgu z ∂μt) =
          ∫ s in J, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
      simpa [μt, J, Fgu, Function.uncurry, mul_comm] using integral_prod Fgu hFguPrefix
    calc
      _ = (∫ z, Fκ z ∂μt) + ∫ z, Fur z ∂μt := by rw [← hκiter, ← huriter]
      _ = ∫ z, Fgu z ∂μt := hsourcePrefix
      _ = _ := hguIter
  have hβu :
      (∫ x, β (u t x) ∂GKEK.gibbs U ε) =
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε := by
    simp only [β]
    rw [integral_const_mul]
  have hβf :
      (∫ x, β (f x) ∂GKEK.gibbs U ε) =
        (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε := by
    simp only [β]
    rw [integral_const_mul]
  have hchainEnergy :
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
          γ * ε * ∫ s in J, ∫ x, ‖G (s, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume =
        (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in J, ∫ x, u s x * r (s, x) ∂GKEK.gibbs U ε ∂volume := by
    calc
      _ = (∫ x, β (u t x) ∂GKEK.gibbs U ε) +
            γ * ε * ∫ s in J, ∫ x, deriv (deriv β) (u s x) *
              ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
        rw [← hβu]
        simp_rw [hβsecond]
        simp
      _ = (∫ x, β (f x) ∂GKEK.gibbs U ε) +
            ∫ s in J, ∫ x, deriv β (u s x) * r (s, x)
              ∂GKEK.gibbs U ε ∂volume := htChain
      _ = _ := by
        rw [hβf]
        simp_rw [hβderiv]
  have htarget := hchainEnergy
  have htarget' :
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in J,
            (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
        (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in J, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
    have hinnerDiss' := by simpa [ha] using hinnerDiss
    linarith [hchainEnergy, hinnerDiss', hsourceIter]
  simpa [J] using htarget'

end GKEK.Internal.Cauchy

end
