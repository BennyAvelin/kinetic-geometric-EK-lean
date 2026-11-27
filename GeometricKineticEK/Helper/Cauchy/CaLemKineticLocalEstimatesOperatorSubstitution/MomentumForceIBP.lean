/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# Momentum force integration by parts for local kinetic estimates
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem phaseQ_isOpenMap (d : ℕ) :
    IsOpenMap (Phase.q : Phase d → Pos d) := by
  change IsOpenMap
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact IsOpenMap.comp isOpenMap_fst
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).isOpenMap

private theorem phaseQ_continuous (d : ℕ) :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous
    (Prod.fst ∘ (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)))
  exact continuous_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (Pos d) (Pos d)).continuous

private theorem configurationProjection_open {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) :
    IsOpen (Phase.q '' (Prod.snd '' D)) := by
  exact phaseQ_isOpenMap d (Prod.snd '' D) (isOpenMap_snd _ hD)

private theorem measurable_gradient {d : ℕ} (U : Pos d → ℝ) :
    Measurable (gradient U) := by
  change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)
private theorem spacetimeQ_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
  change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
    (WithLp.ofLp z.2).1)
  exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)

private theorem spacetimeMomentumPartial_contDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) :=
    (spacetimeQ_contDiff.comp (by fun_prop))
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have ht : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by
    fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem spacetimeMomentumPartial_zero_outside {d : ℕ}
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
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem spacetimeMomentumPartial_tsupport_subset {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := spacetimeMomentumPartial_zero_outside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

private theorem spacetimeMomentumPartial_hasCompactSupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : HasCompactSupport ψ) (i : Fin d) :
    HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (by simpa [HasCompactSupport] using hψ)
  exact (subset_tsupport _).trans (spacetimeMomentumPartial_tsupport_subset ψ i)

private theorem integral_mul_bound_L2 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  let f₂ : α →₂[μ] ℝ := hf.toLp f
  let g₂ : α →₂[μ] ℝ := hg.toLp g
  have hrep : (∫ x, f x * g x ∂μ) = inner ℝ f₂ g₂ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp only [f₂, g₂, hfx, hgx, Real.inner_apply]
  rw [hrep, ← Real.norm_eq_abs]
  calc
    ‖inner ℝ f₂ g₂‖ ≤ ‖f₂‖ * ‖g₂‖ := norm_inner_le_norm _ _
    _ = (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
      simp [f₂, g₂, Lp.norm_toLp]
set_option linter.style.haveILetI false in
private theorem gradientCoord_smoothApproxOn_compact {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (i : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : Pos d → ℝ, HasCompactSupport a ∧ ContDiff ℝ ∞ a ∧
      MemLp (fun q => gradient U q i) 2
        ((volume.restrict K).map (fun z : ℝ × Phase d => z.2.q)) ∧
      eLpNorm (fun q => gradient U q i - a q) 2
        ((volume.restrict K).map (fun z : ℝ × Phase d => z.2.q)) ≤ ENNReal.ofReal δ := by
  let qfun : ℝ × Phase d → Pos d := fun z => z.2.q
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  let ν : Measure (Pos d) := μK.map qfun
  have hEopen : IsOpen (Phase.q '' (Prod.snd '' D)) := configurationProjection_open D hD
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hQcompact : IsCompact Q := by
    exact (hK.image continuous_snd).image (phaseQ_continuous d)
  have hQE : Q ⊆ Phase.q '' (Prod.snd '' D) := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hzK, rfl⟩
    exact ⟨z.2, ⟨z, hKD hzK, rfl⟩, rfl⟩
  obtain ⟨Cgrad, hgrad⟩ := exists_norm_gradient_le_on_compact
    U (Phase.q '' (Prod.snd '' D)) Q hEopen hQcompact hQE hLip
  have hμKfinite : μK Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μK] using hK.measure_lt_top
  letI kineticSubstitutionFiniteCompactSource : IsFiniteMeasure μK := ⟨hμKfinite⟩
  letI kineticSubstitutionFiniteQSource : IsFiniteMeasure ν :=
    Measure.isFiniteMeasure_map μK qfun
  letI kineticSubstitutionFiniteQCompacts : IsFiniteMeasureOnCompacts ν :=
    ⟨fun C hC => (measure_mono (subset_univ C)).trans_lt
      kineticSubstitutionFiniteQSource.measure_univ_lt_top⟩
  have hqcont : Continuous qfun := by
    exact (phaseQ_continuous d).comp continuous_snd
  have hqmeas : Measurable qfun := hqcont.measurable
  have hcoordMeas : Measurable (fun q : Pos d => gradient U q i) := by
    let evi : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := (evi.continuous.measurable).comp (measurable_gradient U)
    have hEq : (fun q : Pos d => gradient U q i) =
        fun q => evi (gradient U q) := by
      funext q
      simp [evi, EuclideanSpace.proj, PiLp.proj_apply]
    rw [hEq]
    exact h
  have hnormMeas : Measurable (fun q : Pos d => ‖gradient U q i‖) :=
    (continuous_norm.measurable.comp hcoordMeas)
  have hcoordBound : ∀ᵐ q ∂ν, ‖gradient U q i‖ ≤ (Cgrad : ℝ) := by
    rw [MeasureTheory.ae_map_iff hqmeas.aemeasurable
      (measurableSet_le hnormMeas measurable_const)]
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hqK : qfun z ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    calc
      ‖gradient U (qfun z) i‖ ≤ ‖gradient U (qfun z)‖ := by
        exact PiLp.norm_apply_le _ _
      _ ≤ Cgrad := hgrad (qfun z) hqK
  have hcoordTop : MemLp (fun q : Pos d => gradient U q i) ⊤ ν :=
    memLp_top_of_bound hcoordMeas.aestronglyMeasurable (Cgrad : ℝ) hcoordBound
  have hcoord2 : MemLp (fun q : Pos d => gradient U q i) 2 ν :=
    hcoordTop.mono_exponent (by norm_num)
  obtain ⟨a, haCompact, haSmooth, haApprox⟩ :=
    hcoord2.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hδ
  refine ⟨a, haCompact, haSmooth, hcoord2, ?_⟩
  change eLpNorm (fun q => gradient U q i - a q) 2 ν ≤ ENNReal.ofReal δ
  exact haApprox
private theorem weakMomentumGradientSpacetime_smoothQMultiplier
    {d : ℕ} {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupp : tsupport ψ ⊆ D) (a : Pos d → ℝ)
    (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ∫ z in D, u z * a z.2.q * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
      -∫ z in D, G z i * (a z.2.q * ψ z) ∂volume := by
  let χ : ℝ × Phase d → ℝ := fun z => a z.2.q
  let θ : ℝ × Phase d → ℝ := fun z => χ z * ψ z
  have hχ : ContDiff ℝ ∞ χ := ha.comp spacetimeQ_contDiff
  have hθsmooth : ContDiff ℝ ∞ θ := hχ.mul hψ.1
  have hθcompact : HasCompactSupport θ := hψ.2.mul_left
  have hθ : GKEK.IsSmoothCompactTimePhaseTest θ := ⟨hθsmooth, hθcompact⟩
  have hθsupp : tsupport θ ⊆ D := tsupport_mul_subset_right.trans hψsupp
  have hpartial (z : ℝ × Phase d) :
      GKEK.spacetimeMomentumPartial θ i z =
        a z.2.q * GKEK.spacetimeMomentumPartial ψ i z := by
    let σ : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
    have hslice : (fun p : Pos d => θ (σ p)) =
        fun p => a z.2.q * ψ (σ p) := by
      funext p
      simp [θ, χ, σ, Phase.mk, Phase.q]
    have hσ : ContDiff ℝ ∞ σ := by
      have hp : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
        contDiff_const.prodMk contDiff_id
      have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
        change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
        exact WithLp.contDiff_toLp.comp hp
      exact contDiff_const.prodMk hphase
    have hψslice : DifferentiableAt ℝ (ψ ∘ σ) z.2.p :=
      ((hψ.1.comp hσ).differentiable (by norm_num)) z.2.p
    change fderiv ℝ (fun p : Pos d => θ (σ p)) z.2.p
      (EuclideanSpace.single i 1) = _
    rw [hslice]
    change fderiv ℝ (fun p : Pos d => a z.2.q * (ψ ∘ σ) p) z.2.p
      (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul hψslice]
    rfl
  have hweak := hG.2.2.2.2 θ hθ hθsupp i
  calc
    ∫ z in D, u z * a z.2.q * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial θ i z ∂volume := by
      apply setIntegral_congr_fun hG.1.measurableSet
      intro z hz
      change u z * a z.2.q * GKEK.spacetimeMomentumPartial ψ i z =
        u z * GKEK.spacetimeMomentumPartial θ i z
      calc
        u z * a z.2.q * GKEK.spacetimeMomentumPartial ψ i z =
            u z * (a z.2.q * GKEK.spacetimeMomentumPartial ψ i z) := by ring
        _ = u z * GKEK.spacetimeMomentumPartial θ i z := by rw [← hpartial z]
    _ = -∫ z in D, G z i * θ z ∂volume := hweak
    _ = -∫ z in D, G z i * (a z.2.q * ψ z) ∂volume := by
      exact congrArg Neg.neg
        (setIntegral_congr_fun hG.1.measurableSet (fun z _ => rfl))
private theorem spacetimeMomentumPartial_eq_gradP {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp
set_option linter.style.haveILetI false in
private theorem weakMomentumGradientSpacetime_gradientPotentialIBP_component
    {d : ℕ} {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d} (U : Pos d → ℝ)
    (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) (hψsupp : tsupport ψ ⊆ D)
    (i : Fin d) :
    ∫ z in D, u z * gradient U z.2.q i * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
      -∫ z in D, G z i * (gradient U z.2.q i * ψ z) ∂volume := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hKcompact : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKD : K ⊆ D := hψsupp
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  let qfun : ℝ × Phase d → Pos d := fun z => z.2.q
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hμKfinite : μK Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μK] using hKcompact.measure_lt_top
  letI kineticSubstitutionComponentFiniteK : IsFiniteMeasure μK := ⟨hμKfinite⟩
  have hpartialCont : ContDiff ℝ ∞
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    spacetimeMomentumPartial_contDiff ψ hψ.1 i
  have hpartialCompact : HasCompactSupport
      (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    spacetimeMomentumPartial_hasCompactSupport ψ hψ.2 i
  have hpartialMem : MemLp (fun z => GKEK.spacetimeMomentumPartial ψ i z)
      ⊤ μK := by
    have hglobal : MemLp (fun z => GKEK.spacetimeMomentumPartial ψ i z)
        ⊤ volume := hpartialCont.continuous.memLp_of_hasCompactSupport hpartialCompact
    exact hglobal.restrict K
  have huK : MemLp u 2 μK := by
    simpa [μK] using hG.2.2.1 K hKcompact hKD
  let F : ℝ × Phase d → ℝ := fun z => u z *
    GKEK.spacetimeMomentumPartial ψ i z
  have hFmem : MemLp F 2 μK := by
    have h : MemLp
        (fun z => GKEK.spacetimeMomentumPartial ψ i z * u z) 2 μK :=
      hpartialMem.mul huK
    simpa [F, mul_comm] using h
  have hGlocal : MemLp G 2 μK := by
    simpa [μK] using hG.2.2.2.1 K hKcompact hKD
  have hGcoord : MemLp (fun z => G z i) 2 μK := by
    let coordL : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := hGlocal.continuousLinearMap_comp coordL
    simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hψmem : MemLp ψ ⊤ μK := by
    have hglobal : MemLp ψ ⊤ volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
    exact hglobal.restrict K
  let H : ℝ × Phase d → ℝ := fun z => G z i * ψ z
  have hHmem : MemLp H 2 μK := by
    have h : MemLp (fun z => ψ z * G z i) 2 μK := hψmem.mul hGcoord
    simpa [H, mul_comm] using h
  have hψzero : ∀ z, z ∉ K → ψ z = 0 := by
    intro z hz
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hpartialzero : ∀ z, z ∉ K →
      GKEK.spacetimeMomentumPartial ψ i z = 0 := by
    intro z hz
    exact spacetimeMomentumPartial_zero_outside ψ z i (by simpa [K] using hz)
  have hsetIntegral (f : ℝ × Phase d → ℝ)
      (hf : ∀ z, z ∉ K → f z = 0) :
      ∫ z in D, f z ∂volume = ∫ z in K, f z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD
    intro z hz
    exact hf z hz.2
  have hCoeffSmooth (δ : ℝ) (hδ : 0 < δ) :
      ∃ a : Pos d → ℝ, HasCompactSupport a ∧ ContDiff ℝ ∞ a ∧
        MemLp (fun q => gradient U q i) 2
          ((volume.restrict K).map qfun) ∧
        eLpNorm (fun q => gradient U q i - a q) 2
          ((volume.restrict K).map qfun) ≤ ENNReal.ofReal δ := by
    exact gradientCoord_smoothApproxOn_compact D hD U hLip K hKcompact hKD i hδ
  have hExactForEveryEpsilon : ∀ δ : ℝ, 0 < δ →
      |(∫ z in K, gradient U z.2.q i * F z ∂volume) +
        (∫ z in K, gradient U z.2.q i * H z ∂volume)| ≤
          δ * ((eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal) := by
    intro δ hδ
    obtain ⟨a, haCompact, haSmooth, hcoeff2, happrox⟩ := hCoeffSmooth δ hδ
    let ν : Measure (Pos d) := μK.map qfun
    have hqcont : Continuous qfun := (phaseQ_continuous d).comp continuous_snd
    have hMap : MeasurePreserving qfun μK ν := ⟨hqcont.measurable, rfl⟩
    let coeff : Pos d → ℝ := fun q => gradient U q i
    have hcoeffDiff : MemLp (fun q => coeff q - a q) 2 ν := by
      have ha2 : MemLp a 2 ν :=
        haSmooth.continuous.memLp_of_hasCompactSupport haCompact
      exact hcoeff2.sub ha2
    have hdiffPull : MemLp (fun z => coeff (qfun z) - a (qfun z)) 2 μK := by
      exact hcoeffDiff.comp_measurePreserving hMap
    have hnormPull : eLpNorm (fun z => coeff (qfun z) - a (qfun z)) 2 μK =
        eLpNorm (fun q => coeff q - a q) 2 ν := by
      simpa only [Function.comp_def] using
        (eLpNorm_comp_measurePreserving hcoeffDiff.aestronglyMeasurable hMap)
    have hdiffNorm :
        (eLpNorm (fun z => coeff (qfun z) - a (qfun z)) 2 μK).toReal ≤ δ := by
      rw [hnormPull]
      calc
        (eLpNorm (fun q => coeff q - a q) 2 ν).toReal ≤
            (ENNReal.ofReal δ).toReal :=
          ENNReal.toReal_mono (ENNReal.ofReal_ne_top) happrox
        _ = δ := ENNReal.toReal_ofReal hδ.le
    let Fa : ℝ × Phase d → ℝ := fun z => a (qfun z) * F z
    let Ha : ℝ × Phase d → ℝ := fun z => a (qfun z) * H z
    let Fe : ℝ × Phase d → ℝ := fun z => (coeff (qfun z) - a (qfun z)) * F z
    let He : ℝ × Phase d → ℝ := fun z => (coeff (qfun z) - a (qfun z)) * H z
    have hdiffFmem : MemLp Fe 1 μK := by
      have h : MemLp
          (fun z => (coeff (qfun z) - a (qfun z)) * F z) 1 μK :=
        hdiffPull.mul hFmem
      simpa [Fe] using h
    have hdiffHmem : MemLp He 1 μK := by
      have h : MemLp
          (fun z => (coeff (qfun z) - a (qfun z)) * H z) 1 μK :=
        hdiffPull.mul hHmem
      simpa [He] using h
    have hdiffFint : Integrable Fe μK := hdiffFmem.integrable (by norm_num)
    have hdiffHint : Integrable He μK := hdiffHmem.integrable (by norm_num)
    have ha2 : MemLp a 2 ν :=
      haSmooth.continuous.memLp_of_hasCompactSupport haCompact
    have haPull : MemLp (fun z => a (qfun z)) 2 μK :=
      ha2.comp_measurePreserving hMap
    have hFaMem : MemLp Fa 1 μK := by
      have h : MemLp (fun z => a (qfun z) * F z) 1 μK := haPull.mul hFmem
      simpa [Fa] using h
    have hHaMem : MemLp Ha 1 μK := by
      have h : MemLp (fun z => a (qfun z) * H z) 1 μK := haPull.mul hHmem
      simpa [Ha] using h
    have hFaInt : Integrable Fa μK := hFaMem.integrable (by norm_num)
    have hHaInt : Integrable Ha μK := hHaMem.integrable (by norm_num)
    have hboundF :
        |∫ z in K, Fe z ∂volume| ≤ δ * (eLpNorm F 2 μK).toReal := by
      have h := integral_mul_bound_L2
        (fun z => coeff (qfun z) - a (qfun z)) F hdiffPull hFmem
      change |∫ z, Fe z ∂μK| ≤ δ * (eLpNorm F 2 μK).toReal
      calc
        |∫ z, Fe z ∂μK| ≤
            (eLpNorm (fun z => coeff (qfun z) - a (qfun z)) 2 μK).toReal *
              (eLpNorm F 2 μK).toReal := by simpa [Fe] using h
        _ ≤ δ * (eLpNorm F 2 μK).toReal :=
          mul_le_mul_of_nonneg_right hdiffNorm ENNReal.toReal_nonneg
    have hboundH :
        |∫ z in K, He z ∂volume| ≤ δ * (eLpNorm H 2 μK).toReal := by
      have h := integral_mul_bound_L2
        (fun z => coeff (qfun z) - a (qfun z)) H hdiffPull hHmem
      change |∫ z, He z ∂μK| ≤ δ * (eLpNorm H 2 μK).toReal
      calc
        |∫ z, He z ∂μK| ≤
            (eLpNorm (fun z => coeff (qfun z) - a (qfun z)) 2 μK).toReal *
              (eLpNorm H 2 μK).toReal := by simpa [He] using h
        _ ≤ δ * (eLpNorm H 2 μK).toReal :=
          mul_le_mul_of_nonneg_right hdiffNorm ENNReal.toReal_nonneg
    have hsmooth := weakMomentumGradientSpacetime_smoothQMultiplier
      hG ψ hψ hψsupp a haSmooth i
    have hsmoothL :
        ∫ z in K, a (qfun z) * F z ∂volume =
          -∫ z in K, a (qfun z) * H z ∂volume := by
      have hL := hsetIntegral
        (fun z => u z * a (qfun z) * GKEK.spacetimeMomentumPartial ψ i z)
        (fun z hz => by
          rw [spacetimeMomentumPartial_zero_outside ψ z i (by simpa [K] using hz)]
          ring)
      have hR := hsetIntegral
        (fun z => G z i * (a (qfun z) * ψ z))
        (fun z hz => by rw [hψzero z hz]; ring)
      have hsmooth' := hsmooth
      rw [hL, hR] at hsmooth'
      calc
        ∫ z in K, a (qfun z) * F z ∂volume =
            ∫ z in K, u z * a (qfun z) *
              GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
                apply setIntegral_congr_fun hKmeas
                intro z hz
                dsimp [F, qfun]
                ring
        _ = -∫ z in K, G z i * (a (qfun z) * ψ z) ∂volume := hsmooth'
        _ = -∫ z in K, a (qfun z) * H z ∂volume := by
          congr 1
          apply setIntegral_congr_fun hKmeas
          intro z hz
          dsimp [H]
          ring
    have hIdec :
        ∫ z in K, coeff (qfun z) * F z ∂volume =
          (∫ z in K, Fe z ∂volume) + (∫ z in K, Fa z ∂volume) := by
      rw [← integral_add hdiffFint hFaInt]
      apply setIntegral_congr_fun hKmeas
      intro z hz
      dsimp [Fe, Fa, coeff]
      ring
    have hJdec :
        ∫ z in K, coeff (qfun z) * H z ∂volume =
          (∫ z in K, He z ∂volume) + (∫ z in K, Ha z ∂volume) := by
      rw [← integral_add hdiffHint hHaInt]
      apply setIntegral_congr_fun hKmeas
      intro z hz
      dsimp [He, Ha, coeff]
      ring
    have htotal :
        (∫ z in K, coeff (qfun z) * F z ∂volume) +
          (∫ z in K, coeff (qfun z) * H z ∂volume) =
            (∫ z in K, Fe z ∂volume) + (∫ z in K, He z ∂volume) := by
      rw [hIdec, hJdec, hsmoothL]
      ring
    rw [htotal]
    calc
      |(∫ z in K, Fe z ∂volume) + (∫ z in K, He z ∂volume)| ≤
          |∫ z in K, Fe z ∂volume| + |∫ z in K, He z ∂volume| := abs_add_le _ _
      _ ≤ δ * (eLpNorm F 2 μK).toReal + δ * (eLpNorm H 2 μK).toReal :=
        add_le_add hboundF hboundH
      _ = δ * ((eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal) := by ring
  have hCnonneg :
      0 ≤ (eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal := by positivity
  have hzero :
      (∫ z in K, gradient U z.2.q i * F z ∂volume) +
        (∫ z in K, gradient U z.2.q i * H z ∂volume) = 0 := by
    by_contra hne
    have hpos : 0 < |(∫ z in K, gradient U z.2.q i * F z ∂volume) +
        (∫ z in K, gradient U z.2.q i * H z ∂volume)| := abs_pos.mpr hne
    let δ : ℝ := |(∫ z in K, gradient U z.2.q i * F z ∂volume) +
        (∫ z in K, gradient U z.2.q i * H z ∂volume)| /
          (2 * ((eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    have hbound := hExactForEveryEpsilon δ hδ
    have hsmall : δ * ((eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal) <
        |(∫ z in K, gradient U z.2.q i * F z ∂volume) +
          (∫ z in K, gradient U z.2.q i * H z ∂volume)| := by
      dsimp [δ]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity)).2
      have hC2 : 0 < (eLpNorm F 2 μK).toReal + (eLpNorm H 2 μK).toReal + 2 := by
        linarith [hCnonneg]
      nlinarith [mul_pos hpos hC2]
    exact (not_le_of_gt hsmall) hbound
  have hleftD :
      ∫ z in D, u z * gradient U z.2.q i *
          GKEK.spacetimeMomentumPartial ψ i z ∂volume =
        ∫ z in K, gradient U z.2.q i * F z ∂volume := by
    rw [hsetIntegral _ (fun z hz => by simp [hpartialzero z hz])]
    apply setIntegral_congr_fun hKmeas
    intro z hz
    dsimp [F]
    ring
  have hrightD :
      ∫ z in D, G z i * (gradient U z.2.q i * ψ z) ∂volume =
        ∫ z in K, gradient U z.2.q i * H z ∂volume := by
    rw [hsetIntegral _ (fun z hz => by simp [hψzero z hz])]
    apply setIntegral_congr_fun hKmeas
    intro z hz
    dsimp [H]
    ring
  rw [hleftD, hrightD]
  linarith

set_option linter.style.haveILetI false in
private theorem weakMomentumGradientSpacetime_gradientPotentialIBP
    {d : ℕ} {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d} (U : Pos d → ℝ)
    (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ)
    (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) (hψsupp : tsupport ψ ⊆ D) :
    ∫ z in D, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume =
      -∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hKcompact : IsCompact K := by
    simpa [K, HasCompactSupport] using hψ.2
  have hKmeas : MeasurableSet K := hKcompact.measurableSet
  have hKD : K ⊆ D := hψsupp
  let μK : Measure (ℝ × Phase d) := volume.restrict K
  have hμKfinite : μK Set.univ < (∞ : ℝ≥0∞) := by
    simpa [μK] using hKcompact.measure_lt_top
  letI kineticSubstitutionVectorFiniteK : IsFiniteMeasure μK := ⟨hμKfinite⟩
  let E : Set (Pos d) := Phase.q '' (Prod.snd '' D)
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hEopen : IsOpen E := configurationProjection_open D hD
  have hQcompact : IsCompact Q := by
    exact (hKcompact.image continuous_snd).image (phaseQ_continuous d)
  have hQE : Q ⊆ E := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hzK, rfl⟩
    exact ⟨z.2, ⟨z, hKD hzK, rfl⟩, rfl⟩
  obtain ⟨Cgrad, hgrad⟩ :=
    exists_norm_gradient_le_on_compact U E Q hEopen hQcompact hQE hLip
  have hpartialTop (i : Fin d) :
      MemLp (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊤ μK := by
    have hglobal : MemLp (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊤ volume :=
      (spacetimeMomentumPartial_contDiff ψ hψ.1 i).continuous.memLp_of_hasCompactSupport
        (spacetimeMomentumPartial_hasCompactSupport ψ hψ.2 i)
    exact hglobal.restrict K
  have huK : MemLp u 2 μK := by
    simpa [μK] using hG.2.2.1 K hKcompact hKD
  have hGlocal : MemLp G 2 μK := by
    simpa [μK] using hG.2.2.2.1 K hKcompact hKD
  have hGcoord (i : Fin d) : MemLp (fun z => G z i) 2 μK := by
    let coordL : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have h := hGlocal.continuousLinearMap_comp coordL
    simpa [coordL, EuclideanSpace.proj, PiLp.proj_apply] using h
  have hψTop : MemLp ψ ⊤ μK := by
    have hglobal : MemLp ψ ⊤ volume := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
    exact hglobal.restrict K
  have hψzero : ∀ z, z ∉ K → ψ z = 0 := by
    intro z hz
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hpartialzero : ∀ z (i : Fin d), z ∉ K →
      GKEK.spacetimeMomentumPartial ψ i z = 0 := by
    intro z i hz
    exact spacetimeMomentumPartial_zero_outside ψ z i (by simpa [K] using hz)
  have hgradPzero : ∀ z, z ∉ K → GKEK.gradP ψ z = 0 := by
    intro z hz
    ext i
    rw [← spacetimeMomentumPartial_eq_gradP]
    exact hpartialzero z i hz
  have hsetIntegral (f : ℝ × Phase d → ℝ)
      (hf : ∀ z, z ∉ K → f z = 0) :
      ∫ z in D, f z ∂volume = ∫ z in K, f z ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD
    intro z hz
    exact hf z hz.2
  have hcoeffTop (i : Fin d) :
      MemLp (fun z => gradient U z.2.q i) ⊤ μK := by
    let evi : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hmeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q i) := by
      have hq : Measurable (fun z : ℝ × Phase d => z.2.q) :=
        (phaseQ_continuous d).comp continuous_snd |>.measurable
      have h := (evi.continuous.measurable).comp
        ((measurable_gradient U).comp hq)
      have hEq : (fun z : ℝ × Phase d => gradient U z.2.q i) =
          fun z => evi (gradient U z.2.q) := by
        funext z
        simp [evi, EuclideanSpace.proj, PiLp.proj_apply]
      rw [hEq]
      exact h
    apply memLp_top_of_bound hmeas.aestronglyMeasurable (Cgrad : ℝ)
    filter_upwards [ae_restrict_mem hKmeas] with z hz
    have hqK : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    calc
      ‖gradient U z.2.q i‖ ≤ ‖gradient U z.2.q‖ := by
        exact PiLp.norm_apply_le _ _
      _ ≤ Cgrad := hgrad z.2.q hqK
  let Lterm : Fin d → ℝ × Phase d → ℝ := fun i z =>
    gradient U z.2.q i * (u z * GKEK.spacetimeMomentumPartial ψ i z)
  let Rterm : Fin d → ℝ × Phase d → ℝ := fun i z =>
    gradient U z.2.q i * (G z i * ψ z)
  have hLtermMem (i : Fin d) : MemLp (Lterm i) 2 μK := by
    have h : MemLp
        (fun z => GKEK.spacetimeMomentumPartial ψ i z * u z) 2 μK :=
      hpartialTop i |>.mul huK
    have h' : MemLp (fun z => u z *
        GKEK.spacetimeMomentumPartial ψ i z) 2 μK := by
      simpa [mul_comm] using h
    have h'' : MemLp (Lterm i) 2 μK := (hcoeffTop i).mul h'
    simpa [Lterm] using h''
  have hRtermMem (i : Fin d) : MemLp (Rterm i) 2 μK := by
    have h : MemLp (fun z => ψ z * G z i) 2 μK := hψTop.mul (hGcoord i)
    have h' : MemLp (fun z => G z i * ψ z) 2 μK := by simpa [mul_comm] using h
    have h'' : MemLp (Rterm i) 2 μK := (hcoeffTop i).mul h'
    simpa [Rterm] using h''
  have hLtermInt (i : Fin d) : Integrable (Lterm i) μK :=
    (hLtermMem i).integrable (by norm_num)
  have hRtermInt (i : Fin d) : Integrable (Rterm i) μK :=
    (hRtermMem i).integrable (by norm_num)
  have hcomponent (i : Fin d) :
      ∫ z in K, Lterm i z ∂volume = -∫ z in K, Rterm i z ∂volume := by
    have hc := weakMomentumGradientSpacetime_gradientPotentialIBP_component
      U hD hLip hG ψ hψ hψsupp i
    have hL := hsetIntegral
      (fun z => u z * gradient U z.2.q i *
        GKEK.spacetimeMomentumPartial ψ i z)
      (fun z hz => by rw [hpartialzero z i hz]; ring)
    have hR := hsetIntegral
      (fun z => G z i * (gradient U z.2.q i * ψ z))
      (fun z hz => by rw [hψzero z hz]; ring)
    rw [hL, hR] at hc
    calc
      ∫ z in K, Lterm i z ∂volume =
          ∫ z in K, u z * gradient U z.2.q i *
            GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
        apply setIntegral_congr_fun hKmeas
        intro z hz
        dsimp [Lterm]
        ring
      _ = -∫ z in K, G z i * (gradient U z.2.q i * ψ z) ∂volume := hc
      _ = -∫ z in K, Rterm i z ∂volume := by
        exact congrArg Neg.neg <| setIntegral_congr_fun hKmeas (fun z _ => by
          dsimp [Rterm]
          ring)
  have hleftD :
      ∫ z in D, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume =
        ∫ z in K, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume := by
    apply hsetIntegral
    intro z hz
    rw [hgradPzero z hz]
    simp
  have hrightD :
      ∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume =
        ∫ z in K, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume := by
    apply hsetIntegral
    intro z hz
    rw [hψzero z hz]
    simp
  have hleftSum :
      ∫ z in K, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume =
        ∑ i : Fin d, ∫ z in K, Lterm i z ∂volume := by
    calc
      _ = ∫ z in K, ∑ i : Fin d, Lterm i z ∂volume := by
        apply setIntegral_congr_fun hKmeas
        intro z hz
        change u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) =
          ∑ i : Fin d, Lterm i z
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← spacetimeMomentumPartial_eq_gradP ψ i z]
        dsimp [Lterm]
        ring
      _ = ∑ i : Fin d, ∫ z in K, Lterm i z ∂volume := by
        simpa [μK] using integral_finsetSum (μ := μK) Finset.univ
          (fun i hi => hLtermInt i)
  have hrightSum :
      ∫ z in K, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume =
        ∑ i : Fin d, ∫ z in K, Rterm i z ∂volume := by
    calc
      _ = ∫ z in K, ∑ i : Fin d, Rterm i z ∂volume := by
        apply setIntegral_congr_fun hKmeas
        intro z hz
        change inner ℝ (G z) (gradient U z.2.q) * ψ z =
          ∑ i : Fin d, Rterm i z
        rw [PiLp.inner_apply]
        simp only [Real.inner_apply]
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [Rterm]
        ring
      _ = ∑ i : Fin d, ∫ z in K, Rterm i z ∂volume := by
        simpa [μK] using integral_finsetSum (μ := μK) Finset.univ
          (fun i hi => hRtermInt i)
  have hsum :
      (∑ i : Fin d, ∫ z in K, Lterm i z ∂volume) =
        -∑ i : Fin d, ∫ z in K, Rterm i z ∂volume := by
    calc
      _ = ∑ i : Fin d, -(∫ z in K, Rterm i z ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hcomponent i
      _ = -∑ i : Fin d, ∫ z in K, Rterm i z ∂volume := by
        rw [Finset.sum_neg_distrib]
  calc
    ∫ z in D, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume =
        ∑ i : Fin d, ∫ z in K, Lterm i z ∂volume := by rw [hleftD, hleftSum]
    _ = -∑ i : Fin d, ∫ z in K, Rterm i z ∂volume := hsum
    _ = -∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume := by
      rw [hrightD, hrightSum]
/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates);
integration by parts against the locally Lipschitz configuration force. -/
theorem weakMomentumGradientSpacetime_gradientPotential_ibp {d : ℕ}
    {D : Set (ℝ × Phase d)} {u : ℝ × Phase d → ℝ}
    {G : ℝ × Phase d → Pos d} (U : Pos d → ℝ)
    (hLip : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) U)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    (∫ z in D, u z * inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z) ∂volume) =
      -∫ z in D, inner ℝ (G z) (gradient U z.2.q) * ψ z ∂volume := by
  exact weakMomentumGradientSpacetime_gradientPotentialIBP
    U hG.1 hLip hG ψ hψ hψD

end GKEK.Internal.Cauchy
