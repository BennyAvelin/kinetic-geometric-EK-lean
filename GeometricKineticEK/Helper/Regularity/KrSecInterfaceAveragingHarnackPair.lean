/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmC
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback

/-! # Rescaled strong Harnack pair for the stationary averaging solution

The rescaled strong Harnack pair for the stationary averaging solution (the application of the
kinetic regularity estimates to the manuscript, paragraph Proposition (lem:ek-averaging)). -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

/-! ### Geometry of kinetic cylinders -/

private theorem avgPairCylinderCongr {d : ℕ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : r = r') (z : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z = GKEK.kineticCylinder r' hr' z := by
  subst h
  rfl

private theorem avgPairCoordContinuous {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) ∧
      Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
  constructor
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    fun_prop
  · change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    fun_prop

private theorem avgPairOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder (d := d) r hr z₀) := by
  obtain ⟨hq, hp⟩ := avgPairCoordContinuous (d := d)
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1 - z₀.1) • z₀.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem avgPairCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : MeasurableSet (GKEK.kineticCylinder (d := d) r hr z₀) := by
  obtain ⟨hq, hp⟩ := avgPairCoordContinuous (d := d)
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      (z.1 - z₀.1) • z₀.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.comp hqexpr).measurable measurable_const).inter
        (measurableSet_lt (continuous_norm.comp hpexpr).measurable measurable_const)))

private theorem avgPairMkQ {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).q = a := rfl

private theorem avgPairMkP {d : ℕ} (a b : GKEK.Pos d) : (GKEK.Phase.mk a b).p = b := rfl

private theorem avgPairMkEta {d : ℕ} (x : GKEK.Phase d) : GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]

/-- Every point of the half-closed cylinder, including its top face, lies in the closure of the
open cylinder: move backwards in time along the sheared characteristic. -/
private theorem avgPairMemClosureOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ z : ℝ × GKEK.Phase d) (hz : z ∈ GKEK.kineticCylinder (d := d) r hr z₀) :
    z ∈ closure (GKEK.kineticOpenCylinder (d := d) r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz
  obtain ⟨ht0, ht1, hq, hp⟩ := hz
  have hγcont : Continuous (fun ε : ℝ =>
      ((z.1 - ε, GKEK.Phase.mk (z.2.q - ε • z₀.2.p) z.2.p) : ℝ × GKEK.Phase d)) := by
    fun_prop [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hγ0 : ((z.1 - 0, GKEK.Phase.mk (z.2.q - (0 : ℝ) • z₀.2.p) z.2.p) :
      ℝ × GKEK.Phase d) = z := by
    simp [avgPairMkEta]
  have htend : Tendsto (fun ε : ℝ =>
      ((z.1 - ε, GKEK.Phase.mk (z.2.q - ε • z₀.2.p) z.2.p) : ℝ × GKEK.Phase d))
      (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have := hγcont.tendsto 0
    rw [hγ0] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  refine mem_closure_of_tendsto htend ?_
  have hmem : Ioo (0 : ℝ) (z.1 - (z₀.1 - r ^ 2)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (by linarith)
  filter_upwards [hmem] with ε hε
  simp only [GKEK.kineticOpenCylinder, avgPairMkQ, avgPairMkP, Set.mem_ofPred_eq]
  refine ⟨by linarith [hε.1, hε.2], by linarith [hε.1], ?_, hp⟩
  have hvec : (z.2.q - ε • z₀.2.p) - z₀.2.q - (z.1 - ε - z₀.1) • z₀.2.p =
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by module
  rw [hvec]
  exact hq

/-- Every neighbourhood of a point of the half-closed cylinder meets it in positive measure. -/
private theorem avgPairCylinderNhdsPos {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ z : ℝ × GKEK.Phase d) (hz : z ∈ GKEK.kineticCylinder (d := d) r hr z₀)
    {V : Set (ℝ × GKEK.Phase d)} (hV : V ∈ 𝓝 z) :
    0 < volume (V ∩ GKEK.kineticCylinder (d := d) r hr z₀) := by
  have hcl := avgPairMemClosureOpen r hr z₀ z hz
  have hne : (interior V ∩ GKEK.kineticOpenCylinder (d := d) r hr z₀).Nonempty := by
    have := mem_closure_iff_nhds.1 hcl (interior V) (interior_mem_nhds.2 hV)
    exact this
  have hopen : IsOpen (interior V ∩ GKEK.kineticOpenCylinder (d := d) r hr z₀) :=
    isOpen_interior.inter (avgPairOpenCylinderIsOpen r hr z₀)
  have hpos := hopen.measure_pos volume hne
  refine lt_of_lt_of_le hpos (measure_mono ?_)
  intro w hw
  refine ⟨interior_subset hw.1, ?_⟩
  have hw2 := hw.2
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq] at hw2 ⊢
  exact ⟨hw2.1, hw2.2.1.le, hw2.2.2.1, hw2.2.2.2⟩

/-- A function continuous on a half-closed cylinder whose values avoid an open set almost
everywhere on the cylinder avoids it everywhere on the cylinder. -/
private theorem avgPairPointwiseOfAE {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (g : ℝ × GKEK.Phase d → ℝ) (hg : ContinuousOn g (GKEK.kineticCylinder (d := d) r hr z₀))
    (T : Set ℝ) (hT : IsOpen T)
    (hae : ∀ᵐ x ∂volume.restrict (GKEK.kineticCylinder (d := d) r hr z₀), g x ∉ T) :
    ∀ x ∈ GKEK.kineticCylinder (d := d) r hr z₀, g x ∉ T := by
  intro x hx hxT
  have hpre : g ⁻¹' T ∈ 𝓝[GKEK.kineticCylinder (d := d) r hr z₀] x :=
    (hg x hx).preimage_mem_nhdsWithin (hT.mem_nhds hxT)
  obtain ⟨u, hu, hxu, hsub⟩ := mem_nhdsWithin.1 hpre
  have hpos := avgPairCylinderNhdsPos r hr z₀ x hx (hu.mem_nhds hxu)
  have hae'' : ∀ᵐ x ∂volume.restrict (u ∩ GKEK.kineticCylinder (d := d) r hr z₀),
      g x ∉ T :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_right hae
  obtain ⟨w, hw, hwT⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := volume) (s := u ∩ GKEK.kineticCylinder (d := d) r hr z₀) hpos.ne' hae''
  exact hwT (hsub hw)

/-! ### Restriction of weak solutions to open subdomains

The vanishing-outside-the-support lemmas and the restriction of weak gradients and
subsolutions are copied from the private helpers of
`GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHolder`
(same repository, same author). The supersolution case is new. -/

private theorem avgPairPartialZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  let slice : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull : z.2.p ∈
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hp
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem avgPairGradPZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  ext i
  rw [show GKEK.gradP φ z i = GKEK.spacetimeMomentumPartial φ i z by
    unfold GKEK.gradP GKEK.spacetimeMomentumPartial
    change (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i = _
    calc
      _ = inner ℝ
          (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p (EuclideanSpace.single i 1) := inner_gradient_left]
  exact avgPairPartialZeroOutside φ z i hz

private theorem avgPairGradQZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  ext i
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = 0
  let slice : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hpair : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (q, z.2.p)) :=
    contDiff_id.prodMk contDiff_const
  have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.q ∉ tsupport slice := by
    intro hq
    have hpull : z.2.q ∈
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap hq
    have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply]
    exact hz (by simpa [hmk] using hpull)
  rw [show (gradient slice z.2.q) i =
      inner ℝ (gradient slice z.2.q) (EuclideanSpace.single i 1) by
        rw [EuclideanSpace.inner_single_right]
        simp]
  rw [inner_gradient_left, fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem avgPairDTZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let slice : ℝ → ℝ := fun t => φ (t, z.2)
  have hmap : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport slice := by
    intro ht
    have hpull : z.1 ∈ (fun t : ℝ => (t, z.2)) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hmap ht
    exact hz (by simpa using hpull)
  change deriv slice z.1 = 0
  rw [deriv_of_notMem_tsupport hslice]

private theorem avgPairTransportZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.kineticTransport φ z = 0 := by
  rw [GKEK.kineticTransport, avgPairDTZeroOutside φ z hz,
    avgPairGradQZeroOutside φ z hz]
  simp

private theorem avgPairTestZeroOutside {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : φ z = 0 := by
  by_contra hne
  exact hz (subset_tsupport _ (by simpa [Function.mem_support] using hne))

private theorem avgPairSetIntegralRestrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {U V : Set α}
    (hU : MeasurableSet U) (hVU : V ⊆ U) (g : α → ℝ)
    (hg : ∀ x ∈ U \ V, g x = 0) :
    ∫ x in U, g x ∂μ = ∫ x in V, g x ∂μ :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hVU hg

private theorem avgPairWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  rcases hG with ⟨_, hGmeas, hfLoc, hGLoc, htest⟩
  refine ⟨hV, hGmeas.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hfLoc K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hGLoc K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have hφU : tsupport φ ⊆ U := hφV.trans hVU
    have heq := htest φ hφ hφU i
    have hleft := avgPairSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) (by
        intro z hz
        have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
        rw [avgPairPartialZeroOutside φ z i hzφ, mul_zero])
    have hright := avgPairSetIntegralRestrict (μ := volume) hU.measurableSet hVU
      (fun z => G z i * φ z) (by
        intro z hz
        rw [avgPairTestZeroOutside φ z
          (fun hz' => hz.2 (hφV hz')), mul_zero])
    calc
      ∫ z in V, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft.symm
      _ = -∫ z in U, G z i * φ z ∂volume := heq
      _ = -∫ z in V, G z i * φ z ∂volume := by rw [hright]

private theorem avgPairWeakSubRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hsub : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  rcases hsub with ⟨hG, hineq⟩
  refine ⟨avgPairWeakGradientRestrict hU hV hVU f G hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineqU := hineq φ hφ hφU hφnonneg
  have htransport := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      rw [avgPairTransportZeroOutside φ z hzφ, mul_zero])
  have hdiffusion := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      rw [avgPairGradPZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), inner_zero_right])
  have hsource := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [avgPairTestZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ ≤ -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqU
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
          rw [hdiffusion, hsource]

private theorem avgPairWeakSuperRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsuper : GKEK.IsWeakSupersolution U A B S f) :
    GKEK.IsWeakSupersolution V A B S f := by
  obtain ⟨G, hG, hineq⟩ := hsuper
  refine ⟨G, avgPairWeakGradientRestrict hU hV hVU f G hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have hφU : tsupport φ ⊆ U := hφV.trans hVU
  have hineqU := hineq φ hφ hφU hφnonneg
  have htransport := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => f z * GKEK.kineticTransport φ z) (by
      intro z hz
      have hzφ : z ∉ tsupport φ := fun hz' => hz.2 (hφV hz')
      rw [avgPairTransportZeroOutside φ z hzφ, mul_zero])
  have hdiffusion := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) (by
      intro z hz
      rw [avgPairGradPZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), inner_zero_right])
  have hsource := avgPairSetIntegralRestrict (μ := volume)
    hU.measurableSet hVU (fun z => (inner ℝ (B z) (G z) + S z) * φ z) (by
      intro z hz
      rw [avgPairTestZeroOutside φ z
        (fun hz' => hz.2 (hφV hz')), mul_zero])
  calc
    -∫ z in V, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume := by rw [htransport]
    _ ≥ -∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := hineqU
    _ = -∫ z in V, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume +
        ∫ z in V, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
          rw [hdiffusion, hsource]

private theorem avgPairWeakSolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsol : GKEK.IsWeakSolution U A B S f) : GKEK.IsWeakSolution V A B S f := by
  obtain ⟨⟨G, hG⟩, hsuper⟩ := hsol
  exact ⟨⟨G, avgPairWeakSubRestrict hU hV hVU A B S f G hG⟩,
    avgPairWeakSuperRestrict hU hV hVU A B S f hsuper⟩

/-! ### The earlier cylinder under the pullback -/

private theorem avgPairMinusPreimage {d : ℕ} (ℓ τ : ℝ) (hℓ : 0 < ℓ) (y p : GKEK.Pos d) :
    (fun z : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul
        ((τ + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
          GKEK.Phase.mk (y + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • p) p) :
            ℝ × GKEK.Phase d) (GKEK.kineticDilation ℓ hℓ z)) ⁻¹'
      GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
        ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d) =
    GKEK.kineticCylinder ((1 / 20 : ℝ) / 4) (by positivity)
      ((-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) : ℝ × GKEK.Phase d) := by
  ext ⟨t, x⟩
  simp only [mem_preimage, GKEK.kineticCylinder, GKEK.kolmogorovMul, GKEK.kineticDilation,
    avgPairMkQ, avgPairMkP, Set.mem_ofPred_eq]
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hℓ3 : 0 < ℓ ^ 3 := by positivity
  have e3 : y + ((19 / 8 : ℝ) * (1 / 20) ^ 2 * ℓ ^ 2) • p + ℓ ^ 3 • x.q + (ℓ ^ 2 * t) • p - y -
      (τ + (19 / 8 : ℝ) * (1 / 20) ^ 2 * ℓ ^ 2 + ℓ ^ 2 * t - τ) • p = ℓ ^ 3 • x.q := by
    module
  have e4 : p + ℓ • x.p - p = ℓ • x.p := by module
  have e5 : ((1 / 20 : ℝ) * ℓ / 4) ^ 3 = ℓ ^ 3 * ((1 / 20 : ℝ) / 4) ^ 3 := by ring
  have e6 : (1 / 20 : ℝ) * ℓ / 4 = ℓ * ((1 / 20 : ℝ) / 4) := by ring
  rw [e3, e4, e5, e6]
  simp only [sub_zero, smul_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hℓ3, abs_of_pos hℓ]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · constructor <;> intro hh <;> nlinarith
  · constructor <;> intro hh <;> nlinarith
  · exact mul_lt_mul_iff_right₀ hℓ3
  · exact mul_lt_mul_iff_right₀ hℓ

/-! ### Almost-everywhere transfer along the pullback map -/

private theorem avgPairMapMeasurable {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) (z₀ : ℝ × GKEK.Phase d) :
    Measurable (fun z : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z)) := by
  fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p]

private theorem avgPairMapQMP {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) (z₀ : ℝ × GKEK.Phase d) :
    QuasiMeasurePreserving
      (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z))
      volume volume := by
  refine ⟨(avgPairMapMeasurable ℓ hℓ z₀).aemeasurable, ?_⟩
  have hmap := pullbackMapVolume (d := d) ℓ hℓ z₀
  rw [hmap]
  exact Measure.smul_absolutelyContinuous

/-- Forward transfer of almost-everywhere statements along the pullback map. -/
private theorem avgPairAEForward {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) (z₀ : ℝ × GKEK.Phase d)
    {E : Set (ℝ × GKEK.Phase d)} {P : ℝ × GKEK.Phase d → Prop}
    (hP : ∀ᵐ x ∂volume.restrict E, P x) :
    ∀ᵐ z ∂volume.restrict
      ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z)) ⁻¹' E),
      P (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z)) :=
  ((avgPairMapQMP ℓ hℓ z₀).restrict (mapsTo_preimage _ E)).ae hP

/-- Backward transfer of an upper bound along the pullback map, for a function that is almost
everywhere measurable on the target set. -/
private theorem avgPairAEBack {d : ℕ} (ℓ : ℝ) (hℓ : 0 < ℓ) (z₀ : ℝ × GKEK.Phase d)
    {E : Set (ℝ × GKEK.Phase d)} (hE : MeasurableSet E) (g : ℝ × GKEK.Phase d → ℝ)
    (hg : AEMeasurable g (volume.restrict E)) (b : ℝ)
    (h : ∀ᵐ z ∂volume.restrict
      ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z)) ⁻¹' E),
      g (GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z)) ≤ b) :
    ∀ᵐ x ∂volume.restrict E, g x ≤ b := by
  set Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation ℓ hℓ z) with hΦ
  have hΦm : Measurable Φ := avgPairMapMeasurable ℓ hℓ z₀
  have hPE : MeasurableSet (Φ ⁻¹' E) := hE.preimage hΦm
  have hgg : g =ᵐ[volume.restrict E] hg.mk g := hg.ae_eq_mk
  have h1 : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' E), g (Φ z) = hg.mk g (Φ z) :=
    avgPairAEForward ℓ hℓ z₀ hgg
  have h2 : ∀ᵐ z ∂volume.restrict (Φ ⁻¹' E), hg.mk g (Φ z) ≤ b := by
    filter_upwards [h, h1] with z hz hz'
    rw [← hz']
    exact hz
  have hM : MeasurableSet (E ∩ {x | b < hg.mk g x}) :=
    hE.inter (measurableSet_lt measurable_const hg.measurable_mk)
  have hnull : volume (Φ ⁻¹' (E ∩ {x | b < hg.mk g x})) = 0 := by
    have h2' := (ae_restrict_iff' hPE).1 h2
    refine measure_mono_null ?_ (ae_iff.1 h2')
    intro z hz
    exact fun hh => absurd (hh hz.1) (not_le.2 hz.2)
  have hvol := pullbackPreimageVolume ℓ hℓ z₀ _ hM
  have hzero : volume (E ∩ {x | b < hg.mk g x}) = 0 := by
    have hc : ENNReal.ofReal (ℓ⁻¹ ^ (4 * d + 2)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hℓ) _)).ne'
    have : ENNReal.ofReal (ℓ⁻¹ ^ (4 * d + 2)) * volume (E ∩ {x | b < hg.mk g x}) = 0 := by
      rw [← hvol]
      exact hnull
    exact (mul_eq_zero.1 this).resolve_left hc
  have h3 : ∀ᵐ x ∂volume.restrict E, hg.mk g x ≤ b := by
    rw [ae_restrict_iff' hE]
    refine ae_iff.2 (measure_mono_null ?_ hzero)
    intro x hx
    exact ⟨(not_imp.1 hx).1, not_le.1 (not_imp.1 hx).2⟩
  filter_upwards [hgg, h3] with x hx1 hx2
  rw [hx1]
  exact hx2

private theorem avgPairOpenSubClosed {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder (d := d) r hr z₀ ⊆ GKEK.kineticCylinder (d := d) r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

/-- The rescaled strong Harnack pair for the stationary averaging solution (the application of the
kinetic regularity estimates to the manuscript, paragraph Proposition (lem:ek-averaging)). The
strong Harnack pair of Theorem C (the weak and strong kinetic Harnack inequalities), pulled back by
the centered kinetic pullback at the later center (the left pullback and the kinetic rescaling),
gives for every `0 < ℓ ≤ 1` a bound `ess sup_{Q⁻} f ≤ C (ess inf_{Q⁺} f + ℓ²)` with a constant
independent of `ℓ`, `f`, the coefficients and the domain. For a representative `fRep` continuous on
the ambient cylinder the bound holds pointwise, and the later top-time window of radii `(r₀ℓ/4)³`
and `r₀ℓ/4` lies in the later comparison cylinder. -/
theorem averagingHarnackPair {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) (hlam : 0 < lam)
    (hΛ : lam ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ℓ : ℝ), (hℓ : 0 < ℓ) → ℓ ≤ 1 → ∀ (τ : ℝ) (y p : GKEK.Pos d)
      (U : Set (ℝ × GKEK.Phase d)),
      let r₀ : ℝ := 1 / 20
      let h : ℝ := (19 / 8 : ℝ) * r₀ ^ 2 * ℓ ^ 2
      let zminus : ℝ × GKEK.Phase d := (τ, GKEK.Phase.mk y p)
      let zplus : ℝ × GKEK.Phase d := (τ + h, GKEK.Phase.mk (y + h • p) p)
      let Qambient : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder ℓ hℓ zplus
      let Qminus : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (r₀ * ℓ / 4) (by positivity) zminus
      let Qplus : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (r₀ * ℓ / 4) (by positivity) zplus
      Qambient ⊆ U → Qminus ⊆ Qambient → Qplus ⊆ Qambient →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
      GKEK.IsWeakSolution U A B S f → GKEK.IsKineticCylinderH ℓ hℓ zplus f →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ S z ∧ S z ≤ 1) →
      (∀ᵐ z ∂volume.restrict U, 0 ≤ f z) →
      ∀ fRep : ℝ × GKEK.Phase d → ℝ, ContinuousOn fRep Qambient →
      (∀ᵐ z ∂volume.restrict Qambient, fRep z = f z) →
      sInf {a : ℝ | ∀ᵐ z ∂volume.restrict Qminus, f z ≤ a} ≤
        C * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict Qplus, a ≤ f z} + ℓ ^ 2) ∧
      (∀ zm ∈ Qminus, ∀ zp ∈ Qplus, fRep zm ≤ C * (fRep zp + ℓ ^ 2)) ∧
      {w : ℝ × GKEK.Phase d | w.1 = τ + h ∧ ‖w.2.q - (y + h • p)‖ < (r₀ * ℓ / 4) ^ 3 ∧
        ‖w.2.p - p‖ < r₀ * ℓ / 4} ⊆ Qplus := by
  classical
  obtain ⟨ζ, C₀, hζ, hζ1, hC₀, hTC⟩ := weakHarnackTheorem (d := d) hd lam Λ
  refine ⟨C₀, hC₀, ?_⟩
  intro ℓ hℓ hℓ1 τ y p U
  dsimp only
  intro hQU hQm hQp A B S f hcoef hsol hH hS hf fRep hcont hae
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hlam hΛ
  set zplus : ℝ × GKEK.Phase d := (τ + (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2,
    GKEK.Phase.mk (y + ((19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2 * ℓ ^ 2) • p) p) with hzplus
  obtain ⟨-, -, hcoefρ, -, -, hsolIff, hHρ, hfL2, -, -, -, -, hSnorm, -, hsmall⟩ :=
    kineticPullback lam Λ ℓ hℓ zplus A B S f hcoef hH
  have hU : IsOpen U := by
    obtain ⟨⟨G, hG, -⟩, -⟩ := hsol
    exact hG.1
  have hsolρ := hsolIff.1 (avgPairWeakSolutionRestrict hU
    (avgPairOpenCylinderIsOpen ℓ hℓ zplus)
    ((avgPairOpenSubClosed ℓ hℓ zplus).trans hQU) A B S f hsol)
  rw [max_eq_left (mul_le_of_le_one_left hΛ0.le hℓ1)] at hcoefρ
  have hlow : ∀ (r : ℝ) (hr : 0 < r), r ≤ ℓ → ∀ a : ℝ,
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr zplus), a ≤ f z) ↔
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (r / ℓ) (by positivity) (0, GKEK.Phase.mk 0 0)),
        a ≤ f (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z)) :=
    fun r hr hrℓ a => ((hsmall r hr hrℓ).2.2.2.2.2.2.2 0).2 a
  have hrad1 : ℓ / ℓ = 1 := div_self hℓ.ne'
  have hf0Q : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder ℓ hℓ zplus), 0 ≤ f z :=
    ae_restrict_of_ae_restrict_of_subset hQU hf
  have hf0 : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)), 0 ≤ f (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z)) := by
    have := (hlow ℓ hℓ le_rfl 0).1 hf0Q
    rwa [avgPairCylinderCongr (by positivity) (by norm_num) hrad1] at this
  have hradP : (1 / 20 : ℝ) * ℓ / 4 / ℓ = (1 / 20 : ℝ) / 4 := by field_simp
  have hstrong : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) ((1 / 20 : ℝ) / 4)
        (by positivity) (-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0)),
      f (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z)) ≤
        C₀ * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d)
          ((1 / 20 : ℝ) / 4) (by positivity) (0, GKEK.Phase.mk 0 0)),
            a ≤ f (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z))} +
          (eLpNorm (fun z => ℓ ^ 2 * S (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z)))
            ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)))).toReal) :=
    (hTC _ _ _ _ hcoefρ).2 hsolρ hHρ hf0
  have hS1 : (eLpNorm S ⊤ (volume.restrict (GKEK.kineticCylinder ℓ hℓ zplus))).toReal ≤ 1 := by
    have hae1 : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder ℓ hℓ zplus), ‖S z‖ ≤ 1 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQU hS] with z hz
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
      exact hz.2
    have h1 := eLpNormEssSup_le_of_ae_bound hae1
    rw [← eLpNorm_exponent_top hcoef.2.2.2.2.1.aestronglyMeasurable] at h1
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rwa [ENNReal.toReal_ofReal zero_le_one] at h2
  have hSρ : (eLpNorm (fun z => ℓ ^ 2 * S (GKEK.kolmogorovMul zplus
        (GKEK.kineticDilation ℓ hℓ z))) ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) 1
          (by norm_num) (0, GKEK.Phase.mk 0 0)))).toReal ≤ ℓ ^ 2 := by
    rw [hSnorm]
    nlinarith [sq_nonneg ℓ]
  have hmeq : sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d)
        ((1 / 20 : ℝ) / 4) (by positivity) (0, GKEK.Phase.mk 0 0)),
        a ≤ f (GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z))} =
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d)
        ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zplus), a ≤ f z} := by
    congr 1
    ext a
    have hle : (1 / 20 : ℝ) * ℓ / 4 ≤ ℓ := by nlinarith
    have := hlow ((1 / 20 : ℝ) * ℓ / 4) (by positivity) hle a
    rw [avgPairCylinderCongr (by positivity) (by positivity) hradP] at this
    exact this.symm
  have hpre : (fun z : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul zplus (GKEK.kineticDilation ℓ hℓ z)) ⁻¹'
      GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
        ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d) =
      GKEK.kineticCylinder ((1 / 20 : ℝ) / 4) (by positivity)
        ((-19 / 8 * (1 / 20 : ℝ) ^ 2, GKEK.Phase.mk 0 0) : ℝ × GKEK.Phase d) :=
    avgPairMinusPreimage ℓ τ hℓ y p
  have hfmeas : AEMeasurable f (volume.restrict (GKEK.kineticCylinder
      ((1 / 20 : ℝ) * ℓ / 4) (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d))) :=
    hfL2.aestronglyMeasurable.aemeasurable.mono_measure (Measure.restrict_mono_set volume hQm)
  have hbound : ∀ᵐ x ∂volume.restrict (GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4)
      (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d)),
      f x ≤ C₀ * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d)
        ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zplus), a ≤ f z} + ℓ ^ 2) := by
    refine avgPairAEBack ℓ hℓ zplus (avgPairCylinderMeasurable _ _ _) f hfmeas _ ?_
    rw [hpre]
    filter_upwards [hstrong] with z hz
    rw [hmeq] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (add_le_add_right hSρ _) hC₀.le)
  have hzm : ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d) ∈ GKEK.kineticCylinder
      ((1 / 20 : ℝ) * ℓ / 4) (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d) := by
    simp only [GKEK.kineticCylinder, avgPairMkQ, avgPairMkP, Set.mem_ofPred_eq, sub_self,
      zero_smul, norm_zero]
    refine ⟨by nlinarith [sq_pos_of_pos (show 0 < (1 / 20 : ℝ) * ℓ / 4 by positivity)],
      le_rfl, by positivity, by positivity⟩
  have hMinusPos : 0 < volume (GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4) (by positivity)
      ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d)) := by
    simpa using avgPairCylinderNhdsPos _ _ _ _ hzm (Filter.univ_mem)
  have hbdd : BddBelow {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder
      ((1 / 20 : ℝ) * ℓ / 4) (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d)),
      f z ≤ a} := by
    refine ⟨0, fun a ha => ?_⟩
    have hboth : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4)
        (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d)), 0 ≤ f z ∧ f z ≤ a :=
      (ae_restrict_of_ae_restrict_of_subset (hQm.trans hQU) hf).and ha
    obtain ⟨z, -, hz0, hza⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      hMinusPos.ne' hboth
    exact hz0.trans hza
  refine ⟨csInf_le hbdd hbound, ?_, ?_⟩
  · intro zm hzm' zp hzp
    have hfrepb : ∀ᵐ x ∂volume.restrict (GKEK.kineticCylinder ((1 / 20 : ℝ) * ℓ / 4)
        (by positivity) ((τ, GKEK.Phase.mk y p) : ℝ × GKEK.Phase d)),
        fRep x ∉ Set.Ioi (C₀ * (sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder
          (d := d) ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zplus), a ≤ f z} + ℓ ^ 2)) := by
      filter_upwards [hbound, ae_restrict_of_ae_restrict_of_subset hQm hae] with x hx1 hx2
      rw [hx2]
      exact not_lt.2 hx1
    have h1 := avgPairPointwiseOfAE _ _ _ fRep (hcont.mono hQm) (Set.Ioi _) isOpen_Ioi
      hfrepb zm hzm'
    have hmle : sSup {a : ℝ | ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d)
        ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zplus), a ≤ f z} ≤ fRep zp := by
      refine csSup_le ⟨0, ae_restrict_of_ae_restrict_of_subset (hQp.trans hQU) hf⟩
        (fun a ha => ?_)
      have hfa : ∀ᵐ x ∂volume.restrict (GKEK.kineticCylinder (d := d)
          ((1 / 20 : ℝ) * ℓ / 4) (by positivity) zplus), fRep x ∉ Set.Iio a := by
        filter_upwards [ha, ae_restrict_of_ae_restrict_of_subset hQp hae] with x hx1 hx2
        rw [hx2]
        exact not_lt.2 hx1
      exact not_lt.1 (avgPairPointwiseOfAE _ _ _ fRep (hcont.mono hQp) (Set.Iio a)
        isOpen_Iio hfa zp hzp)
    exact (not_lt.1 h1).trans (mul_le_mul_of_nonneg_left (add_le_add_left hmle _) hC₀.le)
  · intro w hw
    obtain ⟨hw1, hw2, hw3⟩ := hw
    have hr2 : 0 < ((1 / 20 : ℝ) * ℓ / 4) ^ 2 := by positivity
    simp only [hzplus, GKEK.kineticCylinder, avgPairMkQ, avgPairMkP, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, hw3⟩
    · rw [hw1]
      linarith
    · rw [hw1]
    · rw [hw1, sub_self, zero_smul, sub_zero]
      exact hw2

end GKEK.Internal.Regularity

end
