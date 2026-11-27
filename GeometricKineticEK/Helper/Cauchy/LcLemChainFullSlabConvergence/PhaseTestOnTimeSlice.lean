/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Slicing a spacetime weak momentum derivative
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem phaseTestMomentumPartialContDiff (a : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.phaseMomentumPartial a i x) := by
  let f : Phase d → Pos d → ℝ := fun x p => a (Phase.mk x.q p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d × Pos d => z.1.q) := by
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) × Pos d => (WithLp.ofLp z.1).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞ (fun z : Phase d × Pos d => Phase.mk z.1.q z.2) := by
    have hpair : ContDiff ℝ ∞ (fun z : Phase d × Pos d => (z.1.q, z.2)) :=
      hq.prodMk contDiff_snd
    change ContDiff ℝ ∞
      (fun z : Phase d × Pos d => WithLp.toLp 2 ((WithLp.ofLp z.1).1, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := ha.comp hphase
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hk : ContDiff ℝ ∞ (fun _ : Phase d => EuclideanSpace.single i (1 : ℝ)) :=
    contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.phaseMomentumPartial, f] using hpartial

private theorem phaseTestMomentumPartialZeroOutside (a : Phase d → ℝ)
    (x : Phase d) (i : Fin d) (hx : x ∉ tsupport a) :
    GKEK.phaseMomentumPartial a i x = 0 := by
  let slice : Pos d → ℝ := fun p => a (Phase.mk x.q p)
  have hmap : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    have hmapCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hmapCD.continuous
  have hslice : x.p ∉ tsupport slice := by
    intro hp
    have hpull : x.p ∈ (fun p : Pos d => Phase.mk x.q p) ⁻¹' tsupport a :=
      tsupport_comp_subset_preimage a hmap hp
    have hmk : Phase.mk x.q x.p = x := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hx (by simpa [hmk] using hpull)
  change fderiv ℝ slice x.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem phaseTestMomentumPartialTsupport (a : Phase d → ℝ) (i : Fin d) :
    tsupport (fun x => GKEK.phaseMomentumPartial a i x) ⊆ tsupport a := by
  change closure (Function.support fun x => GKEK.phaseMomentumPartial a i x) ⊆ _
  apply closure_minimal
  · intro x hx
    by_contra hxa
    have hzero := phaseTestMomentumPartialZeroOutside a x i hxa
    have hne : GKEK.phaseMomentumPartial a i x ≠ 0 := by
      simpa [Function.mem_support] using hx
    exact hne hzero
  · exact isClosed_tsupport (f := a)

private theorem integral_eq_integral_of_tsupport_subset {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_tsupport f (Function.mem_support.mpr hne)))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem integral_restrict_eq_of_eq_zero_off {α β : Type*}
    [MeasurableSpace α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {μ : Measure α} {D : Set α} (hD : MeasurableSet D) (f : α → β)
    (hzero : ∀ x, x ∉ D → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hD]
  congr 1
  funext x
  by_cases hx : x ∈ D
  · simp [hx]
  · simp [hx, hzero x hx]

set_option linter.style.haveILetI false in
private theorem cauchySlicePairingLocallyIntegrable (T : ℝ)
    (f : ℝ × Phase d → ℝ)
    (hf : LocallyMemLpOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f)
    (c : Phase d → ℝ) (hc : ContDiff ℝ ∞ c) (K : Set (Phase d))
    (hK : IsCompact K) (hcK : tsupport c ⊆ K) :
    LocallyIntegrableOn (fun t => ∫ y, f (t, y) * c y ∂volume) (Ioo 0 T) volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff isOpen_Ioo.isLocallyClosed]
  intro J hJI hJ
  let μT : Measure ℝ := volume.restrict J
  let μX : Measure (Phase d) := volume.restrict K
  let μ : Measure (ℝ × Phase d) := μT.prod μX
  have hJK : IsCompact (J ×ˢ K) := hJ.prod hK
  have hJKD : J ×ˢ K ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨hJI ht, mem_univ x⟩
  have hmem := hf (J ×ˢ K) hJK hJKD
  have hmeasure : μ = volume.restrict (J ×ˢ K) := by
    dsimp [μ, μT, μX]
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  letI instCauchySlicePairingFiniteRestrict : IsFiniteMeasure μ := by
    rw [hmeasure]
    exact ⟨by simpa using hJK.measure_lt_top⟩
  have hmem' : MemLp f 2 μ := by rw [hmeasure]; exact hmem
  have hfint : Integrable f μ := hmem'.integrable (by norm_num)
  have hcCompact : HasCompactSupport c :=
    hK.of_isClosed_subset (isClosed_tsupport (f := c)) hcK
  obtain ⟨C, hC⟩ := hc.continuous.bounded_above_of_compact_support hcCompact
  have hcAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => c z.2) μ :=
    (hc.continuous.comp continuous_snd).aestronglyMeasurable
  have hcBound : ∀ᵐ z ∂μ, ‖c z.2‖ ≤ C :=
    Filter.Eventually.of_forall (fun z => hC z.2)
  have hprod : Integrable (fun z => f z * c z.2) μ := by
    simpa only [mul_comm] using hfint.bdd_mul hcAEM hcBound
  have hprodLeft : Integrable
      (fun t => ∫ y, f (t, y) * c y ∂μX) μT := hprod.integral_prod_left
  have hsection : ∀ᵐ t ∂μT,
      Integrable (fun y => f (t, y) * c y) μX := hprod.prod_right_ae
  have hsectionEq :
      (fun t => ∫ y, f (t, y) * c y ∂volume) =ᵐ[μT]
        (fun t => ∫ y, f (t, y) * c y ∂μX) := by
    filter_upwards [hsection] with t ht
    have hOn : IntegrableOn (fun y => f (t, y) * c y) K volume := ht
    have hfull : Integrable (fun y => f (t, y) * c y) volume := by
      have hindicator := hOn.integrable_indicator hK.measurableSet
      have heq : K.indicator (fun y => f (t, y) * c y) =
          fun y => f (t, y) * c y := by
        funext y
        by_cases hy : y ∈ K
        · simp [hy]
        · have hcy : c y = 0 := by
            exact image_eq_zero_of_notMem_tsupport (fun hys => hy (hcK hys))
          simp [hy, hcy]
      simpa [heq] using hindicator
    calc
      ∫ y, f (t, y) * c y ∂volume = ∫ y in K, f (t, y) * c y ∂volume := by
        symm
        exact integral_eq_integral_of_tsupport_subset hK.measurableSet hfull
          (tsupport_mul_subset_right.trans hcK)
      _ = ∫ y, f (t, y) * c y ∂μX := by rfl
  have hsectionEq' := hsectionEq.mono (fun _ h => h.symm)
  have hprodLeft' : Integrable
      (fun t => ∫ y, f (t, y) * c y ∂volume) μT := hprodLeft.congr hsectionEq'
  exact hprodLeft'

private theorem phaseTensorMomentumPartial (b : ℝ → ℝ) (a : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (i : Fin d)
    (t : ℝ) (x : Phase d) :
    GKEK.spacetimeMomentumPartial (fun z => b z.1 * a z.2) i (t, x) =
      b t * GKEK.phaseMomentumPartial a i x := by
  let slice : Pos d → ℝ := fun p => a (Phase.mk x.q p)
  have hslice : ContDiff ℝ ∞ slice := by
    exact ha.comp (by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hdiff : DifferentiableAt ℝ slice x.p :=
    (hslice.differentiable (by simp)).differentiableAt
  change fderiv ℝ (fun p => b t * slice p) x.p _ = _
  rw [fderiv_const_mul hdiff]
  simp [GKEK.phaseMomentumPartial, slice, smul_eq_mul]

/-- The full slab convergence step in the proof of the initial-value chain rule for the L² weak
class; the spacetime weak momentum identity yields its phase-test identity for almost every time
(manuscript ). -/
theorem lionsWeakMomentumPhaseTestOnTimeSlice {d : ℕ} (T : ℝ)
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) u G)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) (i : Fin d) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ y, u (t, y) * GKEK.phaseMomentumPartial a i y ∂volume) =
        -∫ y, G (t, y) i * a y ∂volume := by
  let ap : Phase d → ℝ := fun y => GKEK.phaseMomentumPartial a i y
  let F : ℝ → ℝ := fun t => ∫ y, u (t, y) * ap y ∂volume
  let H : ℝ → ℝ := fun t => ∫ y, G (t, y) i * a y ∂volume
  have hapCD : ContDiff ℝ ∞ ap := phaseTestMomentumPartialContDiff a ha.1 i
  have hapSupport : tsupport ap ⊆ tsupport a := phaseTestMomentumPartialTsupport a i
  have hFLoc : LocallyIntegrableOn F (Ioo 0 T) volume :=
    cauchySlicePairingLocallyIntegrable T u hweak.2.2.1 ap hapCD (tsupport a)
      ha.2 hapSupport
  have hHLoc : LocallyIntegrableOn H (Ioo 0 T) volume := by
    let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hGcoord : LocallyMemLpOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
        (fun z => G z i) := by
      intro K hK hKD
      have h := hweak.2.2.2.1 K hK hKD
      have hc := evi.comp_memLp' h
      convert hc using 1
      funext z
      simp [evi]
    simpa [H, evi] using cauchySlicePairingLocallyIntegrable T (fun z => G z i)
      hGcoord a ha.1 (tsupport a) ha.2 (subset_rfl)
  have htestIntegral : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      tsupport b ⊆ Ioo 0 T → ∫ t, b t * (F t + H t) ∂volume = 0 := by
    intro b hb hbCompact hbD
    let χ : ℝ × Phase d → ℝ := fun z => b z.1 * a z.2
    have hχCD : ContDiff ℝ ∞ χ :=
      (hb.comp contDiff_fst).mul (ha.1.comp contDiff_snd)
    have hχTime : tsupport χ ⊆ Prod.fst ⁻¹' tsupport b := by
      change tsupport ((b ∘ Prod.fst) * (a ∘ Prod.snd)) ⊆ _
      exact tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage b continuous_fst)
    have hχPhase : tsupport χ ⊆ Prod.snd ⁻¹' tsupport a := by
      change tsupport ((b ∘ Prod.fst) * (a ∘ Prod.snd)) ⊆ _
      exact tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage a continuous_snd)
    have hχCompact : HasCompactSupport χ := by
      change IsCompact (tsupport χ)
      exact (hbCompact.prod ha.2).of_isClosed_subset (isClosed_tsupport (f := χ))
        (fun z hz => ⟨hχTime hz, hχPhase hz⟩)
    have hχD : tsupport χ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
      intro z hz
      exact ⟨hbD (hχTime hz), mem_univ z.2⟩
    have hpartial (t : ℝ) (y : Phase d) :
        GKEK.spacetimeMomentumPartial χ i (t, y) = b t * ap y := by
      simpa [χ, ap] using phaseTensorMomentumPartial b a ha.1 i t y
    have hweak' := hweak.2.2.2.2 χ ⟨hχCD, hχCompact⟩ hχD i
    let μT : Measure ℝ := volume.restrict (Ioo 0 T)
    have hmeasure : volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) =
        μT.prod volume := by
      dsimp [μT]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp
    rw [hmeasure] at hweak'
    let fL : ℝ × Phase d → ℝ := fun z => u z * GKEK.spacetimeMomentumPartial χ i z
    let fR : ℝ × Phase d → ℝ := fun z => G z i * χ z
    have hScompact : IsCompact (tsupport b ×ˢ tsupport a) := hbCompact.prod ha.2
    have hSD : tsupport b ×ˢ tsupport a ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact ⟨hbD ht, mem_univ y⟩
    have huMem := hweak.2.2.1 (tsupport b ×ˢ tsupport a) hScompact hSD
    have hGMem := hweak.2.2.2.1 (tsupport b ×ˢ tsupport a) hScompact hSD
    have hfinite : IsFiniteMeasure (volume.restrict (tsupport b ×ˢ tsupport a)) :=
      ⟨by simpa using hScompact.measure_lt_top⟩
    have huInt : Integrable u (volume.restrict (tsupport b ×ˢ tsupport a)) :=
      huMem.integrable (by norm_num)
    have hGInt : Integrable G (volume.restrict (tsupport b ×ˢ tsupport a)) :=
      hGMem.integrable (by norm_num)
    have hapBound : ∃ C : ℝ, ∀ y, ‖ap y‖ ≤ C :=
      hapCD.continuous.bounded_above_of_compact_support
        (ha.2.of_isClosed_subset (isClosed_tsupport (f := ap)) hapSupport)
    obtain ⟨Cap, hCap⟩ := hapBound
    obtain ⟨Cb, hCb⟩ := hb.continuous.bounded_above_of_compact_support hbCompact
    obtain ⟨Ca, hCa⟩ := ha.1.continuous.bounded_above_of_compact_support ha.2
    let Bb : ℝ := max Cb 0
    let Bap : ℝ := max Cap 0
    let Ba : ℝ := max Ca 0
    have hcoeffL : AEStronglyMeasurable
        (fun z : ℝ × Phase d => b z.1 * ap z.2)
        (volume.restrict (tsupport b ×ˢ tsupport a)) := by
      exact ((hb.continuous.comp continuous_fst).mul (hapCD.continuous.comp continuous_snd))
        |>.aestronglyMeasurable
    have hcoeffLbound : ∀ᵐ z ∂(volume.restrict (tsupport b ×ˢ tsupport a)),
        ‖b z.1 * ap z.2‖ ≤ Bb * Bap := by
      apply ae_restrict_of_forall_mem hScompact.measurableSet
      intro z hz
      rw [norm_mul]
      exact mul_le_mul ((hCb z.1).trans (le_max_left _ _))
        ((hCap z.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    have hfLintOn : IntegrableOn (fun z => u z * (b z.1 * ap z.2))
        (tsupport b ×ˢ tsupport a) volume := by
      change Integrable (fun z => u z * (b z.1 * ap z.2))
        (volume.restrict (tsupport b ×ˢ tsupport a))
      simpa only [mul_comm, mul_left_comm, mul_assoc] using
        huInt.bdd_mul hcoeffL hcoeffLbound
    let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hGcoordInt := evi.integrable_comp hGInt
    have hcoeffR : AEStronglyMeasurable χ
        (volume.restrict (tsupport b ×ˢ tsupport a)) :=
      hχCD.continuous.aestronglyMeasurable
    have hcoeffRbound : ∀ᵐ z ∂(volume.restrict (tsupport b ×ˢ tsupport a)),
        ‖χ z‖ ≤ Bb * Ba := by
      apply ae_restrict_of_forall_mem hScompact.measurableSet
      intro z hz
      rw [norm_mul]
      exact mul_le_mul ((hCb z.1).trans (le_max_left _ _))
        ((hCa z.2).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    have hfRIntOn : IntegrableOn (fun z => G z i * χ z)
        (tsupport b ×ˢ tsupport a) volume := by
      change Integrable (fun z => G z i * χ z)
        (volume.restrict (tsupport b ×ˢ tsupport a))
      simpa [evi, mul_comm, mul_left_comm, mul_assoc] using
        hGcoordInt.bdd_mul hcoeffR hcoeffRbound
    have hcoeffLzero : ∀ z ∉ tsupport b ×ˢ tsupport a,
        b z.1 * ap z.2 = 0 := by
      intro z hz
      rcases not_and_or.mp hz with ht | hy
      · have hb0 : b z.1 = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [hb0]
      · have ha0 : a z.2 = 0 := image_eq_zero_of_notMem_tsupport hy
        have hap0 : ap z.2 = 0 := by
          exact phaseTestMomentumPartialZeroOutside a z.2 i hy
        simp [hap0]
    have hcoeffRzero : ∀ z ∉ tsupport b ×ˢ tsupport a, χ z = 0 := by
      intro z hz
      rcases not_and_or.mp hz with ht | hy
      · simp [χ, image_eq_zero_of_notMem_tsupport ht]
      · simp [χ, image_eq_zero_of_notMem_tsupport hy]
    have hfLint : Integrable fL volume := by
      have hind := hfLintOn.integrable_indicator hScompact.measurableSet
      have heq : (tsupport b ×ˢ tsupport a).indicator
          (fun z => u z * (b z.1 * ap z.2)) = fL := by
        funext z
        by_cases hz : z ∈ tsupport b ×ˢ tsupport a
        · simp [hz, fL, hpartial]
        · simp [hz, fL, hpartial, hcoeffLzero z hz]
      simpa [heq] using hind
    have hfR : Integrable fR volume := by
      have hind := hfRIntOn.integrable_indicator hScompact.measurableSet
      have heq : (tsupport b ×ˢ tsupport a).indicator
          (fun z => G z i * χ z) = fR := by
        funext z
        by_cases hz : z ∈ tsupport b ×ˢ tsupport a
        · simp [hz, fR]
        · simp [hz, fR, hcoeffRzero z hz]
      simpa [heq] using hind
    have hfLProd : Integrable fL (μT.prod volume) := by
      have h := Integrable.mono_measure hfLint
        (Measure.restrict_le_self :
          volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) ≤ volume)
      rw [hmeasure] at h
      exact h
    have hfRProd : Integrable fR (μT.prod volume) := by
      have h := Integrable.mono_measure hfR
        (Measure.restrict_le_self :
          volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) ≤ volume)
      rw [hmeasure] at h
      exact h
    have hleftFubini := integral_prod fL hfLProd
    have hrightFubini := integral_prod fR hfRProd
    have hleftIterInt : Integrable (fun t => b t * F t) μT := by
      have h := hfLProd.integral_prod_left
      apply h.congr
      filter_upwards with t
      have heq : (fun y => fL (t, y)) = fun y => b t * (u (t, y) * ap y) := by
        funext y
        simp [fL, hpartial]
        ring
      rw [heq, integral_const_mul]
    have hrightIterInt : Integrable (fun t => b t * H t) μT := by
      have h := hfRProd.integral_prod_left
      apply h.congr
      filter_upwards with t
      have heq : (fun y => fR (t, y)) = fun y => b t * (G (t, y) i * a y) := by
        funext y
        simp [fR, χ]
        ring
      rw [heq, integral_const_mul]
    have hleftIter :
        (∫ z, fL z ∂(μT.prod volume)) = ∫ t, b t * F t ∂μT := by
      rw [hleftFubini]
      apply integral_congr_ae
      filter_upwards with t
      have heq : (fun y => fL (t, y)) = fun y => b t * (u (t, y) * ap y) := by
        funext y
        simp [fL, hpartial]
        ring
      rw [heq, integral_const_mul]
    have hrightIter :
        (∫ z, fR z ∂(μT.prod volume)) = ∫ t, b t * H t ∂μT := by
      rw [hrightFubini]
      apply integral_congr_ae
      filter_upwards with t
      have heq : (fun y => fR (t, y)) = fun y => b t * (G (t, y) i * a y) := by
        funext y
        simp [fR, χ]
        ring
      rw [heq, integral_const_mul]
    have hsum : ∫ t, b t * (F t + H t) ∂μT = 0 := by
      have hweakProd : (∫ z, fL z ∂(μT.prod volume)) =
          -∫ z, fR z ∂(μT.prod volume) := by
        simpa [fL, fR, hpartial, χ, mul_assoc, mul_left_comm, mul_comm] using hweak'
      have hpair : ∫ t, b t * F t ∂μT = -∫ t, b t * H t ∂μT := by
        rw [← hleftIter, ← hrightIter]
        exact hweakProd
      calc
        ∫ t, b t * (F t + H t) ∂μT =
            ∫ t, (b t * F t + b t * H t) ∂μT := by
              congr 1
              funext t
              ring
        _ = (∫ t, b t * F t ∂μT) + (∫ t, b t * H t ∂μT) :=
              integral_add hleftIterInt hrightIterInt
        _ = 0 := by rw [hpair]; simp
    have hfull : ∫ t, b t * (F t + H t) ∂volume = 0 := by
      calc
        ∫ t, b t * (F t + H t) ∂volume =
            ∫ t in Ioo 0 T, b t * (F t + H t) ∂volume := by
              symm
              apply integral_restrict_eq_of_eq_zero_off isOpen_Ioo.measurableSet
              intro t ht
              have hb0 : b t = 0 := image_eq_zero_of_notMem_tsupport (fun hs => ht (hbD hs))
              simp [hb0]
        _ = ∫ t, b t * (F t + H t) ∂μT := rfl
        _ = 0 := hsum
    simpa [F, H, ap] using hfull
  have hsumLoc : LocallyIntegrableOn (fun t => F t + H t) (Ioo 0 T) volume :=
    hFLoc.add hHLoc
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsumLoc htestIntegral
  filter_upwards [(ae_restrict_iff' isOpen_Ioo.measurableSet).2 hae] with t ht
  change F t + H t = 0 at ht
  change F t = -H t
  linarith

end GKEK.Internal.Cauchy

end
