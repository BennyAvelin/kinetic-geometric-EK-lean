/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyTimeProductLocallyMemLp
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Weak momentum gradients under a time product
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private theorem forceEnergyTimeProductWeakMomentumPartialContDiff
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) := hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) := by
    exact (contDiff_fst.comp contDiff_fst).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem forceEnergyTimeProductWeakMomentumPartialZeroOutside
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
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

private theorem forceEnergyTimeProductWeakMomentumPartialTsupport
    (ψ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ tsupport ψ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial ψ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzψ
    have hzero := forceEnergyTimeProductWeakMomentumPartialZeroOutside ψ z i hzψ
    have hne : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

set_option linter.style.haveILetI false in
private theorem forceEnergyTimeProductWeakMomentumLocallyIntegrable
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → β)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchyForceEnergyTimeProductWeakMomentumFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem forceEnergyTimeProductWeakMomentumPhaseLocallyIntegrable
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (Phase d)) (hD : IsOpen D) (f : Phase d → β)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [MeasureTheory.locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI instCauchyForceEnergyTimeProductWeakMomentumPhaseFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem forceEnergyTimeProductWeakMomentumIntegralIdentity
    (D : Set (Phase d)) (a : Phase d → ℝ) (G : Phase d → Pos d)
    (b : ℝ → ℝ) (hb : Continuous b)
    (ha : GKEK.HasWeakMomentumGradientOn D a G)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ univ ×ˢ D) (i : Fin d) :
    ∫ z in univ ×ˢ D,
        b z.1 * (a z.2 * GKEK.spacetimeMomentumPartial ψ i z) ∂volume =
      -∫ z in univ ×ˢ D, b z.1 * (G z.2 i * ψ z) ∂volume := by
  let E : Set (ℝ × Phase d) := univ ×ˢ D
  have hE : IsOpen E := isOpen_univ.prod ha.1
  have hAlp : LocallyMemLpOn volume E (fun z : ℝ × Phase d => a z.2) := by
    have h := (forceEnergyTimeProductLocallyMemLp D a (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp ha.2.2.1
    simpa [E] using h
  have hGlp : LocallyMemLpOn volume E (fun z : ℝ × Phase d => G z.2) := by
    have h := (forceEnergyTimeProductLocallyMemLp D G (fun _ => (1 : ℝ))
      continuous_const ⟨0, by norm_num⟩).mp ha.2.2.2.1
    simpa [E] using h
  have hAint : LocallyIntegrableOn (fun z : ℝ × Phase d => a z.2) E volume :=
    forceEnergyTimeProductWeakMomentumLocallyIntegrable E hE _ hAlp
  have hGintV : LocallyIntegrableOn (fun z : ℝ × Phase d => G z.2) E volume :=
    forceEnergyTimeProductWeakMomentumLocallyIntegrable E hE _ hGlp
  let evi : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hGint : LocallyIntegrableOn (fun z : ℝ × Phase d => G z.2 i) E volume := by
    have h := evi.locallyIntegrableOn_comp hGintV
    change LocallyIntegrableOn (fun z : ℝ × Phase d => evi (G z.2)) E volume
    exact h
  have hpartCD : ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) :=
    forceEnergyTimeProductWeakMomentumPartialContDiff ψ hψ.1 i
  have hleftCoeff : Continuous
      (fun z : ℝ × Phase d => b z.1 * GKEK.spacetimeMomentumPartial ψ i z) :=
    hb.comp continuous_fst |>.mul hpartCD.continuous
  have hrightCoeff : Continuous (fun z : ℝ × Phase d => b z.1 * ψ z) :=
    (hb.comp continuous_fst).mul hψ.1.continuous
  let fL : ℝ × Phase d → ℝ := fun z =>
    a z.2 * (b z.1 * GKEK.spacetimeMomentumPartial ψ i z)
  let fR : ℝ × Phase d → ℝ := fun z =>
    G z.2 i * (b z.1 * ψ z)
  have hleftLoc : LocallyIntegrableOn fL E volume := by
    exact hAint.mul_continuousOn hleftCoeff.continuousOn hE.isLocallyClosed
  have hrightLoc : LocallyIntegrableOn fR E volume := by
    exact hGint.mul_continuousOn hrightCoeff.continuousOn hE.isLocallyClosed
  have hleftSupport : tsupport fL ⊆ tsupport ψ := by
    change tsupport (fun z => a z.2 * (b z.1 *
      GKEK.spacetimeMomentumPartial ψ i z)) ⊆ tsupport ψ
    exact tsupport_mul_subset_right.trans
      (tsupport_mul_subset_right.trans
        (forceEnergyTimeProductWeakMomentumPartialTsupport ψ i))
  have hrightSupport : tsupport fR ⊆ tsupport ψ := by
    change tsupport (fun z => G z.2 i * (b z.1 * ψ z)) ⊆ tsupport ψ
    exact tsupport_mul_subset_right.trans tsupport_mul_subset_right
  have hψK : IsCompact (tsupport ψ) := hψ.2
  have hψKsub : tsupport ψ ⊆ E := by simpa [E] using hψD
  have hleftOn : IntegrableOn fL (tsupport ψ) volume :=
    hleftLoc.integrableOn_compact_subset hψKsub hψK
  have hrightOn : IntegrableOn fR (tsupport ψ) volume :=
    hrightLoc.integrableOn_compact_subset hψKsub hψK
  have hleftVolume : Integrable fL volume := by
    have h := hleftOn.integrable_indicator hψK.measurableSet
    have heq : (tsupport ψ).indicator fL = fL := by
      funext z
      by_cases hz : z ∈ tsupport ψ
      · simp [hz]
      · have hz0 : fL z = 0 := by
          by_contra hne
          exact hz (hleftSupport
            (subset_tsupport fL (by simpa [Function.mem_support] using hne)))
        simp [hz, hz0]
    simpa [heq] using h
  have hrightVolume : Integrable fR volume := by
    have h := hrightOn.integrable_indicator hψK.measurableSet
    have heq : (tsupport ψ).indicator fR = fR := by
      funext z
      by_cases hz : z ∈ tsupport ψ
      · simp [hz]
      · have hz0 : fR z = 0 := by
          by_contra hne
          exact hz (hrightSupport
            (subset_tsupport fR (by simpa [Function.mem_support] using hne)))
        simp [hz, hz0]
    simpa [heq] using h
  have hleftProd : Integrable fL (volume.prod (volume.restrict D)) := by
    have h := hleftVolume.mono_measure (Measure.restrict_le_self : volume.restrict E ≤ volume)
    have heq : volume.restrict E = volume.prod (volume.restrict D) := by
      dsimp [E]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp
    rw [← heq]
    exact h
  have hrightProd : Integrable fR (volume.prod (volume.restrict D)) := by
    have h := hrightVolume.mono_measure (Measure.restrict_le_self : volume.restrict E ≤ volume)
    have heq : volume.restrict E = volume.prod (volume.restrict D) := by
      dsimp [E]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp
    rw [← heq]
    exact h
  have hslice (t : ℝ) :
      ∫ x in D, a x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
        -∫ x in D, G x i * ψ (t, x) ∂volume := by
    let ψt : Phase d → ℝ := fun x => ψ (t, x)
    have hψtCD : ContDiff ℝ ∞ ψt := hψ.1.comp (by fun_prop)
    have hKx : IsCompact (Prod.snd '' tsupport ψ) :=
      hψ.2.image continuous_snd
    have hψtSupport : tsupport ψt ⊆ Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull : x ∈ (fun x : Phase d => (t, x)) ⁻¹' tsupport ψ :=
        tsupport_comp_subset_preimage ψ (by fun_prop) hx
      exact ⟨(t, x), hpull, rfl⟩
    have hψtCompact : HasCompactSupport ψt := by
      change IsCompact (tsupport ψt)
      exact hKx.of_isClosed_subset (isClosed_tsupport (f := ψt)) hψtSupport
    have hψtD : tsupport ψt ⊆ D := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hψtSupport hx
      exact (hψD hz).2
    have hweak := ha.2.2.2.2 ψt ⟨hψtCD, hψtCompact⟩ hψtD i
    have hpartial (x : Phase d) :
        GKEK.phaseMomentumPartial ψt i x =
          GKEK.spacetimeMomentumPartial ψ i (t, x) := rfl
    have hweak' :
        ∫ x in D, a x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
          -∫ x in D, G x i * ψ (t, x) ∂volume := by
      calc
        ∫ x in D, a x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume
            = ∫ x in D, a x * GKEK.phaseMomentumPartial ψt i x ∂volume := by
                apply setIntegral_congr_fun ha.1.measurableSet
                intro x hx
                exact congrArg (fun y : ℝ => a x * y) (hpartial x).symm
        _ = -∫ x in D, G x i * ψ (t, x) ∂volume := hweak
    exact hweak'
  have hsliceRestrict (t : ℝ) :
      (∫ x, a x * GKEK.spacetimeMomentumPartial ψ i (t, x)
          ∂(volume.restrict D)) =
        -∫ x, G x i * ψ (t, x) ∂(volume.restrict D) := by
    simpa using hslice t
  have hiter :
      (∫ t, b t * ∫ x, a x * GKEK.spacetimeMomentumPartial ψ i (t, x)
          ∂(volume.restrict D) ∂volume) =
        -∫ t, b t * ∫ x, G x i * ψ (t, x) ∂(volume.restrict D) ∂volume := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    rw [hsliceRestrict t]
    ring
  have hleftFubini := integral_prod fL hleftProd
  have hrightFubini := integral_prod fR hrightProd
  have hleftIter :
      (∫ z, fL z ∂(volume.prod (volume.restrict D))) =
        ∫ t, b t * ∫ x, a x * GKEK.spacetimeMomentumPartial ψ i (t, x)
          ∂(volume.restrict D) ∂volume := by
    rw [hleftFubini]
    apply integral_congr_ae
    filter_upwards with t
    have heq : (fun x => fL (t, x)) = fun x =>
        b t * (a x * GKEK.spacetimeMomentumPartial ψ i (t, x)) := by
      funext x
      simp [fL]
      ring
    rw [heq, integral_const_mul]
  have hrightIter :
      (∫ z, fR z ∂(volume.prod (volume.restrict D))) =
        ∫ t, b t * ∫ x, G x i * ψ (t, x) ∂(volume.restrict D) ∂volume := by
    rw [hrightFubini]
    apply integral_congr_ae
    filter_upwards with t
    have heq : (fun x => fR (t, x)) = fun x =>
        b t * (G x i * ψ (t, x)) := by
      funext x
      simp [fR]
      ring
    rw [heq, integral_const_mul]
  have hresult :
      ∫ z, fL z ∂(volume.prod (volume.restrict D)) =
        -∫ z, fR z ∂(volume.prod (volume.restrict D)) := by
    calc
      ∫ z, fL z ∂(volume.prod (volume.restrict D))
          = ∫ t, b t * ∫ x, a x * GKEK.spacetimeMomentumPartial ψ i (t, x)
                ∂(volume.restrict D) ∂volume := hleftIter
      _ = -∫ t, b t * ∫ x, G x i * ψ (t, x) ∂(volume.restrict D) ∂volume := hiter
      _ = -∫ z, fR z ∂(volume.prod (volume.restrict D)) := by
              rw [hrightIter]
  have hresultSet :
      ∫ z in E, fL z ∂volume = -∫ z in E, fR z ∂volume := by
    have hmeasure : volume.restrict E = volume.prod (volume.restrict D) := by
      dsimp [E]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp
    rw [← hmeasure] at hresult
    simpa [fL, fR, E, mul_assoc, mul_left_comm, mul_comm] using hresult
  simpa [fL, fR, E, mul_assoc, mul_left_comm, mul_comm] using hresultSet

private theorem forceEnergyTimeProductWeakMomentumTimeBump
    (b : ℝ → ℝ) (hb : Continuous b) (hbne : ∃ t, b t ≠ 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∫ t, η t * b t ∂volume) ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := hbne
  have hnorm : 0 < ‖b t₀‖ := norm_pos_iff.mpr ht₀
  let S : Set ℝ := b ⁻¹' Metric.ball (b t₀) (‖b t₀‖ / 2)
  have hSopen : IsOpen S := Metric.isOpen_ball.preimage hb
  have ht₀S : t₀ ∈ S := by
    change b t₀ ∈ Metric.ball (b t₀) (‖b t₀‖ / 2)
    rw [Metric.mem_ball, dist_self]
    exact half_pos hnorm
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hSopen t₀ ht₀S
  let β : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let η : ℝ → ℝ := β.normed volume
  have hβmass : 0 < ∫ t, β t ∂volume := β.integral_pos
  have hβcenter : β t₀ = 1 := by
    apply β.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_self]
    exact le_of_lt β.rIn_pos
  have hηcenter : 0 < η t₀ := by
    change 0 < β.normed volume t₀
    rw [ContDiffBump.normed_def, hβcenter]
    exact one_div_pos.mpr hβmass
  have hηsmooth : ContDiff ℝ ∞ η := by
    exact β.contDiff_normed
  have hηcompact : HasCompactSupport η := by
    exact β.hasCompactSupport_normed
  have hηnonneg (t : ℝ) : 0 ≤ η t := β.nonneg_normed t
  have hηsupport : tsupport η = Metric.closedBall t₀ (r / 2) := by
    simpa [η, β] using (β.tsupport_normed_eq (μ := volume))
  let s : ℝ := if b t₀ < 0 then -1 else 1
  have hsign (t : ℝ) (ht : t ∈ Metric.closedBall t₀ (r / 2)) : 0 ≤ s * b t := by
    have htball : t ∈ Metric.ball t₀ r := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hdist : |t - t₀| ≤ r / 2 := by
        have h := Metric.mem_closedBall.mp ht
        simpa [Real.dist_eq] using h
      exact lt_of_le_of_lt hdist (by linarith)
    have hnear : |b t - b t₀| < |b t₀| / 2 := by
      have h := Metric.mem_ball.mp (hrsub htball)
      rw [dist_eq_norm, Real.norm_eq_abs] at h
      simpa [Real.norm_eq_abs] using h
    by_cases hneg : b t₀ < 0
    · have hbt : b t < 0 := by
        have habs : |b t₀| = -b t₀ := abs_of_neg hneg
        nlinarith [(abs_lt.mp hnear).2]
      have hs : s = -1 := by
        dsimp [s]
        exact ite_eq_left hneg
      rw [hs]
      simpa only [neg_one_mul] using neg_nonneg.mpr hbt.le
    · have hpos : 0 < b t₀ := by
        rcases lt_or_gt_of_ne ht₀ with hlt | hgt
        · exact (hneg hlt).elim
        · exact hgt
      have hbt : 0 < b t := by
        have habs : |b t₀| = b t₀ := abs_of_pos hpos
        nlinarith [(abs_lt.mp hnear).1]
      have hs : s = 1 := by
        dsimp [s]
        exact ite_eq_right hneg
      rw [hs]
      simpa only [one_mul] using hbt.le
  let F : ℝ → ℝ := fun t => s * (η t * b t)
  have hFcont : Continuous F := by
    exact continuous_const.mul (hηsmooth.continuous.mul hb)
  have hFcompact : HasCompactSupport F := by
    have hηb : HasCompactSupport (fun t => η t * b t) := hηcompact.mul_right
    change HasCompactSupport (fun t => (fun _ : ℝ => s) t * (η t * b t))
    exact hηb.mul_left
  have hFnonneg (t : ℝ) : 0 ≤ F t := by
    by_cases hηzero : η t = 0
    · simp [F, hηzero]
    · have htSupport : t ∈ tsupport η :=
        subset_tsupport η (by simpa [Function.mem_support] using hηzero)
      have htBall : t ∈ Metric.closedBall t₀ (r / 2) := by
        simpa [hηsupport] using htSupport
      have hsb := hsign t htBall
      have hηt := hηnonneg t
      dsimp [F]
      nlinarith [mul_nonneg hηt hsb]
  have hFcenter : F t₀ ≠ 0 := by
    have hsne : s ≠ 0 := by
      by_cases hneg : b t₀ < 0 <;> simp [s, hneg]
    exact mul_ne_zero hsne (mul_ne_zero hηcenter.ne' ht₀)
  have hFintpos : 0 < ∫ t, F t ∂volume :=
    hFcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hFcompact hFnonneg hFcenter
  have htime : (∫ t, η t * b t ∂volume) ≠ 0 := by
    intro hzero
    have hFzero : ∫ t, F t ∂volume = 0 := by
      dsimp [F]
      rw [integral_const_mul, hzero]
      simp
    rw [hFzero] at hFintpos
    exact (lt_irrefl 0) hFintpos
  exact ⟨η, hηsmooth, hηcompact, htime⟩

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); a weak momentum gradient is
preserved when both the function and its representative are multiplied by a continuous time factor
that is nonzero somewhere. -/
theorem forceEnergyTimeProductWeakMomentum
    (D : Set (Phase d)) (a : Phase d → ℝ) (G : Phase d → Pos d)
    (b : ℝ → ℝ) (hb : Continuous b) (hbne : ∃ t, b t ≠ 0) :
    GKEK.HasWeakMomentumGradientOn D a G ↔
      GKEK.HasWeakMomentumGradientSpacetimeOn (univ ×ˢ D)
        (fun z : ℝ × Phase d => b z.1 * a z.2)
        (fun z : ℝ × Phase d => b z.1 • G z.2) := by
  constructor
  · intro ha
    have hAlp : LocallyMemLpOn volume (univ ×ˢ D)
        (fun z : ℝ × Phase d => b z.1 * a z.2) := by
      have h := (forceEnergyTimeProductLocallyMemLp D a b hb hbne).mp ha.2.2.1
      simpa [smul_eq_mul] using h
    have hGlp : LocallyMemLpOn volume (univ ×ˢ D)
        (fun z : ℝ × Phase d => b z.1 • G z.2) :=
      (forceEnergyTimeProductLocallyMemLp D G b hb hbne).mp ha.2.2.2.1
    have hGint := forceEnergyTimeProductWeakMomentumLocallyIntegrable
      (univ ×ˢ D) (isOpen_univ.prod ha.1) _ hGlp
    refine ⟨isOpen_univ.prod ha.1, hGint.aestronglyMeasurable, hAlp, hGlp, ?_⟩
    intro ψ hψ hψD i
    simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      forceEnergyTimeProductWeakMomentumIntegralIdentity D a G b hb ha ψ hψ hψD i
  · intro hsp
    have hD : IsOpen D := by
      have hmap : Continuous (fun x : Phase d => ((0 : ℝ), x)) :=
        continuous_const.prodMk continuous_id
      have hpre : IsOpen ((fun x : Phase d => ((0 : ℝ), x)) ⁻¹' (univ ×ˢ D)) :=
        hsp.1.preimage hmap
      simpa using hpre
    have haLp : LocallyMemLpOn volume D a := by
      have h := (forceEnergyTimeProductLocallyMemLp D a b hb hbne).mpr hsp.2.2.1
      simpa [smul_eq_mul] using h
    have hGLp : LocallyMemLpOn volume D G :=
      (forceEnergyTimeProductLocallyMemLp D G b hb hbne).mpr hsp.2.2.2.1
    have hGInt := forceEnergyTimeProductWeakMomentumPhaseLocallyIntegrable D hD G hGLp
    have hGmeas : AEStronglyMeasurable G (volume.restrict D) :=
      hGInt.aestronglyMeasurable
    obtain ⟨η, hηCD, hηcompact, hηb⟩ :=
      forceEnergyTimeProductWeakMomentumTimeBump b hb hbne
    refine ⟨hD, hGmeas, haLp, hGLp, ?_⟩
    intro ψ hψ hψD i
    let χ : ℝ × Phase d → ℝ := fun z => η z.1 * ψ z.2
    have hχCD : ContDiff ℝ ∞ χ := by
      exact (hηCD.comp contDiff_fst).mul (hψ.1.comp contDiff_snd)
    have hχtimeSupport : tsupport χ ⊆ Prod.fst ⁻¹' tsupport η := by
      change tsupport ((η ∘ Prod.fst) * (ψ ∘ Prod.snd)) ⊆ _
      exact tsupport_mul_subset_left.trans
        (tsupport_comp_subset_preimage η continuous_fst)
    have hχphaseSupport : tsupport χ ⊆ Prod.snd ⁻¹' tsupport ψ := by
      change tsupport ((η ∘ Prod.fst) * (ψ ∘ Prod.snd)) ⊆ _
      exact tsupport_mul_subset_right.trans
        (tsupport_comp_subset_preimage ψ continuous_snd)
    have hχcompact : HasCompactSupport χ := by
      change IsCompact (tsupport χ)
      apply (hηcompact.prod hψ.2).of_isClosed_subset (isClosed_tsupport (f := χ))
      intro z hz
      exact ⟨hχtimeSupport hz, hχphaseSupport hz⟩
    have hχD : tsupport χ ⊆ univ ×ˢ D := by
      intro z hz
      exact ⟨mem_univ z.1, hψD (hχphaseSupport hz)⟩
    have hχtest : GKEK.IsSmoothCompactTimePhaseTest χ := ⟨hχCD, hχcompact⟩
    have hpartial (t : ℝ) (x : Phase d) :
        GKEK.spacetimeMomentumPartial χ i (t, x) =
          η t * GKEK.phaseMomentumPartial ψ i x := by
      let sl : Pos d → ℝ := fun p => ψ (Phase.mk x.q p)
      have hslCD : ContDiff ℝ ∞ sl := by
        exact hψ.1.comp (by
          change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
          exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
      have hslDiff : DifferentiableAt ℝ sl x.p :=
        (hslCD.differentiable (by simp)).differentiableAt
      change fderiv ℝ (fun p => η t * sl p) x.p (EuclideanSpace.single i 1) = _
      rw [fderiv_const_mul hslDiff]
      simp [GKEK.phaseMomentumPartial, sl, smul_eq_mul]
    have hweak := hsp.2.2.2.2 χ hχtest hχD i
    let μT : Measure ℝ := volume
    let μX : Measure (Phase d) := volume.restrict D
    have hmeasure : (volume : Measure (ℝ × Phase d)).restrict (univ ×ˢ D) = μT.prod μX := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      simp [μT, μX]
    rw [hmeasure] at hweak
    let A : ℝ := ∫ t, η t * b t ∂volume
    have hleftFactor :
        (∫ z, b z.1 * a z.2 * GKEK.spacetimeMomentumPartial χ i z
            ∂(μT.prod μX)) =
          A * ∫ x in D, a x * GKEK.phaseMomentumPartial ψ i x ∂volume := by
      have hcongr :
          (fun z : ℝ × Phase d =>
            b z.1 * a z.2 * GKEK.spacetimeMomentumPartial χ i z) =
          (fun z => (η z.1 * b z.1) *
            (a z.2 * GKEK.phaseMomentumPartial ψ i z.2)) := by
        funext z
        rw [hpartial]
        ring
      rw [hcongr]
      rw [integral_prod_mul (fun t => η t * b t)
        (fun x => a x * GKEK.phaseMomentumPartial ψ i x)]
    have hrightFactor :
        (∫ z, ((b z.1 • G z.2) i) * χ z
            ∂(μT.prod μX)) =
          A * ∫ x in D, G x i * ψ x ∂volume := by
      have hcongr :
          (fun z : ℝ × Phase d => ((b z.1 • G z.2) i) * χ z) =
          (fun z => (η z.1 * b z.1) * (G z.2 i * ψ z.2)) := by
        funext z
        simp [χ, smul_eq_mul]
        ring
      rw [hcongr]
      rw [integral_prod_mul (fun t => η t * b t) (fun x => G x i * ψ x)]
    have hcancel :
        A * (∫ x in D, a x * GKEK.phaseMomentumPartial ψ i x ∂volume) =
          -(A * ∫ x in D, G x i * ψ x ∂volume) := by
        rw [hleftFactor, hrightFactor] at hweak
        exact hweak
    have hcancel' :
        A * (∫ x in D, a x * GKEK.phaseMomentumPartial ψ i x ∂volume) =
          A * (-(∫ x in D, G x i * ψ x ∂volume)) := by
      calc
        _ = -(A * ∫ x in D, G x i * ψ x ∂volume) := hcancel
        _ = _ := by ring
    have hphase :
        (∫ x in D, a x * GKEK.phaseMomentumPartial ψ i x ∂volume) =
          -(∫ x in D, G x i * ψ x ∂volume) :=
      mul_left_cancel₀ hηb hcancel'
    exact hphase

end GKEK.Internal.Cauchy

end
