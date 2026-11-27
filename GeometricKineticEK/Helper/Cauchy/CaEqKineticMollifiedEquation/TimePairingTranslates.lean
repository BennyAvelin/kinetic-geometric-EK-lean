/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.FiberKernelIntegrable
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Time mollification of compactly supported pairings
-/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). Time convolution may be
transferred across a compactly supported spacetime pairing. -/
theorem spacetimeTimeMollify_pairing_translates {d : ℕ}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (I : Set ℝ) (D D' : Set (Phase d))
    (hD'D : D' ⊆ D) (θ : ℝ → ℝ) (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (J : Set ℝ) (hJI : J ⊆ I)
    (hshift : ∀ t ∈ J, ∀ a ∈ tsupport θ, t - a ∈ I)
    (f : ℝ × Phase d → E)
    (hf : LocallyIntegrableOn f (I ×ˢ D') (volume.prod volume))
    (L : E →L[ℝ] F →L[ℝ] ℝ) (b : ℝ × Phase d → F)
    (hb : StronglyMeasurable b) (hbc : HasCompactSupport b)
    (hbD : tsupport b ⊆ J ×ˢ D') (B : ℝ) (hB : ∀ z, ‖b z‖ ≤ B) :
    let g : ℝ × Phase d → E := fun z => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume
    let r : ℝ → ℝ := fun a => θ a *
      (∫ z in I ×ˢ D, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume))
    IntegrableOn (fun z => L (g z) (b z)) (I ×ˢ D) (volume.prod volume) ∧
      Integrable r volume ∧
      (∫ z in I ×ˢ D, L (g z) (b z) ∂(volume.prod volume)) = ∫ a, r a ∂volume := by
  classical
  let T : Set ℝ := Prod.fst '' tsupport b
  let K : Set (Phase d) := Prod.snd '' tsupport b
  let S : Set ℝ := (fun z : ℝ × ℝ => z.1 - z.2) '' (T ×ˢ tsupport θ)
  have hbc' : IsCompact (tsupport b) := by
    change HasCompactSupport b at hbc
    exact hbc
  have hθc' : IsCompact (tsupport θ) := by
    change HasCompactSupport θ at hθc
    exact hθc
  have hTcompact : IsCompact T := by
    dsimp [T]
    exact hbc'.image continuous_fst
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hbc'.image continuous_snd
  have hScompact : IsCompact S := by
    dsimp [S]
    exact (hTcompact.prod hθc').image (continuous_fst.sub continuous_snd)
  have hTsubset : T ⊆ J := by
    intro t ht
    rcases ht with ⟨z, hz, rfl⟩
    exact (mem_prod.mp (hbD hz)).1
  have hKsubset : K ⊆ D' := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    exact (mem_prod.mp (hbD hz)).2
  have hSsubset : S ⊆ I := by
    intro s hs
    rcases hs with ⟨⟨t, a⟩, ht, rfl⟩
    exact hshift t (hTsubset (mem_prod.mp ht).1) a (mem_prod.mp ht).2
  have hSKcompact : IsCompact (S ×ˢ K) := hScompact.prod hKcompact
  have hSKsubset : S ×ˢ K ⊆ I ×ˢ D' := by
    intro z hz
    exact mem_prod.mpr ⟨hSsubset (mem_prod.mp hz).1, hKsubset (mem_prod.mp hz).2⟩
  have hfSK : IntegrableOn f (S ×ˢ K) (volume.prod volume) :=
    hf.integrableOn_compact_subset hSKsubset hSKcompact
  have hθbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖θ a‖ ≤ M := by
    obtain ⟨M, hM⟩ := hθ.bounded_above_of_compact_support hθc
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro a
    exact (hM a).trans (le_max_left _ _)
  have hTfinite : volume T < (∞ : ℝ≥0∞) :=
    IsFiniteMeasureOnCompacts.lt_top_of_isCompact hTcompact
  have hfSKswap : IntegrableOn (fun z : Phase d × ℝ => f (z.2,z.1))
      (K ×ˢ S) (volume.prod volume) := hfSK.swap
  rcases hθbound with ⟨M, hM0, hM⟩
  let k : ℝ × ℝ → ℝ := fun z => θ (z.1-z.2)
  have hk : Measurable k := by
    exact hθ.measurable.comp (measurable_fst.sub measurable_snd)
  let f' : Phase d × ℝ → E := fun z => f (z.2,z.1)
  have hFiber : Integrable
      (fun p : (Phase d × ℝ) × ℝ => k (p.1.2,p.2) • f' (p.1.1,p.2))
      (((volume.restrict K).prod (volume.restrict T)).prod (volume.restrict S)) := by
    exact GKEK.Internal.Cauchy.integrable_fiberKernel_on_rectangles
      volume volume K T S hTfinite k hk M (by
        intro z
        simpa [k] using hM (z.1-z.2)) f' hfSKswap
  let b' : Phase d × ℝ → F := fun z => b (z.2,z.1)
  have hb' : StronglyMeasurable b' := by
    exact hb.comp_measurable measurable_swap
  let b'' : (Phase d × ℝ) × ℝ → F := fun p => b' p.1
  have hb'' : StronglyMeasurable b'' := by
    exact hb'.comp_fst
  let Q : (Phase d × ℝ) × ℝ → E :=
    fun p => k (p.1.2,p.2) • f' (p.1.1,p.2)
  have hPair : Integrable (fun p => L (Q p) (b'' p))
      (((volume.restrict K).prod (volume.restrict T)).prod (volume.restrict S)) := by
    have hsm : AEStronglyMeasurable (fun p => L (Q p) (b'' p))
        (((volume.restrict K).prod (volume.restrict T)).prod (volume.restrict S)) :=
      L.aestronglyMeasurable_comp₂ hFiber.aestronglyMeasurable hb''.aestronglyMeasurable
    have hmajor : Integrable (fun p => ‖L‖ * ‖Q p‖ * max B 0)
        (((volume.restrict K).prod (volume.restrict T)).prod (volume.restrict S)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hFiber.norm.const_mul ‖L‖).mul_const (max B 0))
    refine Integrable.mono' hmajor hsm ?_
    filter_upwards with p
    have hbnd : ‖b'' p‖ ≤ max B 0 := (hB (p.1.2,p.1.1)).trans (le_max_left B 0)
    calc
      ‖L (Q p) (b'' p)‖ ≤ ‖L‖ * ‖Q p‖ * ‖b'' p‖ := by
        calc
          ‖L (Q p) (b'' p)‖ ≤ ‖L (Q p)‖ * ‖b'' p‖ := (L (Q p)).le_opNorm _
          _ ≤ (‖L‖ * ‖Q p‖) * ‖b'' p‖ := by gcongr; exact L.le_opNorm _
          _ = ‖L‖ * ‖Q p‖ * ‖b'' p‖ := by ring
      _ ≤ ‖L‖ * ‖Q p‖ * max B 0 := by gcongr
  let μKT : Measure (Phase d × ℝ) :=
    (volume.restrict K).prod (volume.restrict T)
  let μS : Measure ℝ := volume.restrict S
  let q : Phase d × ℝ → ℝ → E := fun z a => θ (z.2-a) • f (a,z.1)
  have hQ : Integrable (fun z => ∫ a, q z a ∂μS) μKT := by
    simpa [μKT, μS, q, Q, b'', b', f', k] using hFiber.integral_prod_left
  have hMem : ∀ᵐ z : Phase d × ℝ ∂μKT, z ∈ K ×ˢ T := by
    change ∀ᵐ z ∂((volume.restrict K).prod (volume.restrict T)), z ∈ K ×ˢ T
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hKcompact.measurableSet.prod hTcompact.measurableSet)
  have hSmeas : MeasurableSet S := hScompact.measurableSet
  have hOuterEq : (fun z : Phase d × ℝ => ∫ a, L (q z a) (b' z) ∂μS) =ᵐ[μKT]
      (fun z => L (∫ a, q z a ∂volume) (b' z)) := by
    filter_upwards [hFiber.prod_right_ae, hMem] with z hq hz
    rcases mem_prod.mp hz with ⟨hzK, hzT⟩
    have hqSupport : Function.support (q z) ⊆ S := by
      intro a ha
      change q z a ≠ 0 at ha
      dsimp [q] at ha
      by_contra hnot
      have hθzero : θ (z.2-a) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hu
        apply hnot
        refine ⟨(z.2, z.2-a), ?_, ?_⟩
        · exact mem_prod.mpr ⟨hzT, hu⟩
        · simp
      simp [hθzero] at ha
    have hqGlobal : Integrable (q z) volume :=
      (integrableOn_iff_integrable_of_support_subset hqSupport).mp hq
    have hqIntegral : (∫ a, q z a ∂volume) = ∫ a in S, q z a ∂volume := by
      rw [← integral_indicator hSmeas]
      apply integral_congr_ae
      filter_upwards with a
      by_cases ha : a ∈ S
      · simp [ha]
      · have hzero : q z a = 0 := by
          dsimp [q]
          apply smul_eq_zero.mpr
          left
          apply image_eq_zero_of_notMem_tsupport
          intro hu
          apply ha
          refine ⟨(z.2, z.2-a), ?_, ?_⟩
          · exact mem_prod.mpr ⟨hzT, hu⟩
          · simp
        simp [ha, hzero]
    have hLq : Integrable (fun a => L (q z a)) volume := L.integrable_comp hqGlobal
    calc
      ∫ a, L (q z a) (b' z) ∂μS = ∫ a in S, L (q z a) (b' z) ∂volume := rfl
      _ = ∫ a, L (q z a) (b' z) ∂volume := by
        rw [← integral_indicator hSmeas]
        apply integral_congr_ae
        filter_upwards with a
        by_cases ha : a ∈ S
        · simp [ha]
        · have hzero : q z a = 0 := by
            dsimp [q]
            apply smul_eq_zero.mpr
            left
            apply image_eq_zero_of_notMem_tsupport
            intro hu
            apply ha
            refine ⟨(z.2, z.2-a), ?_, ?_⟩
            · exact mem_prod.mpr ⟨hzT, hu⟩
            · simp
          simp [ha, hzero]
      _ = (∫ a, L (q z a) ∂volume) (b' z) :=
        (ContinuousLinearMap.integral_apply hLq (b' z)).symm
      _ = (L (∫ a, q z a ∂volume)) (b' z) := by
        rw [ContinuousLinearMap.integral_comp_comm L hqGlobal]
      _ = L (∫ a, q z a ∂volume) (b' z) := rfl
  have hOuter : Integrable (fun z : Phase d × ℝ =>
      ∫ a, L (q z a) (b' z) ∂μS) μKT := by
    simpa [μKT, μS, q, Q, b'', b', f', k] using hPair.integral_prod_left
  have hOutput : Integrable (fun z : Phase d × ℝ =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) (z.2,z.1))
        (b (z.2,z.1))) μKT := by
    apply hOuter.congr
    filter_upwards [hOuterEq] with z hz
    simpa [q, b'] using hz
  have hOutputOn : IntegrableOn (fun z : Phase d × ℝ =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) (z.2,z.1))
        (b (z.2,z.1))) (K ×ˢ T) (volume.prod volume) := by
    change Integrable _ ((volume.prod volume).restrict (K ×ˢ T))
    rw [← Measure.prod_restrict]
    exact hOutput
  have hPairOn : IntegrableOn (fun z : ℝ × Phase d =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) z) (b z))
      (T ×ˢ K) (volume.prod volume) := by
    simpa [Function.comp_def] using hOutputOn.swap
  have hSupportTK : Function.support (fun z : ℝ × Phase d =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) z) (b z)) ⊆ T ×ˢ K := by
    intro z hz
    have hbz : b z ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    have hzt : z ∈ tsupport b := subset_tsupport b (by simpa [Function.mem_support] using hbz)
    exact mem_prod.mpr ⟨⟨z, hzt, rfl⟩, ⟨z, hzt, rfl⟩⟩
  have hSupportID : Function.support (fun z : ℝ × Phase d =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) z) (b z)) ⊆ I ×ˢ D := by
    intro z hz
    have h := hSupportTK hz
    exact mem_prod.mpr ⟨hJI (hTsubset (mem_prod.mp h).1), hD'D (hKsubset (mem_prod.mp h).2)⟩
  have hPairGlobal : Integrable (fun z : ℝ × Phase d =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) z) (b z))
      (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hSupportTK).mp hPairOn
  have hTargetInt : IntegrableOn (fun z : ℝ × Phase d =>
      L ((fun z : ℝ × Phase d => ∫ a, θ (z.1-a) • f (a,z.2) ∂volume) z) (b z))
      (I ×ˢ D) (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hSupportID).mpr hPairGlobal
  let μA : Measure ℝ := volume.restrict (tsupport θ)
  let μSK : Measure (ℝ × Phase d) := (volume.restrict S).prod (volume.restrict K)
  letI cauchyTimePairingTranslatesFiniteTimeMeasure : IsFiniteMeasure μA :=
    ⟨by simpa [μA] using hθc'.measure_lt_top⟩
  have hfSKμ : Integrable f μSK := by
    change Integrable f ((volume.restrict S).prod (volume.restrict K))
    rw [Measure.prod_restrict]
    exact hfSK
  have hfLift : Integrable (fun p : ℝ × (ℝ × Phase d) => f p.2) (μA.prod μSK) :=
    hfSKμ.comp_snd μA
  have hbShift : StronglyMeasurable (fun p : ℝ × (ℝ × Phase d) =>
      b (p.2.1+p.1,p.2.2)) := by
    apply hb.comp_measurable
    exact (measurable_snd.fst.add measurable_fst).prodMk measurable_snd.snd
  have hShiftPair : Integrable (fun p : ℝ × (ℝ × Phase d) =>
      L (f p.2) (b (p.2.1+p.1,p.2.2))) (μA.prod μSK) := by
    have hsm : AEStronglyMeasurable (fun p : ℝ × (ℝ × Phase d) =>
        L (f p.2) (b (p.2.1+p.1,p.2.2))) (μA.prod μSK) :=
      L.aestronglyMeasurable_comp₂ hfLift.aestronglyMeasurable hbShift.aestronglyMeasurable
    have hmajor : Integrable (fun p : ℝ × (ℝ × Phase d) =>
        ‖L‖ * ‖f p.2‖ * max B 0) (μA.prod μSK) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hfLift.norm.const_mul ‖L‖).mul_const (max B 0))
    refine Integrable.mono' hmajor hsm ?_
    filter_upwards with p
    have hbnd : ‖b (p.2.1+p.1,p.2.2)‖ ≤ max B 0 :=
      (hB (p.2.1+p.1,p.2.2)).trans (le_max_left B 0)
    calc
      ‖L (f p.2) (b (p.2.1+p.1,p.2.2))‖ ≤
          ‖L‖ * ‖f p.2‖ * ‖b (p.2.1+p.1,p.2.2)‖ := by
        calc
          ‖L (f p.2) (b (p.2.1+p.1,p.2.2))‖ ≤
              ‖L (f p.2)‖ * ‖b (p.2.1+p.1,p.2.2)‖ := (L (f p.2)).le_opNorm _
          _ ≤ (‖L‖ * ‖f p.2‖) * ‖b (p.2.1+p.1,p.2.2)‖ := by
            gcongr
            exact L.le_opNorm _
          _ = ‖L‖ * ‖f p.2‖ * ‖b (p.2.1+p.1,p.2.2)‖ := by ring
      _ ≤ ‖L‖ * ‖f p.2‖ * max B 0 := by gcongr
  have hThetaShift : StronglyMeasurable (fun p : ℝ × (ℝ × Phase d) => θ p.1) :=
    hθ.stronglyMeasurable.comp_measurable measurable_fst
  have hShiftJoint : Integrable (fun p : ℝ × (ℝ × Phase d) =>
      θ p.1 * L (f p.2) (b (p.2.1+p.1,p.2.2))) (μA.prod μSK) := by
    have hθBound : ∀ᵐ p ∂(μA.prod μSK), ‖θ p.1‖ ≤ M := by
      filter_upwards with p
      exact hM p.1
    have hTemp := hShiftPair.bdd_smul M hThetaShift.aestronglyMeasurable hθBound
    convert hTemp using 1
  have hShiftInner : Integrable (fun a =>
      ∫ z, θ a * L (f z) (b (z.1+a,z.2)) ∂μSK) μA := by
    simpa [μSK] using hShiftJoint.integral_prod_left
  let r : ℝ → ℝ := fun a => θ a *
    (∫ z in I ×ˢ D, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume))
  have hPairShiftOn (a : ℝ) : IntegrableOn
      (fun z : ℝ × Phase d => L (f z) (b (z.1+a,z.2))) (S ×ˢ K) (volume.prod volume) := by
    have hbA : StronglyMeasurable (fun z : ℝ × Phase d => b (z.1+a,z.2)) := by
      apply hb.comp_measurable
      exact (measurable_fst.add measurable_const).prodMk measurable_snd
    have hsm : AEStronglyMeasurable (fun z : ℝ × Phase d =>
        L (f z) (b (z.1+a,z.2))) μSK :=
      L.aestronglyMeasurable_comp₂ hfSKμ.aestronglyMeasurable hbA.aestronglyMeasurable
    have hmajor : Integrable (fun z : ℝ × Phase d => ‖L‖ * ‖f z‖ * max B 0) μSK := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((hfSKμ.norm.const_mul ‖L‖).mul_const (max B 0))
    have hInt : Integrable (fun z : ℝ × Phase d => L (f z) (b (z.1+a,z.2))) μSK := by
      refine Integrable.mono' hmajor hsm ?_
      filter_upwards with z
      have hbnd : ‖b (z.1+a,z.2)‖ ≤ max B 0 :=
        (hB (z.1+a,z.2)).trans (le_max_left B 0)
      calc
        ‖L (f z) (b (z.1+a,z.2))‖ ≤ ‖L‖ * ‖f z‖ * ‖b (z.1+a,z.2)‖ := by
          calc
            ‖L (f z) (b (z.1+a,z.2))‖ ≤ ‖L (f z)‖ * ‖b (z.1+a,z.2)‖ := (L (f z)).le_opNorm _
            _ ≤ (‖L‖ * ‖f z‖) * ‖b (z.1+a,z.2)‖ := by gcongr; exact L.le_opNorm _
            _ = ‖L‖ * ‖f z‖ * ‖b (z.1+a,z.2)‖ := by ring
        _ ≤ ‖L‖ * ‖f z‖ * max B 0 := by gcongr
    change Integrable _ ((volume.prod volume).restrict (S ×ˢ K))
    rw [← Measure.prod_restrict]
    exact hInt
  have hPairShiftSupport (a : ℝ) (ha : a ∈ tsupport θ) :
      Function.support (fun z : ℝ × Phase d => L (f z) (b (z.1+a,z.2))) ⊆ S ×ˢ K := by
    intro z hz
    have hbne : b (z.1+a,z.2) ≠ 0 := by
      intro hzero
      apply hz
      simp [hzero]
    have hzt : (z.1+a,z.2) ∈ tsupport b :=
      subset_tsupport b (by simpa [Function.mem_support] using hbne)
    have htT : z.1+a ∈ T := ⟨(z.1+a,z.2), hzt, rfl⟩
    have hxK : z.2 ∈ K := ⟨(z.1+a,z.2), hzt, rfl⟩
    have htS : z.1 ∈ S := by
      dsimp [S]
      refine ⟨(z.1+a,a), mem_prod.mpr ⟨htT, ha⟩, ?_⟩
      simp
    exact mem_prod.mpr ⟨htS, hxK⟩
  have hPairShiftGlobal (a : ℝ) (ha : a ∈ tsupport θ) :
      Integrable (fun z : ℝ × Phase d => L (f z) (b (z.1+a,z.2))) (volume.prod volume) :=
    (integrableOn_iff_integrable_of_support_subset (hPairShiftSupport a ha)).mp
      (hPairShiftOn a)
  have hPairShiftIntegral (a : ℝ) (ha : a ∈ tsupport θ) :
      (∫ z in I ×ˢ D, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume)) =
        ∫ z, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hne
    have hzS := hPairShiftSupport a ha (by simpa [Function.mem_support] using hne)
    exact hz (mem_prod.mpr ⟨hSsubset (mem_prod.mp hzS).1,
      hD'D (hKsubset (mem_prod.mp hzS).2)⟩)
  have hPairShiftSIntegral (a : ℝ) (ha : a ∈ tsupport θ) :
      (∫ z in S ×ˢ K, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume)) =
        ∫ z, L (f z) (b (z.1+a,z.2)) ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hne
    exact hz (hPairShiftSupport a ha (by simpa [Function.mem_support] using hne))
  have hShiftInnerEq (a : ℝ) (ha : a ∈ tsupport θ) :
      (∫ z, θ a * L (f z) (b (z.1+a,z.2)) ∂μSK) = r a := by
    change (∫ z, θ a * L (f z) (b (z.1+a,z.2)) ∂
      ((volume.restrict S).prod (volume.restrict K))) = r a
    rw [Measure.prod_restrict]
    rw [integral_const_mul]
    rw [hPairShiftSIntegral a ha, ← hPairShiftIntegral a ha]
  have hRSupport : Function.support r ⊆ tsupport θ := by
    intro a ha
    have hθa : θ a ≠ 0 := by
      intro hzero
      apply ha
      simp [r, hzero]
    exact subset_tsupport θ (by simpa [Function.mem_support] using hθa)
  have hRμA : Integrable r μA := by
    apply hShiftInner.congr
    filter_upwards [ae_restrict_mem hθc'.measurableSet] with a ha
    exact hShiftInnerEq a ha
  have hR : Integrable r volume :=
    (integrableOn_iff_integrable_of_support_subset hRSupport).mp hRμA
  let P : ℝ × Phase d → ℝ := fun z =>
    L (∫ a, θ (z.1-a) • f (a,z.2) ∂volume) (b z)
  let P' : Phase d × ℝ → ℝ := fun z => P z.swap
  have hPSupport : Function.support P ⊆ T ×ˢ K := by
    simpa [P] using hSupportTK
  have hP'Support : Function.support P' ⊆ K ×ˢ T := by
    intro z hz
    have hz' : z.swap ∈ Function.support P := by simpa [P'] using hz
    have h := hPSupport hz'
    exact mem_prod.mpr ⟨(mem_prod.mp h).2, (mem_prod.mp h).1⟩
  have hPSupportID : Function.support P ⊆ I ×ˢ D := by
    simpa [P] using hSupportID
  have hPswap : (∫ z, P' z ∂(volume.prod volume)) =
      ∫ z, P z ∂(volume.prod volume) := by
    simpa [P, P'] using (integral_prod_swap (fun z : ℝ × Phase d => P z))
  have hPμKT : (∫ z, P' z ∂μKT) =
      ∫ z, P' z ∂(volume.prod volume) := by
    change (∫ z, P' z ∂((volume.restrict K).prod (volume.restrict T))) = _
    rw [Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hne
    exact hz (hP'Support (by simpa [Function.mem_support] using hne))
  have hLhsP : (∫ z in I ×ˢ D, P z ∂(volume.prod volume)) =
      ∫ z, P z ∂(volume.prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_contra hne
    exact hz (hPSupportID (by simpa [Function.mem_support] using hne))
  let H : (Phase d × ℝ) × ℝ → ℝ := fun p =>
    L (θ (p.1.2-p.2) • f (p.2,p.1.1)) (b (p.1.2,p.1.1))
  have hHSupport : Function.support H ⊆ (K ×ˢ T) ×ˢ S := by
    intro p hp
    have hbne : b (p.1.2,p.1.1) ≠ 0 := by
      intro hzero
      apply hp
      simp [H,hzero]
    have hθne : θ (p.1.2-p.2) ≠ 0 := by
      intro hzero
      apply hp
      simp [H,hzero]
    have ht : (p.1.2,p.1.1) ∈ tsupport b :=
      subset_tsupport b (by simpa [Function.mem_support] using hbne)
    have hθt : p.1.2-p.2 ∈ tsupport θ :=
      subset_tsupport θ (by simpa [Function.mem_support] using hθne)
    have hxK : p.1.1 ∈ K := ⟨(p.1.2,p.1.1),ht,rfl⟩
    have htT : p.1.2 ∈ T := ⟨(p.1.2,p.1.1),ht,rfl⟩
    have hrS : p.2 ∈ S := by
      dsimp [S]
      refine ⟨(p.1.2,p.1.2-p.2),mem_prod.mpr ⟨htT,hθt⟩,?_⟩
      ring
    exact mem_prod.mpr ⟨mem_prod.mpr ⟨hxK,htT⟩,hrS⟩
  have hHOn : IntegrableOn H ((K ×ˢ T) ×ˢ S)
      ((volume.prod volume).prod volume) := by
    change Integrable H (((volume.prod volume).prod volume).restrict ((K ×ˢ T) ×ˢ S))
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    simpa [H,Q,k,f',b'',b'] using hPair
  have hHGlobal : Integrable H ((volume.prod volume).prod volume) :=
    (integrableOn_iff_integrable_of_support_subset hHSupport).mp hHOn
  have hHSetIntegral : (∫ p in (K ×ˢ T) ×ˢ S, H p ∂((volume.prod volume).prod volume)) =
      ∫ p, H p ∂((volume.prod volume).prod volume) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    by_contra hne
    exact hp (hHSupport (by simpa [Function.mem_support] using hne))
  have hHRestrictedIntegral : (∫ p, H p ∂(μKT.prod μS)) =
      ∫ p, H p ∂((volume.prod volume).prod volume) := by
    calc
      ∫ p, H p ∂(μKT.prod μS) =
          ∫ p in (K ×ˢ T) ×ˢ S, H p ∂((volume.prod volume).prod volume) := by
        change (∫ p, H p ∂
          (((volume.restrict K).prod (volume.restrict T)).prod (volume.restrict S))) = _
        rw [← Measure.prod_restrict, ← Measure.prod_restrict]
      _ = ∫ p, H p ∂((volume.prod volume).prod volume) := hHSetIntegral
  have hOuterIter : (∫ z, P' z ∂μKT) =
      ∫ z, ∫ a, H (z,a) ∂μS ∂μKT := by
    have h := (integral_congr_ae hOuterEq).symm
    simpa [P,P',H,q,k,f',b',b'',Q,Prod.swap] using h
  have hFubini : (∫ z, ∫ a, H (z,a) ∂μS ∂μKT) =
      ∫ p, H p ∂(μKT.prod μS) := by
    simpa [H,Q,k,f',b'',b'] using
      (integral_prod (fun p => L (Q p) (b'' p)) hPair).symm
  have hLhsH : (∫ z in I ×ˢ D, P z ∂(volume.prod volume)) =
      ∫ p, H p ∂((volume.prod volume).prod volume) := by
    calc
      ∫ z in I ×ˢ D, P z ∂(volume.prod volume) =
          ∫ z, P z ∂(volume.prod volume) := hLhsP
      _ = ∫ z, P' z ∂(volume.prod volume) := hPswap.symm
      _ = ∫ z, P' z ∂μKT := hPμKT.symm
      _ = ∫ z, ∫ a, H (z,a) ∂μS ∂μKT := hOuterIter
      _ = ∫ p, H p ∂(μKT.prod μS) := hFubini
      _ = ∫ p, H p ∂((volume.prod volume).prod volume) := hHRestrictedIntegral
  let Hshift : (Phase d × ℝ) × ℝ → ℝ := fun p =>
    θ p.1.2 * L (f (p.2,p.1.1)) (b (p.1.2+p.2,p.1.1))
  let eTime : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    MeasurableEquiv.prodComm.trans
      ((MeasurableEquiv.shearAddRight ℝ).trans MeasurableEquiv.prodComm)
  let eAssoc : (Phase d × ℝ) × ℝ ≃ᵐ Phase d × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  let e : (Phase d × ℝ) × ℝ ≃ᵐ (Phase d × ℝ) × ℝ :=
    eAssoc.trans (((MeasurableEquiv.refl (Phase d)).prodCongr eTime).trans eAssoc.symm)
  have heTime : ∀ z : ℝ × ℝ, eTime z = (z.1+z.2,z.2) := by
    intro z
    change (z.2 + z.1, z.2) = (z.1 + z.2, z.2)
    congr 1
    exact add_comm _ _
  have hTimeMP : MeasurePreserving eTime (volume.prod volume) (volume.prod volume) := by
    have h := measurePreserving_add_prod (volume : Measure ℝ) volume
    exact h.congr eTime.measurable (ae_of_all _ fun z => (heTime z).symm)
  have hAssocMP := measurePreserving_prodAssoc (volume : Measure (Phase d))
    (volume : Measure ℝ) (volume : Measure ℝ)
  have hMiddleMP := (MeasurePreserving.id (volume : Measure (Phase d))).prod hTimeMP
  have hShearMP : MeasurePreserving e
      ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) := by
    change MeasurePreserving
      (fun p => MeasurableEquiv.prodAssoc.symm
        (Prod.map id eTime (MeasurableEquiv.prodAssoc p))) _ _
    exact hAssocMP.symm.comp (hMiddleMP.comp hAssocMP)
  have he (p : (Phase d × ℝ) × ℝ) :
      e p = ((p.1.1,p.1.2+p.2),p.2) := by
    change MeasurableEquiv.prodAssoc.symm
      (p.1.1,eTime (p.1.2,p.2)) = _
    rw [heTime]
    rfl
  have hShearEq : (∫ p, Hshift p ∂((volume.prod volume).prod volume)) =
      ∫ p, H p ∂((volume.prod volume).prod volume) := by
    calc
      ∫ p, Hshift p ∂((volume.prod volume).prod volume) =
          ∫ p, H (e p) ∂((volume.prod volume).prod volume) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [he]
        simp [Hshift,H]
      _ = ∫ p, H p ∂((volume.prod volume).prod volume) :=
        hShearMP.integral_comp e.measurableEmbedding H
  let R : ℝ × (ℝ × Phase d) → ℝ := fun p =>
    θ p.1 * L (f p.2) (b (p.2.1+p.1,p.2.2))
  have hRSupport3 : Function.support R ⊆ tsupport θ ×ˢ (S ×ˢ K) := by
    intro p hp
    have hθne : θ p.1 ≠ 0 := by
      intro hzero
      apply hp
      simp [R,hzero]
    have hbne : b (p.2.1+p.1,p.2.2) ≠ 0 := by
      intro hzero
      apply hp
      simp [R,hzero]
    have ha : p.1 ∈ tsupport θ := subset_tsupport θ (by simpa [Function.mem_support] using hθne)
    have hzt : (p.2.1+p.1,p.2.2) ∈ tsupport b :=
      subset_tsupport b (by simpa [Function.mem_support] using hbne)
    have htT : p.2.1+p.1 ∈ T := ⟨(p.2.1+p.1,p.2.2),hzt,rfl⟩
    have hxK : p.2.2 ∈ K := ⟨(p.2.1+p.1,p.2.2),hzt,rfl⟩
    have hsS : p.2.1 ∈ S := by
      dsimp [S]
      refine ⟨(p.2.1+p.1,p.1),mem_prod.mpr ⟨htT,ha⟩,?_⟩
      ring
    exact mem_prod.mpr ⟨ha,mem_prod.mpr ⟨hsS,hxK⟩⟩
  have hROn : IntegrableOn R (tsupport θ ×ˢ (S ×ˢ K))
      (volume.prod (volume.prod volume)) := by
    change Integrable R ((volume.prod (volume.prod volume)).restrict
      (tsupport θ ×ˢ (S ×ˢ K)))
    rw [← Measure.prod_restrict, ← Measure.prod_restrict]
    simpa [R] using hShiftJoint
  have hRGlobal : Integrable R (volume.prod (volume.prod volume)) :=
    (integrableOn_iff_integrable_of_support_subset hRSupport3).mp hROn
  have hRSetIntegral : (∫ p in tsupport θ ×ˢ (S ×ˢ K), R p ∂(volume.prod (volume.prod volume))) =
      ∫ p, R p ∂(volume.prod (volume.prod volume)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    by_contra hne
    exact hp (hRSupport3 (by simpa [Function.mem_support] using hne))
  have hJointGlobal : (∫ p, R p ∂(μA.prod μSK)) =
      ∫ p, R p ∂(volume.prod (volume.prod volume)) := by
    calc
      ∫ p, R p ∂(μA.prod μSK) =
          ∫ p in tsupport θ ×ˢ (S ×ˢ K), R p ∂(volume.prod (volume.prod volume)) := by
        change (∫ p, R p ∂
          ((volume.restrict (tsupport θ)).prod ((volume.restrict S).prod (volume.restrict K)))) = _
        rw [← Measure.prod_restrict, ← Measure.prod_restrict]
      _ = ∫ p, R p ∂(volume.prod (volume.prod volume)) := hRSetIntegral
  let ePerm : (Phase d × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × Phase d) :=
    MeasurableEquiv.prodAssoc.trans
      (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc)
  have hPermMP : MeasurePreserving ePerm ((volume.prod volume).prod volume)
      (volume.prod (volume.prod volume)) := by
    have h₁ := measurePreserving_prodAssoc (volume : Measure (Phase d))
      (volume : Measure ℝ) (volume : Measure ℝ)
    have h₂ := Measure.measurePreserving_swap (μ := (volume : Measure (Phase d)))
      (ν := (volume.prod volume : Measure (ℝ × ℝ)))
    have h₃ := measurePreserving_prodAssoc (volume : Measure ℝ)
      (volume : Measure ℝ) (volume : Measure (Phase d))
    change MeasurePreserving
      (fun p => MeasurableEquiv.prodAssoc (MeasurableEquiv.prodAssoc p).swap) _ _
    exact h₃.comp (h₂.comp h₁)
  have hePerm (p : (Phase d × ℝ) × ℝ) :
      ePerm p = (p.1.2,(p.2,p.1.1)) := by
    change MeasurableEquiv.prodAssoc
      (MeasurableEquiv.prodComm (MeasurableEquiv.prodAssoc p)) = _
    rfl
  have hPermIntegral : (∫ p, Hshift p ∂((volume.prod volume).prod volume)) =
      ∫ p, R p ∂(volume.prod (volume.prod volume)) := by
    calc
      ∫ p, Hshift p ∂((volume.prod volume).prod volume) =
          ∫ p, R (ePerm p) ∂((volume.prod volume).prod volume) := by
        apply integral_congr_ae
        filter_upwards with p
        rw [hePerm]
        change θ p.1.2 * L (f (p.2,p.1.1))
            (b (p.1.2+p.2,p.1.1)) =
          θ p.1.2 * L (f (p.2,p.1.1))
            (b (p.2+p.1.2,p.1.1))
        rw [add_comm]
      _ = ∫ p, R p ∂(volume.prod (volume.prod volume)) :=
        hPermMP.integral_comp ePerm.measurableEmbedding R
  have hRIntegral : (∫ a, r a ∂volume) =
      ∫ p, Hshift p ∂((volume.prod volume).prod volume) := by
    calc
      ∫ a, r a ∂volume = ∫ a in tsupport θ, r a ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro a ha
        by_contra hne
        exact ha (hRSupport (by simpa [Function.mem_support] using hne))
      _ = ∫ a in tsupport θ, (fun a => ∫ z, R (a,z) ∂μSK) a ∂volume := by
        apply setIntegral_congr_fun hθc'.measurableSet
        intro a ha
        exact (hShiftInnerEq a ha).symm
      _ = ∫ a, (fun a => ∫ z, R (a,z) ∂μSK) a ∂μA := rfl
      _ = ∫ p, R p ∂(μA.prod μSK) := by
        simpa [R] using (integral_prod R hShiftJoint).symm
      _ = ∫ p, R p ∂(volume.prod (volume.prod volume)) := hJointGlobal
      _ = ∫ p, Hshift p ∂((volume.prod volume).prod volume) := hPermIntegral.symm
  have hFinal : (∫ z in I ×ˢ D, P z ∂(volume.prod volume)) =
      ∫ a, r a ∂volume := hLhsH.trans hShearEq.symm |>.trans hRIntegral.symm
  constructor
  · exact hTargetInt
  · constructor
    · simpa [r] using hR
    · simpa [P,r] using hFinal

end GKEK.Internal.Cauchy
