/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecayHalving
public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecayComparison
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution

/-! # Uniform decay for absorbed kinetic evolutions -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem absorbedDecayCauchySliceMem {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (hγ : 0 < γ) (hε : 0 < ε)
    {κ : GKEK.Phase d → ℝ} {u : ℝ → GKEK.Phase d → ℝ}
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => (1 : ℝ)) (fun _ => 0) κ u)
    (t : ℝ) (ht : 0 ≤ t) : MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  unfold GKEK.Internal.Wells.kineticCauchySolution at hu
  rcases hu with ⟨_, _, _, _, _, _, _, hstrip⟩
  have hT : 0 < t + 1 := by linarith
  have hsol := hstrip (t + 1) hT
  exact hsol.slice_L2 t ⟨ht, by linarith⟩

private theorem absorbedDecayCauchyInitial {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (hγ : 0 < γ) (hε : 0 < ε)
    {κ : GKEK.Phase d → ℝ} {u : ℝ → GKEK.Phase d → ℝ}
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => (1 : ℝ)) (fun _ => 0) κ u) :
    u 0 =ᵐ[GKEK.gibbs U ε] (fun _ => (1 : ℝ)) := by
  unfold GKEK.Internal.Wells.kineticCauchySolution at hu
  rcases hu with ⟨_, _, _, _, _, _, _, hstrip⟩
  exact (hstrip 1 (by norm_num)).initial

private theorem absorbedDecayOneNormToReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] :
    (eLpNorm (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ).toReal =
      Real.sqrt (μ Set.univ).toReal := by
  have hconst : MemLp (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ := memLp_const 1
  have hroot :
      (eLpNorm (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ).toReal =
        Real.sqrt (∫ x, ‖(1 : ℝ)‖ ^ 2 ∂μ) := by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by simp) hconst.aestronglyMeasurable,
      Real.sqrt_eq_rpow]
    norm_num
  calc
    _ = Real.sqrt (∫ x, ‖(1 : ℝ)‖ ^ 2 ∂μ) := hroot
    _ = Real.sqrt (μ Set.univ).toReal := by
      congr 1
      simp [Measure.real]

private theorem absorbedDecayNormLeOneMass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ 1) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal ≤ Real.sqrt (μ Set.univ).toReal := by
  have hmono : eLpNorm f (2 : ℝ≥0∞) μ ≤
      eLpNorm (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ := by
    apply eLpNorm_mono_ae hf.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1, Real.norm_eq_abs, abs_one]
    exact hx.2
  have hleft : eLpNorm f (2 : ℝ≥0∞) μ < ⊤ := hf.eLpNorm_lt_top
  have hright : eLpNorm (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ < ⊤ :=
    (memLp_const (1 : ℝ)).eLpNorm_lt_top
  calc
    _ ≤ (eLpNorm (fun _ : α => (1 : ℝ)) (2 : ℝ≥0∞) μ).toReal :=
      (ENNReal.toReal_le_toReal hleft.ne hright.ne).2 hmono
    _ = Real.sqrt (μ Set.univ).toReal := absorbedDecayOneNormToReal μ

private theorem absorbedDecayCauchyExists {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (R : ℝ)
    (A B : Set (GKEK.Phase d)) (k : ℝ) (hk : 1 ≤ k) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
        hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
        (fun x => k * Set.indicator (interior A ∪ interior B)
            (fun _ => (1 : ℝ)) x +
          Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) u := by
  classical
  let K : Set (GKEK.Phase d) := interior A ∪ interior B
  let H : Set (GKEK.Phase d) := {x | R ≤ GKEK.ham U x}
  let κ : ℝ → GKEK.Phase d → ℝ := fun a x =>
    a * Set.indicator K (fun _ => (1 : ℝ)) x +
      Set.indicator H (fun _ => (1 : ℝ)) x
  have hKmeas : MeasurableSet K := (isOpen_interior.union isOpen_interior).measurableSet
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hhamcont : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU_lip.continuous.comp hqcont).add
      (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hHmeas : MeasurableSet H :=
    (isClosed_Ici.preimage hhamcont).measurableSet
  have hκmeas (a : ℝ) : Measurable (κ a) := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hKmeas) |>.add
      (measurable_const.indicator hHmeas)
  have hκdomain (a : ℝ) : GKEK.MeasurableOnDomain Set.univ (κ a) := by
    change Measurable ((κ a) ∘ Subtype.val)
    exact (hκmeas a).comp measurable_subtype_coe
  have hκbound (a : ℝ) (ha : 1 ≤ a) :
      GKEK.EssentiallyBoundedOn volume Set.univ (κ a) := by
    unfold GKEK.EssentiallyBoundedOn
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound (hκmeas a).aestronglyMeasurable (a + 1)
    filter_upwards [] with x
    have ha0 : 0 ≤ a := by linarith
    by_cases hxK : x ∈ K <;> by_cases hxH : x ∈ H <;>
      simp [κ, hxK, hxH, Real.norm_eq_abs, abs_of_nonneg ha0,
        abs_of_nonneg (show 0 ≤ a + 1 by linarith)] <;>
      linarith
  have hκnonneg (a : ℝ) (ha : 1 ≤ a) : ∀ᵐ x ∂volume, 0 ≤ κ a x := by
    filter_upwards [] with x
    have ha0 : 0 ≤ a := by linarith
    change 0 ≤ a * Set.indicator K (fun _ => (1 : ℝ)) x +
      Set.indicator H (fun _ => (1 : ℝ)) x
    by_cases hxK : x ∈ K
    · by_cases hxH : x ∈ H
      · rw [Set.indicator_of_mem hxK, Set.indicator_of_mem hxH]
        positivity
      · rw [Set.indicator_of_mem hxK, Set.indicator_of_notMem hxH]
        positivity
    · by_cases hxH : x ∈ H
      · rw [Set.indicator_of_notMem hxK, Set.indicator_of_mem hxH]
        positivity
      · rw [Set.indicator_of_notMem hxK, Set.indicator_of_notMem hxH]
        norm_num
  have hfmeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    change Measurable (fun _ : {x : GKEK.Phase d // x ∈ Set.univ} => (1 : ℝ))
    exact measurable_const
  have hgmeas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun _ : {z : ℝ × GKEK.Phase d //
      z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => (0 : ℝ))
    exact measurable_const
  have hfbound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    change MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤
      (volume.restrict Set.univ)
    exact memLp_top_const 1
  have hgbound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
      (volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact MemLp.zero
  obtain ⟨u, hu, _⟩ := GKEK.Internal.Wells.cauchy_global_evolution
    hd .forward U hU_lip hU_nonneg hU_confined γ ε hγ hε
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (κ k)
    hfmeas hgmeas (hκdomain k) hfbound hgbound (hκbound k hk)
    (hκnonneg k hk)
  refine ⟨u, ?_⟩
  simpa [κ, K, H] using hu

/-- Equation (eq:absorbed-decay). Iterate the penalty-one halving estimate, compare every
higher-penalty solution with it, and control the remaining part of each halving interval by the
initial Gibbs mass. -/
theorem absorbed_decay {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ)
    (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ _hεle : ε ≤ 1,
      ∀ k : ℝ, 1 ≤ k → ∀ (varpi : ℝ → ℝ → GKEK.Phase d → ℝ),
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
          hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (fun x => k * Set.indicator (interior A.1 ∪ interior B.1)
              (fun _ => (1 : ℝ)) x +
            Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) (varpi k) →
        ∀ t : ℝ, 0 ≤ t →
          (∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ varpi k t x ∧ varpi k t x ≤ 1) ∧
          (eLpNorm (varpi k t) 2 (GKEK.gibbs U ε)).toReal ≤
            2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) *
              Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
  classical
  have hqa_min : IsLocalMin U q_a := by
    have hmem : q_a ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by simp
    rw [← hStanding.minima] at hmem
    exact hmem
  have hqb_min : IsLocalMin U q_b := by
    have hmem : q_b ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by simp
    rw [← hStanding.minima] at hmem
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
    intro q hq
    have hmem : q ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by
      rw [← hStanding.minima]
      exact hq
    simpa using hmem
  have hA_closed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hB_closed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  obtain ⟨Cbase, hCbase, hHalving⟩ := absorbed_decay_halving U hU_lip
    hU_nonneg hU_confined q_a q_b hStanding γ lam R η hγ hη hlam hR
    A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Cη : ℝ := 4 * Cbase / Real.log 2
  have hCη : 0 < Cη := by
    dsimp [Cη]
    positivity
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε _hεle k hk varpi hvarpi t ht
  let μ := GKEK.gibbs U ε
  let K : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let H : Set (GKEK.Phase d) := {x | R ≤ GKEK.ham U x}
  let κ : ℝ → GKEK.Phase d → ℝ := fun a x =>
    a * Set.indicator K (fun _ => (1 : ℝ)) x +
      Set.indicator H (fun _ => (1 : ℝ)) x
  have hExist (a : ℝ) (ha : 1 ≤ a) := absorbedDecayCauchyExists hd U
    hU_lip hU_nonneg hU_confined γ ε hγ hε R A.1 B.1 a ha
  let canonical : ℝ → ℝ → GKEK.Phase d → ℝ := fun a =>
    if ha : 1 ≤ a then Classical.choose (hExist a ha) else fun _ _ => 0
  have hCanonical (a : ℝ) (ha : 1 ≤ a) :
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
        hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
        (κ a) (canonical a) :=
    by
      dsimp [canonical]
      simpa [ha] using Classical.choose_spec (hExist a ha)
  let vOne : ℝ → GKEK.Phase d → ℝ :=
    if k = 1 then varpi 1 else canonical 1
  have hvOne : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => (1 : ℝ) * Set.indicator K (fun _ => (1 : ℝ)) x +
        Set.indicator H (fun _ => (1 : ℝ)) x) vOne := by
    by_cases hkone : k = 1
    · subst k
      simpa [vOne, κ, K, H, one_mul] using hvarpi
    · have hsol := hCanonical 1 (by norm_num)
      simpa [vOne, κ, K, H, hkone, one_mul] using hsol
  let vRest : ℝ → ℝ → GKEK.Phase d → ℝ := fun a s x =>
    if a = k then varpi a s x else canonical a s x
  have hvRest : ∀ a : ℝ, 1 < a →
      GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
        hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
        (fun x => a * Set.indicator K (fun _ => (1 : ℝ)) x +
          Set.indicator H (fun _ => (1 : ℝ)) x) (vRest a) := by
    intro a ha
    by_cases hae : a = k
    · subst a
      simpa [vRest, K, H] using hvarpi
    · have hsol := hCanonical a ha.le
      simpa [vRest, κ, K, H, hae] using hsol
  have hComparison := absorbed_decay_comparison hd U hU_lip hU_nonneg
    hU_confined q_a q_b hqa_min hqb_min hStanding.ne hminima γ ε hγ hε _hεle
    A.1 B.1 hA_closed hB_closed hAB R hR vOne hvOne
  obtain ⟨vOneRep, hvOneRepData, hComparisonFamily⟩ := hComparison
  obtain ⟨rep, hRepData, hRepOne, hRepOrder⟩ := hComparisonFamily vRest hvRest
  have hMassFinite : μ Set.univ < ⊤ := by
    have hmem0 : MemLp (vOne 0) (2 : ℝ≥0∞) μ :=
      absorbedDecayCauchySliceMem hU_lip hU_nonneg hU_confined hγ hε hvOne 0 le_rfl
    have hinit : vOne 0 =ᵐ[μ] (fun _ => (1 : ℝ)) :=
      absorbedDecayCauchyInitial hU_lip hU_nonneg hU_confined hγ hε hvOne
    have hconst : MemLp (fun _ : GKEK.Phase d => (1 : ℝ))
        (2 : ℝ≥0∞) μ := (memLp_congr_ae hinit).mp hmem0
    have hfinite := (memLp_const_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).mp hconst
    exact hfinite.resolve_left (by norm_num : (1 : ℝ) ≠ 0)
  let instWellsEqAbsorbedDecayFiniteGibbs : IsFiniteMeasure μ := ⟨hMassFinite⟩
  have hmassNorm :
      (eLpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) (2 : ℝ≥0∞) μ).toReal =
        Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    simpa [μ, GKEK.gibbsTotalMass] using
      @absorbedDecayOneNormToReal (GKEK.Phase d) _ μ instWellsEqAbsorbedDecayFiniteGibbs
  have hMem (s : ℝ) (hs : 0 ≤ s) : MemLp (varpi k s) (2 : ℝ≥0∞) μ := by
    exact absorbedDecayCauchySliceMem hU_lip hU_nonneg hU_confined hγ hε
      (by simpa [κ, K, H] using hvarpi) s hs
  have hMemOne (s : ℝ) (hs : 0 ≤ s) : MemLp (vOne s) (2 : ℝ≥0∞) μ :=
    absorbedDecayCauchySliceMem hU_lip hU_nonneg hU_confined hγ hε hvOne s hs
  have hInit : varpi k 0 =ᵐ[μ] (fun _ => (1 : ℝ)) := by
    exact absorbedDecayCauchyInitial hU_lip hU_nonneg hU_confined hγ hε
      (by simpa [κ, K, H] using hvarpi)
  have hInitOne : vOne 0 =ᵐ[μ] (fun _ => (1 : ℝ)) :=
    absorbedDecayCauchyInitial hU_lip hU_nonneg hU_confined hγ hε hvOne
  have hBounds (s : ℝ) (hs : 0 ≤ s) :
      (fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[μ] varpi k s ∧
        varpi k s ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
    have hb := (hRepData k hk).2.2.2.1 s hs
    by_cases hkone : k = 1
    · subst k
      simpa [vOne] using hb
    · simpa [vRest, hkone] using hb
  have hNormBound (s : ℝ) (hs : 0 ≤ s) :
      (eLpNorm (varpi k s) (2 : ℝ≥0∞) μ).toReal ≤
        Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    have hbound : ∀ᵐ x ∂μ, 0 ≤ varpi k s x ∧ varpi k s x ≤ 1 := by
      filter_upwards [(hBounds s hs).1, (hBounds s hs).2] with x hx₀ hx₁
      exact ⟨hx₀, hx₁⟩
    have h := @absorbedDecayNormLeOneMass (GKEK.Phase d) _ μ
      instWellsEqAbsorbedDecayFiniteGibbs (varpi k s) (hMem s hs) hbound
    simpa [μ, GKEK.gibbsTotalMass] using h
  have hNormCompare (s : ℝ) (hs : 0 ≤ s) :
      (eLpNorm (varpi k s) (2 : ℝ≥0∞) μ).toReal ≤
        (eLpNorm (vOne s) (2 : ℝ≥0∞) μ).toReal := by
    by_cases hs0 : s = 0
    · subst s
      rw [eLpNorm_congr_ae hInit, eLpNorm_congr_ae hInitOne]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hAEs : varpi k s =ᵐ[μ] fun x => rep k s x := by
        have h := (hRepData k hk).2.1 s hspos
        by_cases hkone : k = 1
        · subst k
          simpa [vOne] using h.symm
        · simpa [vRest, hkone] using h.symm
      have hAEone : vOne s =ᵐ[μ] fun x => vOneRep s x :=
        (hvOneRepData.2.1 s hspos).symm
      have hpoint : ∀ᵐ x ∂μ, ‖varpi k s x‖ ≤ ‖vOne s x‖ := by
        filter_upwards [hAEs, hAEone] with x hleft hright
        have hleftNonneg : 0 ≤ rep k s x :=
          ((hRepData k hk).2.2.2.2 s hs x).1
        have hrightNonneg : 0 ≤ vOneRep s x :=
          (hvOneRepData.2.2.2.2.1 s hs x).1
        calc
          ‖varpi k s x‖ = rep k s x := by
            rw [Real.norm_eq_abs, hleft]
            exact abs_of_nonneg hleftNonneg
          _ ≤ vOneRep s x := hRepOrder k s hk hs x
          _ = ‖vOne s x‖ := by
            rw [Real.norm_eq_abs, hright]
            exact (abs_of_nonneg hrightNonneg).symm
      have hmono : eLpNorm (varpi k s) (2 : ℝ≥0∞) μ ≤
          eLpNorm (vOne s) (2 : ℝ≥0∞) μ :=
        eLpNorm_mono_ae (hMem s hs).aestronglyMeasurable hpoint
      exact (ENNReal.toReal_le_toReal (hMem s hs).eLpNorm_lt_top.ne
        (hMemOne s hs).eLpNorm_lt_top.ne).2 hmono
  have hNormMonotone (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (eLpNorm (vOne t) (2 : ℝ≥0∞) μ).toReal ≤
        (eLpNorm (vOne s) (2 : ℝ≥0∞) μ).toReal := by
    have ht : 0 < t := lt_of_lt_of_le hs hst
    have hAEt : vOne t =ᵐ[μ] fun x => vOneRep t x :=
      (hvOneRepData.2.1 t ht).symm
    have hAEs : vOne s =ᵐ[μ] fun x => vOneRep s x :=
      (hvOneRepData.2.1 s hs).symm
    have hpoint : ∀ᵐ x ∂μ, ‖vOne t x‖ ≤ ‖vOne s x‖ := by
      filter_upwards [hAEt, hAEs] with x htRep hsRep
      have hnonnegT : 0 ≤ vOneRep t x :=
        (hvOneRepData.2.2.2.2.1 t (le_of_lt ht) x).1
      have hnonnegS : 0 ≤ vOneRep s x :=
        (hvOneRepData.2.2.2.2.1 s (le_of_lt hs) x).1
      have horder := hvOneRepData.2.2.2.2.2.2 s (t - s) hs.le
        (sub_nonneg.mpr hst) x
      calc
        ‖vOne t x‖ = vOneRep t x := by
          rw [Real.norm_eq_abs, htRep]
          exact abs_of_nonneg hnonnegT
        _ ≤ vOneRep s x := by simpa [add_sub_cancel] using horder
        _ = ‖vOne s x‖ := by
          rw [Real.norm_eq_abs, hsRep]
          exact (abs_of_nonneg hnonnegS).symm
    have hmono : eLpNorm (vOne t) (2 : ℝ≥0∞) μ ≤
        eLpNorm (vOne s) (2 : ℝ≥0∞) μ :=
      eLpNorm_mono_ae (hMemOne t (le_of_lt ht)).aestronglyMeasurable hpoint
    exact (ENNReal.toReal_le_toReal
      (hMemOne t (le_of_lt ht)).eLpNorm_lt_top.ne
      (hMemOne s hs.le).eLpNorm_lt_top.ne).2 hmono
  let τ : ℝ := 4 * Cbase * ε⁻¹ * Real.exp (η / ε)
  have hτpos : 0 < τ := by
    dsimp [τ]
    positivity
  have hNormInitial :
      (eLpNorm (vOne 0) (2 : ℝ≥0∞) μ).toReal =
        Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    rw [eLpNorm_congr_ae hInitOne]
    exact hmassNorm
  have hIter : ∀ n : ℕ,
      (eLpNorm (vOne ((n : ℝ) * τ)) (2 : ℝ≥0∞) μ).toReal ≤
        Real.exp (-((n : ℝ) * Real.log 2)) *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    intro n
    induction n with
    | zero =>
      simp [hNormInitial]
    | succ n ih =>
        have hnτ : 0 ≤ (n : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτpos.le
        have hvOneHalving : GKEK.Internal.Wells.kineticCauchySolution .forward U
            hU_lip hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
            (fun x => Set.indicator K (fun _ => (1 : ℝ)) x +
              Set.indicator H (fun _ => (1 : ℝ)) x) vOne := by
          simpa [K, H, one_mul] using hvOne
        have hhalf := hHalving ε hε _hεle vOne hvOneHalving ((n : ℝ) * τ) hnτ
        have hindex : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by
          push_cast
          ring
        rw [hindex]
        calc
          _ ≤ (1 / 2) *
              (eLpNorm (vOne ((n : ℝ) * τ)) (2 : ℝ≥0∞) μ).toReal := hhalf.2
          _ ≤ (1 / 2) *
              (Real.exp (-((n : ℝ) * Real.log 2)) *
                Real.sqrt (GKEK.gibbsTotalMass U ε).toReal) := by
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = Real.exp (-(((n + 1 : ℕ) : ℝ) * Real.log 2)) *
              Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
            have hhalf_eq : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
              rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
              norm_num
            calc
              _ = (Real.exp (-Real.log 2) *
                  Real.exp (-((n : ℝ) * Real.log 2))) *
                    Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
                rw [hhalf_eq]
                ring
              _ = Real.exp (-Real.log 2 - (n : ℝ) * Real.log 2) *
                    Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
                rw [← Real.exp_add]
                congr 1
              _ = _ := by
                congr 1
                push_cast
                ring_nf
  let n : ℕ := ⌊t / τ⌋₊
  have hratio_nonneg : 0 ≤ t / τ := div_nonneg ht hτpos.le
  have hn_le : (n : ℝ) ≤ t / τ := by
    dsimp [n]
    exact Nat.floor_le hratio_nonneg
  have ht_lt : t / τ < (n : ℝ) + 1 := by
    dsimp [n]
    exact_mod_cast (Nat.lt_succ_floor (t / τ))
  have htargetNorm :
      (eLpNorm (varpi k t) (2 : ℝ≥0∞) μ).toReal ≤
        Real.exp (-((n : ℝ) * Real.log 2)) *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
    by_cases hnzero : n = 0
    · have hnzeroReal : (n : ℝ) = 0 := by simp [n, hnzero]
      rw [hnzeroReal]
      have hbound := hNormBound t ht
      simpa using hbound
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
      have htime : (n : ℝ) * τ ≤ t := (le_div_iff₀ hτpos).mp hn_le
      have htimepos : 0 < (n : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hnpos) hτpos
      calc
        _ ≤ (eLpNorm (vOne t) (2 : ℝ≥0∞) μ).toReal := hNormCompare t ht
        _ ≤ (eLpNorm (vOne ((n : ℝ) * τ)) (2 : ℝ≥0∞) μ).toReal :=
          hNormMonotone ((n : ℝ) * τ) t htimepos htime
        _ ≤ Real.exp (-((n : ℝ) * Real.log 2)) *
            Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := hIter n
  have hrateTime : t / (Cη * ε⁻¹ * Real.exp (η / ε)) =
      (t / τ) * Real.log 2 := by
    have hτeq : τ = Real.log 2 * (Cη * ε⁻¹ * Real.exp (η / ε)) := by
      dsimp [τ, Cη]
      field_simp [ne_of_gt hlog2]
    rw [hτeq]
    field_simp [ne_of_gt hlog2, ne_of_gt hτpos]
  have hrateExponent : -((n : ℝ) * Real.log 2) ≤
      Real.log 2 - t / (Cη * ε⁻¹ * Real.exp (η / ε)) := by
    rw [hrateTime]
    have hmul := mul_lt_mul_of_pos_right ht_lt hlog2
    nlinarith
  have hrate : Real.exp (-((n : ℝ) * Real.log 2)) ≤
      2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) := by
    calc
      _ ≤ Real.exp (Real.log 2 - t / (Cη * ε⁻¹ * Real.exp (η / ε))) :=
        Real.exp_le_exp.mpr hrateExponent
      _ = 2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) := by
        calc
          _ = Real.exp (Real.log 2 +
              (-t / (Cη * ε⁻¹ * Real.exp (η / ε)))) := by
                congr 1
                ring
          _ = Real.exp (Real.log 2) *
              Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) := Real.exp_add _ _
          _ = _ := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (GKEK.gibbsTotalMass U ε).toReal :=
    Real.sqrt_nonneg _
  refine ⟨?_, ?_⟩
  · filter_upwards [(hBounds t ht).1, (hBounds t ht).2] with x hx₀ hx₁
    exact ⟨hx₀, hx₁⟩
  calc
    (eLpNorm (varpi k t) (2 : ℝ≥0∞) μ).toReal ≤
        Real.exp (-((n : ℝ) * Real.log 2)) *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := htargetNorm
    _ ≤ (2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε)))) *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal :=
      mul_le_mul_of_nonneg_right hrate hsqrt_nonneg
    _ = 2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) *
          Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by ring

end GKEK.Internal.Wells

end
