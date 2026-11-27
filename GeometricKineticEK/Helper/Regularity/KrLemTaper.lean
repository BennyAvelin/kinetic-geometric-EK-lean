/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemTaperMass

/-! # Terminal taper

The terminal taper and whole-space defect mass. -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Topology Laplacian

namespace GKEK.Internal.Regularity

local instance instRegularityKrLemTaperDecidableProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

private theorem taperSmoothCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K U : Set E) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  have hbumpExists : ∀ x : K, ∃ f : E → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        Set.range f ⊆ Set.Icc (0 : ℝ) 1 ∧ f x = 1 := by
    intro x
    exact exists_contDiff_tsupport_subset (s := U) (x := x.1) (n := (⊤ : ℕ∞))
      (hU.mem_nhds (hKU x.2))
  choose b hb using hbumpExists
  let V (x : K) : Set E := {z | 3 / 4 < b x z}
  have hVopen (x : K) : IsOpen (V x) :=
    isOpen_lt continuous_const ((hb x).2.2.1.continuous)
  have hVcover : K ⊆ ⋃ x : K, V x := by
    intro z hz
    let x : K := ⟨z, hz⟩
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change 3 / 4 < b x z
    rw [(hb x).2.2.2.2]
    norm_num
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hVopen hVcover
  let ψ (x : K) : E → ℝ := fun z =>
    Real.smoothTransition (4 * (b x z - (1 / 2 : ℝ)))
  have hψsmooth (x : K) : ContDiff ℝ ∞ (ψ x) := by
    dsimp [ψ]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((hb x).2.2.1.sub contDiff_const))
  have hψplateau (x : K) {z : E} (hz : z ∈ V x) : ψ x z = 1 := by
    apply Real.smoothTransition.one_of_one_le
    dsimp [V] at hz
    nlinarith
  have hψsupport (x : K) : Function.support (ψ x) ⊆ Function.support (b x) := by
    intro z hz
    apply Function.mem_support.mpr
    intro hbz
    apply Function.mem_support.mp hz
    dsimp [ψ]
    rw [hbz]
    apply Real.smoothTransition.zero_of_nonpos
    norm_num
  have hψtsupport (x : K) : tsupport (ψ x) ⊆ tsupport (b x) := by
    change closure (Function.support (ψ x)) ⊆ closure (Function.support (b x))
    exact closure_mono (hψsupport x)
  let T : Set E := ⋃ x ∈ S, tsupport (b x)
  have hTcompact : IsCompact T := by
    dsimp [T]
    apply Finset.isCompact_biUnion S
    intro x hx
    exact (hb x).2.1.isCompact
  have hTclosed : IsClosed T := hTcompact.isClosed
  have hTU : T ⊆ U := by
    intro z hz
    simp only [T, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxS, hxT⟩ := hz
    exact (hb x).1 hxT
  let χ : E → ℝ := fun z => 1 - S.prod (fun x => 1 - ψ x z)
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    apply contDiff_const.sub
    apply contDiff_prod
    intro x hx
    exact contDiff_const.sub (hψsmooth x)
  have hχsupport : Function.support χ ⊆ T := by
    intro z hz
    by_contra hzT
    have hzero : ∀ x ∈ S, ψ x z = 0 := by
      intro x hx
      by_contra hne
      apply hzT
      simp only [T, Set.mem_iUnion, exists_prop]
      exact ⟨x, hx, hψtsupport x (subset_tsupport (ψ x)
        (Function.mem_support.mpr hne))⟩
    have hprod : S.prod (fun x => 1 - ψ x z) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      simp [hzero x hx]
    apply Function.mem_support.mp hz
    simp [χ, hprod]
  have hχcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hTcompact hχsupport
  have hχtsupport : tsupport χ ⊆ U := by
    change closure (Function.support χ) ⊆ U
    exact (closure_minimal hχsupport hTclosed).trans hTU
  let V' : Set E := ⋃ x ∈ S, V x
  have hV'open : IsOpen V' := by
    dsimp [V']
    exact isOpen_biUnion (fun x hx => hVopen x)
  have hKV' : K ⊆ V' := by
    intro z hz
    have hz' := hS hz
    dsimp [V']
    simpa only [Set.mem_iUnion, exists_prop] using hz'
  have hχone : ∀ z ∈ V', χ z = 1 := by
    intro z hz
    dsimp [V'] at hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxS, hxV⟩ := hz
    have hfactor : 1 - ψ x z = 0 := by rw [hψplateau x hxV]; ring
    have hprod : S.prod (fun y => 1 - ψ y z) = 0 :=
      Finset.prod_eq_zero hxS hfactor
    simp [χ, hprod]
  exact ⟨χ, hχsmooth, hχcompact, hχtsupport, V', hV'open, hKV', hχone⟩

set_option linter.style.longLine false
set_option linter.style.haveILetI false

/-- The terminal taper and whole-space defect mass. -/
theorem terminalTaperLemma {d : ℕ} (s : ℝ) (hs : 0 < s) (g : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d) (F₂ : ℝ × GKEK.Phase d → ℝ) (m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0))}) (hgInt : IntegrableOn g (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hF₁Int : IntegrableOn F₁ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hF₂Int : IntegrableOn F₂ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hgCompact : HasCompactSupport g) (hF₁Compact : HasCompactSupport F₁) (hF₂Compact : HasCompactSupport F₂) (hmRadon : Measure.Regular m₀) (hmLocal : IsFiniteMeasureOnCompacts m₀) (hgNonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0)), 0 ≤ g z) (hgTime : ∀ z ∈ Function.support g, -s ^ 2 ≤ z.1 ∧ z.1 ≤ 0) (hF₁Time : ∀ z ∈ Function.support F₁, -s ^ 2 ≤ z.1 ∧ z.1 ≤ 0) (hF₂Time : ∀ z ∈ Function.support F₂, -s ^ 2 ≤ z.1 ∧ z.1 ≤ 0) (K : Set (ℝ × GKEK.Phase d)) (hKcompact : IsCompact K) (hKmargin : K ⊆ {z : ℝ × GKEK.Phase d | -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s}) (hgK : tsupport g ⊆ K) (hF₁K : tsupport F₁ ⊆ K) (hF₂K : tsupport F₂ ⊆ K) (hmK : (Measure.map Subtype.val m₀).support ⊆ K) (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) ∩ {z | z.1 < 0} → ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), g z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume = -∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume + ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), F₂ z * φ z ∂volume - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0))}, φ z.1 ∂m₀) (σ : ℝ) (hσ : 0 < σ) (hσs : σ < s ^ 2 / 4) (η : ℝ → ℝ) (hηsmooth : ContDiff ℝ ∞ η) (hηmono : Antitone η) (hηrange : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hηone : ∀ t, t ≤ -2 * σ → η t = 1) (hηzero : ∀ t, -σ ≤ t → η t = 0) : let gσ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 * g z else 0; let F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 • F₁ z else 0; let F₂σ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 * F₂ z else 0; let mAmbient : Measure (ℝ × GKEK.Phase d) := Measure.map Subtype.val m₀; let mσ : Measure (ℝ × GKEK.Phase d) := Measure.withDensity mAmbient (fun z => ENNReal.ofReal (η z.1)) + Measure.withDensity volume (fun z => ENNReal.ofReal (-deriv η z.1 * (if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then g z else 0))); let Kσ : Set (ℝ × GKEK.Phase d) := K ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ}; IsCompact Kσ ∧ Kσ ⊆ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) ∧ tsupport gσ ⊆ Kσ ∧ tsupport F₁σ ⊆ Kσ ∧ tsupport F₂σ ⊆ Kσ ∧ mσ.support ⊆ Kσ ∧ Integrable gσ ∧ Integrable F₁σ ∧ Integrable F₂σ ∧ HasCompactSupport gσ ∧ HasCompactSupport F₁σ ∧ HasCompactSupport F₂σ ∧ tsupport gσ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ tsupport F₁σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ tsupport F₂σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ mσ.support ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ IsFiniteMeasure mσ ∧ IsCompact mσ.support ∧ (mσ Set.univ).toReal = ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), η z.1 * F₂ z ∂volume ∧ ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), η z.1 * F₂ z ∂volume ≤ ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), |F₂ z| ∂volume ∧ ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → Integrable (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z)) volume ∧ Integrable (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) volume ∧ Integrable (fun z => F₂σ z * φ z) volume ∧ Integrable (fun z => φ z) mσ ∧ ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume = -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume + ∫ z, F₂σ z * φ z ∂volume - ∫ z', φ z' ∂mσ := by
  have _ := hgTime
  have _ := hF₁Time
  have _ := hF₂Time
  let U_taper : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)
  let gσ_taper : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ U_taper then η z.1 * g z else 0
  let F₁σ_taper : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z ∈ U_taper then η z.1 • F₁ z else 0
  let F₂σ_taper : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z ∈ U_taper then η z.1 * F₂ z else 0
  let mAmbient_taper : Measure (ℝ × GKEK.Phase d) := Measure.map Subtype.val m₀
  let mσ_taper : Measure (ℝ × GKEK.Phase d) :=
    Measure.withDensity mAmbient_taper (fun z => ENNReal.ofReal (η z.1)) +
      Measure.withDensity volume (fun z => ENNReal.ofReal
        (-deriv η z.1 * (if z ∈ U_taper then g z else 0)))
  let Kσ_taper : Set (ℝ × GKEK.Phase d) := K ∩ {z | z.1 ≤ -σ}
  have hWhole := taperToWholeSpace s σ hs hσ hσs g F₁ F₂ m₀ hgInt hF₁Int hF₂Int
    hgCompact hF₁Compact hF₂Compact hmRadon hmLocal hgNonneg K hKcompact hKmargin
    hgK hF₁K hF₂K hmK hEq η hηsmooth hηrange hηmono hηone hηzero
  rcases hWhole with
    ⟨hKσcompact, hKσU, hgσKσ, hF₁σKσ, hF₂σKσ, hmσKσ,
      hgσcompact, hF₁σcompact, hF₂σcompact,
      hgσtime, hF₁σtime, hF₂σtime, hmσtime,
      hmσfinite, hmσsupportCompact, hgσint, hF₁σint, hF₂σint, hWholeEq⟩
  have hUopen : IsOpen U_taper := by
    dsimp [U_taper]
    have hcenter : (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
        (0 : ℝ × GKEK.Phase d) := by
      ext <;> simp [GKEK.Phase.mk]
    rw [hcenter]
    let c : ℝ × GKEK.Phase d := 0
    simp only [GKEK.kineticOpenCylinder]
    change IsOpen {z : ℝ × GKEK.Phase d | c.1 - s ^ 2 < z.1 ∧ z.1 < c.1 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < s ^ 3 ∧ ‖z.2.p - c.2.p‖ < s}
    have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).1
      exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
    have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).2
      exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
    have h1 : IsOpen {z : ℝ × GKEK.Phase d | c.1 - s ^ 2 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < c.1} :=
      isOpen_lt continuous_fst continuous_const
    have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
        z.2.q - c.2.q - (z.1 - c.1) • c.2.p := by
      exact (hq.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const)
    have hvel : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - c.2.p :=
      hp.sub continuous_const
    have h3 : IsOpen {z : ℝ × GKEK.Phase d |
        ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < s ^ 3} :=
      isOpen_lt (continuous_norm.comp hpos) continuous_const
    have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - c.2.p‖ < s} :=
      isOpen_lt (continuous_norm.comp hvel) continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  obtain ⟨ψ, hψsmooth, hψcompact, hψtsupport, V, hVopen, hKV, hψone⟩ :=
    taperSmoothCutoff Kσ_taper U_taper hKσcompact hUopen hKσU
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψsmooth, hψcompact⟩
  have hψsupport :
      (Function.support gσ_taper ∪ Function.support F₁σ_taper ∪
        Function.support F₂σ_taper ∪ mσ_taper.support) ⊆ V := by
    intro z hz
    rcases hz with (((hzG | hzF₁) | hzF₂) | hzm)
    · exact hKV (hgσKσ (subset_tsupport gσ_taper hzG))
    · exact hKV (hF₁σKσ (subset_tsupport F₁σ_taper hzF₁))
    · exact hKV (hF₂σKσ (subset_tsupport F₂σ_taper hzF₂))
    · exact hKV (hmσKσ hzm)
  letI instRegularityKrLemTaperFiniteMeasure : IsFiniteMeasure mσ_taper := hmσfinite
  have hMass := taperedDefectMass gσ_taper F₁σ_taper F₂σ_taper
    (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) mσ_taper
    hgσint hF₁σint hF₂σint hgσcompact hF₁σcompact hF₂σcompact
    hmσsupportCompact contDiff_const (fun _ => ⟨by norm_num, by norm_num⟩)
    (by
      intro φ hφ
      rcases hWholeEq φ hφ with ⟨h1, h2, h3, h4, heq⟩
      simpa only [one_mul] using heq)
    ψ hψtest ⟨V, hVopen, hψsupport, hψone⟩
  have hF₂σ_indicator : F₂σ_taper =
      U_taper.indicator (fun z => η z.1 * F₂ z) := by
    funext z
    by_cases hz : z ∈ U_taper <;> simp [F₂σ_taper, hz]
  have hmassIntegral :
      (mσ_taper Set.univ).toReal =
        ∫ z in U_taper, η z.1 * F₂ z ∂volume := by
    calc
      (mσ_taper Set.univ).toReal =
          ∫ z, (1 : ℝ) * F₂σ_taper z ∂volume := hMass.1
      _ = ∫ z, F₂σ_taper z ∂volume := by simp
      _ = ∫ z in U_taper, η z.1 * F₂ z ∂volume := by
        rw [hF₂σ_indicator, integral_indicator hUopen.measurableSet]
  have hηmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => η z.1)
      (volume.restrict U_taper) :=
    (hηsmooth.comp contDiff_fst).continuous.aestronglyMeasurable
  have hηbound : ∀ᵐ z ∂volume.restrict U_taper, ‖η z.1‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hηrange z.1).1]
    exact (hηrange z.1).2
  have hηF₂int : IntegrableOn (fun z => η z.1 * F₂ z) U_taper volume := by
    change Integrable (fun z => η z.1 * F₂ z) (volume.restrict U_taper)
    simpa only [mul_comm] using hF₂Int.mul_bdd hηmeas hηbound
  have hηF₂bound (z : ℝ × GKEK.Phase d) : η z.1 * F₂ z ≤ |F₂ z| := by
    have hηabs : |η z.1| ≤ 1 := by
      rw [abs_of_nonneg (hηrange z.1).1]
      exact (hηrange z.1).2
    calc
      η z.1 * F₂ z ≤ |η z.1 * F₂ z| := le_abs_self _
      _ = |η z.1| * |F₂ z| := abs_mul _ _
      _ ≤ 1 * |F₂ z| := mul_le_mul_of_nonneg_right hηabs (abs_nonneg _)
      _ = |F₂ z| := one_mul _
  have hmassBound :
      ∫ z in U_taper, η z.1 * F₂ z ∂volume ≤
        ∫ z in U_taper, |F₂ z| ∂volume :=
    integral_mono_ae hηF₂int hF₂Int.abs
      (Filter.Eventually.of_forall hηF₂bound)
  refine ⟨hKσcompact, hKσU, hgσKσ, hF₁σKσ, hF₂σKσ, hmσKσ,
    hgσint, hF₁σint, hF₂σint,
    hgσcompact, hF₁σcompact, hF₂σcompact,
    hgσtime, hF₁σtime, hF₂σtime, hmσtime,
    hmσfinite, hmσsupportCompact, hmassIntegral, hmassBound, ?_⟩
  intro φ hφ
  rcases hWholeEq φ hφ with ⟨h1, h2, h3, h4, heq⟩
  exact ⟨h1, h2, h3, h4, heq⟩

end GKEK.Internal.Regularity

end
