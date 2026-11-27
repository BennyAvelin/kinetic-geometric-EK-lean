/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceLocalHolder.OpenChartCover

/-! # Glue the local Hölder representatives -/

@[expose] public section

open MeasureTheory Set Topology

namespace GKEK.Internal.Regularity

private theorem localHolderGlueOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have htime : Continuous (fun z : ℝ × GKEK.Phase d => z.1 - z₀.1) :=
    continuous_fst.sub continuous_const
  have hqbase : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q - z₀.2.q) :=
    hq.sub continuous_const
  have hqshear : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) := by
    exact hqbase.sub (htime.smul continuous_const)
  have hpmom : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqshear) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpmom) continuous_const)))

private theorem localHolderGlueOpenCylinderSubsetClosed {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨ht, le_of_lt htop, hq, hp⟩

private theorem localHolderGlueOverlapAdherent {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a b x : ℝ × GKEK.Phase d)
    (ha : x ∈ GKEK.kineticCylinder h hh a)
    (hb : x ∈ GKEK.kineticCylinder h hh b) :
    x ∈ closure (GKEK.kineticOpenCylinder h hh a ∩
      GKEK.kineticOpenCylinder h hh b) := by
  classical
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at ha hb
  rcases ha with ⟨haBot, haTop, haPos, haMom⟩
  rcases hb with ⟨hbBot, hbTop, hbPos, hbMom⟩
  let W : Set ℝ := {t |
    a.1 - h ^ 2 < x.1 - t ∧
      ‖x.2.q - a.2.q - ((x.1 - t) - a.1) • a.2.p‖ < h ^ 3 ∧
      b.1 - h ^ 2 < x.1 - t ∧
      ‖x.2.q - b.2.q - ((x.1 - t) - b.1) • b.2.p‖ < h ^ 3}
  have hWopen : IsOpen W := by
    dsimp only [W]
    simp only [Set.ofPred_and]
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop)).inter
          (isOpen_lt (by fun_prop) continuous_const)))
  have hzero : 0 ∈ W := by
    dsimp only [W]
    change a.1 - h ^ 2 < x.1 - 0 ∧
      ‖x.2.q - a.2.q - ((x.1 - 0) - a.1) • a.2.p‖ < h ^ 3 ∧
      b.1 - h ^ 2 < x.1 - 0 ∧
      ‖x.2.q - b.2.q - ((x.1 - 0) - b.1) • b.2.p‖ < h ^ 3
    simp only [sub_zero]
    exact ⟨haBot, haPos, hbBot, hbPos⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hzero)
  let t := min (ε / 2) (δ / 2)
  have ht : 0 < t := by dsimp [t]; positivity
  have htε : t < ε := by
    dsimp [t]
    nlinarith [min_le_left (ε / 2) (δ / 2)]
  have htδ : t < δ := by
    dsimp [t]
    nlinarith [min_le_right (ε / 2) (δ / 2)]
  have htball : t ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht] using htδ
  have htW : t ∈ W := hball htball
  let y : ℝ × GKEK.Phase d := (x.1 - t, x.2)
  have hyA : y ∈ GKEK.kineticOpenCylinder h hh a := by
    simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact htW.1
    · change x.1 - t < a.1
      linarith [haTop]
    · simpa [y] using htW.2.1
    · simpa [y] using haMom
  have hyB : y ∈ GKEK.kineticOpenCylinder h hh b := by
    simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact htW.2.2.1
    · change x.1 - t < b.1
      linarith [hbTop]
    · simpa [y] using htW.2.2.2
    · simpa [y] using hbMom
  refine ⟨y, ⟨hyA, hyB⟩, ?_⟩
  have hdiff : x - y = (t, (0 : GKEK.Phase d)) := by
    ext <;> simp [y]
  rw [dist_eq_norm, hdiff]
  simpa only [Prod.norm_mk, Real.norm_eq_abs, norm_zero, abs_of_pos ht,
    abs_nonneg, max_eq_left ht.le] using htε

private theorem localHolderGlueOverlapAgreement {d : ℕ} (h : ℝ) (hh : 0 < h)
    (a b : ℝ × GKEK.Phase d) (f ga gb : ℝ × GKEK.Phase d → ℝ)
    (hga : ContinuousOn ga (GKEK.kineticCylinder h hh a))
    (hgb : ContinuousOn gb (GKEK.kineticCylinder h hh b))
    (hae : ga =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a)] f)
    (hbe : gb =ᵐ[volume.restrict (GKEK.kineticCylinder h hh b)] f) :
    ∀ x ∈ GKEK.kineticCylinder h hh a ∩ GKEK.kineticCylinder h hh b,
      ga x = gb x := by
  let S := GKEK.kineticCylinder h hh a ∩ GKEK.kineticCylinder h hh b
  have hSa : S ⊆ GKEK.kineticCylinder h hh a := fun _ hx => hx.1
  have hSb : S ⊆ GKEK.kineticCylinder h hh b := fun _ hx => hx.2
  have haeS : ga =ᵐ[volume.restrict S] f :=
    ae_mono (Measure.restrict_mono hSa le_rfl) hae
  have hbeS : gb =ᵐ[volume.restrict S] f :=
    ae_mono (Measure.restrict_mono hSb le_rfl) hbe
  have hEqS : ga =ᵐ[volume.restrict S] gb := haeS.trans hbeS.symm
  have hSdense : S ⊆ closure (interior S) := by
    intro x hx
    have hxOpen := localHolderGlueOverlapAdherent h hh a b x hx.1 hx.2
    have hOpenInter : GKEK.kineticOpenCylinder h hh a ∩
        GKEK.kineticOpenCylinder h hh b ⊆ S := by
      intro y hy
      exact ⟨localHolderGlueOpenCylinderSubsetClosed h hh a hy.1,
        localHolderGlueOpenCylinderSubsetClosed h hh b hy.2⟩
    have hOpenInterOpen : IsOpen (GKEK.kineticOpenCylinder h hh a ∩
        GKEK.kineticOpenCylinder h hh b) :=
      (localHolderGlueOpenCylinderIsOpen h hh a).inter
        (localHolderGlueOpenCylinderIsOpen h hh b)
    have hOpenSub : GKEK.kineticOpenCylinder h hh a ∩
        GKEK.kineticOpenCylinder h hh b ⊆ interior S :=
      interior_maximal hOpenInter hOpenInterOpen
    exact closure_mono hOpenSub hxOpen
  have hEqOn : Set.EqOn ga gb S :=
    MeasureTheory.Measure.eqOn_of_ae_eq hEqS (hga.mono hSa) (hgb.mono hSb) hSdense
  intro x hx
  exact hEqOn hx

private theorem localHolderGlueTopSliceNull {d : ℕ} (t : ℝ) :
    volume {z : ℝ × GKEK.Phase d | z.1 = t} = 0 := by
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
  rw [Measure.prod_apply_symm (by measurability)]
  simp

/-- A step in the proof of the Hölder estimate on strict cylinder pairs, using the chart overlap and
countable-cover argument: the point-centered continuous chart representatives glue on the closed
inner cylinder and represent `f` almost everywhere there. -/
theorem localHolderGlueCharts {d : ℕ} (r h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (z₀ : ℝ × GKEK.Phase d) (f : ℝ × GKEK.Phase d → ℝ)
    (gChart : GKEK.kineticCylinder r hr z₀ → (ℝ × GKEK.Phase d → ℝ))
    (hcont : ∀ a : GKEK.kineticCylinder r hr z₀,
      ContinuousOn (gChart a) (GKEK.kineticCylinder h hh a.1))
    (hae : ∀ a : GKEK.kineticCylinder r hr z₀,
      gChart a =ᵐ[volume.restrict (GKEK.kineticCylinder h hh a.1)] f) :
    let Q := GKEK.kineticCylinder r hr z₀
    ∃ g : ℝ × GKEK.Phase d → ℝ,
      g =ᵐ[volume.restrict Q] f ∧
        ∀ a : Q, Set.EqOn g (gChart a) (Q ∩ GKEK.kineticCylinder h hh a.1) := by
  classical
  let Q : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let U : Set (ℝ × GKEK.Phase d) := GKEK.kineticOpenCylinder r hr z₀
  let T : Set (ℝ × GKEK.Phase d) := Q ∩ {z | z.1 = z₀.1}
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    if hz : z ∈ Q then gChart ⟨z, hz⟩ z else 0
  have hEqChart : ∀ a : Q, ∀ z ∈ Q ∩ GKEK.kineticCylinder h hh a.1,
      g z = gChart a z := by
    intro a z hz
    let b : Q := ⟨z, hz.1⟩
    have hself : z ∈ GKEK.kineticCylinder h hh z := by
      simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq]
      exact ⟨by linarith [pow_pos hh 2], le_rfl,
        by simpa using pow_pos hh 3, by simpa using hh⟩
    have hsame := localHolderGlueOverlapAgreement h hh b.1 a.1 f
      (gChart b) (gChart a) (hcont b) (hcont a) (hae b) (hae a)
    have hpoint := hsame z ⟨hself, hz.2⟩
    simpa only [g, dite_eq_left hz.1, b] using hpoint
  have hUopen : IsOpen U := localHolderGlueOpenCylinderIsOpen r hr z₀
  have hUclosed : U ⊆ Q := localHolderGlueOpenCylinderSubsetClosed r hr z₀
  let V : Q → Set (ℝ × GKEK.Phase d) := fun a =>
    GKEK.kineticOpenCylinder h hh a.1
  have hVopen (a : Q) : IsOpen (V a) :=
    localHolderGlueOpenCylinderIsOpen h hh a.1
  have hcover : U ⊆ ⋃ a : Q, V a := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ :=
      GKEK.Internal.Regularity.localHolderOpenChartCover r h hr hh z₀ x hx
    exact Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩
  obtain ⟨I, hIcount, hIcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
      V hVopen hcover
  let W : Q → Set (ℝ × GKEK.Phase d) := fun a => U ∩ V a
  have hUsubset : U ⊆ ⋃ a ∈ I, W a := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (hIcover hx)
    exact Set.mem_iUnion₂.2 ⟨a, ha, ⟨hx, hxa⟩⟩
  have hAEunion : ∀ᵐ z ∂volume.restrict (⋃ a ∈ I, W a), g z = f z := by
    rw [ae_restrict_biUnion_iff W hIcount]
    intro a ha
    have hWaMeas : MeasurableSet (W a) :=
      hUopen.measurableSet.inter (hVopen a).measurableSet
    have hWchart : W a ⊆ GKEK.kineticCylinder h hh a.1 := by
      intro z hz
      exact localHolderGlueOpenCylinderSubsetClosed h hh a.1 hz.2
    have hWrep : g =ᵐ[volume.restrict (W a)] gChart a := by
      filter_upwards [ae_restrict_mem hWaMeas] with z hz
      have hzQ : z ∈ Q := hUclosed hz.1
      have hzChart : z ∈ GKEK.kineticCylinder h hh a.1 := hWchart hz
      exact hEqChart a z ⟨hzQ, hzChart⟩
    have hWae : gChart a =ᵐ[volume.restrict (W a)] f :=
      ae_restrict_of_ae_restrict_of_subset hWchart (hae a)
    exact hWrep.trans hWae
  have hUAE : g =ᵐ[volume.restrict U] f :=
    ae_restrict_of_ae_restrict_of_subset hUsubset hAEunion
  have hQeq : Q = U ∪ T := by
    ext z
    constructor
    · intro hz
      change z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
        ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
        ‖z.2.p - z₀.2.p‖ < r at hz
      rcases hz with ⟨hbot, htop, hpos, hmom⟩
      by_cases htime : z.1 < z₀.1
      · left
        change z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
          ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
          ‖z.2.p - z₀.2.p‖ < r
        exact ⟨hbot, htime, hpos, hmom⟩
      · right
        have htimeEq : z.1 = z₀.1 := le_antisymm htop (le_of_not_gt htime)
        exact ⟨⟨hbot, htop, hpos, hmom⟩, htimeEq⟩
    · rintro (hz | ⟨hz, _⟩)
      · exact hUclosed hz
      · exact hz
  have hTsub : T ⊆ {z : ℝ × GKEK.Phase d | z.1 = z₀.1} := fun _ hz => hz.2
  have hTnull : volume T = 0 :=
    measure_mono_null hTsub (localHolderGlueTopSliceNull z₀.1)
  have hTrestrict : volume.restrict T Set.univ = 0 := by
    rw [Measure.restrict_apply_univ]
    exact hTnull
  have hTAE : g =ᵐ[volume.restrict T] f := by
    rw [Filter.EventuallyEq, ae_iff]
    apply le_antisymm
    · calc
        volume.restrict T {z | g z ≠ f z} ≤ volume.restrict T Set.univ :=
          measure_mono (Set.subset_univ _)
        _ = 0 := hTrestrict
    · exact bot_le
  have hQAE : g =ᵐ[volume.restrict Q] f := by
    rw [Filter.EventuallyEq, hQeq, ae_restrict_union_iff]
    exact ⟨hUAE, hTAE⟩
  refine ⟨g, ?_, ?_⟩
  · exact hQAE
  · intro a z hz
    exact hEqChart a z hz

end GKEK.Internal.Regularity

end
