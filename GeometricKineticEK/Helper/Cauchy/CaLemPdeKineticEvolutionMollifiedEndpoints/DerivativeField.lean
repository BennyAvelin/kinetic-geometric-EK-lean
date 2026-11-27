/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.AdjointKernelData
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints.BoundedKernelField
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.MemLpFromMajorant

/-!
# Time derivative field for mollified kinetic evolutions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the spatially
mollified weak equation has a measurable time derivative field with continuous spatial slices,
integrable fixed-point time slices, local time majorants, and compact-strip L² bounds (manuscript).
-/
theorem mollifiedEndpointsDerivativeField {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (direction : KineticOperatorDirection) (u : ℝ → Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hu : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u))
    (hg : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    let a : ℝ → Phase d → ℝ := fun t x =>
      ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
        (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume
    let b : ℝ → Phase d → ℝ := fun t x =>
      phaseMollify φ δ (fun y => g (t,y) - κ y * u t y) x
    ∃ D : ℝ × Phase d → ℝ,
      Measurable D ∧
      (∀ t, Continuous (fun x => D (t,x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x, D (t,x) = a t x + b t x) ∧
      (∀ x, IntervalIntegrable (fun t => D (t,x)) volume 0 T ∧
        IntervalIntegrable (fun t => a t x) volume 0 T ∧
        IntervalIntegrable (fun t => b t x) volume 0 T) ∧
      (∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
        ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
          ‖D (t,x)‖ ≤ M t) ∧
      ∀ K : Set (Phase d), IsCompact K →
        MemLp D 2 (volume.restrict (Ioo 0 T ×ˢ K)) := by
  classical
  let μ : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  letI instCauchyDerivativeFieldTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  let a : ℝ → Phase d → ℝ := fun t x =>
    ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
      (fun y0 => phaseMollifier φ δ (x-y0)) y ∂volume
  let b : ℝ → Phase d → ℝ := fun t x =>
    phaseMollify φ δ (fun y => g (t,y) - κ y * u t y) x
  let kAdj : Phase d × Phase d → ℝ := fun z =>
    phaseLebesgueAdjointFor direction U γ ε
      (fun y => phaseMollifier φ δ (z.1-y)) z.2
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let kMol : Phase d × Phase d → ℝ := fun z => ρ (z.1-z.2)
  have hμset : μ = (volume.prod volume).restrict
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [μ]
    simpa using (MeasureTheory.Measure.restrict_prod_eq_prod_univ
      (μ := volume) (ν := volume) (s := Ioo 0 T))
  have htimeSubset : Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) ⊆
      Icc 0 T ×ˢ (Set.univ : Set (Phase d)) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨⟨(mem_Ioo.mp ht).1.le, (mem_Ioo.mp ht).2.le⟩, hx⟩
  have hμle : μ ≤ volume.restrict
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [hμset, Measure.volume_eq_prod]
    exact Measure.restrict_mono_set _ htimeSubset
  have huμ : MemLp (Function.uncurry u) ⊤ μ := by
    have hu' : MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hu
    exact hu'.mono_measure hμle
  have hgμ : MemLp g ⊤ μ := by
    have hg' : MemLp g ⊤ (volume.restrict
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa [EssentiallyBoundedOn] using hg
    have hg'' : MemLp g ⊤ ((volume.prod volume).restrict
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))) := by
      simpa only [← Measure.volume_eq_prod] using hg'
    rw [hμset]
    exact hg''
  have hκvol : MemLp κ ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hκ
  have hsnd : QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d) μ volume := by
    change QuasiMeasurePreserving (Prod.snd : ℝ × Phase d → Phase d)
      ((volume.restrict (Ioo 0 T)).prod volume) volume
    exact Measure.quasiMeasurePreserving_snd
  have hκstrong : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μ :=
    hκvol.aestronglyMeasurable.comp_quasiMeasurePreserving hsnd
  have hκbound : ∀ᵐ z ∂μ, ‖κ z.2‖ ≤ lpNorm κ ⊤ volume :=
    hsnd.ae (ae_le_lpNorm_exponent_top hκvol)
  have huBound : ∀ᵐ z ∂μ, ‖u z.1 z.2‖ ≤ lpNorm (Function.uncurry u) ⊤ μ :=
    ae_le_lpNorm_exponent_top huμ
  have hκuStrong : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) μ := by
    change AEStronglyMeasurable ((fun z : ℝ × Phase d => κ z.2) * Function.uncurry u) μ
    exact hκstrong.mul huμ.aestronglyMeasurable
  have hκuBound : ∀ᵐ z ∂μ,
      ‖κ z.2 * u z.1 z.2‖ ≤ lpNorm κ ⊤ volume *
        lpNorm (Function.uncurry u) ⊤ μ := by
    filter_upwards [hκbound, huBound] with z hκz huz
    calc
      ‖κ z.2 * u z.1 z.2‖ = ‖κ z.2‖ * ‖u z.1 z.2‖ := norm_mul _ _
      _ ≤ lpNorm κ ⊤ volume * lpNorm (Function.uncurry u) ⊤ μ :=
        mul_le_mul hκz huz (norm_nonneg _) (le_trans (norm_nonneg _) hκz)
  have hκu : MemLp (fun z : ℝ × Phase d => κ z.2 * u z.1 z.2) ⊤ μ :=
    memLp_top_of_bound hκuStrong _ hκuBound
  let r : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  have hrStrong : AEStronglyMeasurable r μ := by
    dsimp [r]
    exact hgμ.aestronglyMeasurable.sub hκu.aestronglyMeasurable
  have hrBound : ∀ᵐ z ∂μ,
      ‖r z‖ ≤ lpNorm g ⊤ μ +
        lpNorm κ ⊤ volume * lpNorm (Function.uncurry u) ⊤ μ := by
    filter_upwards [ae_le_lpNorm_exponent_top hgμ, hκuBound] with z hgz hκuz
    calc
      ‖r z‖ ≤ ‖g z‖ + ‖κ z.2 * u z.1 z.2‖ := norm_sub_le _ _
      _ ≤ lpNorm g ⊤ μ + lpNorm κ ⊤ volume * lpNorm (Function.uncurry u) ⊤ μ :=
        add_le_add hgz hκuz
  have hr : MemLp r ⊤ μ := memLp_top_of_bound hrStrong _ hrBound
  obtain ⟨hkAdjMeas, hkAdjCont, hkAdjSupport, hkAdjBound⟩ :=
    mollifiedEndpointsAdjointKernelData U γ ε hγ hε hLip direction φ hφ δ
  obtain ⟨hρTest, hρSupport, _hρEven⟩ :=
    phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hρcont : Continuous ρ := hρTest.1.continuous
  have hρmeas : Measurable ρ := hρcont.measurable
  have hkMolMeas : Measurable kMol := by
    change Measurable (fun z : Phase d × Phase d => ρ (z.1-z.2))
    exact hρmeas.comp (continuous_fst.sub continuous_snd).measurable
  have hkMolCont : ∀ y, Continuous (fun x => kMol (x,y)) := by
    intro y
    dsimp [kMol, ρ]
    exact hρcont.comp (continuous_id.sub continuous_const)
  have hkMolSupport : ∀ x y, δ.1 < dist x y → kMol (x,y) = 0 := by
    intro x y hdist
    dsimp [kMol, ρ]
    by_contra hne
    have hmem : x-y ∈ Function.support (phaseMollifier φ δ) :=
      Function.mem_support.mpr hne
    have hts : x-y ∈ tsupport (phaseMollifier φ δ) := subset_tsupport _ hmem
    have hball := hρSupport hts
    have hnorm : ‖x-y‖ ≤ δ.1 := by
      have hnorm' := Metric.mem_closedBall.mp hball
      simpa only [dist_zero_right] using hnorm'
    have hdist' : dist x y = ‖x-y‖ := by
      rw [dist_eq_norm, norm_sub_rev]
    linarith
  obtain ⟨Cρ, hCρ⟩ := hρcont.bounded_above_of_compact_support hρTest.2
  have hCρnonneg : 0 ≤ Cρ := by
    have h := hCρ (0 : Phase d)
    exact (norm_nonneg _).trans h
  have hkMolBound : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ∀ y, ‖kMol (x,y)‖ ≤ C := by
    intro n
    refine ⟨Cρ, hCρnonneg, ?_⟩
    intro x hx y
    exact hCρ (x-y)
  obtain ⟨DAdj, hDAdjMeas, hDAdjCont, hDAdjFormula, hDAdjInt, hDAdjBound⟩ :=
    mollifiedEndpointsBoundedKernelField T hT (Function.uncurry u) huμ
      kAdj hkAdjMeas hkAdjCont δ.1 δ.2 hkAdjSupport hkAdjBound
  obtain ⟨DMol, hDMolMeas, hDMolCont, hDMolFormula, hDMolInt, hDMolBound⟩ :=
    mollifiedEndpointsBoundedKernelField T hT r hr kMol hkMolMeas hkMolCont
      δ.1 δ.2 hkMolSupport hkMolBound
  let D : ℝ × Phase d → ℝ := fun z => DAdj z + DMol z
  have hDmeas : Measurable D := by
    exact hDAdjMeas.add hDMolMeas
  have hDcont : ∀ t, Continuous (fun x => D (t,x)) := by
    intro t
    exact (hDAdjCont t).add (hDMolCont t)
  have hDformula : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
      D (t,x) = a t x + b t x := by
    filter_upwards [hDAdjFormula, hDMolFormula] with t hAdj hMol
    intro x
    have hAdj' : DAdj (t,x) = a t x := by
      simpa [a, kAdj, Function.uncurry] using hAdj x
    have hMol' : DMol (t,x) = b t x := by
      simpa [b, ρ, kMol, phaseMollify, r] using hMol x
    simp [D, hAdj', hMol']
  have hDinterval : ∀ x, IntervalIntegrable (fun t => D (t,x)) volume 0 T := by
    intro x
    exact (hDAdjInt x).add (hDMolInt x)
  have haInterval : ∀ x, IntervalIntegrable (fun t => a t x) volume 0 T := by
    intro x
    have hAdjOn : Integrable (fun t => DAdj (t,x)) (volume.restrict (Ioo 0 T)) := by
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hDAdjInt x)
    have hAdjEq : (fun t => DAdj (t,x)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t => a t x := by
      filter_upwards [hDAdjFormula] with t ht
      simpa [a, kAdj, Function.uncurry] using ht x
    have haOn : Integrable (fun t => a t x) (volume.restrict (Ioo 0 T)) :=
      hAdjOn.congr hAdjEq
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 haOn
  have hbInterval : ∀ x, IntervalIntegrable (fun t => b t x) volume 0 T := by
    intro x
    have hMolOn : Integrable (fun t => DMol (t,x)) (volume.restrict (Ioo 0 T)) := by
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).1 (hDMolInt x)
    have hMolEq : (fun t => DMol (t,x)) =ᵐ[volume.restrict (Ioo 0 T)]
        fun t => b t x := by
      filter_upwards [hDMolFormula] with t ht
      simpa [b, ρ, kMol, phaseMollify, r] using ht x
    have hbOn : Integrable (fun t => b t x) (volume.restrict (Ioo 0 T)) :=
      hMolOn.congr hMolEq
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hbOn
  have hmajorant : ∀ n : ℕ, ∃ M : ℝ → ℝ,
      Integrable M volume ∧ MemLp M 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ t x, x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) →
        ‖D (t,x)‖ ≤ M t := by
    intro n
    obtain ⟨CAdj, hCAdj, hAdjBound⟩ := hDAdjBound n
    obtain ⟨CMol, hCMol, hMolBound⟩ := hDMolBound n
    let M : ℝ → ℝ := (Ioo (0 : ℝ) T).indicator (fun _ => CAdj + CMol)
    have hM : Integrable M volume := by
      dsimp [M]
      exact (integrableOn_const (s := Ioo (0 : ℝ) T)
        (ne_of_lt measure_Ioo_lt_top)).integrable_indicator measurableSet_Ioo
    have hM2 : MemLp M 2 (volume.restrict (Ioo 0 T)) := by
      have hmeasM : AEStronglyMeasurable M (volume.restrict (Ioo 0 T)) :=
        hM.aestronglyMeasurable.restrict
      have hboundM : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ‖M t‖ ≤ CAdj + CMol := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        simp [M, ht, abs_of_nonneg (add_nonneg hCAdj hCMol)]
      exact MemLp.of_bound hmeasM (CAdj + CMol) hboundM
    have hbound : ∀ t x, x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) →
        ‖D (t,x)‖ ≤ M t := by
      intro t x hx
      have hsum := norm_add_le (DAdj (t,x)) (DMol (t,x))
      calc
        ‖D (t,x)‖ ≤ ‖DAdj (t,x)‖ + ‖DMol (t,x)‖ := by simpa [D] using hsum
        _ ≤ (Ioo (0 : ℝ) T).indicator (fun _ => CAdj) t +
            (Ioo (0 : ℝ) T).indicator (fun _ => CMol) t :=
          add_le_add (hAdjBound t x hx) (hMolBound t x hx)
        _ = M t := by
          by_cases ht : t ∈ Ioo (0 : ℝ) T <;> simp [M, ht]
    exact ⟨M, hM, hM2, hbound⟩
  have hlocalMajorant : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖D (t,x)‖ ≤ M t := by
    intro n
    obtain ⟨M, hM, _hM2, hbound⟩ := hmajorant n
    exact ⟨M, hM, ae_of_all _ fun t x hx => hbound t x hx⟩
  refine ⟨D, hDmeas, hDcont, hDformula, ?_, hlocalMajorant, ?_⟩
  · intro x
    exact ⟨hDinterval x, haInterval x, hbInterval x⟩
  · intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Phase d)
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hKball : K ⊆ Metric.closedBall (0 : Phase d) (n : ℝ) := by
      intro x hx
      exact Metric.closedBall_subset_closedBall (le_of_lt hn) (hR hx)
    obtain ⟨M, hM, hM2, hbound⟩ := hmajorant n
    have hboundK : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x ∈ K,
        ‖D (t,x)‖ ≤ M t := by
      exact ae_of_all _ fun t x hx => hbound t x (hKball hx)
    exact lionsMemLp_of_compact_timeMajorant (Ioo 0 T) K hK M hM2 D
      hDmeas.aestronglyMeasurable hboundK

end GKEK.Internal.Cauchy

end
