/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceTimeTranslation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Long-time limit for homogeneous absorption evolutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private instance instCapacityPdeAbsorptionGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem pdeAbsorptionVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem pdeAbsorptionProductAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν]
      Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (MeasureTheory.Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem pdeAbsorptionVolumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ
    (GKEK.Phase d)] using h

private theorem pdeAbsorptionWeakGradientCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hV : GKEK.HasWeakMomentumGradientSpacetimeOn D v G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hV with ⟨hDopen, hGmeas, hVloc, hGloc, hIBP⟩
  refine ⟨hDopen, hGmeas, ?_, hGloc, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hVloc K hK hKD)
  · intro φ hφ hφD i
    have hcongr :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem pdeAbsorptionContinuousBoundsAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : Continuous f) (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (hAE : ∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ f x ∧ f x ≤ 1) :
    ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  have hLowerAE : f =ᵐ[GKEK.gibbs U ε] fun x => max (f x) 0 := by
    filter_upwards [hAE] with x hx
    rw [max_eq_left hx.1]
  have hUpperAE : f =ᵐ[GKEK.gibbs U ε] fun x => min (f x) 1 := by
    filter_upwards [hAE] with x hx
    rw [min_eq_left hx.2]
  intro x
  have hEqLower : f = fun y => max (f y) 0 := by
    apply Measure.eq_of_ae_eq (hVolGibbs.ae_eq hLowerAE)
    · exact hf
    · exact continuous_max.comp (hf.prodMk continuous_const)
  have hEqUpper : f = fun y => min (f y) 1 := by
    apply Measure.eq_of_ae_eq (hVolGibbs.ae_eq hUpperAE)
    · exact hf
    · exact continuous_min.comp (hf.prodMk continuous_const)
  constructor
  · rw [congrFun hEqLower x]
    exact le_max_right _ _
  · rw [congrFun hEqUpper x]
    exact min_le_right _ _

private theorem pdeAbsorptionSolutionToSubsolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f g κ u := by
  refine ⟨⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
    ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hterminal : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hzSupport hzTerminal
    have hzT : z.1 = T := by simpa using hzTerminal.1
    have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
    rw [hzT] at hztop
    exact (lt_irrefl T) hztop
  have hweak := hu.weak ψ ⟨hψ, hterminal⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hzero : ψ (0, x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hz0 : (0 : ℝ) ∈ Ioo 0 T := by simpa using (hψD hz).1
      exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1
    simp [hzero]
  rw [hinitial, add_zero] at hweak
  exact le_of_eq hweak

private theorem pdeAbsorptionSolutionToSupersolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T f g κ u := by
  refine ⟨⟨hu.data.1, hu.data.2, hu.bounded, hu.graph,
    ⟨hu.slice_L2, hu.cont_L2⟩, hu.initial⟩, ?_⟩
  intro ψ hψ hψD hψnonneg
  have hterminal : Disjoint (tsupport ψ)
      ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    apply Set.disjoint_left.mpr
    intro z hzSupport hzTerminal
    have hzT : z.1 = T := by simpa using hzTerminal.1
    have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
    rw [hzT] at hztop
    exact (lt_irrefl T) hztop
  have hweak := hu.weak ψ ⟨hψ, hterminal⟩
  have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hzero : ψ (0, x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hz
      have hz0 : (0 : ℝ) ∈ Ioo 0 T := by simpa using (hψD hz).1
      exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1
    simp [hzero]
  rw [hinitial, add_zero] at hweak
  exact ge_of_eq hweak

private theorem pdeAbsorptionMeasurableOnUniv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β) (hf : Measurable f) :
    GKEK.MeasurableOnDomain Set.univ f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1)
  exact hf.comp measurable_subtype_coe

private theorem pdeAbsorptionContinuousEvolution {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D}) :
    ∃ v : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution direction U hLip hU0 hConf
        γ hγ ε hε (fun _ => 1) (fun _ => 0)
        (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v ∧
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T
        (fun _ => 1) (fun _ => 0)
        (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v) ∧
      ContinuousOn (Function.uncurry v)
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t, t ≤ 0 → v t = fun _ => 1) := by
  classical
  have hdpos : 0 < d := by omega
  let K : Set (GKEK.Phase d) := interior A.1 ∪ interior B.1
  let κ : GKEK.Phase d → ℝ := fun x => j * K.indicator (fun _ => 1) x
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  have hKopen : IsOpen K := isOpen_interior.union isOpen_interior
  have hKmeas : MeasurableSet K := hKopen.measurableSet
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (measurable_const.indicator hKmeas)
  have hκMeas : GKEK.MeasurableOnDomain Set.univ κ :=
    pdeAbsorptionMeasurableOnUniv κ hκmeas
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) j
    filter_upwards with x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ K <;> simp [κ, hx, abs_of_pos hj, hj.le]
  have hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [κ, hx, hj.le]
  have hf : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) :=
    pdeAbsorptionMeasurableOnUniv _ measurable_const
  have hg : GKEK.MeasurableOnDomain
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change Measurable (fun z : {z : ℝ × GKEK.Phase d //
      z ∈ Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => (0 : ℝ))
    exact measurable_const
  have hfBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (1 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 1
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.EssentiallyBoundedOn g
    exact memLp_top_const 0
  have hGlobal := GKEK.Internal.Wells.cauchy_global_evolution hdpos direction
    U hLip hU0 hConf γ ε hγ hε (fun _ => 1) g κ hf hg hκMeas
    hfBound hgBound hκBound hκNonneg
  rcases hGlobal with ⟨u, huGlobal, _hGlobalUnique⟩
  rcases huGlobal with ⟨_, _, _, _, _, _, _, huEveryT⟩
  let hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hLip
  have hFinite : ∀ n : ℕ, ∃ uN : ℝ → GKEK.Phase d → ℝ,
      ∃ uCont : ℝ × GKEK.Phase d → ℝ,
        GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 1) g κ uN ∧
        (∀ u', GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 1) g κ u' → ∀ t, t ∈ Icc 0 ((n : ℝ) + 1) →
            uN t =ᵐ[GKEK.gibbs U ε] u' t) ∧
        ContinuousOn uCont (Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) ∧
        ∀ t, 0 < t → t ≤ (n : ℝ) + 1 →
          (fun x => uCont (t, x)) =ᵐ[volume] uN t := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hData : GKEK.IsBoundedKineticCauchyData T (fun _ => (1 : ℝ)) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht.1, hx⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 1) g κ hData
        direction with ⟨uN, hSol, hUniq, _, _, _, hRep⟩
    rcases hRep with ⟨uCont, hCont, hContAE, _⟩
    exact ⟨uN, uCont, hSol, hUniq, hCont, hContAE⟩
  choose strip stripCont hstrip hstripUniq hstripCont hstripAE using hFinite
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    pdeAbsorptionVolumeAbsolutelyContinuousGibbs U ε hLip
  have hGibbsVol : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact MeasureTheory.withDensity_absolutelyContinuous volume _
  have hRepAE : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ (n : ℝ) + 1 →
      (fun x => stripCont n (t, x)) =ᵐ[volume] u t := by
    intro n t ht htn
    have huT := huEveryT ((n : ℝ) + 1) (by positivity)
    have hstripU : strip n t =ᵐ[GKEK.gibbs U ε] u t :=
      hstripUniq n u huT t ⟨le_of_lt ht, by linarith⟩
    exact (hstripAE n t ht htn).trans (hVolGibbs.ae_eq hstripU)
  have hSliceCont (n : ℕ) (t : ℝ) (ht : 0 < t)
      (htn : t ≤ (n : ℝ) + 1) : Continuous (fun x => stripCont n (t, x)) := by
    have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by
      fun_prop
    have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
        (Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) := by
      intro x _
      exact ⟨⟨ht, htn⟩, Set.mem_univ _⟩
    apply continuousOn_univ.mp
    simpa only [Function.comp_def] using (hstripCont n).comp hmap hmaps
  have hRepCompat (n m : ℕ) (t : ℝ) (ht : 0 < t)
      (hnt : t ≤ (n : ℝ) + 1) (hmt : t ≤ (m : ℝ) + 1) :
      ∀ x, stripCont n (t, x) = stripCont m (t, x) := by
    intro x
    have hae : (fun y => stripCont n (t, y)) =ᵐ[volume]
        (fun y => stripCont m (t, y)) :=
      (hRepAE n t ht hnt).trans (hRepAE m t ht hmt).symm
    exact congrFun (Measure.eq_of_ae_eq hae
      (hSliceCont n t ht hnt) (hSliceCont m t ht hmt)) x
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let rep (n : ℕ) : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 ≤ 0 then 1 else (stripDomain n).piecewise (stripCont n) 0 z
  have hRepMeas : ∀ n, Measurable (rep n) := by
    intro n
    have hStripCont : ContinuousOn (stripCont n) (stripDomain n) := by
      simpa [stripDomain] using hstripCont n
    have hPositive : Measurable ((stripDomain n).piecewise (stripCont n) 0) :=
      hStripCont.measurable_piecewise continuousOn_const
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hSet : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 ≤ 0} :=
      measurableSet_Iic.preimage measurable_fst
    exact Measurable.ite hSet measurable_const hPositive
  let pickTime : ℝ × GKEK.Phase d → ℕ := fun z => Nat.ceil (max z.1 0)
  have hPickMeas : Measurable pickTime :=
    Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hPredMeas (n : ℕ) :
      MeasurableSet {z : ℝ × GKEK.Phase d | n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hPickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z :=
    ⟨pickTime z, rfl⟩
  let globalSpacetime : ℝ × GKEK.Phase d → ℝ :=
    fun z => rep (Nat.find (cover z)) z
  have hGlobalMeas : Measurable globalSpacetime := by
    simpa [globalSpacetime] using Measurable.find hRepMeas hPredMeas cover
  let v : ℝ → GKEK.Phase d → ℝ := fun t x => globalSpacetime (t, x)
  have hFindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have hvNonpos (t : ℝ) (ht : t ≤ 0) : v t = fun _ => 1 := by
    funext x
    have hi : Nat.find (cover (t, x)) = 0 := by
      calc
        Nat.find (cover (t, x)) = pickTime (t, x) := hFindIndex (t, x)
        _ = 0 := by simp [pickTime, max_eq_right ht]
    change rep (Nat.find (cover (t, x))) (t, x) = 1
    rw [hi]
    simp [rep, ht]
  have hvPositiveRep (t : ℝ) (ht : 0 < t) :
      v t = fun x => stripCont (Nat.ceil t) (t, x) := by
    funext x
    let n : ℕ := Nat.ceil t
    have hmax : max t 0 = t := max_eq_left ht.le
    have hi : Nat.find (cover (t, x)) = n := by
      simpa [cover, pickTime, n, hmax] using hFindIndex (t, x)
    have htn : t ≤ (n : ℝ) := by
      dsimp [n]
      exact Nat.le_ceil t
    have hdom : (t, x) ∈ stripDomain n := by
      change t ∈ Ioc 0 ((n : ℝ) + 1) ∧ x ∈ Set.univ
      exact ⟨⟨ht, by linarith⟩, Set.mem_univ _⟩
    change rep (Nat.find (cover (t, x))) (t, x) = stripCont n (t, x)
    rw [hi]
    simp [rep, hdom, not_le_of_gt ht]
  have hvToFixedRep (N : ℕ) (t : ℝ) (ht : 0 < t)
      (htN : t ≤ (N : ℝ) + 1) : ∀ x, v t x = stripCont N (t, x) := by
    intro x
    rw [hvPositiveRep t ht]
    have hceilBound : t ≤ (Nat.ceil t : ℝ) + 1 := by
      linarith [Nat.le_ceil t]
    exact hRepCompat (Nat.ceil t) N t ht hceilBound htN x
  have hvContinuous : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro z hz
    have ht : 0 < z.1 := hz.1
    let n : ℕ := Nat.ceil z.1
    have hn : z.1 < (n : ℝ) + 1 := by
      dsimp [n]
      linarith [Nat.le_ceil z.1]
    have hnear : Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z := by
      have hz' : z ∈ Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ :=
        ⟨⟨ht, hn⟩, Set.mem_univ _⟩
      exact (isOpen_Ioo.prod isOpen_univ).mem_nhds hz'
    have heq : Function.uncurry v =ᶠ[𝓝 z] fun z' => stripCont n z' := by
      filter_upwards [hnear] with z' hz'
      have hfix := hvToFixedRep n z'.1 hz'.1.1 hz'.1.2.le z'.2
      simpa [Function.uncurry, n] using hfix
    have hnbhd : Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z :=
      Filter.mem_of_superset hnear (by
        rintro z' ⟨⟨hz₁, hz₂⟩, hz'⟩
        exact ⟨⟨hz₁, hz₂.le⟩, hz'⟩)
    have hcont : ContinuousAt (fun z' => stripCont n z') z :=
      (hstripCont n).continuousAt hnbhd
    exact (hcont.congr heq.symm).continuousWithinAt
  have hEveryStrip : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution direction U γ ε T (fun _ => 1) g κ v := by
    intro T hT
    have hBase := huEveryT T hT
    have hAEGibbs : ∀ t, t ∈ Icc 0 T →
        v t =ᵐ[GKEK.gibbs U ε] u t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        rw [hvNonpos 0 le_rfl]
        simpa using hBase.initial.symm
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have htn : t ≤ (Nat.ceil t : ℝ) + 1 := by
          linarith [Nat.le_ceil t]
        have hrepAE := hRepAE (Nat.ceil t) t htpos htn
        exact hGibbsVol.ae_eq (by
          rw [hvPositiveRep t htpos]
          exact hrepAE)
    have hAEVolume : ∀ t, t ∈ Icc 0 T → v t =ᵐ[volume] u t := by
      intro t ht
      exact hVolGibbs.ae_eq (hAEGibbs t ht)
    let Dcc : Set (ℝ × GKEK.Phase d) := Icc 0 T ×ˢ Set.univ
    let Dopen : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ Set.univ
    have hVsmClosed : AEStronglyMeasurable (Function.uncurry u)
        ((volume.restrict (Icc 0 T)).prod (volume : Measure (GKEK.Phase d))) := by
      rw [pdeAbsorptionVolumeProdRestrict (d := d) (Icc 0 T)]
      exact hBase.bounded.aestronglyMeasurable
    have hSliceVolClosed : ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
        (fun x => v t x) =ᵐ[volume] u t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hAEVolume t ht
    have hEqProductClosed := pdeAbsorptionProductAE globalSpacetime
      (fun t x => u t x) hGlobalMeas hVsmClosed hSliceVolClosed
    have hEqProductClosed' := hEqProductClosed
    change globalSpacetime =ᵐ[((volume.restrict (Icc 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry u at hEqProductClosed'
    have hEqClosed : globalSpacetime =ᵐ[volume.restrict Dcc]
        Function.uncurry u := by
      rw [← pdeAbsorptionVolumeProdRestrict (d := d) (Icc 0 T)]
      simpa [Dcc] using hEqProductClosed'
    have hBounded : GKEK.EssentiallyBoundedOn volume Dcc (Function.uncurry v) := by
      change MemLp globalSpacetime (⊤ : ℝ≥0∞) (volume.restrict Dcc)
      exact (memLp_congr_ae hEqClosed).mpr hBase.bounded
    rcases hBase.graph with ⟨G, hUmem, hGmem, hGweak⟩
    have hSliceGibbsOpen : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (fun x => v t x) =ᵐ[GKEK.gibbs U ε] u t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩
    have hEqProductGibbs := pdeAbsorptionProductAE globalSpacetime
      (fun t x => u t x) hGlobalMeas hUmem.aestronglyMeasurable hSliceGibbsOpen
    have hEqProductGibbs' := hEqProductGibbs
    change globalSpacetime =ᵐ[((volume.restrict (Ioo 0 T)).prod
      (GKEK.gibbs U ε))] Function.uncurry u at hEqProductGibbs'
    have hSliceVolOpen : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        (fun x => v t x) =ᵐ[volume] u t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEVolume t ⟨le_of_lt ht.1, ht.2.le⟩
    have htimeLe : volume.restrict (Ioo 0 T) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono_set volume Ioo_subset_Icc_self
    have hVsmOpen : AEStronglyMeasurable (Function.uncurry u)
        ((volume.restrict (Ioo 0 T)).prod (volume : Measure (GKEK.Phase d))) :=
      hVsmClosed.mono_measure (Measure.prod_mono htimeLe le_rfl)
    have hEqProductVolOpen := pdeAbsorptionProductAE globalSpacetime
      (fun t x => u t x) hGlobalMeas hVsmOpen hSliceVolOpen
    have hEqProductVolOpen' := hEqProductVolOpen
    change globalSpacetime =ᵐ[((volume.restrict (Ioo 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry u at hEqProductVolOpen'
    have hEqOpen : globalSpacetime =ᵐ[volume.restrict Dopen]
        Function.uncurry u := by
      rw [← pdeAbsorptionVolumeProdRestrict (d := d) (Ioo 0 T)]
      simpa [Dopen] using hEqProductVolOpen'
    have hGraph : GKEK.KineticCauchyGraphSpace U ε T v := by
      refine ⟨G, ?_, hGmem, ?_⟩
      · change MemLp globalSpacetime (2 : ℝ≥0∞)
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact (memLp_congr_ae hEqProductGibbs').mpr hUmem
      · exact pdeAbsorptionWeakGradientCongr Dopen globalSpacetime
          (Function.uncurry u) G hEqOpen hGweak
    refine ⟨⟨hT, hBase.data.2⟩, hBounded,
      (hAEGibbs 0 ⟨le_rfl, hT.le⟩).trans hBase.initial, hGraph, ?_, ?_, ?_⟩
    · intro t ht
      exact (memLp_congr_ae (hAEGibbs t ht)).mpr (hBase.slice_L2 t ht)
    · intro t₀ ht₀
      apply hBase.cont_L2 t₀ ht₀ |>.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply integral_congr_ae
      filter_upwards [hAEGibbs t ht, hAEGibbs t₀ ht₀] with x hxt hx₀
      rw [hxt, hx₀]
    · intro ψ hψ
      have hleft :
          ∫ t in Ioo 0 T, ∫ x,
            v t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
          ∫ t in Ioo 0 T, ∫ x,
            u t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards [hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩] with x hx
        rw [hx]
      rw [hleft]
      exact hBase.weak ψ hψ
  have hGlobalV : GKEK.Internal.Wells.kineticCauchySolution direction U
      hLip hU0 hConf γ hγ ε hε (fun _ => 1) g κ v := by
    exact ⟨hf, hκMeas, hg, hfBound, hκBound, hgBound,
      hκNonneg, hEveryStrip⟩
  exact ⟨v, hGlobalV, hEveryStrip, hvContinuous, hvNonpos⟩

private theorem pdeAbsorptionContinuousSlice {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (t : ℝ) (ht : 0 < t) : Continuous (v t) := by
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by
    fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨ht, Set.mem_univ _⟩
  have hslice : ContinuousOn (v t) Set.univ := by
    convert hcont.comp hmap hmaps using 1
    ext x
    rfl
  exact continuousOn_univ.mp hslice

private theorem pdeAbsorptionContinuousOrderAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hfgVol : f ≤ᵐ[volume] g := by
    apply ae_iff.mpr
    apply hVolGibbs
    exact ae_iff.mp hfg
  have hmax : (fun x => max (f x - g x) 0) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hfgVol] with x hx
    rw [max_eq_right (sub_nonpos.mpr hx)]
  have hEq : (fun x => max (f x - g x) 0) = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq hmax
      (continuous_max.comp ((hf.sub hg).prodMk continuous_const)) continuous_const
  intro x
  have hle : f x - g x ≤ max (f x - g x) 0 := le_max_left _ _
  have hxEq := congrFun hEq x
  rw [hxEq] at hle
  linarith

private theorem pdeAbsorptionPointwiseBounds {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (v : ℝ → GKEK.Phase d → ℝ)
    (hStrip : ∀ T, 0 < T → IsKineticCauchySolution direction U γ ε T
      (fun _ => 1) (fun _ => 0) κ v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∀ t, 0 < t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1 := by
  classical
  obtain ⟨c, hc, C, hC, hconfLower⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconfLower⟩
  let z : GKEK.Phase d → ℝ := fun _ => 0
  let gzero : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  have hzeroBound : GKEK.EssentiallyBoundedOn volume Set.univ z := by
    unfold GKEK.EssentiallyBoundedOn z
    exact memLp_top_const 0
  have hzeroWeak : GKEK.WeakNegativeGeneratorEquationOn direction
      Set.univ U γ ε z (fun x => z x - κ x * z x) := by
    have hzeroLoc : LocallyIntegrableOn z Set.univ volume := by
      simpa [z] using (locallyIntegrableOn_zero :
        LocallyIntegrableOn (fun _ : GKEK.Phase d => (0 : ℝ)) Set.univ volume)
    have hsourceLoc : LocallyIntegrableOn (fun x => z x - κ x * z x)
        Set.univ volume := by
      simpa [z] using (locallyIntegrableOn_zero :
        LocallyIntegrableOn (fun _ : GKEK.Phase d => (0 : ℝ)) Set.univ volume)
    refine ⟨isOpen_univ, hzeroLoc, hsourceLoc, ?_⟩
    intro φ hφ hφD
    simp [z]
  let hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hUlip
  have hZeroStrip : ∀ T, 0 < T → IsKineticCauchySolution direction U γ ε T
      z gzero κ (fun _ => z) := by
    intro T hT
    have hData := (hStrip T hT).data.2
    exact hEvolution.2.1 direction z κ z hzeroBound hData.2.2.1
      hData.2.2.2 hzeroBound hzeroWeak T hT hUnonneg hConf
  intro t ht x
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t ∈ Icc 0 T := by
    constructor
    · exact le_of_lt ht
    · dsimp [T]; linarith
  have hStripT := hStrip T hT
  have hZeroT := hZeroStrip T hT
  have hcmp := hEvolution.2.2.2.1 T hT hUnonneg hConf direction κ
    z (fun _ => 1) gzero gzero (fun _ => z) v
    (pdeAbsorptionSolutionToSubsolution direction U γ ε T z gzero κ
      (fun _ => z) hZeroT)
    (pdeAbsorptionSolutionToSupersolution direction U γ ε T
      (fun _ => 1) (fun _ => 0) κ v hStripT)
    (Filter.Eventually.of_forall (fun _ => show (0 : ℝ) ≤ 1 by norm_num))
    (Filter.Eventually.of_forall (fun _ => le_rfl))
  have hLowerAE : ∀ᵐ y ∂GKEK.gibbs U ε, 0 ≤ v t y := by
    have htime := hcmp t htT
    change (fun _ : GKEK.Phase d => 0) ≤ᵐ[GKEK.gibbs U ε] v t at htime
    filter_upwards [htime] with y hy
    simpa using hy
  rcases hEvolution.2.2.1 T hT hUnonneg hConf (fun _ => (1 : ℝ))
      (fun _ => (0 : ℝ)) κ hStripT.data.2 direction with
    ⟨uT, huT, hUnique, hpointBound, _, _, _⟩
  have hRawBound := hpointBound t htT
  have hBoundAE : ∀ᵐ y ∂GKEK.gibbs U ε, |uT t y| ≤ 1 := by
    filter_upwards [hRawBound] with y hy
    have hnorm : (eLpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤ volume).toReal = 1 := by
      rw [eLpNorm_exponent_top (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : GKEK.Phase d => (1 : ℝ)) volume)]
      have hvolne : (volume : Measure (GKEK.Phase d)) ≠ 0 := by
        intro hz
        have hpos := Metric.measure_ball_pos (volume : Measure (GKEK.Phase d))
          (0 : GKEK.Phase d) (by norm_num : (0 : ℝ) < 1)
        rw [hz] at hpos
        simp at hpos
      rw [eLpNormEssSup_const (c := (1 : ℝ)) hvolne]
      simp
    simpa [hnorm] using hy
  have hUniqueAE : uT t =ᵐ[GKEK.gibbs U ε] v t := hUnique v hStripT t htT
  have hUpperAE : ∀ᵐ y ∂GKEK.gibbs U ε, v t y ≤ 1 := by
    filter_upwards [hBoundAE, hUniqueAE] with y hy heq
    calc
      v t y = uT t y := heq.symm
      _ ≤ 1 := (abs_le.mp hy).2
  have hBothAE : ∀ᵐ y ∂GKEK.gibbs U ε, 0 ≤ v t y ∧ v t y ≤ 1 := by
    filter_upwards [hLowerAE, hUpperAE] with y hy₀ hy₁
    exact ⟨hy₀, hy₁⟩
  exact pdeAbsorptionContinuousBoundsAE U ε (v t)
    (pdeAbsorptionContinuousSlice v hcont t ht)
    (pdeAbsorptionVolumeAbsolutelyContinuousGibbs U ε hUlip) hBothAE x

private theorem pdeAbsorptionTimeMonotone {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (v : ℝ → GKEK.Phase d → ℝ)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (hGlobal : GKEK.Internal.Wells.kineticCauchySolution direction U
      hUlip hUnonneg hConf γ hγ ε hε (fun _ => 1) (fun _ => 0) κ v)
    (hStrip : ∀ T, 0 < T → IsKineticCauchySolution direction U γ ε T
      (fun _ => 1) (fun _ => 0) κ v)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hBounds : ∀ t, 0 < t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1) :
    ∀ t s, 0 < t → 0 < s → ∀ x, v (t + s) x ≤ v t x := by
  classical
  intro t s ht hs x
  let κfun : GKEK.Phase d → ℝ := κ
  let zsrc : GKEK.Phase d → ℝ := fun _ => 0
  let gsrc : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  obtain ⟨f_s, _, _, hf_s, hShift⟩ :=
    GKEK.Internal.Wells.cauchy_time_translation hd direction U hUlip
      hUnonneg hConf γ ε hγ hε (fun _ => 1) zsrc κfun v hGlobal s hs
  have hfOrder : f_s ≤ᵐ[GKEK.gibbs U ε] (fun _ => (1 : ℝ)) := by
    filter_upwards [hf_s] with y hEq
    rw [hEq]
    exact (hBounds s hs y).2
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have htT : t ∈ Icc 0 T := by
    constructor
    · exact le_of_lt ht
    · dsimp [T]; linarith
  rcases hShift with ⟨_, _, _, _, _, _, _, hShiftEveryT⟩
  have hShiftT := hShiftEveryT T hT
  have hStripT := hStrip T hT
  let hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hUlip
  have hcmp := hEvolution.2.2.2.1 T hT hUnonneg hConf direction κ
    f_s (fun _ => 1) gsrc gsrc (fun τ => v (τ + s)) v
    (pdeAbsorptionSolutionToSubsolution direction U γ ε T f_s gsrc κ
      (fun τ => v (τ + s)) hShiftT)
    (pdeAbsorptionSolutionToSupersolution direction U γ ε T
      (fun _ => 1) (fun _ => 0) κ v hStripT)
    hfOrder (Filter.Eventually.of_forall (fun _ => le_rfl))
  have horderAE := hcmp t htT
  change (fun y => v (t + s) y) ≤ᵐ[GKEK.gibbs U ε] v t at horderAE
  exact pdeAbsorptionContinuousOrderAE U ε
    (pdeAbsorptionVolumeAbsolutelyContinuousGibbs U ε hUlip)
    (v (t + s)) (v t)
    (pdeAbsorptionContinuousSlice v hcont (t + s) (by positivity))
    (pdeAbsorptionContinuousSlice v hcont t ht) horderAE x

set_option linter.style.haveILetI false in
private theorem pdeAbsorptionPointwiseAndL2Limit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hMass : GKEK.gibbsTotalMass U ε < ⊤)
    (v : ℝ → GKEK.Phase d → ℝ)
    (hBounds : ∀ t, 0 < t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1)
    (hMono : ∀ t s, 0 < t → 0 < s → ∀ x, v (t + s) x ≤ v t x)
    (hNonpos : ∀ t, t ≤ 0 → v t = fun _ => 1)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ h : GKEK.Phase d → ℝ,
      (∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x))) ∧
      Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) ∧ MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  letI instPdeAbsorptionFiniteGibbs : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using hMass
  let h : GKEK.Phase d → ℝ := fun x => ⨅ t : ℝ, v t x
  have hAnti (x : GKEK.Phase d) : Antitone (fun t : ℝ => v t x) := by
    intro a b hab
    change v b x ≤ v a x
    by_cases ha : a ≤ 0
    · rw [hNonpos a ha]
      by_cases hb : b ≤ 0
      · rw [hNonpos b hb]
      · exact (hBounds b (lt_of_not_ge hb) x).2
    · have haPos : 0 < a := lt_of_not_ge ha
      by_cases habEq : a = b
      · simp [habEq]
      · have hablt : a < b := lt_of_le_of_ne hab habEq
        have hs : 0 < b - a := by linarith
        have hdecrease := hMono a (b - a) haPos hs x
        simpa [sub_add_cancel] using hdecrease
  have hBdd (x : GKEK.Phase d) : BddBelow (Set.range (fun t : ℝ => v t x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, rfl⟩
    change 0 ≤ v t x
    by_cases ht : t ≤ 0
    · rw [hNonpos t ht]
      norm_num
    · exact (hBounds t (lt_of_not_ge ht) x).1
  have hPoint (x : GKEK.Phase d) :
      Tendsto (fun t : ℝ => v t x) atTop (𝓝 (h x)) :=
    tendsto_atTop_ciInf (hAnti x) (hBdd x)
  have hLower (x : GKEK.Phase d) : 0 ≤ h x := by
    apply le_ciInf
    intro t
    change 0 ≤ v t x
    by_cases ht : t ≤ 0
    · rw [hNonpos t ht]
      norm_num
    · exact (hBounds t (lt_of_not_ge ht) x).1
  have hUpper (x : GKEK.Phase d) : h x ≤ 1 := by
    calc
      h x ≤ v 1 x := ciInf_le (hBdd x) 1
      _ ≤ 1 := (hBounds 1 (by norm_num) x).2
  let rate : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRate : Tendsto rate atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro a
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil a, ?_⟩
    intro n hn
    have hceil : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
    have hn' : (Nat.ceil a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [rate]
    linarith
  have hPointNat (x : GKEK.Phase d) :
      Tendsto (fun n : ℕ => v (rate n) x) atTop (𝓝 (h x)) :=
    (hPoint x).comp hRate
  have hMeas : Measurable h := by
    apply measurable_of_tendsto_metrizable (f := fun n x => v (rate n) x)
    · intro n
      have hn : 0 < rate n := by dsimp [rate]; positivity
      exact (pdeAbsorptionContinuousSlice v hcont (rate n) hn).measurable
    · exact tendsto_pi_nhds.mpr hPointNat
  have hVmeas (t : ℝ) : Measurable (v t) := by
    by_cases ht : t ≤ 0
    · rw [hNonpos t ht]
      exact measurable_const
    · exact (pdeAbsorptionContinuousSlice v hcont t (lt_of_not_ge ht)).measurable
  have hIntegrandMeas (t : ℝ) :
      AEStronglyMeasurable (fun x => (v t x - h x) ^ 2) μ :=
    (((hVmeas t).sub hMeas).pow_const 2).aestronglyMeasurable
  have hOneIntegrable : Integrable (fun _ : GKEK.Phase d => (1 : ℝ)) μ :=
    integrable_const _
  have hBound (t : ℝ) : ∀ᵐ x ∂μ,
      ‖(v t x - h x) ^ 2‖ ≤ 1 := by
    filter_upwards [] with x
    have hvRange : 0 ≤ v t x ∧ v t x ≤ 1 := by
      by_cases ht : t ≤ 0
      · rw [hNonpos t ht]
        norm_num
      · exact hBounds t (lt_of_not_ge ht) x
    have hdiff : |v t x - h x| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hvRange.1, hUpper x], by linarith [hvRange.2, hLower x]⟩
    have hdiffBounds := abs_le.mp hdiff
    have hprod : 0 ≤ (1 - (v t x - h x)) * (1 + (v t x - h x)) :=
      mul_nonneg (sub_nonneg.mpr hdiffBounds.2) (by linarith [hdiffBounds.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (v t x - h x))]
    nlinarith [sq_abs (v t x - h x), hprod]
  have hIntegrandLimit (x : GKEK.Phase d) :
      Tendsto (fun t : ℝ => (v t x - h x) ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => v t x - h x) atTop (𝓝 0) := by
      simpa [h] using (hPoint x).sub_const (h x)
    simpa using hsub.pow 2
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : GKEK.Phase d => (1 : ℝ))
    (Filter.Eventually.of_forall hIntegrandMeas)
    (Filter.Eventually.of_forall hBound) hOneIntegrable
    (Filter.Eventually.of_forall hIntegrandLimit)
  have hMemTop : MemLp h ⊤ μ := by
    apply memLp_top_of_bound hMeas.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hLower x], hUpper x⟩
  have hMem : MemLp h (2 : ℝ≥0∞) μ := hMemTop.mono_exponent (by norm_num)
  refine ⟨h, hPoint, ?_, hMem⟩
  simpa [μ] using hDCT

/-- The decreasing time limit step in the proof of Lemma (ca:lem:pde-absorption-decay). The forward
and adjoint absorbed evolutions decrease to common pointwise limits and converge strongly in Gibbs
`L²`. -/
theorem pdeAbsorptionDecreasingTimeLimit {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε j : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hj : 0 < j)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) :
    ∃ v vStar : ℝ → GKEK.Phase d → ℝ, ∃ h hStar : GKEK.Phase d → ℝ,
      (∀ T, 0 < T →
        IsKineticCauchySolution .forward U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) v ∧
        IsKineticCauchySolution .adjoint U γ ε T (fun _ => 1) (fun _ => 0)
          (fun x => j * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) vStar) ∧
      ContinuousOn (Function.uncurry v)
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ContinuousOn (Function.uncurry vStar)
        (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t s, 0 < t → 0 < s → ∀ x,
        0 ≤ v (t + s) x ∧ v (t + s) x ≤ v t x ∧ v t x ≤ 1 ∧
        0 ≤ vStar (t + s) x ∧ vStar (t + s) x ≤ vStar t x ∧ vStar t x ≤ 1) ∧
      (∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x)) ∧
        Tendsto (fun t => vStar t x) atTop (𝓝 (hStar x))) ∧
      Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
      Tendsto (fun t => ∫ x, (vStar t x - hStar x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧
      MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  classical
  let hUconf' := hUconf
  obtain ⟨c, hc, C, hC, hconfLower⟩ := hUconf
  let hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconfLower⟩
  let κ : GKEK.Phase d → ℝ := fun x =>
    j * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  have _hAB' : Disjoint A.1 B.1 := hAB
  obtain ⟨v, hGlobal, hStrip, hcont, hNonpos⟩ :=
    pdeAbsorptionContinuousEvolution hd .forward U hUlip hUnonneg hConf
      γ ε j hγ hε hj A B
  obtain ⟨vStar, hGlobalStar, hStripStar, hcontStar, hNonposStar⟩ :=
    pdeAbsorptionContinuousEvolution hd .adjoint U hUlip hUnonneg hConf
      γ ε j hγ hε hj A B
  have hBounds := pdeAbsorptionPointwiseBounds hd .forward U hUlip
    hUnonneg hUconf' γ ε hγ hε κ v hStrip hcont
  have hBoundsStar := pdeAbsorptionPointwiseBounds hd .adjoint U hUlip
    hUnonneg hUconf' γ ε hγ hε κ vStar hStripStar hcontStar
  have hMono := pdeAbsorptionTimeMonotone hd .forward U hUlip hUnonneg
    γ ε hγ hε κ v hConf hGlobal hStrip hcont hBounds
  have hMonoStar := pdeAbsorptionTimeMonotone hd .adjoint U hUlip hUnonneg
    γ ε hγ hε κ vStar hConf hGlobalStar hStripStar hcontStar hBoundsStar
  have hMass := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
    hd U ε hε hUlip hUnonneg hConf).1
  obtain ⟨h, hPoint, hL2, hMem⟩ :=
    pdeAbsorptionPointwiseAndL2Limit U ε hMass v hBounds hMono hNonpos hcont
  obtain ⟨hStar, hPointStar, hL2Star, hMemStar⟩ :=
    pdeAbsorptionPointwiseAndL2Limit U ε hMass vStar hBoundsStar hMonoStar
      hNonposStar hcontStar
  refine ⟨v, vStar, h, hStar, ?_⟩
  refine ⟨?_, hcont, hcontStar, ?_, ?_, hL2, hL2Star, hMem, hMemStar⟩
  · intro T hT
    exact ⟨hStrip T hT, hStripStar T hT⟩
  · intro t s ht hs x
    have hF := hBounds (t + s) (by positivity) x
    have hFMono := hMono t s ht hs x
    have hFAtT := hBounds t ht x
    have hS := hBoundsStar (t + s) (by positivity) x
    have hSMono := hMonoStar t s ht hs x
    have hSAtT := hBoundsStar t ht x
    exact ⟨hF.1, hFMono, hFAtT.2, hS.1, hSMono, hSAtT.2⟩
  · intro x
    exact ⟨hPoint x, hPointStar x⟩

end GKEK.Internal.Capacity

end
