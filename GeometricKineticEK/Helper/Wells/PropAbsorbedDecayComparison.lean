/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqAbsorbedEvolution
public import GeometricKineticEK.Helper.Wells.ItemCauchyStationary
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceTimeTranslation
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositiveTimeHolder
public import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Comparison for the absorbed kinetic evolution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem absorbedDecayGibbsAbsolutelyContinuousVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : GKEK.gibbs U ε ≪ volume := by
  rw [GKEK.gibbs]
  exact MeasureTheory.withDensity_absolutelyContinuous volume _

private theorem absorbedDecayVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hU_lip.continuous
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

private theorem absorbedDecayContinuousSlicesEq {d : ℕ} {T S : ℝ}
    {v w : ℝ × GKEK.Phase d → ℝ} {u : ℝ → GKEK.Phase d → ℝ}
    (hv : ContinuousOn v (Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hw : ContinuousOn w (Set.Ioc 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hvAE : ∀ t, 0 < t → t ≤ T → (fun x => v (t, x)) =ᵐ[volume] u t)
    (hwAE : ∀ t, 0 < t → t ≤ S → (fun x => w (t, x)) =ᵐ[volume] u t)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) (htS : t ≤ S) :
    ∀ x, v (t, x) = w (t, x) := by
  have hmapT : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨⟨ht, htT⟩, Set.mem_univ _⟩
  have hmapS : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Set.Ioc 0 S ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨⟨ht, htS⟩, Set.mem_univ _⟩
  have hmapTCont : Continuous (fun x : GKEK.Phase d => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hmapSCont : Continuous (fun x : GKEK.Phase d => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hvCont : ContinuousOn (fun x : GKEK.Phase d => v (t, x)) Set.univ :=
    hv.comp hmapTCont.continuousOn hmapT
  have hwCont : ContinuousOn (fun x : GKEK.Phase d => w (t, x)) Set.univ :=
    hw.comp hmapSCont.continuousOn hmapS
  have hAE : (fun x : GKEK.Phase d => v (t, x)) =ᵐ[volume]
      fun x => w (t, x) := (hvAE t ht htT).trans (hwAE t ht htS).symm
  have hAE' : (fun x : GKEK.Phase d => v (t, x)) =ᵐ[volume.restrict Set.univ]
      fun x => w (t, x) := by simpa using hAE
  have hEq := Measure.eqOn_open_of_ae_eq hAE' isOpen_univ hvCont hwCont
  intro x
  exact hEq (Set.mem_univ x)

private theorem absorbedDecayGlobalRepresentative {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ u) :
    ∃ v : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn v (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ∀ t, 0 < t → (fun x => v (t, x)) =ᵐ[GKEK.gibbs U ε] u t := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  have hStrip : ∀ T, 0 < T → ∃ v : ℝ × GKEK.Phase d → ℝ,
      ContinuousOn v (Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ∀ t, 0 < t → t ≤ T → (fun x => v (t, x)) =ᵐ[volume] u t := by
    intro T hT
    rcases hu with ⟨_, _, _, _, _, _, _, hsol⟩
    rcases GKEK.Internal.Cauchy.pdeKineticEvolutionPositiveTimeHolder hd' U γ ε T
        hγ hε hT hU_lip hU_nonneg hConf f g κ u (hsol T hT) with
      ⟨v, hv, hAE, _⟩
    exact ⟨v, hv, hAE⟩
  let r : ∀ (T : ℝ), 0 < T → ℝ × GKEK.Phase d → ℝ := fun T hT =>
    Classical.choose (hStrip T hT)
  have hr (T : ℝ) (hT : 0 < T) :
      ContinuousOn (r T hT) (Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      ∀ t, 0 < t → t ≤ T → (fun x => r T hT (t, x)) =ᵐ[volume] u t :=
    Classical.choose_spec (hStrip T hT)
  let v : ℝ × GKEK.Phase d → ℝ := fun z =>
    if hz : 0 < z.1 then r (z.1 + 1) (by linarith) z else 0
  have hlocal : ∀ z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)),
      ∃ V : Set (ℝ × GKEK.Phase d), IsOpen V ∧ z ∈ V ∧
        ContinuousOn v ((Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∩ V) := by
    intro z hz
    let V : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 (z.1 + 1) ×ˢ Set.univ
    let T : ℝ := z.1 + 2
    have hzpos : 0 < z.1 := hz.1
    have hT : 0 < T := by dsimp [T]; linarith
    have hzV : z ∈ V := by
      refine ⟨⟨hzpos, ?_⟩, Set.mem_univ _⟩
      linarith
    refine ⟨V, isOpen_Ioo.prod isOpen_univ, hzV, ?_⟩
    have hsub : (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∩ V ⊆
        Set.Ioc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
      intro y hy
      refine ⟨⟨hy.1.1, ?_⟩, Set.mem_univ _⟩
      have hyTime := hy.2.1.2
      dsimp [T]
      linarith
    have hEq : EqOn v (r T hT) ((Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∩ V) := by
      intro y hy
      have hypos : 0 < y.1 := hy.1.1
      have hyUpper : y.1 < z.1 + 1 := hy.2.1.2
      have hyT : y.1 + 1 ≤ T := by dsimp [T]; linarith
      have hunique := absorbedDecayContinuousSlicesEq (hr (y.1 + 1) (by linarith)).1
        (hr T hT).1 (hr (y.1 + 1) (by linarith)).2 (hr T hT).2
        hypos (by linarith) (by linarith) y.2
      dsimp [v]
      rw [dite_eq_left hypos]
      exact hunique
    exact ((hr T hT).1.mono hsub).congr hEq
  have hv : ContinuousOn v (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    continuousOn_of_locally_continuousOn hlocal
  have hGibbsVol := absorbedDecayGibbsAbsolutelyContinuousVolume U ε
  refine ⟨v, hv, ?_⟩
  intro t ht
  have hvol : (fun x => v (t, x)) =ᵐ[volume] u t := by
    have h := (hr (t + 1) (by linarith)).2 t ht (by linarith)
    change (fun x => v (t, x)) =ᵐ[volume] u t
    simpa only [v, dite_eq_left ht] using h
  exact hGibbsVol.ae_le hvol

private theorem absorbedDecayContinuousLeOfAe {d : ℕ}
    {f g : GKEK.Phase d → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : f ≤ᵐ[volume] g) : ∀ x, f x ≤ g x := by
  have hmin : (fun x => min (f x) (g x)) =ᵐ[volume] f := by
    filter_upwards [hle] with x hx
    exact min_eq_left hx
  have hmin' : (fun x => min (f x) (g x)) =ᵐ[volume.restrict Set.univ] f := by
    simpa using hmin
  have hminCont : Continuous (fun x => min (f x) (g x)) :=
    continuous_min.comp (hf.prodMk hg)
  have heq := Measure.eqOn_open_of_ae_eq hmin' isOpen_univ
    hminCont.continuousOn hf.continuousOn
  intro x
  rw [← heq (Set.mem_univ x)]
  exact min_le_right _ _

private theorem absorbedDecaySliceContinuous {d : ℕ}
    {v : ℝ × GKEK.Phase d → ℝ}
    (hv : ContinuousOn v (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {t : ℝ} (ht : 0 < t) : Continuous (fun x => v (t, x)) := by
  have hmap : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨ht, Set.mem_univ _⟩
  have hmapCont : Continuous (fun x : GKEK.Phase d => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hcont := hv.comp hmapCont.continuousOn hmap
  exact continuousOn_univ.mp hcont

private theorem absorbedDecayCauchyAbsorptionData {d : ℕ}
    {U : GKEK.Pos d → ℝ} {hU_lip : LocallyLipschitz U}
    {hU_nonneg : ∀ q, 0 ≤ U q}
    {hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q}
    {γ ε : ℝ} {hγ : 0 < γ} {hε : 0 < ε}
    {f : GKEK.Phase d → ℝ} {g : ℝ × GKEK.Phase d → ℝ}
    {κ : GKEK.Phase d → ℝ} {u : ℝ → GKEK.Phase d → ℝ}
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ u) :
    GKEK.MeasurableOnDomain Set.univ κ ∧
      GKEK.EssentiallyBoundedOn volume Set.univ κ ∧
      ∀ᵐ x ∂volume, 0 ≤ κ x := by
  rcases hu with ⟨_, hκmeas, _, _, hκbound, _, hκnonneg, _⟩
  exact ⟨hκmeas, hκbound, hκnonneg⟩

private theorem absorbedDecayZeroStationary {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ)
    (hκmeas : GKEK.MeasurableOnDomain Set.univ κ)
    (hκbound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0) := by
  have hzeroMeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun x : {x : GKEK.Phase d // x ∈ Set.univ} => (0 : ℝ))
    exact measurable_const
  have hzeroBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact MemLp.zero
  have hweak : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
      (fun _ => 0) (fun _ => 0) := by
    refine ⟨isOpen_univ, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, ?_⟩
    intro φ hφ hφsupport
    simp
  have hgrad : ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ (fun _ => 0) G ∧
        MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    refine ⟨fun _ => 0, ?_, MemLp.zero⟩
    refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
    · intro K hK hKU
      exact MemLp.zero
    · intro K hK hKU
      exact MemLp.zero
    · intro φ hφ hφsupport i
      simp
  exact GKEK.Internal.Wells.cauchy_stationary_solution (Nat.succ_le_iff.mpr hd)
    .forward U hU_lip hU_nonneg hU_confined γ ε hγ hε
    (fun _ => 0) (fun _ => 0) κ hzeroMeas hzeroMeas hκmeas
    hzeroBound hzeroBound hκbound hκnonneg hgrad (by simpa using hweak)

private theorem absorbedDecayNonnegativeAe {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hzero : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0))
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ u) :
    ∀ t, 0 ≤ t → (fun _ => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] u t := by
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hcmp := (GKEK.Internal.Wells.cauchy_comparison hd' .forward U
    hU_lip hU_nonneg hU_confined γ ε hγ hε).1
  intro t ht
  have h := hcmp (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) κ
    (fun _ _ => (0 : ℝ)) u
    (Filter.Eventually.of_forall fun _ => by norm_num)
    (Filter.Eventually.of_forall fun _ => by norm_num) hzero hu t ht
  simpa using h

private theorem absorbedDecayBoundAe {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ u) :
    ∀ t, 0 ≤ t → ∀ᵐ x ∂GKEK.gibbs U ε, |u t x| ≤ 1 := by
  classical
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := hU_confined
  rcases hu with ⟨_, _, _, _, hκbound, _, hκnonneg, hsol⟩
  have hfinite :=
    (GKEK.Internal.Cauchy.pdeKineticEvolution hd' U γ ε hγ hε hU_lip).2.2.1
  have hData : ∀ T, 0 < T → GKEK.IsBoundedKineticCauchyData T
      (fun _ : GKEK.Phase d => (1 : ℝ))
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) κ := by
    intro T hT
    refine ⟨?_, ?_, hκbound, hκnonneg⟩
    · change MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤
        (volume.restrict Set.univ)
      exact memLp_top_const 1
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact memLp_top_const 0
  intro t ht
  let T : ℝ := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hpack := hfinite T hT hU_nonneg hConf
    (fun _ : GKEK.Phase d => (1 : ℝ)) (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) κ
    (hData T hT) .forward
  rcases hpack with ⟨v, hv, huniq, hbound, _⟩
  have hvsol : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ v := hv
  have hut : GKEK.IsKineticCauchySolution .forward U γ ε T
      (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) κ u := hsol T hT
  have htT : t ∈ Set.Icc 0 T := by
    dsimp [T]
    constructor <;> linarith
  have heq := huniq u hut t htT
  have hvolpos : volume (Set.univ : Set (GKEK.Phase d)) ≠ 0 :=
    Measure.IsOpenPosMeasure.open_pos (μ := volume) Set.univ isOpen_univ univ_nonempty
  have hvolne : (volume : Measure (GKEK.Phase d)) ≠ 0 := by
    intro hzero
    apply hvolpos
    simp [hzero]
  have hbeq : (eLpNorm (fun _ : GKEK.Phase d => (1 : ℝ)) ⊤ volume).toReal = 1 := by
    rw [eLpNorm_const (p := (⊤ : ℝ≥0∞)) (μ := volume) (c := (1 : ℝ)) (by simp) hvolne]
    simp
  have hgeq : (eLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
      ((volume.restrict (Set.Ioo 0 T)).prod volume)).toReal = 0 := by
    simp
  have hb := hbound t htT
  have hb' : ∀ᵐ x ∂GKEK.gibbs U ε, |v t x| ≤ 1 := by
    simpa [hbeq, hgeq] using hb
  filter_upwards [heq, hb'] with x hx hb
  rw [← hx]
  exact hb

private theorem absorbedDecayTimeMonotoneAe {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ u)
    (hupper : ∀ s, 0 ≤ s → u s ≤ᵐ[GKEK.gibbs U ε] fun _ => 1) :
    ∀ t s, 0 ≤ t → 0 ≤ s → u (t + s) ≤ᵐ[GKEK.gibbs U ε] u t := by
  have hd' : 1 ≤ d := Nat.succ_le_iff.mpr hd
  have hcmp := (GKEK.Internal.Wells.cauchy_comparison hd' .forward U
    hU_lip hU_nonneg hU_confined γ ε hγ hε).1
  intro t s ht hs
  by_cases hs0 : s = 0
  · subst s
    filter_upwards with x
    simp
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    obtain ⟨fS, _, _, hfSAE, hshift⟩ :=
      GKEK.Internal.Wells.cauchy_time_translation hd' .forward U hU_lip
        hU_nonneg hU_confined γ ε hγ hε (fun _ => (1 : ℝ))
        (fun _ => (0 : ℝ)) κ u hu s hspos
    have hdataOrder : fS ≤ᵐ[GKEK.gibbs U ε] fun _ => (1 : ℝ) := by
      filter_upwards [hfSAE, hupper s hs] with x hfx hx
      rw [hfx]
      exact hx
    have hsourceOrder : (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ≤ᵐ[
        (volume.prod (GKEK.gibbs U ε)).restrict
          (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))] fun _ => (0 : ℝ) :=
      Filter.Eventually.of_forall fun _ => le_rfl
    exact hcmp fS (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
      κ (fun r x => u (r + s) x) u hdataOrder hsourceOrder hshift hu t ht

private theorem absorbedDecayRepresentativeBounds {d : ℕ}
    (hd : 0 < d) (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ u) :
    ∃ rep : ℝ → GKEK.Phase d → ℝ,
      ContinuousOn (fun z : ℝ × GKEK.Phase d => rep z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t, 0 < t → rep t =ᵐ[GKEK.gibbs U ε] u t) ∧
      (∀ x, rep 0 x = 1) ∧
      (∀ t, 0 ≤ t → (fun _ => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] u t ∧
        u t ≤ᵐ[GKEK.gibbs U ε] (fun _ => (1 : ℝ))) ∧
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ rep t x ∧ rep t x ≤ 1) := by
  classical
  have hκdata := absorbedDecayCauchyAbsorptionData hu
  have hzero := absorbedDecayZeroStationary hd U hU_lip hU_nonneg hU_confined
    γ ε hγ hε κ hκdata.1 hκdata.2.1 hκdata.2.2
  obtain ⟨v, hv, hvAE⟩ := absorbedDecayGlobalRepresentative hd U hU_lip
    hU_nonneg hU_confined γ ε hγ hε (fun _ => 1) (fun _ => 0) κ u hu
  let rep : ℝ → GKEK.Phase d → ℝ := fun t x =>
    if ht : 0 < t then v (t, x) else 1
  have hrepCont : ContinuousOn (fun z : ℝ × GKEK.Phase d => rep z.1 z.2)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have hEq : EqOn (fun z : ℝ × GKEK.Phase d => rep z.1 z.2) v
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      intro z hz
      dsimp [rep]
      have hzpos : 0 < z.1 := hz.1
      simp [hzpos]
    exact hv.congr hEq
  have hrepAE : ∀ t, 0 < t →
      (fun x => rep t x) =ᵐ[GKEK.gibbs U ε] u t := by
    intro t ht
    filter_upwards [hvAE t ht] with x hx
    simpa [rep, ht] using hx
  have hnonneg := absorbedDecayNonnegativeAe hd U hU_lip hU_nonneg
    hU_confined γ ε hγ hε κ u hzero hu
  have habs := absorbedDecayBoundAe hd U hU_lip hU_nonneg
    hU_confined γ ε hγ hε κ u hu
  have hupper : ∀ t, 0 ≤ t → u t ≤ᵐ[GKEK.gibbs U ε] fun _ => (1 : ℝ) := by
    intro t ht
    filter_upwards [habs t ht] with x hx
    exact (abs_le.mp hx).2
  have hVolGibbs := absorbedDecayVolumeAbsolutelyContinuousGibbs U ε hU_lip
  have hrepBounds : ∀ t, 0 ≤ t → ∀ x, 0 ≤ rep t x ∧ rep t x ≤ 1 := by
    intro t ht x
    by_cases ht0 : t = 0
    · subst t
      simp [rep]
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hslice : Continuous (fun y => rep t y) := by
        simpa [rep, htpos] using absorbedDecaySliceContinuous hv htpos
      have hRepNonneg : (fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε]
          rep t := by
        filter_upwards [hnonneg t ht, hrepAE t htpos] with y hy hrep
        rw [hrep]
        exact hy
      have hRepUpper : rep t ≤ᵐ[GKEK.gibbs U ε]
          (fun _ : GKEK.Phase d => (1 : ℝ)) := by
        filter_upwards [hupper t ht, hrepAE t htpos] with y hy hrep
        rw [hrep]
        exact hy
      have hVolLower := hVolGibbs.ae_le hRepNonneg
      have hVolUpper := hVolGibbs.ae_le hRepUpper
      refine ⟨?_, ?_⟩
      · exact absorbedDecayContinuousLeOfAe continuous_const hslice hVolLower x
      · exact absorbedDecayContinuousLeOfAe hslice continuous_const hVolUpper x
  refine ⟨rep, hrepCont, hrepAE, ?_, ?_, hrepBounds⟩
  · intro x
    simp [rep]
  · intro t ht
    exact ⟨hnonneg t ht, hupper t ht⟩

/-- The comparison step in the proof of Proposition (prop:absorbed-decay): choose positive-time
representatives for the penalty-one evolution and every higher-penalty evolution, with the stated
bounds and pointwise penalty and time comparisons. -/
theorem absorbed_decay_comparison
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (_hqa_min : IsLocalMin U q_a)
    (_hqb_min : IsLocalMin U q_b) (_hqab : q_a ≠ q_b)
    (_hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (_hε_le : ε ≤ 1)
    (A B : Set (GKEK.Phase d)) (_hA_closed : IsClosed A)
    (_hB_closed : IsClosed B) (_hAB : Disjoint A B)
    (R : ℝ) (_hR : max (U q_a) (U q_b) < R)
    (varpiOne : ℝ → GKEK.Phase d → ℝ)
    (hvarpiOne : GKEK.Internal.Wells.kineticCauchySolution .forward U
      hU_lip hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
      (fun x => (1 : ℝ) * Set.indicator (interior A ∪ interior B)
        (fun _ => (1 : ℝ)) x + Set.indicator {x | R ≤ GKEK.ham U x}
        (fun _ => (1 : ℝ)) x) varpiOne) :
    ∃ varpiOneRep : ℝ → GKEK.Phase d → ℝ,
      (ContinuousOn (fun z : ℝ × GKEK.Phase d => varpiOneRep z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t, 0 < t → varpiOneRep t =ᵐ[GKEK.gibbs U ε] varpiOne t) ∧
      (∀ x, varpiOneRep 0 x = 1) ∧
      (∀ t, 0 ≤ t → (fun _ => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] varpiOne t ∧
        varpiOne t ≤ᵐ[GKEK.gibbs U ε] (fun _ => 1)) ∧
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ varpiOneRep t x ∧ varpiOneRep t x ≤ 1) ∧
      (∀ x, AntitoneOn (fun t => varpiOneRep t x) (Set.Ici 0)) ∧
      ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, varpiOneRep (t + s) x ≤ varpiOneRep t x) ∧
    ∀ (varpiRest : ℝ → ℝ → GKEK.Phase d → ℝ),
      (∀ k, 1 < k →
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
          hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (fun x => k * Set.indicator (interior A ∪ interior B)
            (fun _ => (1 : ℝ)) x + Set.indicator
              {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x)
          (varpiRest k)) →
      ∃ varpiRep : ℝ → ℝ → GKEK.Phase d → ℝ,
        (∀ k, 1 ≤ k →
          ContinuousOn (fun z : ℝ × GKEK.Phase d => varpiRep k z.1 z.2)
            (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
          (∀ t, 0 < t → varpiRep k t =ᵐ[GKEK.gibbs U ε]
            (if k = 1 then varpiOne t else varpiRest k t)) ∧
          (∀ x, varpiRep k 0 x = 1) ∧
          (∀ t, 0 ≤ t → (fun _ => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε]
            (if k = 1 then varpiOne t else varpiRest k t) ∧
            (if k = 1 then varpiOne t else varpiRest k t) ≤ᵐ[GKEK.gibbs U ε]
              (fun _ => 1)) ∧
          (∀ t, 0 ≤ t → ∀ x, 0 ≤ varpiRep k t x ∧ varpiRep k t x ≤ 1)) ∧
        (∀ t x, varpiRep 1 t x = varpiOneRep t x) ∧
        (∀ k t, 1 ≤ k → 0 ≤ t → ∀ x, varpiRep k t x ≤ varpiOneRep t x) := by
  classical
  let W : Set (GKEK.Phase d) := interior A ∪ interior B
  let H : Set (GKEK.Phase d) := {x | R ≤ GKEK.ham U x}
  let κOne : GKEK.Phase d → ℝ := fun x =>
    (1 : ℝ) * Set.indicator W (fun _ => (1 : ℝ)) x +
      Set.indicator H (fun _ => (1 : ℝ)) x
  have hvarpiOneK : GKEK.Internal.Wells.kineticCauchySolution .forward U
      hU_lip hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κOne varpiOne := by
    simpa [κOne, W, H] using hvarpiOne
  have hOneRepData := absorbedDecayRepresentativeBounds hd U hU_lip
    hU_nonneg hU_confined γ ε hγ hε κOne varpiOne hvarpiOneK
  let varpiOneRep : ℝ → GKEK.Phase d → ℝ := Classical.choose hOneRepData
  have hOneRepProps := Classical.choose_spec hOneRepData
  have hOneRepContinuous := hOneRepProps.1
  have hOneRepAE := hOneRepProps.2.1
  have hOneRepInitial := hOneRepProps.2.2.1
  have hOneAEbounds := hOneRepProps.2.2.2.1
  have hOneBounds := hOneRepProps.2.2.2.2
  have hOneUpperAE : ∀ t, 0 ≤ t →
      varpiOne t ≤ᵐ[GKEK.gibbs U ε] fun _ => (1 : ℝ) := fun t ht =>
    (hOneAEbounds t ht).2
  have hVolGibbs := absorbedDecayVolumeAbsolutelyContinuousGibbs U ε hU_lip
  have hOneTimeAE := absorbedDecayTimeMonotoneAe hd U hU_lip hU_nonneg
    hU_confined γ ε hγ hε κOne varpiOne hvarpiOneK hOneUpperAE
  have hOneTimePoint : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x,
      varpiOneRep (t + s) x ≤ varpiOneRep t x := by
    intro t s ht hs x
    by_cases htpos : 0 < t
    · have hplus : 0 < t + s := by linarith
      have hRepOrder : (fun y => varpiOneRep (t + s) y) ≤ᵐ[GKEK.gibbs U ε]
          varpiOneRep t := by
        filter_upwards [hOneTimeAE t s ht hs, hOneRepAE (t + s) hplus,
          hOneRepAE t htpos] with y horder hplusRep hstartRep
        calc
          varpiOneRep (t + s) y = varpiOne (t + s) y := hplusRep
          _ ≤ varpiOne t y := horder
          _ = varpiOneRep t y := hstartRep.symm
      have hPointV := absorbedDecayContinuousLeOfAe
        (absorbedDecaySliceContinuous hOneRepContinuous hplus)
        (absorbedDecaySliceContinuous hOneRepContinuous htpos)
        (hVolGibbs.ae_le hRepOrder) x
      exact hPointV
    · have ht0 : t = 0 := le_antisymm (not_lt.mp htpos) ht
      subst t
      simpa using (calc
        varpiOneRep s x ≤ 1 := (hOneBounds s hs x).2
        _ = varpiOneRep 0 x := (hOneRepInitial x).symm)
  have hOneAntitone : ∀ x, AntitoneOn (fun t => varpiOneRep t x) (Set.Ici 0) := by
    intro x a ha b hb hab
    have htime := hOneTimePoint a (b - a) ha (sub_nonneg.mpr hab) x
    simpa [add_sub_cancel] using htime
  refine ⟨varpiOneRep, ?_⟩
  constructor
  · exact ⟨hOneRepContinuous, hOneRepAE, hOneRepInitial, hOneAEbounds,
      hOneBounds, hOneAntitone, hOneTimePoint⟩
  · intro varpiRest hvarpiRest
    let κk : ℝ → GKEK.Phase d → ℝ := fun k x =>
      k * Set.indicator W (fun _ => (1 : ℝ)) x +
        Set.indicator H (fun _ => (1 : ℝ)) x
    have hvarpiRestK (k : ℝ) (hk : 1 < k) :
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
          hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (κk k) (varpiRest k) := by
      simpa [κk, W, H] using hvarpiRest k hk
    let high := {k : ℝ // 1 < k}
    let restSpec : ∀ k : high, ∃ rep : ℝ → GKEK.Phase d → ℝ,
        ContinuousOn (fun z : ℝ × GKEK.Phase d => rep z.1 z.2)
          (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        (∀ t, 0 < t → rep t =ᵐ[GKEK.gibbs U ε] varpiRest k.1 t) ∧
        (∀ x, rep 0 x = 1) ∧
        (∀ t, 0 ≤ t → (fun _ => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] varpiRest k.1 t ∧
          varpiRest k.1 t ≤ᵐ[GKEK.gibbs U ε] (fun _ => (1 : ℝ))) ∧
        (∀ t, 0 ≤ t → ∀ x, 0 ≤ rep t x ∧ rep t x ≤ 1) := by
      intro k
      exact absorbedDecayRepresentativeBounds hd U hU_lip hU_nonneg
        hU_confined γ ε hγ hε (κk k.1) (varpiRest k.1)
        (hvarpiRestK k.1 k.2)
    let restRep : high → ℝ → GKEK.Phase d → ℝ := fun k =>
      Classical.choose (restSpec k)
    have hrestRep (k : high) := Classical.choose_spec (restSpec k)
    let varpiRep : ℝ → ℝ → GKEK.Phase d → ℝ := fun k t x =>
      if hk : 1 < k then restRep ⟨k, hk⟩ t x else varpiOneRep t x
    refine ⟨varpiRep, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkeq : k = 1
      · subst k
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [varpiRep] using hOneRepContinuous
        · intro t ht
          simpa [varpiRep] using hOneRepAE t ht
        · intro x
          simpa [varpiRep] using hOneRepInitial x
        · intro t ht
          simpa [varpiRep] using hOneAEbounds t ht
        · simpa [varpiRep] using hOneBounds
      · have hkgt : 1 < k := lt_of_le_of_ne hk (Ne.symm hkeq)
        let idx : high := ⟨k, hkgt⟩
        have hprops := hrestRep idx
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simpa [varpiRep, hkgt] using hprops.1
        · intro t ht
          simpa [varpiRep, hkgt, ne_of_gt hkgt] using hprops.2.1 t ht
        · intro x
          simpa [varpiRep, hkgt] using hprops.2.2.1 x
        · intro t ht
          simpa [ne_of_gt hkgt] using hprops.2.2.2.1 t ht
        · intro t ht
          simpa [varpiRep, hkgt] using hprops.2.2.2.2 t ht
    · intro t x
      simp [varpiRep, varpiOneRep]
    · intro k t hk ht x
      by_cases hkeq : k = 1
      · subst k
        simp [varpiRep]
      · have hkgt : 1 < k := lt_of_le_of_ne hk (Ne.symm hkeq)
        let idx : high := ⟨k, hkgt⟩
        have horderKappa : ∀ᵐ x ∂GKEK.gibbs U ε, κOne x ≤ κk k x := by
          filter_upwards with x
          change (1 * Set.indicator W (fun _ => (1 : ℝ)) x +
              Set.indicator H (fun _ => (1 : ℝ)) x) ≤
            (k * Set.indicator W (fun _ => (1 : ℝ)) x +
              Set.indicator H (fun _ => (1 : ℝ)) x)
          by_cases hxW : x ∈ W
          · simp [hxW]
            linarith [le_of_lt hkgt]
          · simp [hxW]
        have hordered := GKEK.Internal.Wells.cauchy_ordered_absorption
          (Nat.succ_le_iff.mpr hd) .forward U hU_lip hU_nonneg hU_confined
          γ ε hγ hε (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
          (κk k) κOne (varpiRest k) varpiOne
          (Filter.Eventually.of_forall fun _ => by norm_num)
          (Filter.Eventually.of_forall fun _ => by norm_num)
          horderKappa (hvarpiRestK k hkgt) hvarpiOneK
        have hsolutionOrder := hordered.2.2.2
        by_cases ht0 : t = 0
        · subst t
          have hzeroRep := (hrestRep idx).2.2.1 x
          simpa [varpiRep, hkgt] using
            (le_of_eq (hzeroRep.trans (hOneRepInitial x).symm))
        · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
          have hpointOrder : (fun x => restRep idx t x) ≤ᵐ[GKEK.gibbs U ε]
              varpiOneRep t := by
            filter_upwards [hsolutionOrder t ht, (hrestRep idx).2.1 t htpos,
              hOneRepAE t htpos] with x horder hrest hbase
            calc
              restRep idx t x = varpiRest k t x := hrest
              _ ≤ varpiOne t x := horder
              _ = varpiOneRep t x := hbase.symm
          have hpointOrderV : (fun x => restRep idx t x) ≤ᵐ[volume]
              varpiOneRep t := hVolGibbs.ae_le hpointOrder
          have hpoint := absorbedDecayContinuousLeOfAe
            (absorbedDecaySliceContinuous (hrestRep idx).1 htpos)
            (absorbedDecaySliceContinuous hOneRepContinuous htpos)
            hpointOrderV x
          simpa [varpiRep, hkgt] using hpoint

end GKEK.Internal.Wells

end
