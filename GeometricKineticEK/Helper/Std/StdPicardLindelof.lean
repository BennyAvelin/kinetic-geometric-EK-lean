/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local ODE existence and continuation

The standard-fact adapter the Picard–Lindelöf theorem with continuation packages local
Picard–Lindelöf existence, uniqueness on common intervals, and continuation under compact graph
containment. -/

@[expose] public noncomputable section

open Set Topology ODE Filter
open scoped NNReal

namespace GKEK.Internal.Std

private theorem picardLocalSolution
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℝ) (_hT : 0 < T) (O : Set (ℝ × X)) (hO : IsOpen O)
    (F : ℝ → X → X)
    (hF : ContinuousOn (fun z : ℝ × X ↦ F z.1 z.2)
      (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))))
    (hLip : ∀ t x, (t, x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
      ∃ δ > 0, ∃ L : ℝ≥0, ∀ s y z, |s - t| < δ → ‖y - x‖ < δ → ‖z - x‖ < δ →
        (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        (s, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        ‖F s y - F s z‖ ≤ (L : ℝ) * ‖y - z‖)
    (a : ℝ) (x : X)
    (hax : (a, x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))) :
    ∃ δ > 0, ∃ α : ℝ → X, α a = x ∧
      ∀ t ∈ Icc (max 0 (a - δ)) (min T (a + δ)),
        (t, α t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
          HasDerivWithinAt α (F t (α t)) (Icc (max 0 (a - δ)) (min T (a + δ))) t := by
  obtain ⟨rLip, hrLip, L, hLipLocal⟩ := hLip a x hax
  rcases hax with ⟨haO, haStrip⟩
  rcases haStrip with ⟨haTime, _⟩
  change a ∈ Icc (0 : ℝ) T at haTime
  rcases haTime with ⟨ha0, haT⟩
  obtain ⟨rO, hrO, hballO⟩ := Metric.isOpen_iff.mp hO (a, x) haO
  let ρ : ℝ := min rO rLip / 2
  have hρ : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρO : ρ < rO := by
    dsimp [ρ]
    have hmin : min rO rLip ≤ rO := min_le_left _ _
    linarith
  have hρLip : ρ < rLip := by
    dsimp [ρ]
    have hmin : min rO rLip ≤ rLip := min_le_right _ _
    linarith
  let rBall : ℝ≥0 := ⟨ρ, le_of_lt hρ⟩
  have hrBall : (rBall : ℝ) = ρ := rfl
  let wide : Set ℝ := Icc (max 0 (a - ρ)) (min T (a + ρ))
  have haWide : a ∈ wide := by
    dsimp [wide]
    refine ⟨max_le ha0 (by linarith [hρ]), le_min haT (by linarith [hρ])⟩
  have htimeWide : ∀ s ∈ wide, |s - a| ≤ ρ := by
    intro s hs
    dsimp [wide] at hs
    apply abs_le.mpr
    constructor
    · have hlow : a - ρ ≤ s := le_trans (le_max_right _ _) hs.1
      linarith
    · have hupp : s ≤ a + ρ := le_trans hs.2 (min_le_right _ _)
      linarith
  have hstrip (s : ℝ) (hs : s ∈ wide) :
      (s, x) ∈ Icc (0 : ℝ) T ×ˢ (Set.univ : Set X) := by
    rcases hs with ⟨hs0, hsT⟩
    have hlow : 0 ≤ s := le_trans (le_max_left _ _) hs0
    have hupp : s ≤ T := le_trans hsT (min_le_left _ _)
    simp [Set.mem_prod, Set.mem_Icc, hlow, hupp]
  have hOrect (s : ℝ) (hs : s ∈ wide) (y : X)
      (hy : y ∈ Metric.closedBall x rBall) : (s, y) ∈ O := by
    apply hballO
    change dist (s, y) (a, x) < rO
    rw [Prod.dist_eq]
    apply max_lt
    · have hs' : |s - a| < rO := lt_of_le_of_lt (htimeWide s hs) hρO
      simpa [Real.dist_eq] using hs'
    · have hy' : ‖y - x‖ < rO := by
        have hynorm : ‖y - x‖ ≤ ρ := by
          have hy' := (Metric.mem_closedBall).mp hy
          simpa [dist_eq_norm, hrBall] using hy'
        exact lt_of_le_of_lt hynorm hρO
      simpa [dist_eq_norm] using hy'
  have hDrect (s : ℝ) (hs : s ∈ wide) (y : X)
      (hy : y ∈ Metric.closedBall x rBall) :
      (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
    exact ⟨hOrect s hs y hy, by
      rcases hs with ⟨hs0, hsT⟩
      have hlow : 0 ≤ s := le_trans (le_max_left _ _) hs0
      have hupp : s ≤ T := le_trans hsT (min_le_left _ _)
      simp [Set.mem_prod, Set.mem_Icc, hlow, hupp]⟩
  have hlineMaps (y : X) (hy : y ∈ Metric.closedBall x rBall) :
      MapsTo (fun s : ℝ ↦ (s, y)) wide
        (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))) := by
    intro s hs
    exact hDrect s hs y hy
  have hlineContinuous (y : X) :
      ContinuousOn (fun s : ℝ ↦ (s, y)) wide :=
    continuousOn_id.prodMk continuousOn_const
  have hxball : x ∈ Metric.closedBall x rBall := by
    simp [Metric.mem_closedBall]
  have hcenterContinuous : ContinuousOn (fun s : ℝ ↦ F s x) wide := by
    convert hF.comp (hlineContinuous x) (hlineMaps x hxball) using 1
    · rfl
  have hcenterBounded : BddAbove ((fun s : ℝ ↦ ‖F s x‖) '' wide) :=
    isCompact_Icc.bddAbove_image hcenterContinuous.norm
  obtain ⟨B, hB⟩ := hcenterBounded
  have hBcenter : ∀ s ∈ wide, ‖F s x‖ ≤ B := by
    intro s hs
    exact hB ⟨s, hs, rfl⟩
  let speed : ℝ := max B 0 + (L : ℝ) * ρ
  have hspeedNonneg : 0 ≤ speed := by
    dsimp [speed]
    positivity
  let speedNN : ℝ≥0 := ⟨speed, hspeedNonneg⟩
  have hspeed (s : ℝ) (hs : s ∈ wide) (y : X)
      (hy : y ∈ Metric.closedBall x rBall) : ‖F s y‖ ≤ speed := by
    have hynorm : ‖y - x‖ ≤ ρ := by
      have hy' := (Metric.mem_closedBall).mp hy
      simpa [dist_eq_norm, hrBall] using hy'
    have hsδ : |s - a| < rLip := lt_of_le_of_lt (htimeWide s hs) hρLip
    have hyδ : ‖y - x‖ < rLip := lt_of_le_of_lt hynorm hρLip
    have hxδ : ‖x - x‖ < rLip := by simpa using hrLip
    have hys := hDrect s hs y hy
    have hxs := hDrect s hs x hxball
    have hdiff := hLipLocal s y x hsδ hyδ hxδ hys hxs
    calc
      ‖F s y‖ = ‖(F s y - F s x) + F s x‖ := by congr 1; abel
      _ ≤ ‖F s y - F s x‖ + ‖F s x‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖y - x‖ + B := add_le_add hdiff (hBcenter s hs)
      _ ≤ (L : ℝ) * ρ + B := by gcongr
      _ ≤ speed := by dsimp [speed]; nlinarith [le_max_left B 0]
  let η : ℝ := min ρ (ρ / (speed + 1))
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηρ : η ≤ ρ := min_le_left _ _
  have hηfrac : η ≤ ρ / (speed + 1) := min_le_right _ _
  have hspeedη : speed * η ≤ ρ := by
    have hden : 0 < speed + 1 := by linarith
    have hquot : speed * (ρ / (speed + 1)) ≤ ρ := by
      calc
        speed * (ρ / (speed + 1)) = (speed * ρ) / (speed + 1) := by ring
        _ ≤ ρ := (div_le_iff₀ hden).2 (by nlinarith [hspeedNonneg, hρ])
    exact (mul_le_mul_of_nonneg_left hηfrac hspeedNonneg).trans hquot
  let tmin : ℝ := max 0 (a - η)
  let tmax : ℝ := min T (a + η)
  have haFinal : a ∈ Icc tmin tmax := by
    dsimp [tmin, tmax]
    exact ⟨max_le ha0 (by linarith [hη]), le_min haT (by linarith [hη])⟩
  have hFinalSubset : Icc tmin tmax ⊆ wide := by
    apply Icc_subset_Icc
    · dsimp [tmin, wide]
      exact max_le_max le_rfl (sub_le_sub_left hηρ a)
    · dsimp [tmax, wide]
      exact min_le_min le_rfl (add_le_add_right hηρ a)
  have htimeFinal : ∀ s ∈ Icc tmin tmax, |s - a| ≤ η := by
    intro s hs
    apply abs_le.mpr
    constructor
    · have hlow : a - η ≤ s := le_trans (le_max_right _ _) hs.1
      linarith
    · have hupp : s ≤ a + η := le_trans hs.2 (min_le_right _ _)
      linarith
  have hPL : IsPicardLindelof F ⟨a, haFinal⟩ x rBall 0 speedNN L := by
    constructor
    · intro s hs
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hynorm : ‖y - x‖ ≤ ρ := by
        have h := (Metric.mem_closedBall).mp hy
        simpa [dist_eq_norm, hrBall] using h
      have hznorm : ‖z - x‖ ≤ ρ := by
        have h := (Metric.mem_closedBall).mp hz
        simpa [dist_eq_norm, hrBall] using h
      have hsδ : |s - a| < rLip := by
        exact lt_of_le_of_lt (htimeWide s (hFinalSubset hs)) hρLip
      have hyδ : ‖y - x‖ < rLip := lt_of_le_of_lt hynorm hρLip
      have hzδ : ‖z - x‖ < rLip := lt_of_le_of_lt hznorm hρLip
      have hys := hDrect s (hFinalSubset hs) y hy
      have hzs := hDrect s (hFinalSubset hs) z hz
      have hdiff := hLipLocal s y z hsδ hyδ hzδ hys hzs
      simpa [dist_eq_norm] using hdiff
    · intro y hy
      have hmaps : MapsTo (fun s : ℝ ↦ (s, y)) (Icc tmin tmax)
          (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))) := by
        intro s hs
        exact hlineMaps y hy (hFinalSubset hs)
      have hcont := hF.comp (hlineContinuous y |>.mono hFinalSubset) hmaps
      convert hcont using 1
      rfl
    · intro s hs y hy
      exact hspeed s (hFinalSubset hs) y hy
    · change speedNN * max (tmax - a) (a - tmin) ≤ rBall - 0
      have hdist : max (tmax - a) (a - tmin) ≤ η := by
        apply max_le
        · dsimp [tmax]
          linarith [min_le_right T (a + η)]
        · dsimp [tmin]
          linarith [le_max_right 0 (a - η)]
      have hreal : speed * max (tmax - a) (a - tmin) ≤ ρ := by
        calc
          speed * max (tmax - a) (a - tmin) ≤ speed * η :=
            mul_le_mul_of_nonneg_left hdist hspeedNonneg
          _ ≤ ρ := hspeedη
      have hcast : speedNN * max (tmax - a) (a - tmin) ≤ rBall := by
        exact_mod_cast hreal
      simpa using hcast
  let t₀ : Icc tmin tmax := ⟨a, haFinal⟩
  obtain ⟨α₀, hfix⟩ := FunSpace.exists_isFixedPt_next (x := x) hPL (by simp)
  let α : ℝ → X := α₀.compProj
  have hαinitial : α a = x := by
    dsimp [α]
    change α₀.compProj t₀ = x
    have hx₀ : x ∈ Metric.closedBall x 0 := by simp
    calc
      α₀.compProj t₀ = α₀ t₀ := FunSpace.compProj_val
      _ = (FunSpace.next hPL hx₀ α₀).toFun t₀ := by
        exact congrArg (fun β : FunSpace t₀ x 0 speedNN ↦ β.toFun t₀) hfix.symm
      _ = x := FunSpace.next_apply₀ hPL hx₀ α₀
  have hαball (s : ℝ) : α s ∈ Metric.closedBall x rBall :=
    α₀.compProj_mem_closedBall hPL.mul_max_le
  have hαderiv (s : ℝ) (hs : s ∈ Icc tmin tmax) :
      HasDerivWithinAt α (F s (α s)) (Icc tmin tmax) s := by
    dsimp [α]
    apply hasDerivWithinAt_picard_Icc t₀.2 hPL.continuousOn_uncurry
      α₀.continuous_compProj.continuousOn
      (fun _ _ ↦ α₀.compProj_mem_closedBall hPL.mul_max_le)
      x hs |>.congr_of_mem _ hs
    intro s' hs'
    nth_rw 1 [← hfix]
    rw [FunSpace.compProj_of_mem hs', FunSpace.next_apply]
  refine ⟨η, hη, α, hαinitial, ?_⟩
  intro s hs
  refine ⟨?_, hαderiv s hs⟩
  have hsWide : s ∈ wide := hFinalSubset hs
  exact hDrect s hsWide (α s) (hαball s)

private theorem ordConnected_nhdsWithin_Ici
    {I : Set ℝ} (hI : OrdConnected I) {u v r : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (hur : u ≤ r) (hrv : r < v) :
    I ∈ 𝓝[Ici r] r := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  refine ⟨v - r, sub_pos.mpr hrv, ?_⟩
  rintro q ⟨hqball, hqIci⟩
  have hd : |q - r| < v - r := by simpa [Real.dist_eq] using hqball
  have hqv : q < v := by linarith [(abs_lt.mp hd).2]
  have hqr : q ∈ Icc r v := ⟨hqIci, le_of_lt hqv⟩
  exact hI.out hu hv ((Icc_subset_Icc hur le_rfl) hqr)

private theorem ordConnected_nhdsWithin_Iic
    {I : Set ℝ} (hI : OrdConnected I) {u v r : ℝ}
    (hu : u ∈ I) (hv : v ∈ I) (hru : u < r) (hrv : r ≤ v) :
    I ∈ 𝓝[Iic r] r := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  refine ⟨r - u, sub_pos.mpr hru, ?_⟩
  rintro q ⟨hqball, hqIic⟩
  have hd : |q - r| < r - u := by simpa [Real.dist_eq] using hqball
  have hqu : u < q := by linarith [ (abs_lt.mp hd).1 ]
  have hqr : q ∈ Icc u r := ⟨le_of_lt hqu, hqIic⟩
  exact hI.out hu hv ((Icc_subset_Icc le_rfl hrv) hqr)

private theorem picardLocalUniquenessRadius
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (O : Set (ℝ × X)) (F : ℝ → X → X)
    (hLip : ∀ t x, (t, x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
      ∃ δ > 0, ∃ L : ℝ≥0, ∀ s y z, |s - t| < δ → ‖y - x‖ < δ → ‖z - x‖ < δ →
        (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        (s, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        ‖F s y - F s z‖ ≤ (L : ℝ) * ‖y - z‖)
    (I J : Set ℝ) (hI : OrdConnected I) (hJ : OrdConnected J)
    (β γ : ℝ → X)
    (hβ : ∀ t ∈ I,
      (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt β (F t (β t)) I t)
    (hγ : ∀ t ∈ J,
      (t, γ t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt γ (F t (γ t)) J t)
    (u : ℝ) (huI : u ∈ I) (huJ : u ∈ J) (hβγ : β u = γ u) :
    ∃ ε > 0, ∀ s ∈ I ∩ J, |s - u| < ε → β s = γ s := by
  obtain ⟨δ, hδ, L, hLipLocal⟩ := hLip u (β u) (hβ u huI).1
  have hβcont : ContinuousWithinAt β I u := (hβ u huI).2.continuousWithinAt
  have hγcont : ContinuousWithinAt γ J u := (hγ u huJ).2.continuousWithinAt
  let r : ℝ := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨εβ, hεβ, hβnear⟩ := Metric.continuousWithinAt_iff.mp hβcont r hr
  obtain ⟨εγ, hεγ, hγnear⟩ := Metric.continuousWithinAt_iff.mp hγcont r hr
  let ε : ℝ := min (δ / 2) (min εβ εγ)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : ε < δ := by
    dsimp [ε]
    have : min (δ / 2) (min εβ εγ) ≤ δ / 2 := min_le_left _ _
    linarith
  have hεβ' : ε ≤ εβ := by
    dsimp [ε]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεγ' : ε ≤ εγ := by
    dsimp [ε]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε, hε, ?_⟩
  intro s hs hsu
  rcases lt_trichotomy u s with hlt | rfl | hgt
  · have hIseg : Icc u s ⊆ I := hI.out huI hs.1
    have hJseg : Icc u s ⊆ J := hJ.out huJ hs.2
    have hclose (q : ℝ) (hq : q ∈ Icc u s) :
        dist (β q) (β u) < r ∧ dist (γ q) (β u) < r := by
      have hqt : dist q u < εβ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = q - u := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
            _ ≤ s - u := by linarith [hq.2]
            _ = |s - u| := (abs_of_nonneg (sub_nonneg.mpr hlt.le)).symm
        exact hqball.trans_lt hsu |>.trans_le hεβ'
      have hb := hβnear (hIseg hq) hqt
      have hqt' : dist q u < εγ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = q - u := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
            _ ≤ s - u := by linarith [hq.2]
            _ = |s - u| := (abs_of_nonneg (sub_nonneg.mpr hlt.le)).symm
        exact hqball.trans_lt hsu |>.trans_le hεγ'
      have hg := hγnear (hJseg hq) hqt'
      exact ⟨by simpa [hβγ] using hb, by simpa [hβγ] using hg⟩
    have hLipSeg (q : ℝ) (hq : q ∈ Ico u s) :
        LipschitzOnWith L (F q) (insert (β q) ({γ q} : Set X)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hyD : (q, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact (hβ q (hIseg (Ico_subset_Icc_self hq))).1
        · exact (hγ q (hJseg (Ico_subset_Icc_self hq))).1
      have hzD : (q, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact (hβ q (hIseg (Ico_subset_Icc_self hq))).1
        · exact (hγ q (hJseg (Ico_subset_Icc_self hq))).1
      have hynear : ‖y - β u‖ < δ := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · have hqclose := hclose q (Ico_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.1 (by dsimp [r]; linarith)
        · have hqclose := hclose q (Ico_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.2 (by dsimp [r]; linarith)
      have hznear : ‖z - β u‖ < δ := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · have hqclose := hclose q (Ico_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.1 (by dsimp [r]; linarith)
        · have hqclose := hclose q (Ico_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.2 (by dsimp [r]; linarith)
      have htime : |q - u| < δ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = q - u := by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq.1)]
            _ ≤ s - u := by linarith [hq.2]
            _ = |s - u| := (abs_of_nonneg (sub_nonneg.mpr hlt.le)).symm
        have hqδ : dist q u < δ := hqball.trans_lt hsu |>.trans_le (le_of_lt hεδ)
        simpa [Real.dist_eq] using hqδ
      have h := hLipLocal q y z htime hynear hznear hyD hzD
      simpa [dist_eq_norm] using h
    have hβderiv : ∀ q ∈ Ico u s,
        HasDerivWithinAt β (F q (β q)) (Ici q) q := by
      intro q hq
      exact (hβ q (hIseg (Ico_subset_Icc_self hq))).2.mono_of_mem_nhdsWithin
        (ordConnected_nhdsWithin_Ici hI huI hs.1 hq.1 hq.2)
    have hγderiv : ∀ q ∈ Ico u s,
        HasDerivWithinAt γ (F q (γ q)) (Ici q) q := by
      intro q hq
      exact (hγ q (hJseg (Ico_subset_Icc_self hq))).2.mono_of_mem_nhdsWithin
        (ordConnected_nhdsWithin_Ici hJ huJ hs.2 hq.1 hq.2)
    have hβcontSeg : ContinuousOn β (Icc u s) := by
      intro q hq
      exact (hβ q (hIseg hq)).2.continuousWithinAt.mono hIseg
    have hγcontSeg : ContinuousOn γ (Icc u s) := by
      intro q hq
      exact (hγ q (hJseg hq)).2.continuousWithinAt.mono hJseg
    have hβgraph : ∀ q ∈ Ico u s, β q ∈ insert (β q) ({γ q} : Set X) := by
      intro q hq
      simp
    have hγgraph : ∀ q ∈ Ico u s, γ q ∈ insert (β q) ({γ q} : Set X) := by
      intro q hq
      simp
    have heq : β u = γ u := hβγ
    have hEqOn := ODE_solution_unique_of_mem_Icc_right hLipSeg hβcontSeg hβderiv hβgraph
      hγcontSeg hγderiv hγgraph heq
    exact hEqOn (show s ∈ Icc u s from ⟨hlt.le, le_rfl⟩)
  · simp [hβγ]
  · have hIseg : Icc s u ⊆ I := hI.out hs.1 huI
    have hJseg : Icc s u ⊆ J := hJ.out hs.2 huJ
    have hclose (q : ℝ) (hq : q ∈ Icc s u) :
        dist (β q) (β u) < r ∧ dist (γ q) (β u) < r := by
      have hqt : dist q u < εβ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = u - q := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by linarith [hq.2]))]
              ring
            _ ≤ u - s := by linarith [hq.1]
            _ = |s - u| := by rw [abs_of_nonpos (sub_nonpos.mpr hgt.le)]; ring
        exact hqball.trans_lt hsu |>.trans_le hεβ'
      have hb := hβnear (hIseg hq) hqt
      have hqt' : dist q u < εγ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = u - q := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by linarith [hq.2]))]
              ring
            _ ≤ u - s := by linarith [hq.1]
            _ = |s - u| := by rw [abs_of_nonpos (sub_nonpos.mpr hgt.le)]; ring
        exact hqball.trans_lt hsu |>.trans_le hεγ'
      have hg := hγnear (hJseg hq) hqt'
      exact ⟨by simpa [hβγ] using hb, by simpa [hβγ] using hg⟩
    have hLipSeg (q : ℝ) (hq : q ∈ Ioc s u) :
        LipschitzOnWith L (F q) (insert (β q) ({γ q} : Set X)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have hyD : (q, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact (hβ q (hIseg (Ioc_subset_Icc_self hq))).1
        · exact (hγ q (hJseg (Ioc_subset_Icc_self hq))).1
      have hzD : (q, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact (hβ q (hIseg (Ioc_subset_Icc_self hq))).1
        · exact (hγ q (hJseg (Ioc_subset_Icc_self hq))).1
      have hynear : ‖y - β u‖ < δ := by
        simp only [mem_insert_iff, mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · have hqclose := hclose q (Ioc_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.1 (by dsimp [r]; linarith)
        · have hqclose := hclose q (Ioc_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.2 (by dsimp [r]; linarith)
      have hznear : ‖z - β u‖ < δ := by
        simp only [mem_insert_iff, mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · have hqclose := hclose q (Ioc_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.1 (by dsimp [r]; linarith)
        · have hqclose := hclose q (Ioc_subset_Icc_self hq)
          simpa [dist_eq_norm] using lt_trans hqclose.2 (by dsimp [r]; linarith)
      have htime : |q - u| < δ := by
        have hqball : dist q u ≤ |s - u| := by
          calc
            dist q u = u - q := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by linarith [hq.2]))]
              ring
            _ ≤ u - s := by linarith [hq.1]
            _ = |s - u| := by rw [abs_of_nonpos (sub_nonpos.mpr hgt.le)]; ring
        have hqδ : dist q u < δ := hqball.trans_lt hsu |>.trans_le (le_of_lt hεδ)
        simpa [Real.dist_eq] using hqδ
      have h := hLipLocal q y z htime hynear hznear hyD hzD
      simpa [dist_eq_norm] using h
    have hβderiv : ∀ q ∈ Ioc s u,
        HasDerivWithinAt β (F q (β q)) (Iic q) q := by
      intro q hq
      exact (hβ q (hIseg (Ioc_subset_Icc_self hq))).2.mono_of_mem_nhdsWithin
        (ordConnected_nhdsWithin_Iic hI hs.1 huI hq.1 hq.2)
    have hγderiv : ∀ q ∈ Ioc s u,
        HasDerivWithinAt γ (F q (γ q)) (Iic q) q := by
      intro q hq
      exact (hγ q (hJseg (Ioc_subset_Icc_self hq))).2.mono_of_mem_nhdsWithin
        (ordConnected_nhdsWithin_Iic hJ hs.2 huJ hq.1 hq.2)
    have hβcontSeg : ContinuousOn β (Icc s u) := by
      intro q hq
      exact (hβ q (hIseg hq)).2.continuousWithinAt.mono hIseg
    have hγcontSeg : ContinuousOn γ (Icc s u) := by
      intro q hq
      exact (hγ q (hJseg hq)).2.continuousWithinAt.mono hJseg
    have hβgraph : ∀ q ∈ Ioc s u, β q ∈ insert (β q) ({γ q} : Set X) := by
      intro q hq
      simp
    have hγgraph : ∀ q ∈ Ioc s u, γ q ∈ insert (β q) ({γ q} : Set X) := by
      intro q hq
      simp
    have heq : β u = γ u := hβγ
    have hEqOn := ODE_solution_unique_of_mem_Icc_left hLipSeg hβcontSeg hβderiv hβgraph
      hγcontSeg hγderiv hγgraph heq
    exact hEqOn (show s ∈ Icc s u from ⟨le_rfl, hgt.le⟩)

private theorem picardUniquenessOnIcc
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (O : Set (ℝ × X)) (F : ℝ → X → X)
    (hLip : ∀ t x, (t, x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
      ∃ δ > 0, ∃ L : ℝ≥0, ∀ s y z, |s - t| < δ → ‖y - x‖ < δ → ‖z - x‖ < δ →
        (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        (s, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        ‖F s y - F s z‖ ≤ (L : ℝ) * ‖y - z‖)
    (I J : Set ℝ) (hI : OrdConnected I) (hJ : OrdConnected J)
    (β γ : ℝ → X)
    (hβ : ∀ t ∈ I,
      (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt β (F t (β t)) I t)
    (hγ : ∀ t ∈ J,
      (t, γ t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt γ (F t (γ t)) J t)
    (l r a : ℝ) (_hlr : l ≤ r) (ha : a ∈ Icc l r)
    (hIseg : Icc l r ⊆ I) (hJseg : Icc l r ⊆ J)
    (hstart : β a = γ a) : EqOn β γ (Icc l r) := by
  have hβcont : ContinuousOn β (Icc l r) := by
    intro s hs
    exact (hβ s (hIseg hs)).2.continuousWithinAt.mono hIseg
  have hγcont : ContinuousOn γ (Icc l r) := by
    intro s hs
    exact (hγ s (hJseg hs)).2.continuousWithinAt.mono hJseg
  have hβsub : Continuous (fun s : Icc l r ↦ β s) := by
    exact continuousOn_iff_continuous_domRestrict.mp hβcont
  have hγsub : Continuous (fun s : Icc l r ↦ γ s) := by
    exact continuousOn_iff_continuous_domRestrict.mp hγcont
  let S : Set (Icc l r) := {s | β s = γ s}
  have hSclosed : IsClosed S := by
    exact isClosed_eq hβsub hγsub
  have hSopen : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro s hs
    obtain ⟨ε, hε, hnear⟩ := picardLocalUniquenessRadius T O F hLip I J hI hJ
      β γ hβ hγ (s : ℝ) (hIseg s.property) (hJseg s.property) hs
    refine ⟨ε, hε, ?_⟩
    intro t ht
    have hdist : |(t : ℝ) - (s : ℝ)| < ε := by
      change dist (t : ℝ) (s : ℝ) < ε at ht
      simpa [Real.dist_eq] using ht
    have hEq := hnear (t : ℝ) ⟨hIseg t.property, hJseg t.property⟩ hdist
    exact hEq
  have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  have hpre : IsPreconnected (Set.univ : Set (Icc l r)) := by
    have hpreType : PreconnectedSpace (Icc l r) :=
      Subtype.preconnectedSpace (isPreconnected_Icc (a := l) (b := r))
    exact hpreType.isPreconnected_univ
  have hSub : (Set.univ : Set (Icc l r)) ⊆ S := by
    apply hpre.subset_isClopen hSclopen
    exact ⟨⟨a, ha⟩, by simpa [S] using hstart⟩
  intro s hs
  have : (⟨s, hs⟩ : Icc l r) ∈ S := hSub (Set.mem_univ _)
  simpa [S] using this

private theorem compactGraphLimit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℝ) (O : Set (ℝ × X)) (F : ℝ → X → X)
    (hF : ContinuousOn (fun z : ℝ × X ↦ F z.1 z.2)
      (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))))
    (a b : ℝ) (_ha : 0 ≤ a) (hab : a < b) (_hbT : b ≤ T)
    (β : ℝ → X)
    (hSol : ∀ t ∈ Ico a b,
      (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt β (F t (β t)) (Ico a b) t)
    (K : Set (ℝ × X)) (hKcompact : IsCompact K)
    (hKsubset : K ⊆ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)))
    (hKgraph : ∀ t ∈ Ico a b, (t, β t) ∈ K) :
    ∃ y : X, Tendsto β (𝓝[Ico a b] b) (𝓝 y) ∧ (b, y) ∈ K := by
  let g : ℝ → X := fun t ↦ F t (β t)
  have hβcont : ContinuousOn β (Ico a b) := by
    intro t ht
    exact (hSol t ht).2.continuousWithinAt
  have hpathCont : ContinuousOn (fun t : ℝ ↦ (t, β t)) (Ico a b) :=
    continuousOn_id.prodMk hβcont
  have hpathMaps : MapsTo (fun t : ℝ ↦ (t, β t)) (Ico a b)
      (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))) := by
    intro t ht
    exact (hSol t ht).1
  have hgcont : ContinuousOn g (Ico a b) := by
    convert hF.comp hpathCont hpathMaps using 1
    rfl
  have hnormcont : ContinuousOn (fun z : ℝ × X ↦ ‖F z.1 z.2‖) K :=
    hF.norm.mono hKsubset
  obtain ⟨M, hM⟩ := hKcompact.bddAbove_image hnormcont
  have hMbound (t : ℝ) (ht : t ∈ Ico a b) : ‖g t‖ ≤ M := by
    apply hM
    exact ⟨(t, β t), hKgraph t ht, rfl⟩
  have haI : a ∈ Ico a b := ⟨le_rfl, hab⟩
  have hMnonneg : 0 ≤ M := (norm_nonneg (g a)).trans (hMbound a haI)
  have hβLip (s : ℝ) (hs : s ∈ Ico a b) (t : ℝ) (ht : t ∈ Ico a b) :
      ‖β t - β s‖ ≤ M * ‖t - s‖ := by
    apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq ↦ (hSol q hq).2)
      (fun q hq ↦ hMbound q hq)
      (convex_Ico a b) hs ht
  let u : ℕ → ℝ := fun n ↦ b - (b - a) / ((n : ℝ) + 1)
  have hu_mem : ∀ n, u n ∈ Ico a b := by
    intro n
    have hnpos : 0 < (n : ℝ) + 1 := by positivity
    have hnge : 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.le_add_left 1 n
    have hd : 0 < b - a := sub_pos.mpr hab
    have hdiv_nonneg : 0 ≤ (b - a) / ((n : ℝ) + 1) := div_nonneg (le_of_lt hd) (le_of_lt hnpos)
    have hdiv_pos : 0 < (b - a) / ((n : ℝ) + 1) := div_pos hd hnpos
    have hdiv_le : (b - a) / ((n : ℝ) + 1) ≤ b - a := by
      apply (div_le_iff₀ hnpos).2
      nlinarith
    dsimp [u]
    constructor
    · linarith
    · linarith
  have hrecip : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hu_tendsto : Tendsto u atTop (𝓝 b) := by
    have hconst : Tendsto (fun _ : ℕ ↦ b - a) atTop (𝓝 (b - a)) := tendsto_const_nhds
    have hprod : Tendsto (fun n : ℕ ↦ (b - a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hconst.mul hrecip
    simpa [u, div_eq_mul_inv, mul_comm] using tendsto_const_nhds.sub hprod
  have hβu_cauchy : CauchySeq (fun n : ℕ ↦ β (u n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let σ : ℝ := ε / (2 * (M + 1))
    have hσ : 0 < σ := by dsimp [σ]; positivity
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu_tendsto σ hσ
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hmI := hu_mem m
    have hnI := hu_mem n
    have hdistβ : dist (β (u m)) (β (u n)) ≤ M * dist (u m) (u n) := by
      simpa [dist_eq_norm] using hβLip (u n) hnI (u m) hmI
    have hdistTime : dist (u m) (u n) ≤ dist (u m) b + dist b (u n) := dist_triangle _ _ _
    have hmb : dist (u m) b < σ := hN m hm
    have hnb : dist b (u n) < σ := by simpa [dist_comm] using hN n hn
    have hsmall : M * (σ + σ) < ε := by
      dsimp [σ]
      have hden : 0 < 2 * (M + 1) := by positivity
      have hfrac : M / (M + 1) < 1 := by
        apply (div_lt_one₀ (by linarith [hMnonneg])).2
        linarith
      have hcalc : M * (ε / (2 * (M + 1)) + ε / (2 * (M + 1))) =
          ε * (M / (M + 1)) := by field_simp; ring
      rw [hcalc]
      simpa [mul_comm] using (mul_lt_mul_of_pos_right hfrac hε)
    calc
      dist (β (u m)) (β (u n)) ≤ M * dist (u m) (u n) := hdistβ
      _ ≤ M * (dist (u m) b + dist b (u n)) := by gcongr
      _ ≤ M * (σ + σ) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (le_of_lt hmb) (le_of_lt hnb)) hMnonneg
      _ < ε := hsmall
  obtain ⟨y, hySeq⟩ := cauchySeq_tendsto_of_complete hβu_cauchy
  have hlimit : Tendsto β (𝓝[Ico a b] b) (𝓝 y) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let σ : ℝ := ε / (8 * (M + 1))
    have hσ : 0 < σ := by dsimp [σ]; positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu_tendsto σ hσ
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hySeq (ε / 2) (by linarith)
    let N := max N₁ N₂
    have hNtime : dist (u N) b < σ := hN₁ N (le_max_left _ _)
    have hNtime' : dist b (u N) < σ := by simpa [dist_comm] using hNtime
    have hNvalue : dist (β (u N)) y < ε / 2 := hN₂ N (le_max_right _ _)
    have hsmall : M * (σ + σ) + ε / 2 < ε := by
      dsimp [σ]
      have hden : 0 < 8 * (M + 1) := by positivity
      have hfrac : M / (M + 1) < 1 := by
        apply (div_lt_one₀ (by linarith [hMnonneg])).2
        linarith
      have hcalc : M * (ε / (8 * (M + 1)) + ε / (8 * (M + 1))) =
          ε * (M / (4 * (M + 1))) := by field_simp; ring
      rw [hcalc]
      have hfrac' : M / (4 * (M + 1)) < 1 / 4 := by
        have := div_lt_div_of_pos_right hfrac (by norm_num : 0 < (4 : ℝ))
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      nlinarith [mul_lt_mul_of_pos_right hfrac' hε]
    refine ⟨σ, hσ, ?_⟩
    intro t ht htσ
    have htI : t ∈ Ico a b := ht
    have hdistβ : dist (β t) (β (u N)) ≤ M * dist t (u N) := by
      simpa [dist_eq_norm] using hβLip (u N) (hu_mem N) t htI
    have hdistTime : dist t (u N) ≤ dist t b + dist b (u N) := dist_triangle _ _ _
    calc
      dist (β t) y ≤ dist (β t) (β (u N)) + dist (β (u N)) y := dist_triangle _ _ _
      _ ≤ M * dist t (u N) + dist (β (u N)) y := add_le_add hdistβ (le_refl _)
      _ ≤ M * (dist t b + dist b (u N)) + dist (β (u N)) y := by gcongr
      _ ≤ M * (σ + σ) + ε / 2 := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (add_le_add (le_of_lt htσ) (le_of_lt hNtime')) hMnonneg)
          (le_of_lt hNvalue)
      _ < ε := hsmall
  have hpair : Tendsto (fun n : ℕ ↦ (u n, β (u n))) atTop (𝓝 (b, y)) :=
    hu_tendsto.prodMk_nhds hySeq
  have hevent : ∀ᶠ n : ℕ in atTop, (u n, β (u n)) ∈ K :=
    Filter.Eventually.of_forall fun n ↦ hKgraph (u n) (hu_mem n)
  have hclosed : IsClosed K := hKcompact.isClosed
  have hmem : (b, y) ∈ K := hclosed.mem_of_tendsto hpair hevent
  exact ⟨y, hlimit, hmem⟩

private theorem Ico_mem_nhdsWithin_Icc
    {a b t : ℝ} (ht : t < b) :
    Ico a b ∈ 𝓝[Icc a b] t := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  refine ⟨b - t, sub_pos.mpr ht, ?_⟩
  rintro q ⟨hqt, hqIcc⟩
  have hdist : |q - t| < b - t := by simpa [Real.dist_eq] using hqt
  refine ⟨hqIcc.1, ?_⟩
  have hupper := (abs_lt.mp hdist).2
  exact lt_of_le_of_lt (by linarith [hqIcc.2]) (by linarith)

private theorem continuousOn_extend_Icc
    {X : Type*} [PseudoMetricSpace X]
    (a b : ℝ) (f : ℝ → X) (y : X)
    (hcont : ContinuousOn f (Ico a b))
    (hlim : Tendsto f (𝓝[Ico a b] b) (𝓝 y)) :
    ContinuousOn (fun t ↦ if t = b then y else f t) (Icc a b) := by
  intro t ht
  by_cases htb : t = b
  · subst t
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ :=
      (Metric.tendsto_nhdsWithin_nhds.mp hlim) ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hqI hqt
    by_cases hqb : q = b
    · simp [hqb, hε]
    · have hq_lt : q < b := lt_of_le_of_ne hqI.2 hqb
      have hqIco : q ∈ Ico a b := ⟨hqI.1, hq_lt⟩
      simpa [hqb] using hnear hqIco hqt
  · have htlt : t < b := lt_of_le_of_ne ht.2 htb
    have htIco : t ∈ Ico a b := ⟨ht.1, htlt⟩
    have hIcoNhd : Ico a b ∈ 𝓝[Icc a b] t := Ico_mem_nhdsWithin_Icc htlt
    have heq : (fun q ↦ if q = b then y else f q) =ᶠ[𝓝[Ico a b] t] f := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      simp [ne_of_lt hq.2]
    exact ((hcont t htIco).congr_of_eventuallyEq heq (by simp [htb])).mono_of_mem_nhdsWithin hIcoNhd

private theorem compactGraphExtend
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℝ) (O : Set (ℝ × X)) (F : ℝ → X → X)
    (hF : ContinuousOn (fun z : ℝ × X ↦ F z.1 z.2)
      (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))))
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbT : b ≤ T)
    (β : ℝ → X)
    (hSol : ∀ t ∈ Ico a b,
      (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt β (F t (β t)) (Ico a b) t)
    (K : Set (ℝ × X)) (hKcompact : IsCompact K)
    (hKsubset : K ⊆ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)))
    (hKgraph : ∀ t ∈ Ico a b, (t, β t) ∈ K) :
    ∃ y : ℝ → X, (∀ t ∈ Ico a b, y t = β t) ∧
      ∀ t ∈ Icc a b,
        (t, y t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
          HasDerivWithinAt y (F t (y t)) (Icc a b) t := by
  obtain ⟨y₀, hβlimit, hy₀K⟩ :=
    compactGraphLimit T O F hF a b ha hab hbT β hSol K hKcompact hKsubset hKgraph
  let βext : ℝ → X := fun t ↦ if t = b then y₀ else β t
  have hβcont : ContinuousOn β (Ico a b) := by
    intro t ht
    exact (hSol t ht).2.continuousWithinAt
  have hβextcont : ContinuousOn βext (Icc a b) := by
    simpa [βext] using continuousOn_extend_Icc a b β y₀ hβcont hβlimit
  have hβextgraph : ∀ t ∈ Icc a b,
      (t, βext t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
    intro t ht
    by_cases htb : t = b
    · subst t
      have hpair : (b, y₀) ∈ K := hy₀K
      have hD := hKsubset hpair
      simpa [βext] using hD
    · have htlt : t < b := lt_of_le_of_ne ht.2 htb
      have hsol := hSol t ⟨ht.1, htlt⟩
      simpa [βext, htb] using hsol.1
  let g : ℝ → X := fun t ↦ F t (βext t)
  have hgcont : ContinuousOn g (Icc a b) := by
    have hcomp := hF.comp (continuousOn_id.prodMk hβextcont) hβextgraph
    convert hcomp using 1; rfl
  let P : ℝ → X := fun t ↦ β a + ∫ s in a..t, g s
  have hgint : IntervalIntegrable g MeasureTheory.volume a b :=
    hgcont.intervalIntegrable_of_Icc (le_of_lt hab)
  have hPderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt P (g t) (Icc a b) t := by
    have hfact : Fact (t ∈ Icc a b) := ⟨ht⟩
    have hgt : ContinuousOn g (Icc a t) :=
      hgcont.mono (Icc_subset_Icc le_rfl ht.2)
    have hgtint : IntervalIntegrable g MeasureTheory.volume a t :=
      hgt.intervalIntegrable_of_Icc ht.1
    have hprimitive : HasDerivWithinAt
        (fun u ↦ ∫ s in a..u, g s) (g t) (Icc a b) t :=
      intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) (t := Icc a b) hgtint
      (hgcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hgcont t ht)
    simpa [P] using hprimitive.const_add (β a)
  have hPcont : ContinuousOn P (Icc a b) := by
    intro t ht
    exact (hPderiv t ht).continuousWithinAt
  have hmatch : ∀ t ∈ Ico a b, P t = β t := by
    intro t ht
    let φ : ℝ → X := fun q ↦ β q - P q
    have hφderiv : ∀ q ∈ Icc a t,
        HasDerivWithinAt φ 0 (Icc a t) q := by
      intro q hq
      have hqIco : q ∈ Ico a b := ⟨hq.1, lt_of_le_of_lt hq.2 ht.2⟩
      have hIcoNhd : Ico a b ∈ 𝓝[Icc a t] q :=
        Filter.mem_of_superset self_mem_nhdsWithin
          (fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 ht.2⟩)
      have hβq := (hSol q hqIco).2.mono_of_mem_nhdsWithin hIcoNhd
      have hPq := (hPderiv q ⟨hq.1, le_trans hq.2 ht.2.le⟩).mono
        (Icc_subset_Icc le_rfl (le_of_lt ht.2))
      have hgq : g q = F q (β q) := by
        dsimp [g, βext]
        simp [ne_of_lt hqIco.2]
      change HasDerivWithinAt (β - P) 0 (Icc a t) q
      simpa [hgq] using hβq.sub hPq
    have hbound : ∀ q ∈ Icc a t, ‖(0 : X)‖ ≤ 0 := by
      intro q hq
      simp
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun q hq ↦ hφderiv q hq) hbound (convex_Icc a t)
      (show a ∈ Icc a t from ⟨le_rfl, ht.1⟩)
      (show t ∈ Icc a t from ⟨ht.1, le_rfl⟩)
    have hφa : φ a = 0 := by
      dsimp [φ, P]
      simp
    have hzero : φ t - φ a = 0 := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      simpa [hφa] using hmv
    have hφt : φ t = 0 := by
      exact sub_eq_zero.mp (by simpa [hφa] using hzero)
    have := sub_eq_zero.mp hφt
    simpa [φ] using this.symm
  have hPtoY : Tendsto P (𝓝[Ico a b] b) (𝓝 y₀) := by
    have hpeq : P =ᶠ[𝓝[Ico a b] b] β := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hmatch t ht
    exact Tendsto.congr' hpeq.symm hβlimit
  have hbIcc : b ∈ Icc a b := ⟨le_of_lt hab, le_rfl⟩
  have hPtoPb : Tendsto P (𝓝[Ico a b] b) (𝓝 (P b)) :=
    (hPcont b hbIcc).tendsto.mono_left
      (nhdsWithin_mono b (Ico_subset_Icc_self))
  have hPend : P b = y₀ :=
    tendsto_nhds_unique' (right_nhdsWithin_Ico_neBot hab) hPtoPb hPtoY
  refine ⟨P, hmatch, ?_⟩
  intro t ht
  refine ⟨?_, ?_⟩
  · by_cases htb : t = b
    · subst t
      simpa [βext, hPend] using hβextgraph b hbIcc
    · have htlt : t < b := lt_of_le_of_ne ht.2 htb
      have hgraph := hβextgraph t ht
      simpa [hmatch t ⟨ht.1, htlt⟩, βext, htb] using hgraph
  · have hderiv := hPderiv t ht
    have hfg : g t = F t (P t) := by
      by_cases htb : t = b
      · subst t
        simp [g, βext, hPend]
      · have htlt : t < b := lt_of_le_of_ne ht.2 htb
        simp [g, βext, htb, hmatch t ⟨ht.1, htlt⟩]
    simpa [hfg] using hderiv

private theorem Icc_mem_nhdsWithin_Icc_left
    {a b c t : ℝ} (htb : t < b) :
    Icc a b ∈ 𝓝[Icc a c] t := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  refine ⟨b - t, sub_pos.mpr htb, ?_⟩
  rintro q ⟨hqt, hq⟩
  have habs : |q - t| < b - t := by simpa [Real.dist_eq] using hqt
  refine ⟨hq.1, ?_⟩
  have hupper := (abs_lt.mp habs).2
  exact le_of_lt (by linarith)

private theorem Icc_mem_nhdsWithin_Icc_right
    {a b c t : ℝ} (hbt : b < t) :
    Icc b c ∈ 𝓝[Icc a c] t := by
  rw [Metric.nhdsWithin_basis_ball.mem_iff]
  refine ⟨t - b, sub_pos.mpr hbt, ?_⟩
  rintro q ⟨hqt, hq⟩
  have habs : |q - t| < t - b := by simpa [Real.dist_eq] using hqt
  refine ⟨?_, hq.2⟩
  have hlower := (abs_lt.mp habs).1
  exact le_of_lt (by linarith)

private theorem picardContinuationInterior
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : ℝ) (hT : 0 < T) (O : Set (ℝ × X)) (hO : IsOpen O)
    (F : ℝ → X → X)
    (hF : ContinuousOn (fun z : ℝ × X ↦ F z.1 z.2)
      (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))))
    (hLip : ∀ t x, (t, x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
      ∃ δ > 0, ∃ L : ℝ≥0, ∀ s y z, |s - t| < δ → ‖y - x‖ < δ → ‖z - x‖ < δ →
        (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        (s, z) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) →
        ‖F s y - F s z‖ ≤ (L : ℝ) * ‖y - z‖)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hbT : b < T)
    (β : ℝ → X)
    (hSol : ∀ t ∈ Ico a b,
      (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
        HasDerivWithinAt β (F t (β t)) (Ico a b) t)
    (K : Set (ℝ × X)) (hKcompact : IsCompact K)
    (hKsubset : K ⊆ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)))
    (hKgraph : ∀ t ∈ Ico a b, (t, β t) ∈ K) :
    ∃ δ > 0, b + δ ≤ T ∧ ∃ y : ℝ → X,
      (∀ t ∈ Ico a b, y t = β t) ∧
      ∀ t ∈ Icc a (b + δ),
        (t, y t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
          HasDerivWithinAt y (F t (y t)) (Icc a (b + δ)) t := by
  have hbT' : b ≤ T := le_of_lt hbT
  obtain ⟨βext, hβmatch, hβextsol⟩ :=
    compactGraphExtend T O F hF a b ha hab hbT' β hSol K hKcompact hKsubset hKgraph
  have hbD : (b, βext b) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) := by
    exact hβextsol b ⟨le_of_lt hab, le_rfl⟩ |>.1
  obtain ⟨r, hr, α, hαb, hαsol⟩ :=
    picardLocalSolution T hT O hO F hF hLip b (βext b) hbD
  let δ : ℝ := min (r / 2) ((T - b) / 2)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ ≤ r := by
    dsimp [δ]
    exact (min_le_left _ _).trans (by linarith)
  have hδT : δ ≤ (T - b) / 2 := by dsimp [δ]; exact min_le_right _ _
  have hbcT : b + δ ≤ T := by linarith
  have hbδ : b < b + δ := by linarith
  have hb0 : 0 ≤ b := le_trans ha (le_of_lt hab)
  let tmin : ℝ := max 0 (b - r)
  let tmax : ℝ := min T (b + r)
  let J : Set ℝ := Icc tmin tmax
  have hbJ : b ∈ J := by
    dsimp [J, tmin, tmax]
    refine ⟨max_le hb0 (by linarith [hr]), le_min hbT' (by linarith [hr])⟩
  have hbδJ : b + δ ∈ J := by
    dsimp [J, tmin, tmax]
    refine ⟨max_le (le_trans hb0 (le_of_lt hbδ)) (by linarith [hδr]), ?_⟩
    exact le_min hbcT (by linarith [hδr])
  have hJord : OrdConnected J := ordConnected_Icc
  have hβextderivAtB : HasDerivWithinAt βext (F b (βext b)) (Icc a b) b :=
    (hβextsol b ⟨le_of_lt hab, le_rfl⟩).2
  have hβleft : HasDerivWithinAt βext (F b (βext b)) (Iic b) b :=
    hβextderivAtB.mono_of_mem_nhdsWithin
      (ordConnected_nhdsWithin_Iic (ordConnected_Icc (a := a) (b := b))
        ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ hab le_rfl)
  have hαderivAtB : HasDerivWithinAt α (F b (α b)) J b := (hαsol b hbJ).2
  have hαright : HasDerivWithinAt α (F b (α b)) (Ici b) b :=
    hαderivAtB.mono_of_mem_nhdsWithin
      (ordConnected_nhdsWithin_Ici hJord hbJ hbδJ le_rfl hbδ)
  have hvalueB : βext b = α b := hαb.symm
  let y : ℝ → X := fun t ↦ if t < b then βext t else α t
  have hyAtB : y b = βext b := by simp [y, hvalueB]
  have hyLeft : HasDerivWithinAt y (F b (y b)) (Iic b) b := by
    have h := hβleft.congr (fun q hq ↦ by
      dsimp [y]
      by_cases hqb : q < b
      · simp [hqb]
      · have : q = b := le_antisymm hq (le_of_not_gt hqb)
        simp [this, hvalueB]) hyAtB
    simpa [hyAtB] using h
  have hyRight : HasDerivWithinAt y (F b (y b)) (Ici b) b := by
    have h : HasDerivWithinAt y (F b (α b)) (Ici b) b := by
      apply hαright.congr
      · intro q hq
        change (if q < b then βext q else α q) = α q
        by_cases hqb : q < b
        · exact False.elim (not_lt_of_ge hq hqb)
        · simp [hqb]
      · change (if b < b then βext b else α b) = α b
        simp
    simpa [hyAtB, hvalueB] using h
  have hyAtBTarget : HasDerivWithinAt y (F b (y b)) (Icc a (b + δ)) b := by
    have h := hyLeft.union hyRight
    apply h.mono
    intro q hq
    rcases le_total q b with hqb | hbq
    · exact Or.inl hqb
    · exact Or.inr hbq
  have hyExtends : ∀ t ∈ Ico a b, y t = β t := by
    intro t ht
    simp [y, ht.2, hβmatch t ht]
  refine ⟨δ, hδ, hbcT, y, hyExtends, ?_⟩
  intro t ht
  by_cases htb : t < b
  · have htIco : t ∈ Ico a b := ⟨ht.1, htb⟩
    have htSmall : t ∈ Icc a b := ⟨ht.1, le_of_lt htb⟩
    have hyt : y t = βext t := by simp [y, htb]
    have hnear : Icc a b ∈ 𝓝[Icc a (b + δ)] t :=
      Icc_mem_nhdsWithin_Icc_left htb
    have hderivSmall : HasDerivWithinAt y (F t (βext t)) (Icc a b) t := by
      apply (hβextsol t htSmall).2.congr
      · intro q hq
        change (if q < b then βext q else α q) = βext q
        by_cases hqb : q < b
        · simp [hqb]
        · have : q = b := le_antisymm hq.2 (le_of_not_gt hqb)
          simp [this, hvalueB]
      · change (if t < b then βext t else α t) = βext t
        simp [htb]
    have hderiv := hderivSmall.mono_of_mem_nhdsWithin hnear
    have hgraph := (hSol t htIco).1
    refine ⟨?_, ?_⟩
    · have hβextEq : βext t = β t := hβmatch t htIco
      simpa [y, htb, hβextEq] using hgraph
    · simpa [hyt] using hderiv
  · have hbt : b ≤ t := le_of_not_gt htb
    by_cases htbEq : t = b
    · subst t
      have hgraph := (hαsol b hbJ).1
      exact ⟨by simpa [y, hvalueB] using hgraph, hyAtBTarget⟩
    · have hbt' : b < t := lt_of_le_of_ne hbt (Ne.symm htbEq)
      have htRight : t ∈ Icc b (b + δ) := ⟨hbt, ht.2⟩
      have hRightSub : Icc b (b + δ) ⊆ J := hJord.out hbJ hbδJ
      have htJ : t ∈ J := hRightSub htRight
      have hJnear : J ∈ 𝓝[Icc b (b + δ)] t :=
        Filter.mem_of_superset self_mem_nhdsWithin hRightSub
      have hαonRight := (hαsol t htJ).2.mono_of_mem_nhdsWithin hJnear
      have hyt : y t = α t := by
        change (if t < b then βext t else α t) = α t
        by_cases htb' : t < b
        · exact False.elim (not_lt_of_ge hbt htb')
        · simp [htb']
      have hderivRight : HasDerivWithinAt y (F t (y t)) (Icc b (b + δ)) t := by
        have h := hαonRight.congr
          (fun q hq ↦ by
            change (if q < b then βext q else α q) = α q
            by_cases hqb : q < b
            · exact False.elim (not_lt_of_ge hq.1 hqb)
            · simp [hqb]) hyt
        simpa [hyt] using h
      have hbigNear : Icc b (b + δ) ∈ 𝓝[Icc a (b + δ)] t :=
        Icc_mem_nhdsWithin_Icc_right hbt'
      have hderiv := hderivRight.mono_of_mem_nhdsWithin hbigNear
      have hgraph := (hαsol t htJ).1
      refine ⟨?_, ?_⟩
      · rw [hyt]
        exact hgraph
      · exact hderiv


/-- The Picard–Lindelöf theorem with continuation proves local existence, uniqueness on common
order-connected intervals, and compact-graph continuation through interior and terminal times. -/
theorem picardLindelof {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  (T : ℝ) (hT : 0 < T) (O : Set (ℝ × X)) (hO : IsOpen O) (F : ℝ → X → X) (hF : ContinuousOn
  (fun z : ℝ × X ↦ F z.1 z.2) (O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)))) (hLip : ∀ t x, (t,
  x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) → ∃ δ > 0, ∃ L : ℝ≥0, ∀ s y z, |s - t| < δ →
  ‖y - x‖ < δ → ‖z - x‖ < δ → (s, y) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) → (s, z) ∈ O
  ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) → ‖F s y - F s z‖ ≤ (L : ℝ) * ‖y - z‖) : (∀ a x, (a,
  x) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) → ∃ δ > 0, ∃ α : ℝ → X, α a = x ∧ ∀ t ∈ Icc
  (max 0 (a - δ)) (min T (a + δ)), (t, α t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
  HasDerivWithinAt α (F t (α t)) (Icc (max 0 (a - δ)) (min T (a + δ))) t) ∧ (∀ a x, (a, x) ∈ O
  ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) → ∀ I₁ I₂ : Set ℝ, OrdConnected I₁ → OrdConnected I₂
  → a ∈ I₁ → a ∈ I₂ → I₁ ⊆ Icc (0 : ℝ) T → I₂ ⊆ Icc (0 : ℝ) T → ∀ β γ : ℝ → X, β a = x → γ a =
  x → (∀ t ∈ I₁, (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧ HasDerivWithinAt β (F
  t (β t)) I₁ t) → (∀ t ∈ I₂, (t, γ t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧
  HasDerivWithinAt γ (F t (γ t)) I₂ t) → ∀ t ∈ I₁ ∩ I₂, β t = γ t) ∧ (∀ a b : ℝ, 0 ≤ a → a < b
  → b ≤ T → ∀ β : ℝ → X, (∀ t ∈ Ico a b, (t, β t) ∈ O ∩ (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X))
  ∧ HasDerivWithinAt β (F t (β t)) (Ico a b) t) → (∃ K : Set (ℝ × X), IsCompact K ∧ K ⊆ O ∩
  (Icc (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧ ∀ t ∈ Ico a b, (t, β t) ∈ K) → ((b < T → ∃ δ > 0, b
  + δ ≤ T ∧ ∃ y : ℝ → X, (∀ t ∈ Ico a b, y t = β t) ∧ ∀ t ∈ Icc a (b + δ), (t, y t) ∈ O ∩ (Icc
  (0 : ℝ) T ×ˢ (Set.univ : Set X)) ∧ HasDerivWithinAt y (F t (y t)) (Icc a (b + δ)) t) ∧ (b =
  T → ∃ y : ℝ → X, (∀ t ∈ Ico a b, y t = β t) ∧ ∀ t ∈ Icc a b, (t, y t) ∈ O ∩ (Icc (0 : ℝ) T
  ×ˢ (Set.univ : Set X)) ∧ HasDerivWithinAt y (F t (y t)) (Icc a b) t))) := by
  refine ⟨?_, ?_⟩
  · intro a x hax
    exact picardLocalSolution T hT O hO F hF hLip a x hax
  · refine ⟨?_, ?_⟩
    · intro a x hax I₁ I₂ hI₁ hI₂ ha₁ ha₂ hI₁strip hI₂strip β γ hβa hγa hβsol hγsol t ht
      let l : ℝ := min a t
      let r : ℝ := max a t
      have hlr : l ≤ r := by dsimp [l, r]; exact min_le_max
      have haSeg : a ∈ Icc l r := by
        dsimp [l, r]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      have hIseg : Icc l r ⊆ I₁ := by
        intro q hq
        by_cases hta : t ≤ a
        · have hsub := hI₁.out ht.1 ha₁
          have hq' : q ∈ Icc t a := by
            simpa [l, r, min_eq_right hta, max_eq_left hta] using hq
          exact hsub hq'
        · have hat : a ≤ t := le_of_not_ge hta
          have hsub := hI₁.out ha₁ ht.1
          have hq' : q ∈ Icc a t := by
            simpa [l, r, min_eq_left hat, max_eq_right hat] using hq
          exact hsub hq'
      have hJseg : Icc l r ⊆ I₂ := by
        intro q hq
        by_cases hta : t ≤ a
        · have hsub := hI₂.out ht.2 ha₂
          have hq' : q ∈ Icc t a := by
            simpa [l, r, min_eq_right hta, max_eq_left hta] using hq
          exact hsub hq'
        · have hat : a ≤ t := le_of_not_ge hta
          have hsub := hI₂.out ha₂ ht.2
          have hq' : q ∈ Icc a t := by
            simpa [l, r, min_eq_left hat, max_eq_right hat] using hq
          exact hsub hq'
      have _hcommonStrip : Icc l r ⊆ Icc (0 : ℝ) T := hIseg.trans hI₁strip
      have _hotherStrip : Icc l r ⊆ Icc (0 : ℝ) T := hJseg.trans hI₂strip
      have hstart : β a = γ a := hβa.trans hγa.symm
      have hEq := picardUniquenessOnIcc T O F hLip I₁ I₂ hI₁ hI₂ β γ hβsol hγsol
        l r a hlr haSeg hIseg hJseg hstart
      exact hEq ⟨min_le_right _ _, le_max_right _ _⟩
    · intro a b ha hab hbT β hSol hK
      rcases hK with ⟨K, hKcompact, hKsubset, hKgraph⟩
      refine ⟨?_, ?_⟩
      · intro hbLt
        exact picardContinuationInterior T hT O hO F hF hLip a b ha hab hbLt
          β hSol K hKcompact hKsubset hKgraph
      · intro hbEq
        obtain ⟨P, hPmatch, hPsol⟩ :=
          compactGraphExtend T O F hF a b ha hab hbT β hSol K hKcompact hKsubset hKgraph
        exact ⟨P, hPmatch, hPsol⟩
end GKEK.Internal.Std
