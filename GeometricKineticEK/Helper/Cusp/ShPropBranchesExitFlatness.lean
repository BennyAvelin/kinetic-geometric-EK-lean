/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqExit
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeight
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import GeometricKineticEK.Helper.Wells.LemSeparator
public import GeometricKineticEK.Helper.Wells.ThmFlatness
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularity
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityPointwiseTerminalInteriors

/-! Proof support for the cusp branch exit flatness proposition. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cusp

private theorem cuspExitProfileActionPos {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} {geo : CuspGeometrySeparation hd U qa qb}
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop) {δ : ℝ} (hδ : 0 < δ) :
    0 < cuspProfileAction geo.unstable δ := by
  have hevent : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      1 < geo.unstable t / t ^ 2 :=
    hsharp.eventually (Ioi_mem_atTop 1)
  have hδmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) := by
    refine mem_nhdsWithin.2 ⟨Iio δ, isOpen_Iio, hδ, ?_⟩
    intro t ht
    exact ⟨ht.2, ht.1⟩
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem hevent hδmem)
  have htpos : 0 < t := ht.2.1
  have htlt : t < δ := ht.2.2
  have hft : 0 < geo.unstable t := by
    have hratio := ht.1
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hmul : t ^ 2 < geo.unstable t := (one_lt_div ht2).1 hratio
    linarith
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hfsqrtcont : Continuous (fun s : ℝ => Real.sqrt (geo.unstable s)) :=
    Real.continuous_sqrt.comp hfcont
  let μ := volume.restrict (Icc (0 : ℝ) δ)
  have hfi : Integrable (fun s : ℝ => Real.sqrt (geo.unstable s)) μ := by
    change IntegrableOn (fun s : ℝ => Real.sqrt (geo.unstable s)) (Icc 0 δ) volume
    exact hfsqrtcont.continuousOn.integrableOn_compact isCompact_Icc
  have hposOn : ∀ s ∈ Ioo t δ, 0 < geo.unstable s := by
    intro s hs
    have hspos : 0 < s := lt_trans htpos hs.1
    have hts : t / s ≤ 1 := (div_le_one hspos).2 (le_of_lt hs.1)
    have hxs : s ∈ (Set.univ : Set ℝ) := Set.mem_univ s
    have hy0 : (0 : ℝ) ∈ (Set.univ : Set ℝ) := Set.mem_univ 0
    have hwa : 0 ≤ t / s := div_nonneg (le_of_lt htpos) (le_of_lt hspos)
    have hwb : 0 ≤ 1 - t / s := sub_nonneg.mpr hts
    have hab : t / s + (1 - t / s) = 1 := by ring
    have hconv := geo.unstable_convex.2 hxs hy0 hwa hwb hab
    simp only [smul_eq_mul] at hconv
    have hinterp : t / s * s + (1 - t / s) * 0 = t := by
      field_simp [ne_of_gt hspos]
      ring
    rw [hinterp, geo.unstable_zero, mul_zero, add_zero] at hconv
    have hmult : 0 < t / s := div_pos htpos hspos
    by_contra hnot
    have hle : geo.unstable s ≤ 0 := le_of_not_gt hnot
    have hnonneg := geo.unstable_nonneg s
    have hs0 : geo.unstable s = 0 := le_antisymm hle hnonneg
    rw [hs0, mul_zero] at hconv
    linarith
  have hsub : Ioo t δ ⊆ Function.support (fun s : ℝ => Real.sqrt (geo.unstable s)) := by
    intro s hs
    simp only [Function.mem_support, ne_eq]
    exact (Real.sqrt_pos.2 (hposOn s hs)).ne'
  have hmeasure : 0 < μ (Function.support (fun s : ℝ => Real.sqrt (geo.unstable s))) := by
    have hmeasureIoo : 0 < μ (Ioo t δ) := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hIoo_sub : Ioo t δ ⊆ Icc 0 δ := by
        intro s hs
        exact ⟨le_of_lt (lt_trans htpos hs.1), le_of_lt hs.2⟩
      rw [inter_eq_left.mpr hIoo_sub]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hmeasureIoo (measure_mono hsub)
  have hintegral : 0 < ∫ s : ℝ, Real.sqrt (geo.unstable s) ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ => Real.sqrt_nonneg _) hfi).2 hmeasure
  change 0 < ∫ s in Icc (0 : ℝ) δ, Real.sqrt (geo.unstable s) ∂volume
  exact hintegral

private theorem cuspExitNestedNeighborhood {d : ℕ}
    {K W : Set (Phase d)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ V Vtilde, IsOpen V ∧ IsOpen Vtilde ∧ Bornology.IsBounded V ∧
      Bornology.IsBounded Vtilde ∧ K ⊆ V ∧ K ⊆ Vtilde ∧ closure V ⊆ Vtilde ∧
      closure Vtilde ⊆ W ∧ IsCompact (closure Vtilde) := by
  rcases hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.2 hKW) with
    ⟨V₁, hV₁open, hKV₁, hclV₁W⟩
  rcases exists_isOpen_superset_and_isCompact_closure hK with
    ⟨V₂, hV₂open, hKV₂, hclV₂compact⟩
  let Vtilde := V₁ ∩ V₂
  have hVtildeopen : IsOpen Vtilde := hV₁open.inter hV₂open
  have hKVtilde : K ⊆ Vtilde := subset_inter hKV₁ hKV₂
  have hclVtildeW : closure Vtilde ⊆ W :=
    (closure_mono inter_subset_left).trans hclV₁W
  have hclVtildeV₂ : closure Vtilde ⊆ closure V₂ :=
    closure_mono inter_subset_right
  have hclVtildecompact : IsCompact (closure Vtilde) :=
    hclV₂compact.of_isClosed_subset isClosed_closure hclVtildeV₂
  have hVtildeBound : Bornology.IsBounded Vtilde :=
    hclV₂compact.isBounded.subset (subset_trans (inter_subset_right) subset_closure)
  rcases hK.exists_isOpen_closure_subset (hVtildeopen.mem_nhdsSet.2 hKVtilde) with
    ⟨V, hVopen, hKV, hclV⟩
  have hVBound : Bornology.IsBounded V :=
    hVtildeBound.subset (subset_trans subset_closure hclV)
  refine ⟨V, Vtilde, hVopen, hVtildeopen, hVBound, hVtildeBound, hKV, hKVtilde, hclV,
    hclVtildeW, hclVtildecompact⟩

private theorem cuspExitPositiveTiltedBall {d : ℕ} (q : Pos d) (θ r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  let F : Phase d → ℝ := fun x => ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hqcont : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuous
  have hpcont : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuous
  have hdiffcont : Continuous (fun x : Phase d => x.q - q) := hqcont.sub continuous_const
  have hskewcont : Continuous (fun x : Phase d => x.p + θ • (x.q - q)) :=
    hpcont.add ((continuous_const : Continuous (fun _ : Phase d => θ)).smul hdiffcont)
  have hFcont : Continuous F := by
    dsimp [F]
    exact (continuous_norm.comp hdiffcont).pow 2 |>.add
      ((continuous_norm.comp hskewcont).pow 2)
  have hcenter : F (Phase.mk q 0) < r ^ 2 := by
    simpa [F, Phase.q, Phase.p, Phase.mk] using sq_pos_of_pos hr
  have hO : IsOpen {x : Phase d | F x < r ^ 2} := isOpen_lt hFcont continuous_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO (Phase.mk q 0) hcenter
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  have hx' : x ∈ {y : Phase d | F y < r ^ 2} := hball hx
  change F x < r ^ 2 at hx'
  change x ∈ GKEK.tiltedEllipsoid q θ r
  exact le_of_lt (by simpa [F, GKEK.tiltedEllipsoid] using hx')

private theorem cuspExitSelectedForwardFacts {d : ℕ} (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (lam γ : ℝ) (hγ : 0 < γ)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    ∀ ε, 0 < ε →
      Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
        (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
          GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1) ∧
        (∀ x ∈ A, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 1) ∧
        ∀ x ∈ B, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 0 := by
  intro ε hε
  have hAoriginal : GKEK.IsTerminal U lam qa A := hA
  have hBoriginal : GKEK.IsTerminal U lam qb B := hB
  rcases hA with ⟨⟨θA, rA, hθA, hrA, hAeq⟩, hAwell⟩
  rcases hB with ⟨⟨θB, rB, hθB, hrB, hBeq⟩, hBwell⟩
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hdpos
  rcases hstand.coercive with ⟨c, hc, C, hconf⟩
  let C' := max 0 C
  have hC' : 0 ≤ C' := le_max_left _ _
  have hCC' : C ≤ C' := le_max_right _ _
  have hconf' : ∀ q, c * ‖q‖ ^ 2 - C' ≤ U q := by
    intro q
    have h := hconf q
    dsimp [C'] at *
    linarith
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, hc, C', hC', hconf'⟩
  have hUconfFlat : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, C', hc, hC', hconf'⟩
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hqbMin : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ {q | IsLocalMin U q} := hq
    rw [hstand.minima] at hmem
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  let A' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨A, hAclosure⟩
  let B' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨B, hBclosure⟩
  have hAB' : Disjoint A'.1 B'.1 := by simpa [A', B'] using hAB
  have hAclosed : IsClosed A := by
    obtain ⟨Ω, hΩ, hΩA⟩ := hAclosure
    rw [hΩA]
    exact isClosed_closure
  have hBclosed : IsClosed B := by
    obtain ⟨Ω, hΩ, hΩB⟩ := hBclosure
    rw [hΩB]
    exact isClosed_closure
  have hAbounded : Bornology.IsBounded A := by
    obtain ⟨Ω, hΩ, hΩA⟩ := hAclosure
    rw [hΩA]
    exact hΩ.1.closure
  have hBbounded : Bornology.IsBounded B := by
    obtain ⟨Ω, hΩ, hΩB⟩ := hBclosure
    rw [hΩB]
    exact hΩ.1.closure
  have hAcompact : IsCompact A :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hAclosed, hAbounded⟩
  have hBcompact : IsCompact B :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hBclosed, hBbounded⟩
  obtain ⟨ra, hra, hAball⟩ := cuspExitPositiveTiltedBall qa θA rA hrA
  obtain ⟨rb, hrb, hBball⟩ := cuspExitPositiveTiltedBall qb θB rB hrB
  have hA_ball : Metric.ball (Phase.mk qa 0) ra ⊆ A := by
    intro x hx
    rw [hAeq]
    exact hAball hx
  have hB_ball : Metric.ball (Phase.mk qb 0) rb ⊆ B := by
    intro x hx
    rw [hBeq]
    exact hBball hx
  obtain ⟨f, hf, hf01, hk, hkStar, Gk, GStarK, u, uStar, h, hStar,
      hcauchy, htimeCont, hstat, hgrad, htimePoint, htimeL2, hpt, hL2, hL2Star,
      hMem, hStarMem, henergy, hmass⟩ :=
    GKEK.Internal.Capacity.kineticSelectedFamily hd1 U hstand.lip hstand.nonneg hUconf
      γ ε hγ hε A' B' hAB'
  rcases henergy with ⟨Cε, hCε, hen⟩
  have hAwell' : A'.1 ⊆ GKEK.well U lam (Phase.mk qa 0) := by simpa [A'] using hAwell
  have hBwell' : B'.1 ⊆ GKEK.well U lam (Phase.mk qb 0) := by simpa [B'] using hBwell
  have hselector : ∀ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = h x := by
    simpa using
      (GKEK.Internal.Wells.potentialSelectionCapacityIdentification hdpos U hstand.lip
        hstand.nonneg hUconfFlat qa qb hqaMin hqbMin hstand.ne hminima γ ε lam ra rb hγ hε
        hra hrb A' B' hAB' hA_ball hB_ball hAwell' hBwell'
        GKEK.KineticOperatorDirection.forward
        hk h
        (fun k => (hstat k).1) (fun x => (hpt x).1))
  obtain ⟨hkCont, hCont, hptCont, hstatCont, hrangeCont, hcontCont, hholder, hweak⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd1 U hstand.lip hstand.nonneg hUconf
      γ ε hγ hε qa qb lam A B hAoriginal hBoriginal hstand.ne hAB
  have hsame := GKEK.Internal.Capacity.kineticSelectedFamilyPointwiseIdentification
    hd1 U hstand.lip hstand.nonneg hUconf γ ε hγ hε A' B' hAB'
    GKEK.KineticOperatorDirection.forward
    hk hkCont
    h hCont (fun k => (hstat k).1) hstatCont
    (fun x => (hpt x).1) hptCont
  have hEq : h = hCont := funext hsame.2
  have hContH : Continuous h := by rw [hEq]; exact hcontCont
  have hRangeH : ∀ x, 0 ≤ h x ∧ h x ≤ 1 := by
    intro x
    rw [hEq]
    exact hrangeCont x
  have hboundaryEnergy : ∃ Cε, 0 ≤ Cε ∧ ∀ k : {r : ℝ // 0 < r}, 0 < k.1 →
      k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε := by
    refine ⟨Cε, hCε, fun k hkpos => ?_⟩
    have hkin : 0 ≤ GKEK.kineticEnergy U γ ε (Gk k) := by
      rw [GKEK.kineticEnergy]
      exact mul_nonneg (mul_nonneg hγ.le hε.le)
        (integral_nonneg fun _ => by positivity)
    have henergyForward := (hen k).1
    have henergyForward' : GKEK.kineticEnergy U γ ε (Gk k) +
        k.1 * (∫ x in A, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε := by
      simpa [A', B'] using henergyForward
    linarith
  obtain ⟨_, hfrontA, hfrontB⟩ :=
    GKEK.Internal.Capacity.kineticRegularity hd1 U hstand.lip hstand.nonneg hUconf
      γ ε hγ hε qa qb lam A' B' hAoriginal hBoriginal hAB' (fun k => (hk k).1)
      (fun k => (hstat k).1)
      (fun k x => ⟨((hk k).2 x).1, ((hk k).2 x).2⟩)
      hboundaryEnergy h (fun x => (hpt x).1) hL2
  have hinterior := GKEK.Internal.Capacity.kineticWeakCapacityPointwiseTerminalInteriors
    hd1 U hstand.lip hstand.nonneg hUconf γ ε Cε hγ hε hCε A' B' hAB'
    (fun k => (hk k).1) (fun k => (hkStar k).1) Gk GStarK hgrad hstat
    (fun k x =>
      ⟨((hk k).2 x).1, ((hk k).2 x).2,
        ((hkStar k).2 x).1, ((hkStar k).2 x).2⟩) hen
  have hkval : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => k.1) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun R => ?_
    refine Filter.eventually_atTop.2 ⟨⟨max R 1, by positivity⟩, ?_⟩
    intro k hk
    exact le_trans (le_max_left R 1) hk
  have hroot : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => Real.sqrt (Cε / k.1))
      atTop (nhds 0) := by
    have hquot : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => Cε / k.1) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hkval
    have heq : (fun k : {r : ℝ // 0 < r} => Real.sqrt (Cε / k.1)) =
        Real.sqrt ∘ (fun k => Cε / k.1) := by
      funext k
      rfl
    rw [heq]
    simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hquot
  have hpointA : ∀ x ∈ interior A, h x = 1 := by
    intro x hx
    obtain ⟨Ck, hCk, hbound⟩ := hinterior.1 {x} isCompact_singleton (by simpa using hx)
    have herr : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => Ck * Real.sqrt (Cε / k.1))
        atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hroot
    have habs : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => |1 - (hk k).1 x|)
        atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_nhds : Filter.Tendsto (fun _ : {r : ℝ // 0 < r} => (0 : ℝ)) atTop (nhds 0))
        herr
      · exact fun _ => abs_nonneg _
      · exact fun k => (hbound k x (by simp)).1
    have hto1 : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 x)
        atTop (nhds 1) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa [Real.norm_eq_abs, abs_sub_comm] using habs
    exact tendsto_nhds_unique ((hpt x).1) hto1
  have hAvalue : ∀ x ∈ A, h x = 1 := by
    intro x hx
    by_cases hxi : x ∈ interior A
    · exact hpointA x hxi
    · have hxf : x ∈ frontier A := by
        rw [hAclosed.frontier_eq]
        exact ⟨hx, hxi⟩
      exact (hfrontA x hxf).1
  have hBvalue : ∀ x ∈ B, h x = 0 := by
    intro x hx
    by_cases hxi : x ∈ interior B
    · have hpointB : ∀ x ∈ interior B, h x = 0 := by
        intro y hy
        obtain ⟨Ck, hCk, hbound⟩ := hinterior.2 {y} isCompact_singleton (by simpa using hy)
        have herr : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => Ck * Real.sqrt (Cε / k.1))
            atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hroot
        have habs : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => |(hk k).1 y|)
            atTop (nhds 0) := by
          apply tendsto_of_tendsto_of_tendsto_of_le_of_le
            (tendsto_const_nhds : Filter.Tendsto
              (fun _ : {r : ℝ // 0 < r} => (0 : ℝ)) atTop (nhds 0))
            herr
          · exact fun _ => abs_nonneg _
          · exact fun k => (hbound k y (by simp)).1
        have hto0 : Filter.Tendsto (fun k : {r : ℝ // 0 < r} => (hk k).1 y)
            atTop (nhds 0) := by
          apply tendsto_iff_norm_sub_tendsto_zero.mpr
          simpa [Real.norm_eq_abs] using habs
        exact tendsto_nhds_unique ((hpt y).1) hto0
      exact hpointB x hxi
    · have hxf : x ∈ frontier B := by
        rw [hBclosed.frontier_eq]
        exact ⟨hx, hxi⟩
      exact (hfrontB x hxf).1
  have hselectedEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h :=
    funext hselector
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hselectedEq]
    exact hContH
  · intro x
    rw [hselectedEq]
    exact hRangeH x
  · intro x hx
    rw [hselectedEq]
    exact hAvalue x hx
  · intro x hx
    rw [hselectedEq]
    exact hBvalue x hx

set_option linter.style.longLine false in
/-- The exit flatness step in the proof of Proposition (sh:prop:branches). -/
theorem cuspExitFlatness {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb) (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) (lam : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (γ P : ℝ) (hγ : 0 < γ) (_hP : 0 < P) (δ₀ c₀ C₀ ε₀ c₂ thetaStar : ℝ) (Ebar : ℝ → ℝ → ℝ) (_hδ₀ : 0 < δ₀) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hε₀ : 0 < ε₀) (hc₂ : 0 < c₂) (_hthetaStar : 0 < thetaStar) (hcurve : ∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧ ∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε) (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) - Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) (hspeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧ 2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) (hwidth : Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0)) (hcalibration : 2 * thetaStar ≤ c₂ ∧ (∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ; ∀ z ∈ closure tube, (WithLp.ofLp z.1).1 = δ → (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤ -c₂ * γ * cuspProfileAction geo.unstable δ) (hExit : ∃ Cexit : ℝ, 0 < Cexit ∧ ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ Kδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ IsCompact Kδ ∧ Kδ.Nonempty ∧ Disjoint Kδ (A ∪ B) ∧ (∀ x ∈ Kδ, 0 < (WithLp.ofLp (geo.chart x.q)).1 ∧ (WithLp.ofLp (geo.chart x.q)).1 < geo.radius ∧ (WithLp.ofLp (geo.chart x.q)).2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 ∧ (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1 ≥ Real.sqrt (c₀ * geo.unstable δ / 2)) ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let θ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ; let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε θ K δ; let exitCoords : Set (Chart (d - 1) × Chart (d - 1)) := {z | z ∈ closure tube ∧ (WithLp.ofLp z.1).1 = δ}; let exitFace : Set (Phase d) := (fun z : Chart (d - 1) × Chart (d - 1) => cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) '' exitCoords; Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ ∧ IsCompact exitFace ∧ exitFace.Nonempty ∧ exitFace ⊆ Kδ ∧ ∀ x ∈ exitFace, let q := WithLp.ofLp (geo.chart x.q); let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p); q.1 = δ ∧ q.2 ∈ closure Y ∧ q.2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ Real.sqrt (c₀ * geo.unstable δ / 2) ≤ p.1 ∧ |p.1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤ θ * (ε + geo.unstable δ) ∧ Q q.2 p.2 ≤ K * (ε + force.positive.controls.k δ) ∧ ham U x = geo.height + (p.1 ^ 2 / 2 - geo.unstable δ) + Q q.2 p.2 + cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q.2 ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ + K * (ε + force.positive.controls.k δ) + (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) + Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ * (ε ^ force.positive.controls.b + force.positive.controls.k δ ^ force.positive.controls.b)) : ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ Kδ levelδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ IsCompact Kδ ∧ Kδ.Nonempty ∧ Disjoint Kδ (A ∪ B) ∧ (∀ x ∈ Kδ, 0 < (WithLp.ofLp (geo.chart x.q)).1 ∧ (WithLp.ofLp (geo.chart x.q)).1 < geo.radius ∧ (WithLp.ofLp (geo.chart x.q)).2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) ∧ max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) < levelδ ∧ levelδ < geo.height ∧ GKEK.IsLevel U qa qb levelδ ∧ (∀ x ∈ Kδ, ham U x < levelδ) ∧ (let Wb := connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qb 0); let Wa := connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qa 0); Kδ ⊆ Wb ∧ ∃ Va Vta Vb Vtb : Set (Phase d), IsOpen Va ∧ IsOpen Vta ∧ IsOpen Vb ∧ IsOpen Vtb ∧ Bornology.IsBounded Va ∧ Bornology.IsBounded Vta ∧ Bornology.IsBounded Vb ∧ Bornology.IsBounded Vtb ∧ A ⊆ Vta ∧ B ⊆ Vtb ∧ Kδ ⊆ Vb ∧ closure Va ⊆ Vta ∧ closure Vb ⊆ Vtb ∧ closure Vta ⊆ Wa ∧ closure Vtb ⊆ Wb ∧ (∀ x ∈ Vta, ham U x < levelδ) ∧ (∀ x ∈ Vtb, ham U x < levelδ) ∧ ∃ lam₀ : ℝ, lam₀ = max (sSup (Set.image (fun x => ham U x) Vta)) (sSup (Set.image (fun x => ham U x) Vtb)) ∧ lam₀ < levelδ ∧ ∃ lift : Phase d → ℝ, ContDiff ℝ ∞ lift ∧ HasCompactSupport lift ∧ (∀ x, 0 ≤ lift x ∧ lift x ≤ 1) ∧ (∀ x ∈ Vta, lift x = 1) ∧ (∀ x ∈ Vtb, lift x = 0) ∧ (∀ x ∈ connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qa 0), lift x = 1) ∧ (∀ x ∈ connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qb 0), lift x = 0) ∧ ∃ Klift, IsCompact Klift ∧ Klift ⊆ {x | levelδ < ham U x} ∧ (∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n lift x) ⊆ Klift) ∧ (∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ; let exitCoords : Set (Chart (d - 1) × Chart (d - 1)) := {z | z ∈ closure tube ∧ (WithLp.ofLp z.1).1 = δ}; let exitFace : Set (Phase d) := (fun z : Chart (d - 1) × Chart (d - 1) => cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) '' exitCoords; IsCompact exitFace ∧ exitFace.Nonempty ∧ exitFace ⊆ Kδ ∧ ∀ x ∈ exitFace, let q := WithLp.ofLp (geo.chart x.q); let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p); q.1 = δ ∧ q.2 ∈ closure Y ∧ q.2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ Real.sqrt (c₀ * geo.unstable δ / 2) ≤ p.1 ∧ |p.1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤ thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ * (ε + geo.unstable δ) ∧ Q q.2 p.2 ≤ K * (ε + force.positive.controls.k δ) ∧ ham U x = geo.height + (p.1 ^ 2 / 2 - geo.unstable δ) + Q q.2 p.2 + cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q.2 ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) ∧ Filter.Tendsto (fun ε => sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ)) (nhdsWithin 0 (Ioo 0 (min ε₀ εδ))) (nhds 0)) ∧ ∀ ε ∈ Ioo 0 ε₀, Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧ (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1) ∧ (∀ x ∈ A, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 1) ∧ (∀ x ∈ B, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x = 0) := by
  classical
  rcases hExit with ⟨Cexit, hCexit, hExit⟩
  have hdpos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hdpos
  have hhamData := GKEK.Internal.Standing.hamiltonianSublevels hdpos U qa qb hstand
  rcases hhamData with ⟨hhamCont, hhamCompact, hhamMinima, hhamStrict⟩
  have hHamA : ham U (Phase.mk qa 0) = U qa := by
    simp [ham, Phase.q, Phase.p, Phase.mk]
  have hHamB : ham U (Phase.mk qb 0) = U qb := by
    simp [ham, Phase.q, Phase.p, Phase.mk]
  have hxab : Phase.mk qa 0 ≠ Phase.mk qb 0 := by
    intro h
    apply hstand.ne
    have hq := congrArg Phase.q h
    simpa [Phase.q, Phase.mk] using hq
  have hqaStrict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x (Phase.mk qa 0) < r →
      x ≠ Phase.mk qa 0 → ham U (Phase.mk qa 0) < ham U x := by
    obtain ⟨s, hs, hsmin⟩ := hhamStrict (Phase.mk qa 0) (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r, hr, ?_⟩
    intro x hdist hne
    apply hsmin x (hball ?_) hne
    simpa [Metric.mem_ball] using hdist
  have hqbStrict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x (Phase.mk qb 0) < r →
      x ≠ Phase.mk qb 0 → ham U (Phase.mk qb 0) < ham U x := by
    obtain ⟨s, hs, hsmin⟩ := hhamStrict (Phase.mk qb 0) (by simp)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨r, hr, ?_⟩
    intro x hdist hne
    apply hsmin x (hball ?_) hne
    simpa [Metric.mem_ball] using hdist
  have hminima : ∀ x, IsLocalMin (ham U) x →
      x = Phase.mk qa 0 ∨ x = Phase.mk qb 0 := by
    intro x hx
    have hx' : x ∈ {x : Phase d | IsLocalMin (ham U) x} := hx
    rw [hhamMinima] at hx'
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx'
  let H : C(Phase d, ℝ) := ⟨ham U, hhamCont⟩
  have hHcompact : ∀ c : ℝ, IsCompact {x : Phase d | H x ≤ c} := by
    intro c
    simpa [H] using hhamCompact c
  obtain ⟨_, hseparator⟩ := GKEK.Internal.Wells.separator hdpos H hHcompact
    (Phase.mk qa 0) (Phase.mk qb 0) hxab hqaStrict hqbStrict hminima
  have hSaddle := GKEK.Internal.Cusp.cuspSaddleHeight hd U qa qb geo hstand
  have hHheight : GKEK.Internal.Wells.phaseCommunicationHeight H
      (Phase.mk qa 0) (Phase.mk qb 0) = geo.height := by
    rw [GKEK.Internal.Wells.phaseCommunicationHeight_ham U hhamCont]
    exact hSaddle.1
  rcases hstand.coercive with ⟨cconf, hcconf, Cconf, hconf⟩
  let Cconf' := max 0 Cconf
  have hCconf' : 0 ≤ Cconf' := le_max_left _ _
  have hCconfLe : Cconf ≤ Cconf' := le_max_right _ _
  have hCconfbound : ∀ q, cconf * ‖q‖ ^ 2 - Cconf' ≤ U q := by
    intro q
    have h := hconf q
    dsimp [Cconf'] at hCconfLe ⊢
    exact le_trans (sub_le_sub_left hCconfLe _) h
  have hUconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q :=
    ⟨cconf, Cconf', hcconf, hCconf', hCconfbound⟩
  have hselectedFacts := cuspExitSelectedForwardFacts U qa qb hstand lam γ hγ A B hA hB hAB
  intro K hK
  rcases hExit K hK with ⟨δKsrc, hδKsrcpos, hδKsrcle, hδKsrc⟩
  let M := max K (max 1 (Cexit * K ^ force.positive.controls.b))
  have hMpos : 0 < M := by
    dsimp [M]
    apply lt_of_lt_of_le zero_lt_one
    exact le_trans (le_max_left 1 (Cexit * K ^ force.positive.controls.b))
      (le_max_right K (max 1 (Cexit * K ^ force.positive.controls.b)))
  let η := c₂ * γ / (8 * M)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  rcases force.positive.exit_small η hη with ⟨δforce, hδforcepos, hδforcele, hδforce⟩
  let δK := min δKsrc δforce
  have hδKpos : 0 < δK := by
    dsimp [δK]
    exact lt_min hδKsrcpos hδforcepos
  have hδKle : δK ≤ min δ₀ force.positive.controls.a₁ := by
    dsimp [δK]
    exact le_trans (min_le_left _ _) hδKsrcle
  refine ⟨δK, hδKpos, hδKle, ?_⟩
  intro δ hδ
  have hδsrc : δ ∈ Ioo 0 δKsrc := by
    constructor
    · exact hδ.1
    · exact lt_of_lt_of_le hδ.2 (min_le_left _ _)
  have hδforce' : δ ∈ Ioo 0 δforce := by
    constructor
    · exact hδ.1
    · exact lt_of_lt_of_le hδ.2 (min_le_right _ _)
  rcases hδKsrc δ hδsrc with ⟨εδsrc, Kδ, hεδsrcpos, hεδsrcle, hKcompact,
    hKnonempty, hKdisjoint, hKsource, hExitEps⟩
  have hAction : 0 < cuspProfileAction geo.unstable δ :=
    cuspExitProfileActionPos hsharp hδ.1
  have hgap : 0 < c₂ * γ * cuspProfileAction geo.unstable δ := by
    positivity
  have hforceRatio := hδforce δ hδforce'
  have hforceError : K * force.positive.controls.k δ +
      (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
      Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
        force.positive.controls.k δ ^ force.positive.controls.b <
      c₂ * γ * cuspProfileAction geo.unstable δ / 8 := by
    have hratio : (force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * force.positive.controls.k δ ^
          force.positive.controls.b) / cuspProfileAction geo.unstable δ < η := by
      simpa [one_mul] using hforceRatio
    have hsum : force.positive.controls.k δ +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * force.positive.controls.k δ ^
          force.positive.controls.b < η * cuspProfileAction geo.unstable δ :=
      (div_lt_iff₀ hAction).1 hratio
    have h0Ico : (0 : ℝ) ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have hδIco : δ ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨hδ.1.le, lt_of_lt_of_le
        (lt_of_lt_of_le hδ.2 (min_le_right δKsrc δforce)) hδforcele⟩
    have hkδnonneg : 0 ≤ force.positive.controls.k δ := by
      have hmono := force.positive.controls.k_monotone h0Ico hδIco hδ.1.le
      simpa [force.positive.controls.k_zero] using hmono
    have hIntnonneg : 0 ≤ ∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume := by
      apply setIntegral_nonneg measurableSet_Ioc
      intro t ht
      exact force.positive.controls.F_nonneg t
        ⟨le_of_lt ht.1, lt_of_le_of_lt ht.2
          (lt_of_lt_of_le (lt_of_lt_of_le hδ.2 (min_le_right δKsrc δforce)) hδforcele)⟩
    have hRpow : 0 ≤ force.positive.controls.k δ ^ force.positive.controls.b := by positivity
    have hcoefK : K ≤ M := le_max_left _ _
    have hcoefI : 1 ≤ M := le_trans (le_max_left 1 (Cexit * K ^ force.positive.controls.b))
      (le_max_right K (max 1 (Cexit * K ^ force.positive.controls.b)))
    have hcoefR : Cexit * K ^ force.positive.controls.b ≤ M :=
      le_trans (le_max_right 1 (Cexit * K ^ force.positive.controls.b))
        (le_max_right K (max 1 (Cexit * K ^ force.positive.controls.b)))
    have hCR : 0 ≤ force.positive.controls.C_R := force.positive.controls.C_R_nonneg
    have hdelta : 0 ≤ δ := hδ.1.le
    have hmult := mul_lt_mul_of_pos_right hsum hMpos
    have hforcele : K * force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
            force.positive.controls.k δ ^ force.positive.controls.b ≤
        M * (force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * force.positive.controls.k δ ^
            force.positive.controls.b) := by
      have h1 : K * force.positive.controls.k δ ≤ M * force.positive.controls.k δ :=
        mul_le_mul_of_nonneg_right hcoefK hkδnonneg
      have h2 : (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) ≤
          M * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) := by
        calc
          _ = 1 * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) := by ring
          _ ≤ M * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) :=
            mul_le_mul_of_nonneg_right hcoefI hIntnonneg
      have h3 : Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          force.positive.controls.k δ ^ force.positive.controls.b ≤
          M * (force.positive.controls.C_R * δ * force.positive.controls.k δ ^
            force.positive.controls.b) := by
        calc
          _ = (Cexit * K ^ force.positive.controls.b) *
              (force.positive.controls.C_R * δ * force.positive.controls.k δ ^
                force.positive.controls.b) := by ring
          _ ≤ M * (force.positive.controls.C_R * δ * force.positive.controls.k δ ^
              force.positive.controls.b) :=
            mul_le_mul_of_nonneg_right hcoefR (mul_nonneg (mul_nonneg hCR hdelta) hRpow)
      calc
        _ = K * force.positive.controls.k δ +
              (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
              Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
                force.positive.controls.k δ ^ force.positive.controls.b := rfl
        _ ≤ M * force.positive.controls.k δ +
              M * (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
              M * (force.positive.controls.C_R * δ * force.positive.controls.k δ ^
                force.positive.controls.b) := by linarith
        _ = M * (force.positive.controls.k δ +
              (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
              force.positive.controls.C_R * δ * force.positive.controls.k δ ^
                force.positive.controls.b) := by ring
    calc
      _ ≤ M * (force.positive.controls.k δ +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * force.positive.controls.k δ ^
            force.positive.controls.b) := hforcele
      _ < M * (η * cuspProfileAction geo.unstable δ) := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmult
      _ = c₂ * γ * cuspProfileAction geo.unstable δ / 8 := by
        dsimp [η]
        field_simp [ne_of_gt hMpos]
  have hεerrorSmall : ∃ εsmall, 0 < εsmall ∧ ∀ ε ∈ Ioo 0 εsmall,
      K * ε + Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
        ε ^ force.positive.controls.b < c₂ * γ * cuspProfileAction geo.unstable δ / 4 := by
    let D := Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have hKpow : 0 ≤ K ^ force.positive.controls.b :=
      Real.rpow_nonneg hKpos.le _
    have hD : 0 ≤ D := by
      dsimp [D]
      exact mul_nonneg (mul_nonneg (mul_nonneg hCexit.le force.positive.controls.C_R_nonneg)
        hKpow) hδ.1.le
    have hid : Filter.Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      Filter.tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Filter.Tendsto (fun ε : ℝ => ε ^ force.positive.controls.b)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hpow' := (Real.continuousAt_rpow_const 0 force.positive.controls.b
        (Or.inr force.positive.controls.b_pos.le)).tendsto.comp hid
      have heq : (fun ε : ℝ => ε ^ force.positive.controls.b) =
          (fun x : ℝ => x ^ force.positive.controls.b) ∘ fun ε => ε := by
        funext ε
        rfl
      rw [heq]
      simpa [Real.zero_rpow (ne_of_gt force.positive.controls.b_pos)] using hpow'
    have herr : Filter.Tendsto (fun ε : ℝ => K * ε + D * ε ^ force.positive.controls.b)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hKconst : Filter.Tendsto (fun _ : ℝ => K)
          (nhdsWithin 0 (Ioi 0)) (nhds K) := tendsto_const_nhds
      have hDconst : Filter.Tendsto (fun _ : ℝ => D)
          (nhdsWithin 0 (Ioi 0)) (nhds D) := tendsto_const_nhds
      have hlin := hKconst.mul hid
      have hnonlin := hDconst.mul hpow
      simpa using hlin.add hnonlin
    have hevent : {ε : ℝ | K * ε + D * ε ^ force.positive.controls.b <
        c₂ * γ * cuspProfileAction geo.unstable δ / 4} ∈ nhdsWithin 0 (Ioi 0) :=
      herr.eventually (Iio_mem_nhds (by positivity))
    rcases mem_nhdsWithin.1 hevent with ⟨s, hsopen, hs0, hssub⟩
    obtain ⟨εsmall, hεsmallpos, hball⟩ := Metric.isOpen_iff.mp hsopen 0 hs0
    refine ⟨εsmall, hεsmallpos, ?_⟩
    intro ε hε
    have hεball : ε ∈ Metric.ball (0 : ℝ) εsmall := by
      rw [Metric.mem_ball, dist_zero_right]
      simpa [Real.norm_eq_abs, abs_of_pos hε.1] using hε.2
    have hsmall := hssub ⟨hball hεball, hε.1⟩
    simpa [D] using hsmall
  rcases hεerrorSmall with ⟨εsmall, hεsmallpos, hεsmall⟩
  let εδ := min εδsrc εsmall
  have hεδpos : 0 < εδ := by dsimp [εδ]; exact lt_min hεδsrcpos hεsmallpos
  have hεδle : εδ ≤ geo.unstable δ := le_trans (min_le_left _ _) hεδsrcle
  have hKgeom : ∀ x ∈ Kδ,
      0 < (WithLp.ofLp (geo.chart x.q)).1 ∧
      (WithLp.ofLp (geo.chart x.q)).1 < geo.radius ∧
      (WithLp.ofLp (geo.chart x.q)).2 ∈ geo.transverseDomain ∧
      x.q ∉ closure geo.separatingDomain ∧
      ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
    intro x hx
    rcases hKsource x hx with ⟨h1, h2, h3, h4, h5, _⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  let levelδ := (max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) + geo.height) / 2
  have hmaxlevel : max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) < levelδ := by
    have hg : max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) < geo.height := by
      apply max_lt hlam
      linarith [hgap]
    dsimp [levelδ]
    linarith
  have hlevelheight : levelδ < geo.height := by
    have hg : max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) < geo.height := by
      apply max_lt hlam
      linarith [hgap]
    dsimp [levelδ]
    linarith
  have hIsLevel : GKEK.IsLevel U qa qb levelδ := by
    rw [GKEK.IsLevel]
    constructor
    · have hlow : max (U qa) (U qb) < lam := hlevel.1
      exact lt_of_lt_of_le hlow (le_trans (le_max_left _ _) hmaxlevel.le)
    · rw [hSaddle.1]
      exact hlevelheight
  have hKbelow : ∀ x ∈ Kδ, ham U x < levelδ := by
    intro x hx
    have := (hKgeom x hx).2.2.2.2
    exact lt_of_le_of_lt this (lt_of_le_of_lt (le_max_right _ _) hmaxlevel)
  have hlevels0 : max (H (Phase.mk qa 0)) (H (Phase.mk qb 0)) < levelδ := by
    change max (ham U (Phase.mk qa 0)) (ham U (Phase.mk qb 0)) < levelδ
    rw [hHamA, hHamB]
    exact hIsLevel.1
  have hlevelSep : levelδ < GKEK.Internal.Wells.phaseCommunicationHeight H
      (Phase.mk qa 0) (Phase.mk qb 0) := by
    rw [hHheight]
    exact hlevelheight
  have hsepdata := hseparator levelδ hlevels0 hlevelSep
  dsimp only at hsepdata
  rcases hsepdata with ⟨hKaCompact, hKbCompact, hKaConnected, hKbConnected, hqaKa,
    hqbKb, hKaKbDisjoint, hKaKbUnion, csep, hcsep1, hcsep2, ρsep, hρsep,
    hseparation, lift, hliftSmooth, hliftCompact, hliftRange, hliftKa, hliftKb,
    Klift, hKliftCompact, hKliftHigh, hKliftDeriv, _⟩
  let Wa : Set (Phase d) := connectedComponentIn {x | ham U x < levelδ} (Phase.mk qa 0)
  let Wb : Set (Phase d) := connectedComponentIn {x | ham U x < levelδ} (Phase.mk qb 0)
  have hsublevelOpen : IsOpen {x : Phase d | ham U x < levelδ} := isOpen_lt hhamCont continuous_const
  have hWaOpen : IsOpen Wa := by dsimp [Wa]; exact hsublevelOpen.connectedComponentIn
  have hWbOpen : IsOpen Wb := by dsimp [Wb]; exact hsublevelOpen.connectedComponentIn
  have hAinWa : A ⊆ Wa := by
    have hcomp : connectedComponentIn {x : Phase d | ham U x ≤ lam} (Phase.mk qa 0) ⊆ Wa := by
      dsimp [Wa]
      apply connectedComponentIn_mono
      intro x hx
      exact lt_of_le_of_lt hx (lt_of_le_of_lt (le_max_left _ _) hmaxlevel)
    intro x hx
    exact hcomp (hA.2 hx)
  have hBinWb : B ⊆ Wb := by
    have hcomp : connectedComponentIn {x : Phase d | ham U x ≤ lam} (Phase.mk qb 0) ⊆ Wb := by
      dsimp [Wb]
      apply connectedComponentIn_mono
      intro x hx
      exact lt_of_le_of_lt hx (lt_of_le_of_lt (le_max_left _ _) hmaxlevel)
    intro x hx
    exact hcomp (hB.2 hx)
  have hKintoWb : Kδ ⊆ Wb := by
    intro x hx
    have hxlevel : ham U x < levelδ := hKbelow x hx
    have hside := hSaddle.2.1 levelδ (le_of_lt hlevelheight) x hxlevel
    have hself : x ∈ connectedComponentIn {y : Phase d | ham U y < levelδ} x :=
      mem_connectedComponentIn hxlevel
    rcases hside with hleft | hright
    · have hxsep : x.q ∈ geo.separatingDomain := hleft.1 hself
      exfalso
      exact (hKgeom x hx).2.2.2.1 (subset_closure hxsep)
    · have heq : connectedComponentIn {y : Phase d | ham U y < levelδ} x = Wb := by
        dsimp [Wb]
        exact connectedComponentIn_eq hright.2
      rw [← heq]
      exact hself
  rcases hA.1 with ⟨θA, rA, hθA, hrA, hAshape⟩
  rcases hB.1 with ⟨θB, rB, hθB, hrB, hBshape⟩
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAshape]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBshape]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  have hAclosed : IsClosed A := by
    obtain ⟨Ω, _, hΩA⟩ := hAclosure
    rw [hΩA]
    exact isClosed_closure
  have hBclosed : IsClosed B := by
    obtain ⟨Ω, _, hΩB⟩ := hBclosure
    rw [hΩB]
    exact isClosed_closure
  have hAbounded : Bornology.IsBounded A := by
    obtain ⟨Ω, hΩ, hΩA⟩ := hAclosure
    rw [hΩA]
    exact hΩ.1.closure
  have hBbounded : Bornology.IsBounded B := by
    obtain ⟨Ω, hΩ, hΩB⟩ := hBclosure
    rw [hΩB]
    exact hΩ.1.closure
  have hAcompact : IsCompact A := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hAclosed, hAbounded⟩
  have hBcompact : IsCompact B := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hBclosed, hBbounded⟩
  obtain ⟨ra, hra, hAball⟩ := cuspExitPositiveTiltedBall qa θA rA hrA
  obtain ⟨rb, hrb, hBball⟩ := cuspExitPositiveTiltedBall qb θB rB hrB
  have hA_ball : Metric.ball (Phase.mk qa 0) ra ⊆ A := fun x hx => by rw [hAshape]; exact hAball hx
  have hB_ball : Metric.ball (Phase.mk qb 0) rb ⊆ B := fun x hx => by rw [hBshape]; exact hBball hx
  have hqaA : Phase.mk qa 0 ∈ A := hA_ball (Metric.mem_ball_self hra)
  have hqbB : Phase.mk qb 0 ∈ B := hB_ball (Metric.mem_ball_self hrb)
  let hA' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨A, hAclosure⟩
  let hB' : {D : Set (Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} :=
    ⟨B, hBclosure⟩
  have hAB' : Disjoint hA'.1 hB'.1 := by simpa [hA', hB'] using hAB
  obtain ⟨Va, Vta, hVaOpen, hVtaOpen, hVaBound, hVtaBound, hAVa, hAVta,
    hclVaVta, hclVtaWa, hclVtaCompact⟩ :=
    cuspExitNestedNeighborhood hAcompact hWaOpen hAinWa
  have hBunionCompact : IsCompact (B ∪ Kδ) := hBcompact.union hKcompact
  have hBunionWb : B ∪ Kδ ⊆ Wb := by
    rintro x (hx | hx)
    · exact hBinWb hx
    · exact hKintoWb hx
  obtain ⟨Vb, Vtb, hVbOpen, hVtbOpen, hVbBound, hVtbBound,
    hBunionVb, hBunionVtb, hclVbVtb, hclVtbWb, hclVtbCompact⟩ :=
    cuspExitNestedNeighborhood hBunionCompact hWbOpen hBunionWb
  have hAVta' : A ⊆ Vta := hAVta
  have hBVtb : B ⊆ Vtb := fun x hx => hBunionVtb (Or.inl hx)
  have hKVb : Kδ ⊆ Vb := fun x hx => hBunionVb (Or.inr hx)
  have hVtaBelow : ∀ x ∈ Vta, ham U x < levelδ := by
    intro x hx
    have hxWa : x ∈ Wa := hclVtaWa (subset_closure hx)
    exact connectedComponentIn_subset _ _ hxWa
  have hVtbBelow : ∀ x ∈ Vtb, ham U x < levelδ := by
    intro x hx
    have hxWb : x ∈ Wb := hclVtbWb (subset_closure hx)
    exact connectedComponentIn_subset _ _ hxWb
  have hVtaNonempty : Vta.Nonempty := ⟨Phase.mk qa 0, hAVta hqaA⟩
  have hVtbNonempty : Vtb.Nonempty := ⟨Phase.mk qb 0, hBVtb hqbB⟩
  have hclVtaNonempty : (closure Vta).Nonempty := hVtaNonempty.mono subset_closure
  have hclVtbNonempty : (closure Vtb).Nonempty := hVtbNonempty.mono subset_closure
  have hHamContMap : Continuous (ham U) := hhamCont
  have hVtaSupClosure : sSup (ham U '' closure Vta) < levelδ :=
    (hclVtaCompact.sSup_lt_iff_of_continuous hclVtaNonempty
      hHamContMap.continuousOn levelδ).2 (by
        intro x hx
        exact connectedComponentIn_subset _ _ (hclVtaWa hx))
  have hVtbSupClosure : sSup (ham U '' closure Vtb) < levelδ :=
    (hclVtbCompact.sSup_lt_iff_of_continuous hclVtbNonempty
      hHamContMap.continuousOn levelδ).2 (by
        intro x hx
        exact connectedComponentIn_subset _ _ (hclVtbWb hx))
  have hVtaSupBound : BddAbove (ham U '' closure Vta) :=
    hclVtaCompact.bddAbove_image hHamContMap.continuousOn
  have hVtbSupBound : BddAbove (ham U '' closure Vtb) :=
    hclVtbCompact.bddAbove_image hHamContMap.continuousOn
  have hVtaSupLe : sSup (ham U '' Vta) ≤ sSup (ham U '' closure Vta) := by
    apply csSup_le (hVtaNonempty.image (ham U))
    rintro y ⟨x, hx, rfl⟩
    exact le_csSup hVtaSupBound (mem_image_of_mem (ham U) (subset_closure hx))
  have hVtbSupLe : sSup (ham U '' Vtb) ≤ sSup (ham U '' closure Vtb) := by
    apply csSup_le (hVtbNonempty.image (ham U))
    rintro y ⟨x, hx, rfl⟩
    exact le_csSup hVtbSupBound (mem_image_of_mem (ham U) (subset_closure hx))
  let lam₀ := max (sSup (ham U '' Vta)) (sSup (ham U '' Vtb))
  have hlam₀eq : lam₀ = max (sSup (ham U '' Vta)) (sSup (ham U '' Vtb)) := rfl
  have hlam₀ : lam₀ < levelδ := by
    dsimp [lam₀]
    apply max_lt
    · exact hVtaSupLe.trans_lt hVtaSupClosure
    · exact hVtbSupLe.trans_lt hVtbSupClosure
  have hAwell : hA'.1 ⊆ GKEK.well U levelδ (Phase.mk qa 0) := by
    intro x hx
    have hxA := hA.2 hx
    dsimp [GKEK.well] at hxA ⊢
    have hsub : {x : Phase d | ham U x ≤ lam} ⊆ {x : Phase d | ham U x ≤ levelδ} := by
      intro y hy
      exact le_of_lt (lt_of_le_of_lt hy (lt_of_le_of_lt (le_max_left _ _) hmaxlevel))
    have hcomp : connectedComponentIn {x : Phase d | ham U x ≤ lam} (Phase.mk qa 0) ⊆
        connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qa 0) := by
      apply connectedComponentIn_mono
      exact hsub
    exact hcomp hxA
  have hBwell : hB'.1 ⊆ GKEK.well U levelδ (Phase.mk qb 0) := by
    intro x hx
    have hxB := hB.2 hx
    dsimp [GKEK.well] at hxB ⊢
    have hsub : {x : Phase d | ham U x ≤ lam} ⊆ {x : Phase d | ham U x ≤ levelδ} := by
      intro y hy
      exact le_of_lt (lt_of_le_of_lt hy (lt_of_le_of_lt (le_max_left _ _) hmaxlevel))
    have hcomp : connectedComponentIn {x : Phase d | ham U x ≤ lam} (Phase.mk qb 0) ⊆
        connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qb 0) := by
      apply connectedComponentIn_mono
      exact hsub
    exact hcomp hxB
  have hWaToKa : Wa ⊆ connectedComponentIn
      {x : Phase d | ham U x ≤ levelδ} (Phase.mk qa 0) := by
    apply connectedComponentIn_mono
    intro x hx
    change ham U x < levelδ at hx
    exact le_of_lt hx
  have hWbToKb : Wb ⊆ connectedComponentIn
      {x : Phase d | ham U x ≤ levelδ} (Phase.mk qb 0) := by
    apply connectedComponentIn_mono
    intro x hx
    change ham U x < levelδ at hx
    exact le_of_lt hx
  have hVtaLift : ∀ x ∈ Vta, lift x = 1 := by
    intro x hx
    apply hliftKa x
    exact hWaToKa (hclVtaWa (subset_closure hx))
  have hVtbLift : ∀ x ∈ Vtb, lift x = 0 := by
    intro x hx
    apply hliftKb x
    exact hWbToKb (hclVtbWb (subset_closure hx))
  let cFlat := (levelδ - lam₀) / 4
  have hcFlat : 0 < cFlat := by dsimp [cFlat]; linarith
  have hcFlatSmall : cFlat < (levelδ - lam₀) / 2 := by dsimp [cFlat]; linarith
  obtain ⟨Cc, hCc, εc, hεcpos, hεcle, hFlat⟩ :=
    GKEK.Internal.Wells.flatness_theorem U hstand.lip hstand.nonneg hUconf qa qb hstand γ
      levelδ lam₀ hγ ⟨hIsLevel.1, hIsLevel.2⟩ hA' hB' hAB' ra rb hra hrb hA_ball hB_ball
      hAwell hBwell lift hliftSmooth hliftCompact hliftRange hliftKa hliftKb Klift
      hKliftCompact hKliftHigh hKliftDeriv Va Vb Vta Vtb
      ⟨hVaOpen, hVaBound, hclVaVta⟩ ⟨hVbOpen, hVbBound, hclVbVtb⟩
      ⟨hVtaOpen, hVtaBound⟩ ⟨hVtbOpen, hVtbBound⟩ hAVta' hBVtb hVtaLift
      hVtbLift ⟨hlam₀eq, hlam₀⟩ cFlat hcFlat hcFlatSmall
  have hFlatForward : ∀ ε, 0 < ε → ε < εc →
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Va)) +
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Vb)) ≤
        Cc * Real.exp (-(((levelδ - lam₀) / 4) / ε)) := by
    intro ε hε hεc
    have h := (hFlat ε hε hεc).2
    simpa [cFlat, neg_div] using h
  let εδFinal := min εδ εc
  have hεδFinalpos : 0 < εδFinal := by
    dsimp [εδFinal]
    exact lt_min hεδpos hεcpos
  have hεδFinalle : εδFinal ≤ geo.unstable δ := le_trans (min_le_left _ _) hεδle
  have hεsource : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) →
      ε ∈ Ioo 0 (min ε₀ εδsrc) := by
    intro ε hε
    refine ⟨hε.1, ?_⟩
    apply lt_of_lt_of_le hε.2
    exact min_le_min le_rfl
      (le_trans (min_le_left εδ εc) (min_le_left εδsrc εsmall))
  have hεsmallFinal : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) → ε ∈ Ioo 0 εsmall := by
    intro ε hε
    refine ⟨hε.1, ?_⟩
    exact lt_of_lt_of_le hε.2
      (le_trans (min_le_right ε₀ εδFinal)
        (le_trans (min_le_left εδ εc) (min_le_right εδsrc εsmall)))
  have hεflatFinal : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) → ε < εc := by
    intro ε hε
    exact lt_of_lt_of_le hε.2
      (le_trans (min_le_right ε₀ εδFinal) (min_le_right εδ εc))
  have hεerrorFinal : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) →
      K * ε + Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
        ε ^ force.positive.controls.b < c₂ * γ * cuspProfileAction geo.unstable δ / 4 := by
    intro ε hε
    have hs := hεsmall ε (hεsmallFinal ε hε)
    simpa [mul_assoc, mul_comm, mul_left_comm] using hs
  have hsupForwardLower : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) →
      0 ≤ sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) := by
    intro ε hε
    have hrange := (hselectedFacts ε hε.1).2.1
    have hImageBound : BddAbove
        (Set.image (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) Kδ) := by
      refine ⟨1, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact (hrange x).2
    obtain ⟨x, hx⟩ := hKnonempty
    exact le_trans (hrange x).1
      (le_csSup hImageBound (mem_image_of_mem _ hx))
  have hsupForwardUpper : ∀ ε, ε ∈ Ioo 0 (min ε₀ εδFinal) →
      sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) ≤
        Cc * Real.exp (-(cFlat / ε)) := by
    intro ε hε
    have hfacts := hselectedFacts ε hε.1
    have hrange := hfacts.2.1
    have hflat := hFlatForward ε hε.1 (hεflatFinal ε hε)
    have hDevABounded : BddAbove (insert (0 : ℝ)
        (Set.image (fun x => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Vb)) := by
      refine ⟨1, ?_⟩
      rintro y (hy | hy)
      · simp [hy]
      · rcases hy with ⟨x, hx, rfl⟩
        change |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x| ≤ 1
        rw [abs_of_nonneg (hrange x).1]
        exact (hrange x).2
    have hDevANonneg : 0 ≤ sSup (insert (0 : ℝ)
        (Set.image (fun x => |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Va)) := by
      have hbdd : BddAbove (insert (0 : ℝ)
          (Set.image (fun x => |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Va)) := by
        refine ⟨1, ?_⟩
        rintro y (hy | hy)
        · simp [hy]
        · rcases hy with ⟨x, hx, rfl⟩
          have hxrange := hrange x
          change |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x| ≤ 1
          rw [abs_of_nonneg (sub_nonneg.mpr hxrange.2)]
          linarith [hxrange.1]
      exact le_csSup hbdd (Or.inl rfl)
    have hDevBLe : sSup (insert (0 : ℝ)
        (Set.image (fun x => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x|) Vb)) ≤
        Cc * Real.exp (-(cFlat / ε)) := by
      have hflat' := hflat
      simpa [cFlat] using (le_add_of_nonneg_left hDevANonneg).trans hflat'
    have hImageBound : BddAbove
        (Set.image (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) Kδ) := by
      refine ⟨1, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact (hrange x).2
    apply csSup_le (hKnonempty.image (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B))
    rintro y ⟨x, hx, rfl⟩
    have hxrange := hrange x
    have hfx : |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x| =
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x := abs_of_nonneg hxrange.1
    have hmem : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈
        insert (0 : ℝ) (Set.image
          (fun z => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A B z|) Vb) := by
      right
      exact ⟨x, hKVb hx, hfx⟩
    exact le_csSup hDevABounded hmem |>.trans hDevBLe
  have hsourceFilter : nhdsWithin (0 : ℝ) (Ioo 0 (min ε₀ εδFinal)) ≤
      nhdsWithin 0 (Ioi 0) := nhdsWithin_mono 0 Ioo_subset_Ioi_self
  have hscale : Filter.Tendsto (fun ε : ℝ => cFlat / ε)
      (nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal))) atTop := by
    have hinv := tendsto_inv_nhdsGT_zero.mono_left hsourceFilter
    simpa [div_eq_mul_inv] using hinv.const_mul_atTop hcFlat
  have hexp : Filter.Tendsto (fun ε : ℝ => Real.exp (-(cFlat / ε)))
      (nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal))) (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
  have hupperLimit : Filter.Tendsto (fun ε : ℝ => Cc * Real.exp (-(cFlat / ε)))
      (nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal))) (nhds 0) := by
    have hC : Filter.Tendsto (fun _ : ℝ => Cc)
        (nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal))) (nhds Cc) := tendsto_const_nhds
    simpa using hC.mul hexp
  have hsourceEventually : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal)),
      ε ∈ Ioo 0 (min ε₀ εδFinal) := self_mem_nhdsWithin
  have hsupTendsto : Filter.Tendsto
      (fun ε => sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ))
      (nhdsWithin 0 (Ioo 0 (min ε₀ εδFinal))) (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupperLimit
      (hsourceEventually.mono fun ε hε => hsupForwardLower ε hε)
      (hsourceEventually.mono fun ε hε => hsupForwardUpper ε hε)
  refine ⟨εδFinal, Kδ, levelδ, hεδFinalpos, hεδFinalle, hKcompact, hKnonempty,
    hKdisjoint, hKgeom, hmaxlevel, hlevelheight, hIsLevel, hKbelow, ?_, ?_⟩
  · refine ⟨hKintoWb, ?_⟩
    refine ⟨Va, Vta, Vb, Vtb, hVaOpen, hVtaOpen, hVbOpen, hVtbOpen,
      hVaBound, hVtaBound, hVbBound, hVtbBound, hAVta', hBVtb, hKVb,
      hclVaVta, hclVbVtb, hclVtaWa, hclVtbWb, hVtaBelow, hVtbBelow,
      lam₀, hlam₀eq, hlam₀, lift, hliftSmooth, hliftCompact, hliftRange,
      hVtaLift, hVtbLift, hliftKa, hliftKb, Klift, hKliftCompact, hKliftHigh,
      hKliftDeriv, ?_⟩
    refine ⟨?_, hsupTendsto⟩
    intro ε hε
    have hεsrc := hεsource ε hε
    rcases hExitEps ε hεsrc with ⟨hθ, _hEbar, hFaceCompact, hFaceNonempty,
      hFaceSubset, hFacePoint⟩
    refine ⟨hθ, hFaceCompact, hFaceNonempty, hFaceSubset, ?_⟩
    intro x hx
    rcases hFacePoint x hx with ⟨hq1, hq2, hq3, hq4, hpLower, hpError,
      hQ, hHamiltonianEq, hHamiltonianUpper⟩
    have herror := hforceError
    have hεerror := hεerrorFinal ε hε
    have htotalError : K * (ε + force.positive.controls.k δ) +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          (ε ^ force.positive.controls.b + force.positive.controls.k δ ^
            force.positive.controls.b) ≤ c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
      have hstrict : K * (ε + force.positive.controls.k δ) +
          (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
            (ε ^ force.positive.controls.b + force.positive.controls.k δ ^
              force.positive.controls.b) < c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
        calc
          _ = (K * force.positive.controls.k δ +
                (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
                Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
                  force.positive.controls.k δ ^ force.positive.controls.b) +
                (K * ε + Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b *
                  δ * ε ^ force.positive.controls.b) := by ring
          _ < c₂ * γ * cuspProfileAction geo.unstable δ / 8 +
                c₂ * γ * cuspProfileAction geo.unstable δ / 4 := add_lt_add herror hεerror
          _ < c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by linarith [hgap]
      exact hstrict.le
    have htotalUpper : (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ +
        K * (ε + force.positive.controls.k δ) +
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        Cexit * force.positive.controls.C_R * K ^ force.positive.controls.b * δ *
          (ε ^ force.positive.controls.b + force.positive.controls.k δ ^
            force.positive.controls.b)) ≤
        geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2 := by
      linarith [htotalError]
    refine ⟨hq1, hq2, hq3, hq4, hpLower, hpError, hQ, hHamiltonianEq, ?_⟩
    exact le_trans hHamiltonianUpper htotalUpper
  · intro ε hε
    exact hselectedFacts ε hε.1

end GKEK.Internal.Cusp
