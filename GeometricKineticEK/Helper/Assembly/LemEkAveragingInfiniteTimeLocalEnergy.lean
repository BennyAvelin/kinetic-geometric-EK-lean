/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingInfiniteTimeContinuity
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingStationaryHarnackClass
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingUniformLocalBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.LocalWeakGradientLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseTestMomentumPartial
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.WeakGradientCompatibility

/-! # Local momentum energy of the killed occupation, passed to the infinite-time limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Assembly

/-! ### Cutoffs and the adjoint of a cutoff -/

/-- A smooth cutoff equal to one on a compact set `K` inside an open set `D`. -/
private theorem ile_cutoff {d : ℕ} (D K : Set (GKEK.Phase d)) (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ χ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest χ ∧ tsupport χ ⊆ D ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hD hKD
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (Metric.isOpen_thickening (δ := δ) (E := K)) hK.isClosed
    (Metric.self_subset_thickening hδ K)
  have hsuppSub : Function.support χ ⊆ Metric.cthickening δ K := by
    rw [hsupp]
    exact Metric.thickening_subset_cthickening δ K
  have hcs : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact
      (hK.cthickening : IsCompact (Metric.cthickening δ K)) hsuppSub
  refine ⟨χ, ⟨hχ, hcs⟩, ?_, fun x => ⟨(hrange ⟨x, rfl⟩).1, (hrange ⟨x, rfl⟩).2⟩,
    fun x hx => (hone x).1 hx⟩
  exact (closure_minimal hsuppSub Metric.isClosed_cthickening).trans hsub

/-- The gradient of a locally Lipschitz potential is bounded along a compact set of phase points. -/
private theorem ile_gradient_bound {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image (by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    fun_prop)
  obtain ⟨δ, hδ, -⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) := hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

/-- The Lebesgue adjoint of a phase test vanishes off the support of the test and is bounded. -/
private theorem ile_adjoint_bound {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε : ℝ) (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ x,
      |GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x| ≤ Λ ∧
        (x ∉ tsupport χ → GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x = 0) := by
  obtain ⟨⟨hQc, hQs⟩, ⟨hPc, hPs⟩, ⟨hDc, hDs⟩⟩ :=
    GKEK.Internal.Cauchy.kineticCauchyPhaseDifferentialData χ hχ
  have hS : IsCompact (tsupport χ) := hχ.2
  obtain ⟨CQ, hCQ⟩ := hS.exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨CP, hCP⟩ := hS.exists_bound_of_continuousOn hPc.continuousOn
  obtain ⟨CD, hCD⟩ := hS.exists_bound_of_continuousOn hDc.continuousOn
  obtain ⟨Cχ, hCχ⟩ := hS.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  obtain ⟨L, hL0, hL⟩ := ile_gradient_bound U hLip hS
  have hpc : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    refine continuous_norm.comp ?_
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    fun_prop
  obtain ⟨Rp, hRp⟩ := hS.exists_bound_of_continuousOn hpc.continuousOn
  let Q' := max CQ 0
  let P' := max CP 0
  let D' := max CD 0
  let X' := max Cχ 0
  let R' := max Rp 0
  refine ⟨R' * Q' + (L + |γ| * R') * P' + |γ| * d * X' + |γ| * |ε| * D', ?_, ?_⟩
  · positivity
  intro x
  have hform : GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x =
      -inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x)) +
        inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x)) +
        γ * (d : ℝ) * χ x + γ * ε * GKEK.lapP (fun z => χ z.2) (0, x) := rfl
  by_cases hx : x ∈ tsupport χ
  · refine ⟨?_, fun h => (h hx).elim⟩
    rw [hform]
    have h1 : ‖x.p‖ ≤ R' := (le_of_eq_of_le (norm_norm _).symm (hRp x hx)).trans (le_max_left _ _)
    have h2 : ‖GKEK.gradQ (fun z => χ z.2) (0, x)‖ ≤ Q' := (hCQ x hx).trans (le_max_left _ _)
    have h3 : ‖GKEK.gradP (fun z => χ z.2) (0, x)‖ ≤ P' := (hCP x hx).trans (le_max_left _ _)
    have h4 : |GKEK.lapP (fun z => χ z.2) (0, x)| ≤ D' := by
      rw [← Real.norm_eq_abs]; exact (hCD x hx).trans (le_max_left _ _)
    have h5 : |χ x| ≤ X' := by
      rw [← Real.norm_eq_abs]; exact (hCχ x hx).trans (le_max_left _ _)
    have h6 : ‖gradient U x.q + γ • x.p‖ ≤ L + |γ| * R' := by
      calc ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
        _ ≤ L + |γ| * R' := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (hL x hx) (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    have t1 : |inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x))| ≤ R' * Q' :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (le_max_right _ _))
    have t2 : |inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x))| ≤
        (L + |γ| * R') * P' :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul h6 h3 (norm_nonneg _) (by positivity))
    have t3 : |γ * (d : ℝ) * χ x| ≤ |γ| * d * X' := by
      rw [abs_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    have t4 : |γ * ε * GKEK.lapP (fun z => χ z.2) (0, x)| ≤ |γ| * |ε| * D' := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    calc _ ≤ |-inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x)) +
          inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x)) +
          γ * (d : ℝ) * χ x| + |γ * ε * GKEK.lapP (fun z => χ z.2) (0, x)| := abs_add_le _ _
      _ ≤ (|-inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x)) +
          inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x))| +
          |γ * (d : ℝ) * χ x|) + |γ * ε * GKEK.lapP (fun z => χ z.2) (0, x)| := by
        gcongr; exact abs_add_le _ _
      _ ≤ ((|inner ℝ x.p (GKEK.gradQ (fun z => χ z.2) (0, x))| +
          |inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => χ z.2) (0, x))|) +
          |γ * (d : ℝ) * χ x|) + |γ * ε * GKEK.lapP (fun z => χ z.2) (0, x)| := by
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
      _ ≤ _ := by linarith
  · refine ⟨?_, fun _ => ?_⟩
    · have h0 : GKEK.phaseLebesgueAdjointFor .forward U γ ε χ x = 0 := by
        rw [hform]
        have hq : GKEK.gradQ (fun z => χ z.2) (0, x) = 0 :=
          Function.notMem_support.mp (fun h => hx (hQs h))
        have hp : GKEK.gradP (fun z => χ z.2) (0, x) = 0 :=
          Function.notMem_support.mp (fun h => hx (hPs h))
        have hl : GKEK.lapP (fun z => χ z.2) (0, x) = 0 :=
          Function.notMem_support.mp (fun h => hx (hDs h))
        have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [hq, hp, hl, hc]
      rw [h0]
      simp only [abs_zero]
      positivity
    · rw [hform]
      have hq : GKEK.gradQ (fun z => χ z.2) (0, x) = 0 :=
        Function.notMem_support.mp (fun h => hx (hQs h))
      have hp : GKEK.gradP (fun z => χ z.2) (0, x) = 0 :=
        Function.notMem_support.mp (fun h => hx (hPs h))
      have hl : GKEK.lapP (fun z => χ z.2) (0, x) = 0 :=
        Function.notMem_support.mp (fun h => hx (hDs h))
      have hc : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hq, hp, hl, hc]

/-! ### Facts copied from `LemEkAveragingInfiniteTimeContinuity.lean`

The following private lemmas are copied (same author, same licence) from
`GeometricKineticEK/Helper/Assembly/LemEkAveragingInfiniteTimeContinuity.lean`, where they are
private: the phase reflection, coordinate continuity, closedness of a terminal, the auxiliary
starting terminal at `qa`, the pointwise range `0 ≤ w_ε(T) ≤ 1`, and the compact bound obtained
from `uniformLocalBounds`. -/

private theorem ilePhaseReflect {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
      (GKEK.Phase.mk (-x.q) x.p).p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, neg_neg]

private theorem ileCoordContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) ∧ Continuous (fun x : GKEK.Phase d => x.p) :=
  ⟨continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _),
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)⟩

private theorem ileHamContinuous {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : Continuous U) :
    Continuous (GKEK.ham U) := by
  obtain ⟨hq, hp⟩ := ileCoordContinuous (d := d)
  unfold GKEK.ham
  exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)

/-- A terminal is closed. -/
private theorem ileTerminal_isClosed {d : ℕ} {U : GKEK.Pos d → ℝ} {lam : ℝ} {q₀ : GKEK.Pos d}
    {B : Set (GKEK.Phase d)} (hB : GKEK.IsTerminal U lam q₀ B) : IsClosed B := by
  obtain ⟨⟨θ, r, -, -, rfl⟩, -⟩ := hB
  obtain ⟨hq, hp⟩ := ileCoordContinuous (d := d)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q₀) := hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q₀)) :=
    hp.add (hq'.const_smul θ)
  have hc : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2) :=
    ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hc continuous_const

/-- An auxiliary starting terminal at `qa` for the level `lam`: the tilt-one ellipsoid of a small
radius lies in the connected ball inside the strict sublevel set. -/
private theorem ileAuxTerminal {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) :
    ∃ A : Set (GKEK.Phase d), GKEK.IsTerminal U lam qa A := by
  have hham := ileHamContinuous hU.lip.continuous
  have hhamP : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.ham U (WithLp.toLp 2 z)) := hham.comp (WithLp.prod_continuous_toLp 2 _ _)
  have h0 : GKEK.ham U (WithLp.toLp 2 (qa, (0 : GKEK.Pos d))) < lam := by
    have : GKEK.ham U (WithLp.toLp 2 (qa, (0 : GKEK.Pos d))) = U qa := by
      simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p]
    rw [this]
    exact lt_of_le_of_lt (le_max_left _ _) hlevel.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hhamP continuous_const)
    (qa, (0 : GKEK.Pos d)) h0
  refine ⟨GKEK.tiltedEllipsoid qa 1 (δ / 4), ⟨1, δ / 4, one_pos, by positivity, rfl⟩, ?_⟩
  have hpre : IsPreconnected (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ :
      Set (GKEK.Phase d)) :=
    ((convex_ball _ _).isPreconnected).image _ (WithLp.prod_continuous_toLp 2 _ _).continuousOn
  have hmem : (GKEK.Phase.mk qa 0) ∈ (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ :
      Set (GKEK.Phase d)) :=
    ⟨(qa, 0), Metric.mem_ball_self hδ, rfl⟩
  have hsub : (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ : Set (GKEK.Phase d)) ⊆
      GKEK.well U lam (GKEK.Phase.mk qa 0) :=
    hpre.subset_connectedComponentIn hmem (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hball hz).le)
  intro x hx
  apply hsub
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, one_smul] at hx
  refine ⟨WithLp.ofLp x, ?_, by simp⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
  have ha := norm_nonneg (x.q - qa)
  have hb := norm_nonneg (x.p + (x.q - qa))
  have hnorm : ‖x.p‖ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := by
    calc ‖x.p‖ = ‖(x.p + (x.q - qa)) - (x.q - qa)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := norm_sub_le _ _
  have h1 : ‖x.q - qa‖ ≤ δ / 4 := by nlinarith
  have h2 : ‖x.p + (x.q - qa)‖ ≤ δ / 4 := by nlinarith
  exact max_lt (by change ‖x.q - qa‖ < δ; linarith) (by change ‖x.p‖ < δ; linarith)

/-- The selected survival function takes values in `[0,1]` at every phase point and positive
time, by the pointwise source range of `stationaryHarnackClass` at the reflected point. -/
private theorem ileRange {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ T > 0, ∀ x, 0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε T x ∧
      GKEK.Internal.Assembly.selectedKilledEvolution w ε T x ≤ 1 := by
  intro T hT x
  have hClass := GKEK.Internal.Assembly.stationaryHarnackClass U qa qb hU γ ε hγ hε lam
    hlevel B hB w hw
  rcases hClass with ⟨_, hClass⟩
  rcases hClass T hT with ⟨_, _, _, hrange, _⟩
  have h := hrange (0, GKEK.Phase.mk (-x.q) x.p)
  change 0 ≤ 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T
      (GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q) (GKEK.Phase.mk (-x.q) x.p).p) ∧ _ at h
  rw [ilePhaseReflect] at h
  constructor <;> linarith [h.1, h.2]


/-- Compact exterior bounds for the finite-time occupation, from `uniformLocalBounds` applied
at the auxiliary starting terminal. -/
private theorem ileCompactBound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C, ∀ T ≥ (0 : ℝ), ∀ x ∈ K,
      GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T x ≤ C := by
  obtain ⟨A, hA⟩ := ileAuxTerminal U qa qb hU lam hlevel
  have h := GKEK.Internal.Assembly.uniformLocalBounds U qa qb hU γ ε hγ hε lam hlevel A B hA hB
    w hw
  dsimp only at h
  obtain ⟨ηA, ηB, -, -, -, z₀, -, -, -, -, hK⟩ := h
  intro K hK' hKB
  obtain ⟨C, -, hC⟩ := hK K hK' hKB
  exact ⟨C, hC⟩

/-! ### The localized quadratic energy identity -/

private theorem ile_setIntegral_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S D : Set α} {f : α → ℝ} (hSD : S ⊆ D) (hzero : ∀ x, x ∉ S → f x = 0) :
    ∫ x in D, f x ∂μ = ∫ x in S, f x ∂μ :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hzero x (fun h => hx (hSD h)))).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm

private theorem ile_integrableOn_mul_test {d : ℕ} {D : Set (GKEK.Phase d)} (hD : IsOpen D)
    {f : GKEK.Phase d → ℝ} (hf : LocallyIntegrableOn f D volume)
    {χ : GKEK.Phase d → ℝ} (hχ : GKEK.IsPhaseTest χ) (hχD : tsupport χ ⊆ D) :
    IntegrableOn (fun x => f x * χ x) D volume := by
  have hS : IsCompact (tsupport χ) := hχ.2
  have h1 : IntegrableOn f (tsupport χ) volume := hf.integrableOn_compact_subset hχD hS
  have h2 : IntegrableOn (fun x => f x * χ x) (tsupport χ) volume :=
    h1.mul_continuousOn hχ.1.continuous.continuousOn hS
  refine h2.of_forall_sdiff_eq_zero hD.measurableSet ?_
  intro x hx
  have : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx.2 h)
  simp [this]

/-- The localized energy inequality: the chain rule for `s ↦ s²` tested against a cutoff. -/
private theorem ile_energy {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (hχD : tsupport χ ⊆ D)
    (hχ01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
      GKEK.LocallyEssentiallyBoundedOn volume D u → GKEK.LocallyMemLpOn volume D r →
      GKEK.HasWeakMomentumGradientOn D u G →
      GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u r →
      (∀ x ∈ tsupport χ, 0 ≤ u x ∧ u x ≤ M) → (∀ x ∈ tsupport χ, |r x| ≤ 1) →
      (∫ x in D, ‖G x‖ ^ 2 * χ x ∂volume) ≤ C := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := ile_adjoint_bound U hLip γ ε χ hχ
  have hS : IsCompact (tsupport χ) := hχ.2
  refine ⟨((2 * M + M ^ 2 * Λ) * volume.real (tsupport χ)) / (2 * γ * ε), by positivity, ?_⟩
  intro u r G hub hr hG heq hu hr1
  let β : ℝ → ℝ := fun s => s ^ 2
  have hβ : ContDiff ℝ 2 β := contDiff_id.pow 2
  have hd1 : ∀ s, deriv β s = 2 * s := fun s => by simp [β]
  have hd2 : ∀ s, deriv (deriv β) s = 2 := by
    intro s
    have : deriv β = fun s => 2 * s := funext hd1
    rw [this]; simp
  have hUloc : LocallyLipschitzOn (GKEK.projQ D) U :=
    hLip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hpair : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      GKEK.OrdinaryPhaseTestPairing .forward D U γ ε u φ = ∫ x in D, r x * φ x ∂volume := by
    intro φ hφ hφD
    simpa [GKEK.OrdinaryPhaseTestPairing] using heq.2.2.2 φ hφ hφD
  have hchain := (GKEK.Internal.Cauchy.localChainRule U γ ε hγ hε .forward β hβ).2
    D hD hUloc u r G hub hr hG hpair
  have hrenorm := GKEK.Internal.Cauchy.local_chain_renormalized_locallyIntegrable
    (μ := volume) D hD u r G hub hr hG.2.2.2.1 β hβ
  have hid := hchain.1 χ hχ hχD
  have I1 := ile_integrableOn_mul_test hD hrenorm.2.1 hχ hχD
  have I2 := ile_integrableOn_mul_test hD hrenorm.2.2 hχ hχD
  set J : ℝ := ∫ x in D, ‖G x‖ ^ 2 * χ x ∂volume with hJ
  set S := tsupport χ with hSdef
  have hsplit : (∫ x in D, (deriv β (u x) * r x -
        γ * ε * deriv (deriv β) (u x) * ‖G x‖ ^ 2) * χ x) =
      (∫ x in D, (deriv β (u x) * r x) * χ x) -
        γ * ε * ∫ x in D, (deriv (deriv β) (u x) * ‖G x‖ ^ 2) * χ x := by
    rw [← integral_const_mul, ← integral_sub I1 (I2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have hb : (∫ x in D, (deriv (deriv β) (u x) * ‖G x‖ ^ 2) * χ x) = 2 * J := by
    rw [hJ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd2]; ring
  have hA : ‖∫ x in D, deriv β (u x) * r x * χ x‖ ≤ (2 * M) * volume.real S := by
    rw [ile_setIntegral_eq volume hχD (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; simp)]
    refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top (fun x hx => ?_)
    obtain ⟨hu0, huM⟩ := hu x hx
    have hr := hr1 x hx
    obtain ⟨hc0, hc1⟩ := hχ01 x
    rw [hd1, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu0,
      abs_of_nonneg hc0, abs_two]
    have : |r x| * χ x ≤ 1 := by nlinarith [abs_nonneg (r x)]
    nlinarith [mul_nonneg hu0 (abs_nonneg (r x)), mul_nonneg hu0 hc0]
  have hB : ‖GKEK.OrdinaryPhaseTestPairing .forward D U γ ε (fun x => β (u x)) χ‖ ≤
      (M ^ 2 * Λ) * volume.real S := by
    unfold GKEK.OrdinaryPhaseTestPairing
    rw [ile_setIntegral_eq volume hχD (fun x hx => by
      rw [(hΛ x).2 hx]; simp)]
    refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top (fun x hx => ?_)
    obtain ⟨hu0, huM⟩ := hu x hx
    have h1 := (hΛ x).1
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have : |β (u x)| ≤ M ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hu0 huM 2
    exact mul_le_mul this h1 (abs_nonneg _) (sq_nonneg _)
  have hmain : 2 * γ * ε * J ≤ (2 * M + M ^ 2 * Λ) * volume.real S := by
    have hident : 2 * γ * ε * J = (∫ x in D, deriv β (u x) * r x * χ x) -
        GKEK.OrdinaryPhaseTestPairing .forward D U γ ε (fun x => β (u x)) χ := by
      rw [hid, hsplit, hb]; ring
    rw [hident]
    have h3 := le_trans (le_abs_self ((∫ x in D, deriv β (u x) * r x * χ x) -
        GKEK.OrdinaryPhaseTestPairing .forward D U γ ε (fun x => β (u x)) χ))
      (abs_sub _ _)
    rw [Real.norm_eq_abs] at hA hB
    nlinarith [h3, hA, hB]
  rw [le_div_iff₀ (by positivity)]
  linarith [hmain]

/-- Local energy bound on a compact set, with the cutoff support fixed before the sup bound. -/
private theorem ile_energy_compact {d : ℕ} (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧ K' ⊆ D ∧ ∀ M : ℝ, 0 ≤ M →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        GKEK.LocallyEssentiallyBoundedOn volume D u → GKEK.LocallyMemLpOn volume D r →
        GKEK.HasWeakMomentumGradientOn D u G →
        GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε u r →
        (∀ x ∈ K', 0 ≤ u x ∧ u x ≤ M) → (∀ x ∈ K', |r x| ≤ 1) →
        (∫ x in K, ‖G x‖ ^ 2 ∂volume) ≤ C := by
  obtain ⟨χ, hχ, hχD, hχ01, hχK⟩ := ile_cutoff D K hD hK hKD
  refine ⟨tsupport χ, hχ.2, hχD, fun M hM => ?_⟩
  obtain ⟨C, hC0, hC⟩ := ile_energy U hLip γ ε hγ hε D hD χ hχ hχD hχ01 M hM
  refine ⟨C, hC0, fun u r G hub hr hG heq hu hr1 => ?_⟩
  refine le_trans ?_ (hC u r G hub hr hG heq hu hr1)
  have hGint : IntegrableOn (fun x => ‖G x‖ ^ 2) (tsupport χ) volume := by
    have hmem := hG.2.2.2.1 (tsupport χ) hχ.2 hχD
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hint : IntegrableOn (fun x => ‖G x‖ ^ 2 * χ x) D volume := by
    have h2 : IntegrableOn (fun x => ‖G x‖ ^ 2 * χ x) (tsupport χ) volume :=
      hGint.mul_continuousOn hχ.1.continuous.continuousOn hχ.2
    refine h2.of_forall_sdiff_eq_zero hD.measurableSet ?_
    intro x hx
    have : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx.2 h)
    simp [this]
  calc (∫ x in K, ‖G x‖ ^ 2 ∂volume) = ∫ x in K, ‖G x‖ ^ 2 * χ x ∂volume := by
        refine setIntegral_congr_fun hK.measurableSet (fun x hx => ?_)
        simp [hχK x hx]
    _ ≤ ∫ x in D, ‖G x‖ ^ 2 * χ x ∂volume := by
        refine setIntegral_mono_set hint ?_ (Eventually.of_forall hKD)
        exact Eventually.of_forall (fun x => mul_nonneg (sq_nonneg _) (hχ01 x).1)

/-! ### Application to the finite-time occupations -/

private theorem ile_weakGradient_restrict {d : ℕ} {D : Set (GKEK.Phase d)} (hD : IsOpen D)
    {u : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (h : GKEK.HasWeakMomentumGradientOn Set.univ u G) : GKEK.HasWeakMomentumGradientOn D u G := by
  refine ⟨hD, ?_, fun K hK _ => h.2.2.1 K hK (Set.subset_univ _),
    fun K hK _ => h.2.2.2.1 K hK (Set.subset_univ _), ?_⟩
  · exact h.2.1.mono_measure (Measure.restrict_mono_set volume (Set.subset_univ D))
  · intro φ hφ hφD i
    have hpart := (GKEK.Internal.Cauchy.stationary_phase_test_momentum_partial φ hφ i).2
    have h1 : ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in Set.univ, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      rw [ile_setIntegral_eq volume hφD (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hpart h')), mul_zero]),
        ile_setIntegral_eq volume (Set.subset_univ (tsupport φ)) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hpart h')), mul_zero])]
    have h2 : ∫ x in D, G x i * φ x ∂volume = ∫ x in Set.univ, G x i * φ x ∂volume := by
      rw [ile_setIntegral_eq volume hφD (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]),
        ile_setIntegral_eq volume (Set.subset_univ (tsupport φ)) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero])]
    rw [h1, h2]
    exact h.2.2.2.2 φ hφ (Set.subset_univ _) i

/-- Uniform local `L²` bound for the weak momentum gradients of the finite-time occupations. -/
private theorem ile_energy_T {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C : ℝ, 0 ≤ C ∧ ∀ T > (0 : ℝ),
      ∃ G : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn Set.univ
          (GKEK.Internal.Assembly.killedTimeIntegral
            (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T) G ∧
        ∫ x in K, ‖G x‖ ^ 2 ∂volume ≤ C := by
  intro K hK hKB
  have hDopen : IsOpen Bᶜ := (ileTerminal_isClosed hB).isOpen_compl
  obtain ⟨K', hK'c, hK'D, hrest⟩ :=
    ile_energy_compact U hU.lip γ ε hγ hε Bᶜ hDopen K hK hKB
  obtain ⟨M0, hM0⟩ := ileCompactBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw K' hK'c hK'D
  obtain ⟨C, hC0, hC⟩ := hrest (max M0 0) (le_max_right _ _)
  have hrange := ileRange U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  refine ⟨C, hC0, fun T hT => ?_⟩
  have hP := selectedTruncatedPoisson U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
  dsimp only at hP
  obtain ⟨G, hGuniv, -, hbd, -, heq⟩ := hP
  have hGD := ile_weakGradient_restrict hDopen hGuniv
  refine ⟨G, hGuniv, hC _ _ G ?_ ?_ hGD heq ?_ ?_⟩
  · intro K'' hK'' hK''D
    have hmeas := (hGD.2.2.1 K'' hK'' hK''D).aestronglyMeasurable
    refine memLp_top_of_bound hmeas T (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd x).1]
    exact (hbd x).2
  · intro K'' hK'' hK''D
    have hint := heq.2.2.1.integrableOn_compact_subset hK''D hK''
    have : IsFiniteMeasure (volume.restrict K'') := ⟨by simpa using hK''.measure_lt_top⟩
    refine MemLp.of_bound hint.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    obtain ⟨h0, h1⟩ := hrange T hT x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · intro x hx
    exact ⟨(hbd x).1, (hM0 T hT.le x hx).trans (le_max_left _ _)⟩
  · intro x hx
    obtain ⟨h0, h1⟩ := hrange T hT x
    rw [abs_le]
    constructor <;> linarith

/-! ### Exhaustion of an open set by compact sets and gluing of local weak gradients -/

/-- A monotone exhaustion of an open set by compact sets such that every compact subset lies in
the interior of one member. -/
private theorem ile_exhaustion {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D) :
    ∃ K : ℕ → Set (GKEK.Phase d), (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ D) ∧ Monotone K ∧
      ∀ L, IsCompact L → L ⊆ D → ∃ n, L ⊆ interior (K n) := by
  let K : ℕ → Set (GKEK.Phase d) := fun n =>
    Metric.closedBall 0 (n : ℝ) ∩ ⋂ y ∈ Dᶜ, {x | 1 / ((n : ℝ) + 1) ≤ dist x y}
  have hKclosed : ∀ n, IsClosed (K n) := fun n =>
    Metric.isClosed_closedBall.inter (isClosed_biInter fun y _ =>
      isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hKcompact : ∀ n, IsCompact (K n) := fun n =>
    Metric.isCompact_of_isClosed_isBounded (hKclosed n)
      ((Metric.isBounded_closedBall (x := (0 : GKEK.Phase d)) (r := (n : ℝ))).subset
        Set.inter_subset_left)
  have hKD : ∀ n, K n ⊆ D := by
    intro n x hx
    by_contra hxD
    have h := Set.mem_iInter₂.1 hx.2 x hxD
    simp only [Set.mem_ofPred_eq, dist_self] at h
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hmono : Monotone K := by
    intro n m hnm x hx
    refine ⟨Metric.closedBall_subset_closedBall (Nat.cast_le.2 hnm) hx.1,
      Set.mem_iInter₂.2 fun y hy => ?_⟩
    have h := Set.mem_iInter₂.1 hx.2 y hy
    have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
    exact le_trans (one_div_le_one_div_of_le (by positivity) hnm') h
  refine ⟨K, hKcompact, hKD, hmono, fun L hL hLD => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := hL.exists_cthickening_subset_open hD hLD
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall (0 : GKEK.Phase d)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (R + δ / 2) (2 / δ))
  refine ⟨n, ?_⟩
  have hn1 : R + δ / 2 < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hn2 : 2 / δ < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hthick : Metric.thickening (δ / 2) L ⊆ K n := by
    intro x hx
    obtain ⟨ℓ, hℓ, hxℓ⟩ := Metric.mem_thickening_iff.1 hx
    refine ⟨?_, Set.mem_iInter₂.2 fun y hy => ?_⟩
    · rw [Metric.mem_closedBall]
      have h1 : dist ℓ 0 ≤ R := Metric.mem_closedBall.1 (hR hℓ)
      have h2 := dist_triangle x ℓ 0
      linarith
    · have h1 : δ < dist ℓ y := by
        by_contra hle
        have hle : dist ℓ y ≤ δ := not_lt.1 hle
        exact hy (hsub (Metric.mem_cthickening_of_dist_le y ℓ δ L hℓ (by rwa [dist_comm])))
      have h2 : dist ℓ y ≤ dist ℓ x + dist x y := dist_triangle _ _ _
      rw [dist_comm ℓ x] at h2
      have h3 : 2 < δ * n := by
        have := (div_lt_iff₀ hδ).1 hn2
        linarith
      have h4 : 1 / ((n : ℝ) + 1) ≤ δ / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      change 1 / ((n : ℝ) + 1) ≤ dist x y
      linarith
  exact (Metric.self_subset_thickening (half_pos hδ) L).trans
    (interior_maximal hthick Metric.isOpen_thickening)

/-- Compatible local weak momentum gradients on an increasing open cover glue to one weak momentum
gradient on the union. This adapts `stationary_momentum_sobolev_on_univ_of_balls` from balls to
an arbitrary exhaustion. -/
private theorem ile_glue {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (O : ℕ → Set (GKEK.Phase d)) (hOopen : ∀ n, IsOpen (O n)) (hmono : Monotone O)
    (hOD : ∀ n, O n ⊆ D) (hcov : ∀ L, IsCompact L → L ⊆ D → ∃ n, L ⊆ O n)
    (w : GKEK.Phase d → ℝ) (hloc : ∀ n, GKEK.MomentumSobolevOn (O n) w) :
    GKEK.MomentumSobolevOn D w := by
  classical
  let G : ℕ → GKEK.Phase d → GKEK.Pos d := fun n => Classical.choose (hloc n)
  have hG : ∀ n, GKEK.HasWeakMomentumGradientOn (O n) w (G n) :=
    fun n => Classical.choose_spec (hloc n)
  have hcompat : ∀ k n, k ≤ n → G k =ᵐ[volume.restrict (O k)] G n := fun k n hkn =>
    GKEK.Internal.Cauchy.stationary_weak_gradients_ae_eq_on (hmono hkn) (hG k) (hG n)
  have hex : ∀ x ∈ D, ∃ n, x ∈ O n := fun x hx => by
    obtain ⟨n, hn⟩ := hcov {x} isCompact_singleton (by simpa using hx)
    exact ⟨n, hn rfl⟩
  let idx : GKEK.Phase d → ℕ := fun x => if h : ∃ n, x ∈ O n then Nat.find h else 0
  have hidx : ∀ x n, x ∈ O n → x ∈ O (idx x) ∧ idx x ≤ n := by
    intro x n hn
    have h : ∃ n, x ∈ O n := ⟨n, hn⟩
    simp only [idx, h, ↓reduceDIte]
    exact ⟨Nat.find_spec h, Nat.find_min' h hn⟩
  let Gl : GKEK.Phase d → GKEK.Pos d := fun x => G (idx x) x
  have hglue : ∀ n, Gl =ᵐ[volume.restrict (O n)] G n := by
    intro n
    have hk : ∀ k, ∀ᵐ x ∂volume, k ≤ n → x ∈ O k → G k x = G n x := by
      intro k
      by_cases hkn : k ≤ n
      · have := (ae_restrict_iff' (hOopen k).measurableSet).1 (hcompat k n hkn)
        filter_upwards [this] with x hx _ hxk using hx hxk
      · exact Eventually.of_forall fun x h => (hkn h).elim
    have hall : ∀ᵐ x ∂volume, ∀ k, k ≤ n → x ∈ O k → G k x = G n x := ae_all_iff.2 hk
    refine (ae_restrict_iff' (hOopen n).measurableSet).2 ?_
    filter_upwards [hall] with x hx hxn
    obtain ⟨h1, h2⟩ := hidx x n hxn
    exact hx (idx x) h2 h1
  refine ⟨Gl, ?_⟩
  have hcover : D = ⋃ n, O n :=
    Set.Subset.antisymm (fun x hx => Set.mem_iUnion.2 (hex x hx)) (Set.iUnion_subset hOD)
  refine ⟨hD, ?_, ?_, ?_, ?_⟩
  · rw [hcover, aestronglyMeasurable_iUnion_iff]
    intro n
    exact (hG n).2.1.congr (hglue n).symm
  · intro K hK hKD
    obtain ⟨n, hn⟩ := hcov K hK hKD
    exact (hG n).2.2.1 K hK hn
  · intro K hK hKD
    obtain ⟨n, hn⟩ := hcov K hK hKD
    have hGK : Gl =ᵐ[volume.restrict K] G n := by
      have := (ae_restrict_iff' (hOopen n).measurableSet).1 (hglue n)
      refine (ae_restrict_iff' hK.measurableSet).2 ?_
      filter_upwards [this] with x hx hxK using hx (hn hxK)
    exact (memLp_congr_ae hGK).2 ((hG n).2.2.2.1 K hK hn)
  · intro φ hφ hφD i
    obtain ⟨n, hn⟩ := hcov (tsupport φ) hφ.2 hφD
    have hpart := (GKEK.Internal.Cauchy.stationary_phase_test_momentum_partial φ hφ i).2
    have h1 : ∫ x in D, w x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in O n, w x * GKEK.phaseMomentumPartial φ i x ∂volume :=
      ile_setIntegral_eq volume (hOD n) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hn (hpart h'))), mul_zero])
    have h2 : ∫ x in D, Gl x i * φ x ∂volume = ∫ x in O n, G n x i * φ x ∂volume := by
      rw [ile_setIntegral_eq volume (hOD n) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hn h')), mul_zero])]
      refine integral_congr_ae ?_
      filter_upwards [hglue n] with x hx
      simp only [Gl] at hx ⊢
      rw [hx]
    rw [h1, h2]
    exact (hG n).2.2.2.2 φ hφ hn i

/-- Uniform convergence on a compact set gives `L²` convergence there. -/
private theorem ile_l2_tendsto {d : ℕ} {K : Set (GKEK.Phase d)} (hK : IsCompact K)
    (f : ℕ → GKEK.Phase d → ℝ) (w : GKEK.Phase d → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (fun x => f n x - w x) (volume.restrict K))
    (hconv : ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, |f n x - w x| < δ) :
    Tendsto (fun n => eLpNorm (fun x => f n x - w x) 2 (volume.restrict K)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact Eventually.of_forall fun n => by simp [hεtop]
  have hfin : (volume.restrict K) Set.univ < ⊤ := by
    simpa [Measure.restrict_apply_univ] using hK.measure_lt_top
  set V : ℝ≥0∞ := (volume.restrict K) Set.univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ with hV
  have hVfin : V < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hv0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  obtain ⟨N, hN⟩ := hconv (ε.toReal / (V.toReal + 1)) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (eLpNorm_le_of_ae_bound (p := 2) (C := ε.toReal / (V.toReal + 1)) (hf n)
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => by
      rw [Real.norm_eq_abs]; exact (hN n hn x hx).le))).trans ?_
  rw [← hV]
  have key : V.toReal * (ε.toReal / (V.toReal + 1)) ≤ ε.toReal := by
    calc V.toReal * (ε.toReal / (V.toReal + 1)) = ε.toReal * (V.toReal / (V.toReal + 1)) := by ring
      _ ≤ ε.toReal * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
      _ = ε.toReal := mul_one _
  calc V * ENNReal.ofReal (ε.toReal / (V.toReal + 1)) =
        ENNReal.ofReal V.toReal * ENNReal.ofReal (ε.toReal / (V.toReal + 1)) := by
        rw [ENNReal.ofReal_toReal hVfin.ne]
    _ = ENNReal.ofReal (V.toReal * (ε.toReal / (V.toReal + 1))) :=
        (ENNReal.ofReal_mul hv0).symm
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal key
    _ = ε := ENNReal.ofReal_toReal hεtop

/-- A locally uniform limit of functions with locally uniformly bounded weak momentum gradients has
a weak momentum gradient on the open domain. -/
private theorem ile_limit {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (u : ℕ → GKEK.Phase d → ℝ) (w : GKEK.Phase d → ℝ) (hw : ContinuousOn w D)
    (hgrad : ∀ K, IsCompact K → K ⊆ D → ∃ C : ℝ, ∃ G : ℕ → GKEK.Phase d → GKEK.Pos d,
      (∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (u n) (G n)) ∧
        ∀ n, ∫ x in K, ‖G n x‖ ^ 2 ∂volume ≤ C)
    (hconv : ∀ K, IsCompact K → K ⊆ D → ∀ δ > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K, |u n x - w x| < δ) :
    GKEK.MomentumSobolevOn D w := by
  obtain ⟨K, hKc, hKD, hKmono, hKcov⟩ := ile_exhaustion D hD
  refine ile_glue D hD (fun n => interior (K n)) (fun n => isOpen_interior)
    (fun n m h => interior_mono (hKmono h)) (fun n => interior_subset.trans (hKD n)) ?_ w ?_
  · intro L hL hLD
    obtain ⟨n, hn⟩ := hKcov L hL hLD
    exact ⟨n, hn⟩
  · intro n
    obtain ⟨C, G, hG, hC⟩ := hgrad (K n) (hKc n) (hKD n)
    have hwK : ContinuousOn w (K n) := hw.mono (hKD n)
    have hwmem : MemLp w 2 (volume.restrict (K n)) := by
      obtain ⟨M, hM⟩ := (hKc n).exists_bound_of_continuousOn hwK
      have : IsFiniteMeasure (volume.restrict (K n)) :=
        ⟨by simpa using (hKc n).measure_lt_top⟩
      exact MemLp.of_bound (hwK.aestronglyMeasurable (hKc n).measurableSet) M
        ((ae_restrict_iff' (hKc n).measurableSet).2 (Eventually.of_forall hM))
    refine GKEK.Internal.Cauchy.stationary_weak_gradient_on_open_of_local_l2_limit (K n)
      (interior (K n)) (hKc n) isOpen_interior interior_subset w hwmem u G hG ?_
      ⟨C, Eventually.of_forall hC⟩
    exact ile_l2_tendsto (hKc n) u w (fun m =>
      ((hG m).2.2.1 _ (hKc n) (Set.subset_univ _)).aestronglyMeasurable.sub
        hwmem.aestronglyMeasurable) (hconv (K n) (hKc n) (hKD n))

private theorem ile_timeZero {d : ℕ} (f : ℝ → GKEK.Phase d → ℝ) :
    GKEK.Internal.Assembly.killedTimeIntegral f 0 = fun _ => 0 := by
  funext x
  change (∫ t in (0 : ℝ)..(0 : ℝ), f t x) = 0
  exact intervalIntegral.integral_same

/-- The infinite time local energy step in the proof of Proposition (lem:ek-averaging). For fixed
noise `ε > 0`, the extended infinite-time occupation of the canonical selected killed evolution is
finite on `Bᶜ`, its real part `u_∞` has a weak momentum gradient on `Bᶜ` (so
`u_∞, ∇ₚu_∞ ∈ L²_loc(Bᶜ)`), and the finite-time occupations `u_T` have weak momentum gradients on
`Bᶜ` with squared `L²` norm on every compact subset `K ⊆ Bᶜ` bounded uniformly in `T ≥ 0`. -/
theorem infiniteTimeLocalEnergy {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let occ := GKEK.Internal.Assembly.infiniteTimeOccupation wε
    (∀ x ∉ B, occ x < ⊤) ∧
      ∃ Ginf : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn Bᶜ (fun x => (occ x).toReal) Ginf ∧
        ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C, 0 ≤ C ∧ ∀ T ≥ 0,
          let uT := GKEK.Internal.Assembly.killedTimeIntegral wε T
          ∃ GT : GKEK.Phase d → GKEK.Pos d,
            GKEK.HasWeakMomentumGradientOn Bᶜ uT GT ∧
              ∫ x in K, ‖GT x‖ ^ 2 ∂volume ≤ C := by
  classical
  dsimp only
  obtain ⟨-, hfin, hcont, hconv⟩ :=
    GKEK.Internal.Assembly.infiniteTimeContinuity U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  dsimp only at hfin hcont hconv
  have hDopen : IsOpen Bᶜ := (ileTerminal_isClosed hB).isOpen_compl
  have henergy := ile_energy_T U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  refine ⟨hfin, ?_⟩
  have hsob : GKEK.MomentumSobolevOn Bᶜ
      (fun x => (GKEK.Internal.Assembly.infiniteTimeOccupation
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) x).toReal) := by
    refine ile_limit Bᶜ hDopen
      (fun n => GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) ((n : ℝ) + 1)) _ hcont ?_ ?_
    · intro K hK hKB
      obtain ⟨C, -, hex⟩ := henergy K hK hKB
      choose G hGuniv hGbd using fun n : ℕ => hex ((n : ℝ) + 1) (by positivity)
      exact ⟨C, G, hGuniv, hGbd⟩
    · intro K hK hKB δ hδ
      obtain ⟨T₀, hT₀⟩ := hconv K hK hKB δ hδ
      refine ⟨⌈T₀⌉₊, fun n hn x hx => hT₀ _ ?_ x hx⟩
      have h1 : T₀ ≤ (n : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast hn)
      linarith
  obtain ⟨Ginf, hGinf⟩ := hsob
  refine ⟨Ginf, hGinf, fun K hK hKB => ?_⟩
  obtain ⟨C, hC0, hex⟩ := henergy K hK hKB
  refine ⟨C, hC0, fun T hT => ?_⟩
  rcases hT.eq_or_lt with h | h
  · subst h
    refine ⟨fun _ => 0, ?_, by simpa using hC0⟩
    rw [ile_timeZero]
    refine ⟨hDopen, aestronglyMeasurable_const, fun K _ _ => by simp, fun K _ _ => by simp, ?_⟩
    intro φ _ _ i
    simp
  · obtain ⟨G, hGuniv, hbd⟩ := hex T h
    exact ⟨G, ile_weakGradient_restrict hDopen hGuniv, hbd⟩

end GKEK.Internal.Assembly

end
