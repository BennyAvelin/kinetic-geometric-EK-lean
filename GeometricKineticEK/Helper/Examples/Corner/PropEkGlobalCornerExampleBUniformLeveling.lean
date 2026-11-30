/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Helper.Assembly.EqEkPoissonGlobal
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleStanding
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatness

/-! # Uniform leveling on the fixed neighborhood -/

@[expose] public section
noncomputable section

open Set Topology MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Examples.Corner

private abbrev cornerLevQa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
private abbrev cornerLevXa : GKEK.Phase 1 := GKEK.Phase.mk cornerLevQa 0

private lemma cornerLevel_phase_dist_sq (x y : GKEK.Phase 1) :
    dist x y ^ 2 = (x.q 0 - y.q 0) ^ 2 + (x.p 0 - y.p 0) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [GKEK.Phase.q, GKEK.Phase.p]

private lemma cornerLevel_mk_dist (q : GKEK.Pos 1) :
    dist (GKEK.Phase.mk q 0) cornerLevXa = dist q cornerLevQa := by
  have hphase : dist (GKEK.Phase.mk q 0) cornerLevXa ^ 2 =
      (q 0 + 1) ^ 2 := by
    rw [cornerLevel_phase_dist_sq]
    simp [cornerLevXa, cornerLevQa, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hq : dist q cornerLevQa ^ 2 = (q 0 + 1) ^ 2 := by
    rw [dist_eq_norm]
    rw [show q - cornerLevQa = EuclideanSpace.single 0 (q 0 + 1) by
      ext i
      fin_cases i
      simp [cornerLevQa]]
    simp
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (hphase.trans hq.symm)

private theorem cornerLevel_terminal_closed {B : Set (GKEK.Phase 1)} {lam : ℝ}
    {qb : GKEK.Pos 1} (hB : GKEK.IsTerminal GKEK.cornerU lam qb B) :
    IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase 1 => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase 1 => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hq' : Continuous (fun x : GKEK.Phase 1 => x.q - qb) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase 1 => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase 1 => θ).smul hq')
  have hsum : Continuous (fun x : GKEK.Phase 1 =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hsum continuous_const

set_option linter.style.longLine false in
set_option linter.unusedVariables false in
/-- The b uniform leveling step in the proof of Proposition (prop:ek-global-corner-example) and
frozen anchor. The fixed neighborhood is leveled uniformly for every later terminal set contained in
W. -/
theorem bUniformLeveling (γ : ℝ) (hγ : 0 < γ) (W V₀ Q₀ : Set (GKEK.Phase 1)) (ρ b₁ b₂ b₃ r_q r_p Δ₀ : ℝ) (hW : IsClosed W ∧ (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0) ∈ interior W) (hGeom : 0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ρ) W ∧ (∀ x ∈ Metric.closedBall ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) ρ, GKEK.ham GKEK.cornerU ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) ≤ GKEK.ham GKEK.cornerU x ∧ (GKEK.ham GKEK.cornerU x = GKEK.ham GKEK.cornerU ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) → x = (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0))) ∧ GKEK.ham GKEK.cornerU ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ (∀ x, dist x ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) = ρ → b₃ < GKEK.ham GKEK.cornerU x) ∧ 0 < r_q ∧ 0 < r_p ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) r_q r_p ∧ IsOpen Q₀ ∧ IsOpen V₀ ∧ (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ∈ V₀ ∧ closure V₀ ⊆ Q₀ ∧ closure Q₀ ⊆ {x | GKEK.ham GKEK.cornerU x < b₁} ∧ closure Q₀ ⊆ Metric.ball (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0) ρ ∧ Δ₀ = b₁ - sSup (GKEK.ham GKEK.cornerU '' Q₀) ∧ 0 < Δ₀ ∧ Disjoint (closure V₀) W) (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1) (rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1))) (hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ ((EuclideanSpace.single 0 (-1))) ((EuclideanSpace.single 0 1)) 0 (GKEK.psNormal γ ((EuclideanSpace.single 0 1))) E P 1 (γ / (1 + γ ^ 2)) rstar IY) (lam : ℝ) (hLevel : GKEK.IsLevel GKEK.cornerU ((EuclideanSpace.single 0 (-1))) ((EuclideanSpace.single 0 1)) lam) (A B : Set (GKEK.Phase 1)) (hA : GKEK.IsTerminal GKEK.cornerU lam ((EuclideanSpace.single 0 (-1))) A) (hB : GKEK.IsTerminal GKEK.cornerU lam ((EuclideanSpace.single 0 1)) B) (hBW : B ⊆ W) (w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cornerU γ ε B k (w ε k)) : ∀ c : ℝ, 0 < c → c < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → (let rawT : GKEK.Phase 1 → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x; let T : GKEK.Phase 1 → ℝ := fun x => (rawT x).toReal; rawT ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) < ⊤ ∧ 0 < T ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) ∧ (∀ x ∈ Bᶜ, rawT x < ⊤ ∧ 0 ≤ T x) ∧ ContinuousOn T Bᶜ ∧ ∀ x ∈ V₀, rawT x < ⊤ ∧ |T x / T ((GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)) - 1| ≤ C * Real.exp (-c / ε)) := by
  classical
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let xa : GKEK.Phase 1 := GKEK.Phase.mk qa 0
  have hU : GKEK.Standing GKEK.cornerU qa qb := by
    simpa [qa, qb] using GKEK.Internal.Examples.Corner.standing
  rcases hGeom with ⟨hρ, hrest⟩
  rcases hrest with ⟨hBallW, hrest⟩
  rcases hrest with ⟨hMin, hrest⟩
  rcases hrest with ⟨hHamB₁, hrest⟩
  rcases hrest with ⟨hb₁b₂, hrest⟩
  rcases hrest with ⟨hb₂b₃, hrest⟩
  rcases hrest with ⟨hSphere, hrest⟩
  rcases hrest with ⟨hrq, hrest⟩
  rcases hrest with ⟨hrp, hrest⟩
  rcases hrest with ⟨hCube, hrest⟩
  rcases hrest with ⟨hQopen, hrest⟩
  rcases hrest with ⟨hVopen, hrest⟩
  rcases hrest with ⟨hxaV, hrest⟩
  rcases hrest with ⟨hVQ, hrest⟩
  rcases hrest with ⟨hQham, hrest⟩
  rcases hrest with ⟨hQball, hrest⟩
  rcases hrest with ⟨hGapEq, hrest⟩
  rcases hrest with ⟨hGapPos, hVdisj⟩
  have hUstrict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - qa‖ < r → q ≠ qa →
        GKEK.cornerU qa < GKEK.cornerU q := by
    refine ⟨ρ, hρ, ?_⟩
    intro q hq hqne
    have hqdist : dist q cornerLevQa < ρ := by
      simpa [dist_eq_norm, qa, cornerLevQa] using hq
    have hphase : dist (GKEK.Phase.mk q 0) xa < ρ := by
      have hdist : dist (GKEK.Phase.mk q 0) xa = dist q cornerLevQa := by
        simpa [xa, qa, cornerLevQa] using cornerLevel_mk_dist q
      rw [hdist]
      exact hqdist
    have hxball : GKEK.Phase.mk q 0 ∈ Metric.closedBall xa ρ :=
      Metric.mem_closedBall.mpr hphase.le
    have hxne : GKEK.Phase.mk q 0 ≠ xa := by
      intro heq
      apply hqne
      have hqeq := congrArg GKEK.Phase.q heq
      simpa [xa, qa, GKEK.Phase.mk, GKEK.Phase.q] using hqeq
    have hminx := hMin (GKEK.Phase.mk q 0) hxball
    have hneq : GKEK.ham GKEK.cornerU xa ≠
        GKEK.ham GKEK.cornerU (GKEK.Phase.mk q 0) := by
      intro heq
      exact hxne (hminx.2 heq.symm)
    have hstrictHam : GKEK.ham GKEK.cornerU xa <
        GKEK.ham GKEK.cornerU (GKEK.Phase.mk q 0) :=
      lt_of_le_of_ne hminx.1 hneq
    simpa [xa, qa, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hstrictHam
  have hbarrier : ∀ x ∈ Metric.closedBall xa ρ, x ≠ xa →
      GKEK.ham GKEK.cornerU xa < GKEK.ham GKEK.cornerU x := by
    intro x hx hxne
    rcases hMin x hx with ⟨hle, heq⟩
    exact lt_of_le_of_ne hle (by
      intro h
      exact hxne (heq h.symm))
  have hBclosed : IsClosed B := by
    rcases hB.1 with ⟨θ, r, hθ, hr, hBeq⟩
    rw [hBeq, GKEK.tiltedEllipsoid]
    have hq : Continuous (fun x : GKEK.Phase 1 => x.q) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase 1 => x.p) :=
      WithLp.continuous_snd 2 _ _
    have hq' : Continuous (fun x : GKEK.Phase 1 => x.q - qb) :=
      hq.sub continuous_const
    have hp' : Continuous (fun x : GKEK.Phase 1 => x.p + θ • (x.q - qb)) :=
      hp.add ((continuous_const : Continuous fun _ : GKEK.Phase 1 => θ).smul hq')
    have hsum : Continuous (fun x : GKEK.Phase 1 =>
        ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
      (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
    exact isClosed_le hsum continuous_const
  have hDopen : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hballD : Metric.closedBall xa ρ ⊆ Bᶜ := by
    intro x hx
    change x ∉ B
    intro hxB
    exact (Set.disjoint_left.mp hBallW hx (hBW hxB))
  have hV0D : V₀ ⊆ Bᶜ := by
    intro x hx
    change x ∉ B
    intro hxB
    exact (Set.disjoint_left.mp hVdisj (subset_closure hx) (hBW hxB))
  have hxaD : xa ∈ Bᶜ := hV0D hxaV
  have hxaQ : xa ∈ Q₀ := hVQ (subset_closure hxaV)
  have hQsub : closure Q₀ ⊆ {x | GKEK.ham GKEK.cornerU x < b₁} := hQham
  have hlevels :
      GKEK.ham GKEK.cornerU xa < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
        ∀ x, dist x xa = ρ → b₃ < GKEK.ham GKEK.cornerU x := by
    exact ⟨hHamB₁, hb₁b₂, hb₂b₃, hSphere⟩
  have hgap : 0 < b₁ - sSup (GKEK.ham GKEK.cornerU '' Q₀) := by
    rw [← hGapEq]
    exact hGapPos
  have hflat := GKEK.Internal.Wells.poisson_flatness
    (d := 1) (by norm_num) GKEK.cornerU hU.lip γ hγ qa hUstrict
    Bᶜ hDopen hxaD ρ hρ hballD hbarrier b₁ b₂ b₃ r_q r_p xa hlevels
    hrq hrp Q₀ V₀ hCube hQopen hxaQ hQsub hVopen hxaV hVQ hgap
  intro c hc hcΔ
  have hcflat : c < (b₁ - sSup (GKEK.ham GKEK.cornerU '' Q₀)) / 4 := by
    rw [← hGapEq]
    exact hcΔ
  rcases hflat with ⟨Cpoly, εpoly, hεpoly, hεpolyle, hpoly, hexponential⟩
  obtain ⟨Cflat, εflat, hεflat, hεle, hflat⟩ := hexponential c hc hcflat
  refine ⟨max Cflat 1, εflat, ?_, hεflat, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  intro ε hε hεflat
  let rawT : GKEK.Phase 1 → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x
  let T : GKEK.Phase 1 → ℝ := fun x => (rawT x).toReal
  have hwε : ∀ k > 0,
      GKEK.IsPenalizedSolution GKEK.cornerU γ ε B k (w ε k) := by
    intro k hk
    exact hw ε hε k hk
  have hpg := GKEK.Internal.Assembly.poissonGlobal
    GKEK.cornerU qa qb hU γ ε hγ hε lam hLevel B hB w hwε
  rcases hpg with ⟨hfinite', hpg⟩
  rcases hpg with ⟨hnonneg, hpg⟩
  rcases hpg with ⟨hTcont, hpg⟩
  rcases hpg with ⟨hSob, hEqn⟩
  have hfinite : ∀ x ∉ B, rawT x < ⊤ := fun x hx => (hfinite' x hx).1
  have hlocal : GKEK.IsLocalPoissonSolution Bᶜ GKEK.cornerU γ ε T :=
    ⟨hSob, hEqn⟩
  have haeNonneg : ∀ᵐ x ∂(volume.restrict Bᶜ), 0 ≤ T x := by
    filter_upwards [ae_restrict_mem hDopen.measurableSet] with x hx
    exact hnonneg x hx
  obtain ⟨T', hT'cont, hT'ae, hT'pos, hT'sup⟩ :=
    hflat ε hε hεflat T hlocal haeNonneg
  have hEqOn : EqOn T' T Bᶜ :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hT'ae hDopen hT'cont hTcont
  have hTcenter : 0 < T xa := by
    rw [← hEqOn hxaD]
    exact hT'pos
  have hclosureVball : closure V₀ ⊆ Metric.closedBall xa ρ := by
    intro x hx
    exact Metric.ball_subset_closedBall (hQball (subset_closure (hVQ hx)))
  have hclosureVD : closure V₀ ⊆ Bᶜ := hclosureVball.trans hballD
  have hVcompact : IsCompact (closure V₀) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, Metric.isBounded_closedBall.subset hclosureVball⟩
  have hT'contV : ContinuousOn T' (closure V₀) := hT'cont.mono hclosureVD
  obtain ⟨M, hM⟩ := hVcompact.exists_bound_of_continuousOn hT'contV
  have hImageBdd : BddAbove
      (Set.image (fun x => |T' x / T' xa - 1|) V₀) := by
    refine ⟨M / T' xa + 1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hMx : ‖T' x‖ ≤ M := hM x (subset_closure hx)
    have habsx : |T' x| ≤ M := by simpa [Real.norm_eq_abs] using hMx
    calc
      |T' x / T' xa - 1| ≤ |T' x / T' xa| + 1 := by
        simpa using abs_sub_le (T' x / T' xa) 0 1
      _ = |T' x| / T' xa + 1 := by
        rw [abs_div, abs_of_pos hT'pos]
      _ ≤ M / T' xa + 1 := by gcongr
  have hpoint : ∀ x ∈ V₀,
      |T x / T xa - 1| ≤ max Cflat 1 * Real.exp (-c / ε) := by
    intro x hx
    have hsupPoint : |T' x / T' xa - 1| ≤
        sSup (Set.image (fun y => |T' y / T' xa - 1|) V₀) :=
      le_csSup hImageBdd ⟨x, hx, rfl⟩
    have hsupScaled : Cflat * Real.exp (-c / ε) ≤
        max Cflat 1 * Real.exp (-c / ε) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    rw [← hEqOn (hV0D hx), ← hEqOn hxaD]
    exact (hsupPoint.trans hT'sup).trans hsupScaled
  refine ⟨hfinite xa hxaD, hTcenter, ?_, hTcont, ?_⟩
  · intro x hxB
    exact ⟨hfinite x hxB, hnonneg x hxB⟩
  · intro x hxV
    exact ⟨hfinite x (hV0D hxV), hpoint x hxV⟩

end GKEK.Internal.Examples.Corner

end
