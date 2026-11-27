/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.CorEkUniformChooseNeighborhood
public import GeometricKineticEK.Helper.Assembly.LemEkAveraging
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatness

/-! # Uniform relative leveling of the selected hitting time

Corollary (cor:ek-uniform). -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Assembly

private theorem corEkUniform_strictMinimum {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) :
    ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - qa‖ < r → q ≠ qa → U qa < U q := by
  have hqa : IsLocalMin U qa := by
    have hmem : qa ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
      rw [hU.minima]
      simp
    exact hmem
  change ∀ᶠ q in 𝓝 qa, U qa ≤ U q at hqa
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hqa
  have hqab : 0 < dist qa qb := dist_pos.mpr hU.ne
  let r : ℝ := min (δ / 2) (dist qa qb / 2)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  refine ⟨r, hr, ?_⟩
  intro q hq hqne
  have hqdist : dist q qa < r := by simpa [dist_eq_norm] using hq
  have hqδ : dist q qa < δ := by
    dsimp [r] at hqdist
    linarith [min_le_left (δ / 2) (dist qa qb / 2)]
  have hle : U qa ≤ U q := hlocal hqδ
  by_contra hnot
  have heq : U q = U qa := le_antisymm (le_of_not_gt hnot) hle
  have hqmin : IsLocalMin U q := by
    change ∀ᶠ y in 𝓝 q, U q ≤ U y
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / 2, by positivity, ?_⟩
    intro y hy
    have hydist : dist y q < δ / 2 := by simpa [dist_eq_norm] using hy
    have hyδ : dist y qa < δ := by
      have htri := dist_triangle y q qa
      dsimp [r] at hqdist
      linarith [min_le_left (δ / 2) (dist qa qb / 2)]
    rw [heq]
    exact hlocal hyδ
  have hqmem : q ∈ {z : GKEK.Pos d | IsLocalMin U z} := hqmin
  rw [hU.minima] at hqmem
  have hcases : q = qa ∨ q = qb := by simpa using hqmem
  rcases hcases with hqa' | hqb'
  · exact (hqne hqa').elim
  · have hdist' : dist qa qb = dist q qa := by rw [hqb', dist_comm]
    have hlt : dist q qa < dist qa qb / 2 := by
      dsimp [r] at hqdist
      linarith [min_le_right (δ / 2) (dist qa qb / 2)]
    rw [← hdist'] at hlt
    linarith

private theorem corEkUniform_hamiltonianContinuous {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) : Continuous (GKEK.ham U) := by
  have hUc : Continuous U := LocallyLipschitz.continuous hU.lip
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hUc.comp (WithLp.continuous_fst 2 _ _)).add
    (((continuous_norm.comp (WithLp.continuous_snd 2 _ _)).pow 2).div_const 2)

private theorem corEkUniform_terminalClosed {d : ℕ} (U : GKEK.Pos d → ℝ)
    (lam : ℝ) (q : GKEK.Pos d) (A : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam q A) : IsClosed A := by
  obtain ⟨θ, r, hθ, hr, hAeq⟩ := hA.1
  rw [hAeq, GKEK.tiltedEllipsoid]
  apply isClosed_le
  · have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
      WithLp.continuous_snd 2 _ _
    have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) := hq.sub continuous_const
    have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
      hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  · exact continuous_const

private theorem corEkUniform_wellsDisjoint {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) :
    Disjoint (GKEK.well U lam (GKEK.Phase.mk qa 0))
      (GKEK.well U lam (GKEK.Phase.mk qb 0)) := by
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let xb : GKEK.Phase d := GKEK.Phase.mk qb 0
  let sublevel : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ lam}
  let mid : ℝ := (lam + GKEK.Raw.commHeight U xa xb) / 2
  let openSublevel : Set (GKEK.Phase d) := {x | GKEK.ham U x < mid}
  have hqaLam : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
  have hqbLam : U qb < lam := lt_of_le_of_lt (le_max_right _ _) hlevel.1
  have hxaSublevel : xa ∈ sublevel := by
    dsimp [sublevel, xa]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hqaLam.le
  have hxbSublevel : xb ∈ sublevel := by
    dsimp [sublevel, xb]
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hqbLam.le
  have hlamMid : lam < mid := by
    dsimp [mid]
    linarith [hlevel.2]
  have hmidHeight : mid < GKEK.Raw.commHeight U xa xb := by
    dsimp [mid]
    linarith [hlevel.2]
  have hsublevelOpen : IsOpen openSublevel := by
    apply isOpen_lt (corEkUniform_hamiltonianContinuous U qa qb hU) continuous_const
  have hsublevelSubset : sublevel ⊆ openSublevel := by
    intro x hx
    exact lt_of_le_of_lt hx hlamMid
  have hxaOpen : xa ∈ openSublevel := hsublevelSubset hxaSublevel
  have hxbOpen : xb ∈ openSublevel := hsublevelSubset hxbSublevel
  apply Set.disjoint_left.mpr
  intro x hxaWell hxbWell
  have hcomponentsEq : GKEK.well U lam xa = GKEK.well U lam xb := by
    change connectedComponentIn sublevel xa = connectedComponentIn sublevel xb
    exact (connectedComponentIn_eq hxaWell).trans (connectedComponentIn_eq hxbWell).symm
  have hxbInQaWell : xb ∈ GKEK.well U lam xa := by
    rw [hcomponentsEq]
    exact mem_connectedComponentIn hxbSublevel
  have hqaWellInOpen : GKEK.well U lam xa ⊆ openSublevel := by
    change connectedComponentIn sublevel xa ⊆ openSublevel
    exact (connectedComponentIn_subset sublevel xa).trans hsublevelSubset
  have hqaWellPreconnected : IsPreconnected (GKEK.well U lam xa) := by
    change IsPreconnected (connectedComponentIn sublevel xa)
    exact isPreconnected_connectedComponentIn
  have hqaWellInOpenComponent :
      GKEK.well U lam xa ⊆ connectedComponentIn openSublevel xa :=
    hqaWellPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hxaSublevel) hqaWellInOpen
  have hxbInOpenComponent : xb ∈ connectedComponentIn openSublevel xa :=
    hqaWellInOpenComponent hxbInQaWell
  have hopenComponentOpen : IsOpen (connectedComponentIn openSublevel xa) :=
    hsublevelOpen.connectedComponentIn
  have hopenComponentConnected : IsConnected (connectedComponentIn openSublevel xa) :=
    isConnected_connectedComponentIn_iff.mpr hxaOpen
  have hopenComponentPathConnected :
      IsPathConnected (connectedComponentIn openSublevel xa) :=
    hopenComponentOpen.isConnected_iff_isPathConnected.mp hopenComponentConnected
  have hjoined : JoinedIn (connectedComponentIn openSublevel xa) xa xb :=
    hopenComponentPathConnected.joinedIn xa (mem_connectedComponentIn hxaOpen)
      xb hxbInOpenComponent
  obtain ⟨σPath, hσPath⟩ :=
    hjoined.mono (connectedComponentIn_subset openSublevel xa)
  let σ : C(unitInterval, GKEK.Phase d) := σPath.toContinuousMap
  have hσzero : σ 0 = xa := by simp [σ]
  have hσone : σ 1 = xb := by simp [σ]
  have hσBelow : ∀ t : unitInterval, GKEK.ham U (σ t) < mid := by
    intro t
    exact hσPath t
  have hσBounded (τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb}) :
      BddAbove (Set.range fun t : unitInterval => GKEK.ham U (τ.1 t)) := by
    have hcont : Continuous fun t : unitInterval => GKEK.ham U (τ.1 t) :=
      (corEkUniform_hamiltonianContinuous U qa qb hU).comp τ.1.continuous
    exact (isCompact_range hcont).bddAbove
  have hpathHeightBddBelow :
      BddBelow (Set.range fun
        τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
          ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) := by
    refine ⟨max (GKEK.ham U xa) (GKEK.ham U xb), ?_⟩
    rintro y ⟨τ, rfl⟩
    have hbdd := hσBounded τ
    apply max_le
    · calc
        GKEK.ham U xa = GKEK.ham U (τ.1 0) := by rw [τ.2.1]
        _ ≤ ⨆ t : unitInterval, GKEK.ham U (τ.1 t) := le_ciSup hbdd 0
    · calc
        GKEK.ham U xb = GKEK.ham U (τ.1 1) := by rw [τ.2.2]
        _ ≤ ⨆ t : unitInterval, GKEK.ham U (τ.1 t) := le_ciSup hbdd 1
  let σEndpoints : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} :=
    ⟨σ, ⟨hσzero, hσone⟩⟩
  have hheightLe : GKEK.Raw.commHeight U xa xb ≤
      ⨆ t : unitInterval, GKEK.ham U (σ t) := by
    change sInf (Set.range fun
      τ : {τ : C(unitInterval, GKEK.Phase d) // τ 0 = xa ∧ τ 1 = xb} =>
        ⨆ t : unitInterval, GKEK.ham U (τ.1 t)) ≤ _
    exact csInf_le hpathHeightBddBelow ⟨σEndpoints, rfl⟩
  have hsupLe : (⨆ t : unitInterval, GKEK.ham U (σ t)) ≤ mid :=
    ciSup_le fun t => (hσBelow t).le
  have hcontr : GKEK.Raw.commHeight U xa xb ≤ mid := hheightLe.trans hsupLe
  exact (not_lt_of_ge hcontr) hmidHeight

private theorem corEkUniform_terminalGeometry {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) :
    IsClosed B ∧ GKEK.Phase.mk qa 0 ∉ B := by
  have hBclosed : IsClosed B := corEkUniform_terminalClosed U lam qb B hB
  have hwellDisjoint := corEkUniform_wellsDisjoint U qa qb hU lam hlevel
  have hxaWell : GKEK.Phase.mk qa 0 ∈ GKEK.well U lam (GKEK.Phase.mk qa 0) := by
    apply mem_connectedComponentIn
    have hqaLam : U qa < lam := lt_of_le_of_lt (le_max_left _ _) hlevel.1
    simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hqaLam.le
  have hxaNotB : GKEK.Phase.mk qa 0 ∉ B := by
    intro hxaB
    exact hwellDisjoint.notMem_of_mem_left hxaWell (hB.2 hxaB)
  exact ⟨hBclosed, hxaNotB⟩

private theorem corEkUniform_auxTerminal {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) :
    ∃ A : Set (GKEK.Phase d), GKEK.IsTerminal U lam qa A := by
  have hham : Continuous (GKEK.ham U) := by
    have hUc : Continuous U := LocallyLipschitz.continuous hU.lip
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUc.comp (WithLp.continuous_fst 2 _ _)).add
      (((continuous_norm.comp (WithLp.continuous_snd 2 _ _)).pow 2).div_const 2)
  have hhamPair : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.ham U (WithLp.toLp 2 z)) :=
    hham.comp (WithLp.prod_continuous_toLp 2 _ _)
  have hcenter : GKEK.ham U (GKEK.Phase.mk qa 0) < lam := by
    rw [show GKEK.ham U (GKEK.Phase.mk qa 0) = U qa by
      simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]]
    exact lt_of_le_of_lt (le_max_left _ _) hlevel.1
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_lt hhamPair continuous_const) (qa, 0) hcenter
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  let C : Set (GKEK.Phase d) :=
    WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ
  have hCpre : IsPreconnected C :=
    ((convex_ball _ _).isPreconnected).image _
      (WithLp.prod_continuous_toLp 2 _ _).continuousOn
  have hxaC : xa ∈ C := by
    exact ⟨(qa, 0), Metric.mem_ball_self hδ, rfl⟩
  have hCwell : C ⊆ GKEK.well U lam xa := by
    apply hCpre.subset_connectedComponentIn hxaC
    rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).le
  refine ⟨GKEK.tiltedEllipsoid qa 1 (δ / 4),
    ⟨⟨1, δ / 4, one_pos, by positivity, rfl⟩, ?_⟩⟩
  intro x hx
  apply hCwell
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, one_smul] at hx
  refine ⟨WithLp.ofLp x, ?_, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
  have hqnonneg := norm_nonneg (x.q - qa)
  have hpnonneg := norm_nonneg (x.p + (x.q - qa))
  have hpbound : ‖x.p‖ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := by
    calc
      ‖x.p‖ = ‖(x.p + (x.q - qa)) - (x.q - qa)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := norm_sub_le _ _
  have hqbound : ‖x.q - qa‖ ≤ δ / 4 := by nlinarith
  have hp'bound : ‖x.p + (x.q - qa)‖ ≤ δ / 4 := by nlinarith
  exact max_lt (by change ‖x.q - qa‖ < δ; linarith)
    (by change ‖x.p‖ < δ; linarith)

private theorem corEkUniform_cube_subset_ball {d : ℕ} (U : GKEK.Pos d → ℝ)
    (xa : GKEK.Phase d) (ρ rq rp b₁ : ℝ) (Q : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xa rq rp)
    (_hcenter : xa ∈ Q) (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hρ : 0 < ρ)
    (hsphere : ∀ x, dist x xa = ρ → b₁ < GKEK.ham U x) :
    Q ⊆ Metric.closedBall xa ρ := by
  intro x hx
  by_contra hxball
  have hρx : ρ < dist x xa := by
    exact lt_of_not_ge (by simpa [Metric.mem_closedBall] using hxball)
  have hdistpos : 0 < dist x xa := lt_trans hρ hρx
  let t : ℝ := ρ / dist x xa
  have htpos : 0 < t := div_pos hρ hdistpos
  have htlt : t < 1 := (div_lt_one hdistpos).2 hρx
  let y : GKEK.Phase d := xa + t • (x - xa)
  have hxcoords := (GKEK.Internal.Wells.mem_phaseProductCube xa x rq rp).mp
    (by simpa [hQ] using hx)
  have hyQ : y ∈ Q := by
    rw [hQ, GKEK.Internal.Wells.mem_phaseProductCube]
    constructor
    · intro i
      have hlin : y.q i - xa.q i = t * (x.q i - xa.q i) := by
        simp [y, GKEK.Phase.q]
      rw [hlin, abs_mul, abs_of_nonneg htpos.le]
      have hmul := mul_nonneg (abs_nonneg (x.q i - xa.q i)) (sub_nonneg.mpr htlt.le)
      nlinarith [hxcoords.1 i]
    · intro i
      have hlin : y.p i - xa.p i = t * (x.p i - xa.p i) := by
        simp [y, GKEK.Phase.p]
      rw [hlin, abs_mul, abs_of_nonneg htpos.le]
      have hmul := mul_nonneg (abs_nonneg (x.p i - xa.p i)) (sub_nonneg.mpr htlt.le)
      nlinarith [hxcoords.2 i]
  have hySphere : dist y xa = ρ := by
    have hnorm : ‖x - xa‖ = dist x xa := (dist_eq_norm x xa).symm
    calc
      dist y xa = ‖y - xa‖ := dist_eq_norm _ _
      _ = ‖t • (x - xa)‖ := by simp [y]
      _ = t * ‖x - xa‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg htpos.le]
      _ = t * dist x xa := by rw [hnorm]
      _ = ρ := by
        dsimp [t]
        exact div_mul_cancel₀ ρ (ne_of_gt hdistpos)
  have hyLow : GKEK.ham U y < b₁ := hQsub (subset_closure hyQ)
  exact (not_lt_of_ge (le_of_lt (hsphere y hySphere))) hyLow

/-- Corollary (cor:ek-uniform): the fixed neighborhood and uniform relative exponential bound for
the selected hitting time. -/
theorem corEKUniform {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb) (B : Set (GKEK.Phase d)) :
    (∃ lam : ℝ, GKEK.IsLevel U qa qb lam ∧ GKEK.IsTerminal U lam qb B) →
    ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ V₀ : Set (GKEK.Phase d), ∃ Δ₀ : ℝ,
      0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧
      (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
        GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
          (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) → x = GKEK.Phase.mk qa 0)) ∧
      GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
      0 < rq ∧ 0 < rp ∧
      Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧
      IsOpen Q₀ ∧ IsOpen V₀ ∧ GKEK.Phase.mk qa 0 ∈ V₀ ∧ closure V₀ ⊆ Q₀ ∧
      V₀ ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
      Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ ∧
      ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel U qa qb lam →
        GKEK.IsTerminal U lam qb B →
        ∀ (_hcase :
          (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
            GKEK.CuspSaddle hdP U qa qb) ∨
          (∃ hdP : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1,
            GKEK.Internal.Assembly.SeparableCuspSaddle hdP U qa qb) ∨
          ∃ hdΦ : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1,
            ∃ z n : GKEK.Phase d,
            ∃ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
            ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
            ∃ Hs a rs : ℝ, ∃ I : (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
              GKEK.DiffusiveSaddle hdΦ U γ qa qb z n E P Hs a rs I),
        ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
          ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
            (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
            ∀ ε, 0 < ε → ε < ε₀ →
              let rawT : GKEK.Phase d → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x;
              let T : GKEK.Phase d → ℝ := fun x => (rawT x).toReal;
              rawT (GKEK.Phase.mk qa 0) < ⊤ ∧ 0 < T (GKEK.Phase.mk qa 0) ∧
                ContinuousOn T V₀ ∧
                ∀ x ∈ V₀, rawT x < ⊤ ∧
                  |T x / T (GKEK.Phase.mk qa 0) - 1| ≤ C * Real.exp (-c₀ / ε) := by
  intro hcommon
  obtain ⟨lamCommon, hlevelCommon, hterminalCommon⟩ := hcommon
  obtain ⟨hBclosed, hxaNotB⟩ :=
    corEkUniform_terminalGeometry U qa qb hU lamCommon hlevelCommon B hterminalCommon
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, V₀, Δ₀, hρ, hdisj, hmin, hcenter,
    hb12, hb23, hb3sphere, hrq, hrp, hQeq, hQopen, hVopen, hxaV, hVQ,
    hQsub, hΔeq, hΔpos⟩ :=
      GKEK.Internal.Assembly.ekUniform_chooseNeighborhood hd U qa qb hU B hBclosed
        (by simpa [xa] using hxaNotB)
  have hSphere : ∀ x, dist x xa = ρ → b₁ < GKEK.ham U x := by
    intro x hx
    have hxball : x ∈ Metric.closedBall xa ρ :=
      Metric.mem_closedBall.mpr (le_of_eq hx)
    have hminx := hmin x hxball
    have hneq : GKEK.ham U xa ≠ GKEK.ham U x := by
      intro heq
      have hxeq : x = xa := hminx.2 heq.symm
      have hzero : dist x xa = 0 := by simp [hxeq]
      rw [hx] at hzero
      exact hρ.ne' hzero
    have hsphereMem : GKEK.ham U x ∈
        GKEK.ham U '' Metric.sphere xa ρ :=
      ⟨x, Metric.mem_sphere.mpr hx, rfl⟩
    have hSbelow : BddBelow (GKEK.ham U '' Metric.sphere xa ρ) := by
      refine ⟨GKEK.ham U xa, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact (hmin z (Metric.mem_closedBall.mpr
        (le_of_eq (Metric.mem_sphere.mp hz)))).1
    have hinf : sInf (GKEK.ham U '' Metric.sphere xa ρ) ≤ GKEK.ham U x :=
      csInf_le hSbelow hsphereMem
    have hb1b3 : b₁ < b₃ := lt_trans hb12 hb23
    exact lt_trans hb1b3 (lt_of_lt_of_le hb3sphere hinf)
  have hxaQ : xa ∈ Q₀ := by
    rw [hQeq, GKEK.Internal.Wells.mem_phaseProductCube]
    constructor <;> intro i <;> simp [xa, hrq, hrp]
  have hQball : Q₀ ⊆ Metric.closedBall xa ρ :=
    corEkUniform_cube_subset_ball U xa ρ rq rp b₁ Q₀ hQeq hxaQ hQsub hρ hSphere
  have hVavoid : V₀ ⊆ Bᶜ := by
    intro x hx
    have hxQ : x ∈ Q₀ := hVQ (subset_closure hx)
    have hxball := hQball hxQ
    intro hxB
    exact (Set.disjoint_left.mp hdisj hxball) hxB
  refine ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, V₀, Δ₀, hρ, hdisj, hmin,
    hcenter, hb12, hb23, hb3sphere, hrq, hrp, hQeq, hQopen, hVopen,
    hxaV, hVQ, hVavoid, hQsub, hΔeq, hΔpos, ?_⟩
  intro γ hγ lam hlevel hterminal hcase c₀ hc₀ hc₀Δ
  obtain ⟨rStrict, hrStrict, hStrict⟩ := corEkUniform_strictMinimum U qa qb hU
  have hcurrentGeometry := corEkUniform_terminalGeometry U qa qb hU lam hlevel B hterminal
  have hSphere3 : ∀ x, dist x xa = ρ → b₃ < GKEK.ham U x := by
    intro x hx
    have hsphereMem : GKEK.ham U x ∈
        GKEK.ham U '' Metric.sphere xa ρ :=
      ⟨x, Metric.mem_sphere.mpr hx, rfl⟩
    have hSbelow : BddBelow (GKEK.ham U '' Metric.sphere xa ρ) := by
      refine ⟨GKEK.ham U xa, ?_⟩
      rintro y ⟨z, hz, rfl⟩
      exact (hmin z (Metric.mem_closedBall.mpr
        (le_of_eq (Metric.mem_sphere.mp hz)))).1
    exact lt_of_lt_of_le hb3sphere (csInf_le hSbelow hsphereMem)
  have hflat := GKEK.Internal.Wells.poisson_flatness hd U hU.lip γ hγ qa
    ⟨rStrict, hrStrict, hStrict⟩ Bᶜ (hBclosed.isOpen_compl)
    (by simpa [xa] using hcurrentGeometry.2)
    ρ hρ (by
      intro x hx
      exact (Set.disjoint_left.mp hdisj hx))
    (by
      intro x hx hxne
      have hmx := hmin x hx
      have hne : GKEK.ham U xa ≠ GKEK.ham U x := by
        intro heq
        exact hxne (hmx.2 heq.symm)
      exact lt_of_le_of_ne hmx.1 hne)
    b₁ b₂ b₃ rq rp xa
    ⟨hcenter, hb12, hb23, hSphere3⟩ hrq hrp Q₀ V₀ hQeq hQopen hxaQ hQsub
    hVopen hxaV hVQ (by simpa [hΔeq] using hΔpos)
  rcases hflat with ⟨C₀, εbar, hεbar, hεbarle, _, hExpo⟩
  have hc₀flat : c₀ < (b₁ - sSup (GKEK.ham U '' Q₀)) / 4 := by
    simpa [hΔeq] using hc₀Δ
  obtain ⟨Cc, εc, hεc, hεcle, hExpoUse⟩ := hExpo c₀ hc₀ hc₀flat
  let C : ℝ := |Cc| + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, εc, hCpos, hεc, ?_⟩
  intro w hw ε hε hεsmall
  let rawT : GKEK.Phase d → ℝ≥0∞ := fun x => GKEK.Raw.hitTime (w ε) x
  let T : GKEK.Phase d → ℝ := fun x => (rawT x).toReal
  have hwε : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
    intro k hk
    exact hw ε hε k hk
  let occ := GKEK.Internal.Assembly.infiniteTimeOccupation
    (GKEK.Internal.Assembly.selectedKilledEvolution w ε)
  let Tε : GKEK.Phase d → ℝ := fun x => occ x |>.toReal
  obtain ⟨Aaux, hAaux⟩ := corEkUniform_auxTerminal U qa qb hU lam hlevel
  have havg := GKEK.Internal.Assembly.ekAveragingLemma U qa qb hU γ ε hγ hε
    lam hlevel Aaux B hAaux hterminal w hwε
  have hlocal : GKEK.IsLocalPoissonSolution Bᶜ U γ ε Tε :=
    ⟨havg.2.2.1, havg.2.2.2.1⟩
  have hnonneg : ∀ᵐ x ∂(volume.restrict Bᶜ), 0 ≤ Tε x := by
    apply (ae_restrict_iff' (hBclosed.isOpen_compl).measurableSet).2
    filter_upwards with x
    intro hx
    exact (havg.1 x hx).2.2.2.1
  have hflatUse := hExpoUse ε hε hεsmall Tε hlocal hnonneg
  obtain ⟨T', hT'contD, hT'ae, hT'pos, hT'sup⟩ := hflatUse
  have hD : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hballD : Metric.closedBall xa ρ ⊆ Bᶜ := by
    intro x hx
    exact (Set.disjoint_left.mp hdisj hx)
  have hclosureVball : closure V₀ ⊆ Metric.closedBall xa ρ :=
    hVQ.trans hQball
  have hclosureVD : closure V₀ ⊆ Bᶜ := hclosureVball.trans hballD
  have hVcompact : IsCompact (closure V₀) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, Metric.isBounded_closedBall.subset hclosureVball⟩
  have hT'contK : ContinuousOn T' (closure V₀) := hT'contD.mono hclosureVD
  obtain ⟨M, hM⟩ := hVcompact.exists_bound_of_continuousOn hT'contK
  have hcanonical : EqOn Tε T V₀ := by
    intro x hx
    have hpoint := (havg.1 x (hVavoid hx)).2.2.2.2
    simpa [T, Tε] using hpoint
  have hTcont : ContinuousOn T V₀ := by
    apply (havg.2.1.mono hVavoid).congr
    intro x hx
    exact (hcanonical hx).symm
  have hDmeas := hD.measurableSet
  have hAEvol : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
      x ∈ V₀ → T' x = Tε x := by
    have hAEonD : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
        x ∈ Bᶜ → T' x = Tε x :=
      (ae_restrict_iff' hDmeas).mp hT'ae
    filter_upwards [hAEonD] with x hx
    intro hxV
    exact hx (hVavoid hxV)
  have hAEV : T' =ᵐ[volume.restrict V₀] Tε :=
    (ae_restrict_iff' hVopen.measurableSet).2 hAEvol
  have hEqOnRep : EqOn T' Tε V₀ :=
    Measure.eqOn_open_of_ae_eq hAEV hVopen (hT'contD.mono hVavoid)
      ((havg.2.1.mono hVavoid))
  have hEqOn : EqOn T' T V₀ := by
    intro x hx
    exact (hEqOnRep hx).trans (hcanonical hx)
  have hdenom : 0 < T' xa := hT'pos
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
        simp [abs_div, abs_of_pos hdenom]
      _ ≤ M / T' xa + 1 := by gcongr
  have hpointBound : ∀ x ∈ V₀,
      |T x / T xa - 1| ≤ C * Real.exp (-c₀ / ε) := by
    intro x hx
    have hbound' : |T' x / T' xa - 1| ≤
        sSup (Set.image (fun y => |T' y / T' xa - 1|) V₀) :=
      le_csSup hImageBdd ⟨x, hx, rfl⟩
    have hbound := le_trans hbound' hT'sup
    have hfactor : Cc ≤ C := by
      dsimp [C]
      linarith [le_abs_self Cc]
    have hexp : 0 ≤ Real.exp (-c₀ / ε) := (Real.exp_pos _).le
    have hscaled : Cc * Real.exp (-c₀ / ε) ≤ C * Real.exp (-c₀ / ε) :=
      mul_le_mul_of_nonneg_right hfactor hexp
    rw [← hEqOn hx, ← hEqOn hxaV]
    exact hbound.trans hscaled
  change rawT xa < ⊤ ∧ 0 < T xa ∧ ContinuousOn T V₀ ∧
    ∀ x ∈ V₀, rawT x < ⊤ ∧
      |T x / T xa - 1| ≤ C * Real.exp (-c₀ / ε)
  refine ⟨(havg.1 xa (hVavoid hxaV)).2.1,
    ?_, hTcont, ?_⟩
  · rw [← hEqOn hxaV]
    exact hT'pos
  · intro x hx
    refine ⟨(havg.1 x (hVavoid hx)).2.1, hpointBound x hx⟩

end GKEK.Internal.Assembly

end
