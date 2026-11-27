/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTransportStep

/-!
# Transport along the access-tube interval
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

private def accessTubeTransportClamp (a b t : ℝ) : ℝ := max a (min b t)

private noncomputable def accessTubeTransportNode (a c b : ℝ) (N k : ℕ) (t : ℝ) : ℝ :=
  c + ((k : ℝ) / N) * (accessTubeTransportClamp a b t - c)

private noncomputable def accessTubeTransportIter {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (T : F × F → F →L[ℝ] F) (v : ℝ → F)
    (a c b : ℝ) (N k : ℕ) (t : ℝ) : F →L[ℝ] F :=
  Nat.rec (motive := fun _ => ℝ → F →L[ℝ] F)
    (fun _ => ContinuousLinearMap.id ℝ F)
    (fun j B u => T (v (accessTubeTransportNode a c b N j u),
      v (accessTubeTransportNode a c b N (j + 1) u)) * B u) k t

private lemma accessTubeTransportClamp_mem (a b t : ℝ) (hab : a ≤ b) :
    accessTubeTransportClamp a b t ∈ Icc a b := by
  dsimp [accessTubeTransportClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le_iff.mpr ⟨hab, min_le_left _ _⟩

private lemma accessTubeTransportClamp_eq (a b t : ℝ) (ht : t ∈ Icc a b) :
    accessTubeTransportClamp a b t = t := by
  dsimp [accessTubeTransportClamp]
  rw [min_eq_right ht.2, max_eq_right ht.1]

private lemma accessTubeTransportConvex_mem {l r x y θ : ℝ}
    (hx : x ∈ Icc l r) (hy : y ∈ Icc l r) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x + θ * (y - x) ∈ Icc l r := by
  have hleftx : 0 ≤ (1 - θ) * (x - l) :=
    mul_nonneg (by linarith) (by linarith [hx.1])
  have hlefty : 0 ≤ θ * (y - l) := mul_nonneg hθ0 (by linarith [hy.1])
  have hrightx : 0 ≤ (1 - θ) * (r - x) :=
    mul_nonneg (by linarith) (by linarith [hx.2])
  have hrighty : 0 ≤ θ * (r - y) := mul_nonneg hθ0 (by linarith [hy.2])
  constructor <;> nlinarith

private lemma accessTubeTransportNode_mem {a c b : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hcb : c ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (t : ℝ) : accessTubeTransportNode a c b N k t ∈ Icc a b := by
  have hclamp := accessTubeTransportClamp_mem a b t hab
  have hθ0 : 0 ≤ (k : ℝ) / N :=
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (Nat.zero_le N))
  have hθ1 : (k : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).2 (by exact_mod_cast hk)
  have hnode : accessTubeTransportNode a c b N k t =
      c + ((k : ℝ) / N) * (accessTubeTransportClamp a b t - c) := rfl
  rw [hnode]
  exact accessTubeTransportConvex_mem ⟨hac, hcb⟩ hclamp hθ0 hθ1

private lemma accessTubeTransportNode_mem_Icc {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {N k : ℕ}
    (hN : 0 < N) (hk : k ≤ N) {t : ℝ} (ht : t ∈ Icc c d) :
    accessTubeTransportNode a c b N k t ∈ Icc c d := by
  have hclamp : accessTubeTransportClamp a b t = t := by
    apply accessTubeTransportClamp_eq
    exact ⟨le_trans hac ht.1, le_trans ht.2 hdb⟩
  rw [show accessTubeTransportNode a c b N k t =
    c + ((k : ℝ) / N) * (t - c) by simp [accessTubeTransportNode, hclamp]]
  have hθ0 : 0 ≤ (k : ℝ) / N :=
    div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast (Nat.zero_le N))
  have hθ1 : (k : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).2 (by exact_mod_cast hk)
  exact accessTubeTransportConvex_mem ⟨le_rfl, hcd⟩ ht hθ0 hθ1

private lemma accessTubeTransportNode_mem_ab {a c b : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hcb : c ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (t : ℝ) : accessTubeTransportNode a c b N k t ∈ Icc a b :=
  accessTubeTransportNode_mem hab hac hcb hN hk t

private lemma accessTubeTransportNode_zero {a c b : ℝ} (N : ℕ) (t : ℝ) :
    accessTubeTransportNode a c b N 0 t = c := by
  simp [accessTubeTransportNode]

private lemma accessTubeTransportNode_last {a c b : ℝ} {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Icc a b) : accessTubeTransportNode a c b N N t = t := by
  rw [show accessTubeTransportNode a c b N N t =
    c + ((N : ℝ) / N) * (accessTubeTransportClamp a b t - c) by
      rfl]
  rw [accessTubeTransportClamp_eq a b t ht, div_self (Nat.cast_ne_zero.mpr hN.ne')]
  ring

private lemma accessTubeTransportNode_continuous (a c b : ℝ) (N k : ℕ) :
    Continuous (fun t => accessTubeTransportNode a c b N k t) := by
  fun_prop [accessTubeTransportNode, accessTubeTransportClamp]

private lemma accessTubeTransportFactor_continuous {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a c b : ℝ}
    (T : F × F → F →L[ℝ] F) (hT : ContinuousOn T {p | p.1 ≠ 0})
    (v : ℝ → F) (hv : ContinuousOn v (Icc a b))
    (hv0 : ∀ t ∈ Icc a b, v t ≠ 0) (hab : a ≤ b)
    (hac : a ≤ c) (hcb : c ≤ b) {N k : ℕ} (hN : 0 < N) (hk : k < N) :
    Continuous (fun t => T
      (v (accessTubeTransportNode a c b N k t),
        v (accessTubeTransportNode a c b N (k + 1) t))) := by
  have hnode₀ : ContinuousOn
      (fun t => v (accessTubeTransportNode a c b N k t)) univ :=
    hv.comp (accessTubeTransportNode_continuous a c b N k).continuousOn
      (by
        intro t ht
        exact accessTubeTransportNode_mem_ab hab hac hcb hN (Nat.le_of_lt hk) t)
  have hnode₁ : ContinuousOn
      (fun t => v (accessTubeTransportNode a c b N (k + 1) t)) univ :=
    hv.comp (accessTubeTransportNode_continuous a c b N (k + 1)).continuousOn
      (by
        intro t ht
        exact accessTubeTransportNode_mem_ab hab hac hcb hN (by omega) t)
  have hpair : Continuous fun t : ℝ =>
      (v (accessTubeTransportNode a c b N k t),
        v (accessTubeTransportNode a c b N (k + 1) t)) := by
    exact continuousOn_univ.mp (hnode₀.prodMk hnode₁)
  have hmap : ∀ t, (v (accessTubeTransportNode a c b N k t),
      v (accessTubeTransportNode a c b N (k + 1) t)) ∈ {p | p.1 ≠ 0} := by
    intro t
    apply Set.mem_ofPred.mpr
    apply hv0
    exact accessTubeTransportNode_mem_ab hab hac hcb hN (Nat.le_of_lt hk) t
  have hcomp : ContinuousOn (fun t : ℝ => T
      (v (accessTubeTransportNode a c b N k t),
        v (accessTubeTransportNode a c b N (k + 1) t))) univ :=
    hT.comp hpair.continuousOn (fun t ht => hmap t)
  exact continuousOn_univ.mp hcomp

private lemma accessTubeTransportIter_continuous {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : F × F → F →L[ℝ] F) (v : ℝ → F) (a c b : ℝ) (N : ℕ)
    (hFactor : ∀ k < N, Continuous (fun t => T
      (v (accessTubeTransportNode a c b N k t),
        v (accessTubeTransportNode a c b N (k + 1) t)))) :
    ∀ k ≤ N, Continuous (fun t => accessTubeTransportIter T v a c b N k t) := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact continuous_const
  | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hkprev : k ≤ N := by omega
      change Continuous (fun t => T
        (v (accessTubeTransportNode a c b N k t),
          v (accessTubeTransportNode a c b N (k + 1) t)) *
        accessTubeTransportIter T v a c b N k t)
      exact (hFactor k hk').mul (ih hkprev)

private lemma accessTubeTransportIter_spec {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : F × F → F →L[ℝ] F) (v : ℝ → F) (a c b : ℝ) (N : ℕ)
    (hN : 0 < N) (hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b)
    (hv0 : ∀ t ∈ Icc a b, v t ≠ 0)
    (hMap : ∀ x ≠ (0 : F), ∀ y, T (x, y) x = y)
    (hBij : ∀ x y : F, ‖y - x‖ < ‖x‖ → Function.Bijective (T (x, y)))
    (hStep : ∀ t ∈ Icc a b, ∀ k < N,
      ‖v (accessTubeTransportNode a c b N (k + 1) t) -
        v (accessTubeTransportNode a c b N k t)‖ <
          ‖v (accessTubeTransportNode a c b N k t)‖) :
    ∀ k ≤ N, ∀ t ∈ Icc a b,
      accessTubeTransportIter T v a c b N k t (v c) =
        v (accessTubeTransportNode a c b N k t) ∧
      Function.Bijective (accessTubeTransportIter T v a c b N k t) := by
  intro k
  induction k with
  | zero =>
      intro hk t ht
      have hzero := accessTubeTransportNode_zero (a := a) (c := c) (b := b) N t
      constructor
      · simp [accessTubeTransportIter, hzero]
      · exact Function.bijective_id
  | succ k ih =>
      intro hk t ht
      have hk' : k < N := by omega
      have hkprev : k ≤ N := by omega
      have hprev := ih hkprev t ht
      have hxmem := accessTubeTransportNode_mem_ab hab hac hcb hN
        (Nat.le_of_lt hk') t
      have hymem := accessTubeTransportNode_mem_ab hab hac hcb hN
        (by omega) t
      have hx0 : v (accessTubeTransportNode a c b N k t) ≠ 0 :=
        hv0 _ hxmem
      have hsmall := hStep t ht k hk'
      have hfactorBij : Function.Bijective (T
          (v (accessTubeTransportNode a c b N k t),
            v (accessTubeTransportNode a c b N (k + 1) t))) :=
        hBij _ _ hsmall
      constructor
      · change T
          (v (accessTubeTransportNode a c b N k t),
            v (accessTubeTransportNode a c b N (k + 1) t))
          (accessTubeTransportIter T v a c b N k t (v c)) =
            v (accessTubeTransportNode a c b N (k + 1) t)
        rw [hprev.1]
        exact hMap _ hx0 _
      · change Function.Bijective
          (T
            (v (accessTubeTransportNode a c b N k t),
              v (accessTubeTransportNode a c b N (k + 1) t)) *
            accessTubeTransportIter T v a c b N k t)
        have hmul :
            ⇑(T
              (v (accessTubeTransportNode a c b N k t),
                v (accessTubeTransportNode a c b N (k + 1) t)) *
              accessTubeTransportIter T v a c b N k t) =
              (T
                (v (accessTubeTransportNode a c b N k t),
                  v (accessTubeTransportNode a c b N (k + 1) t))) ∘
                accessTubeTransportIter T v a c b N k t := by
          funext x
          exact mul_apply_eq_comp _ _ x
        rw [hmul]
        exact hfactorBij.comp hprev.2

private lemma accessTubeTransportIter_eq_id {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : F × F → F →L[ℝ] F) (v : ℝ → F) (a c d b : ℝ) (N : ℕ)
    (hN : 0 < N) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hconst : EqOn v (fun _ => v c) (Icc c d))
    (hTId : ∀ x ≠ (0 : F), T (x, x) = ContinuousLinearMap.id ℝ F)
    (hv0 : ∀ t ∈ Icc a b, v t ≠ 0) :
    ∀ k ≤ N, ∀ t ∈ Icc c d,
      accessTubeTransportIter T v a c b N k t = ContinuousLinearMap.id ℝ F := by
  intro k
  induction k with
  | zero =>
      intro hk t ht
      simp [accessTubeTransportIter]
  | succ k ih =>
      intro hk t ht
      have hkprev : k ≤ N := by omega
      have hprev := ih hkprev t ht
      have hxmem := accessTubeTransportNode_mem_Icc hac hcd hdb hN
        hkprev ht
      have hymem := accessTubeTransportNode_mem_Icc (a := a) (c := c)
        (d := d) (b := b) (N := N) (k := k + 1) hac hcd hdb hN
        (by omega) ht
      have hx : v (accessTubeTransportNode a c b N k t) = v c :=
        hconst hxmem
      have hy : v (accessTubeTransportNode a c b N (k + 1) t) = v c :=
        hconst hymem
      have hc0 : v c ≠ 0 :=
        hv0 c ⟨hac, le_trans hcd hdb⟩
      change T
        (v (accessTubeTransportNode a c b N k t),
          v (accessTubeTransportNode a c b N (k + 1) t)) *
        accessTubeTransportIter T v a c b N k t =
        ContinuousLinearMap.id ℝ F
      rw [hx, hy, hTId _ hc0, hprev]
      exact one_mul _

private lemma accessTubeTransportSubdivision {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (a c b : ℝ) (hab : a ≤ b) (hac : a ≤ c) (hcb : c ≤ b)
    (v : ℝ → F) (hv : ContinuousOn v (Icc a b))
    (hv0 : ∀ t ∈ Icc a b, v t ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc a b, ∀ k < N,
      ‖v (accessTubeTransportNode a c b N (k + 1) t) -
        v (accessTubeTransportNode a c b N k t)‖ <
          ‖v (accessTubeTransportNode a c b N k t)‖ := by
  have hnorm : ContinuousOn (fun x => ‖v x‖) (Icc a b) := hv.norm
  have hnonempty : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (isCompact_Icc (a := a) (b := b)).exists_isMinOn hnonempty hnorm
  have hmpos : 0 < ‖v x₀‖ :=
    norm_pos_iff.mpr (hv0 x₀ hx₀)
  have hlower : ∀ x ∈ Icc a b, ‖v x₀‖ ≤ ‖v x‖ := by
    intro x hx
    exact hmin hx
  have hUC : UniformContinuousOn v (Icc a b) :=
    (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hv
  obtain ⟨η, hη, hclose⟩ :=
    (Metric.uniformContinuousOn_iff.mp hUC) (‖v x₀‖) hmpos
  obtain ⟨N, hNgt⟩ := exists_nat_gt ((b - a) / η)
  have hNreal : 0 < (N : ℝ) := by
    have hnonneg : 0 ≤ (b - a) / η :=
      div_nonneg (sub_nonneg.mpr hab) hη.le
    exact lt_of_le_of_lt hnonneg hNgt
  have hN : 0 < N := by exact_mod_cast hNreal
  have hmesh : (b - a) / (N : ℝ) < η := by
    apply (div_lt_iff₀ hNreal).2
    have hmul : b - a < (N : ℝ) * η :=
      (div_lt_iff₀ hη).mp hNgt
    nlinarith [hmul]
  refine ⟨N, hN, ?_⟩
  intro t ht k hk
  have hxmem := accessTubeTransportNode_mem_ab hab hac hcb hN
    (Nat.le_of_lt hk) t
  have hymem := accessTubeTransportNode_mem_ab (a := a) (c := c) (b := b)
    (N := N) (k := k + 1) hab hac hcb hN (by omega) t
  have humem := accessTubeTransportClamp_mem a b t hab
  have hdiff : accessTubeTransportNode a c b N (k + 1) t -
      accessTubeTransportNode a c b N k t =
        (accessTubeTransportClamp a b t - c) / (N : ℝ) := by
    simp only [accessTubeTransportNode]
    push_cast
    ring
  have hdist : dist (accessTubeTransportNode a c b N k t)
      (accessTubeTransportNode a c b N (k + 1) t) =
        |accessTubeTransportClamp a b t - c| / (N : ℝ) := by
    rw [dist_comm, Real.dist_eq, hdiff, abs_div, abs_of_pos hNreal]
  have hgap : |accessTubeTransportClamp a b t - c| ≤ b - a := by
    rw [abs_le]
    constructor <;> nlinarith [humem.1, humem.2, hac, hcb]
  have hdistle :
      |accessTubeTransportClamp a b t - c| / (N : ℝ) ≤ (b - a) / (N : ℝ) :=
    div_le_div_of_nonneg_right hgap hNreal.le
  have hdistlt : dist (accessTubeTransportNode a c b N k t)
      (accessTubeTransportNode a c b N (k + 1) t) < η := by
    rw [hdist]
    exact lt_of_le_of_lt hdistle hmesh
  have hnear := hclose _ hxmem _ hymem hdistlt
  have hnearNorm :
      ‖v (accessTubeTransportNode a c b N (k + 1) t) -
        v (accessTubeTransportNode a c b N k t)‖ < ‖v x₀‖ := by
    simpa [dist_eq_norm, norm_sub_rev] using hnear
  exact lt_of_lt_of_le hnearNorm (hlower _ hxmem)

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a nonvanishing continuous
vector field admits a continuous family of invertible linear transports, fixed on any interval where
the field is constant. -/
theorem accessTubeTransportAlongInterval {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (a c d b : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (v : ℝ → F) (hv : ContinuousOn v (Icc a b))
    (hv0 : ∀ t ∈ Icc a b, v t ≠ 0)
    (hconst : EqOn v (fun _ => v c) (Icc c d)) :
    ∃ B : ℝ → F →L[ℝ] F, Continuous B ∧
      EqOn B (fun _ => ContinuousLinearMap.id ℝ F) (Icc c d) ∧
      ∀ t ∈ Icc a b, B t (v c) = v t ∧ Function.Bijective (B t) := by
  have hcb : c ≤ b := le_trans hcd hdb
  have hab : a ≤ b := le_trans hac hcb
  obtain ⟨T, hTcont, hTId, hTmap, hTbij⟩ :=
    accessTubeTransportStep (F := F)
  obtain ⟨N, hN, hStep⟩ :=
    accessTubeTransportSubdivision a c b hab hac hcb v hv hv0
  have hFactor : ∀ k < N, Continuous (fun t => T
      (v (accessTubeTransportNode a c b N k t),
        v (accessTubeTransportNode a c b N (k + 1) t))) := by
    intro k hk
    exact accessTubeTransportFactor_continuous T hTcont v hv hv0 hab hac hcb hN hk
  let B : ℝ → F →L[ℝ] F :=
    fun t => accessTubeTransportIter T v a c b N N t
  have hBcont : Continuous B := by
    exact accessTubeTransportIter_continuous T v a c b N hFactor N le_rfl
  refine ⟨B, hBcont, ?_, ?_⟩
  · intro t ht
    change accessTubeTransportIter T v a c b N N t =
      ContinuousLinearMap.id ℝ F
    exact accessTubeTransportIter_eq_id T v a c d b N hN hac hcd hdb
      hconst hTId hv0 N le_rfl t ht
  · intro t ht
    have hspec := accessTubeTransportIter_spec T v a c b N hN hab hac hcb
      hv0 hTmap hTbij hStep N le_rfl t ht
    have hend := accessTubeTransportNode_last (a := a) (c := c) (b := b) hN ht
    constructor
    · simpa [B, hend] using hspec.1
    · simpa [B] using hspec.2

end GKEK.Internal.Diffusive

