/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessLowConnectingCurves
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessWellProduct
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.AnchoredCover
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.ClippedPath
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.CompactPathDomain
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.ConnectedPathSet
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.ExteriorMesh
public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.HamiltonianLipschitz
public import GeometricKineticEK.Helper.Wells.Defs

/-! # Exterior cube chains for the kinetic Cauchy--Schwarz access paths -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology Metric MeasureTheory

private theorem kineticCsExteriorCubePositionNormBound {d : ℕ} (x : GKEK.Pos d)
    {r : ℝ} (hr : 0 ≤ r) (hx : ∀ i : Fin d, |x i| ≤ r) :
    ‖x‖ ≤ ((d : ℝ) + 1) * r := by
  have hs : ‖x‖ ^ 2 = ∑ i : Fin d, |x i| ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hsum : ∑ i : Fin d, |x i| ^ 2 ≤ (d : ℝ) * r ^ 2 := by
    calc
      ∑ i : Fin d, |x i| ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact (sq_le_sq₀ (abs_nonneg _) hr).2 (hx i)
      _ = (d : ℝ) * r ^ 2 := by simp
  have hsq : ‖x‖ ^ 2 ≤ ((d : ℝ) + 1) ^ 2 * r ^ 2 := by
    rw [hs]
    calc
      ∑ i : Fin d, |x i| ^ 2 ≤ (d : ℝ) * r ^ 2 := hsum
      _ ≤ ((d : ℝ) + 1) ^ 2 * r ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
        nlinarith [sq_nonneg (d : ℝ)]
  nlinarith [norm_nonneg x, mul_nonneg (by positivity : 0 ≤ (d : ℝ) + 1) hr]

private theorem kineticCsExteriorCubePhaseDistanceBound {d : ℕ}
    (x y : GKEK.Phase d) {r : ℝ} (hr : 0 ≤ r)
    (hq : ∀ i : Fin d, |x.q i - y.q i| ≤ r)
    (hp : ∀ i : Fin d, |x.p i - y.p i| ≤ r) :
    dist x y ≤ 5 * ((d : ℝ) + 1) * r := by
  have hqnorm := kineticCsExteriorCubePositionNormBound (x.q - y.q) hr hq
  have hpnorm := kineticCsExteriorCubePositionNormBound (x.p - y.p) hr hp
  have hprod : ‖x - y‖ ^ 2 = ‖x.q - y.q‖ ^ 2 + ‖x.p - y.p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [GKEK.Phase.q, GKEK.Phase.p]
  rw [dist_eq_norm]
  have hD : 0 ≤ ((d : ℝ) + 1) * r := by positivity
  have hqSq := (sq_le_sq₀ (norm_nonneg (x.q - y.q)) hD).2 hqnorm
  have hpSq := (sq_le_sq₀ (norm_nonneg (x.p - y.p)) hD).2 hpnorm
  have hfinal : ‖x - y‖ ^ 2 ≤ (5 * ((d : ℝ) + 1) * r) ^ 2 := by
    rw [hprod]
    nlinarith [hqSq, hpSq, sq_nonneg (((d : ℝ) + 1) * r)]
  exact (sq_le_sq₀ (norm_nonneg (x - y)) (by positivity)).1 hfinal

private theorem kineticCsExteriorCubeDoubledMetricBound {d : ℕ}
    (c x : GKEK.Phase d) {r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ GKEK.Internal.Wells.phaseProductCube c (2 * r) (2 * r)) :
    dist x c ≤ 10 * ((d : ℝ) + 1) * r := by
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
  calc
    dist x c ≤ 5 * ((d : ℝ) + 1) * (2 * r) :=
      kineticCsExteriorCubePhaseDistanceBound x c (by positivity) (fun i => (hx.1 i).le)
        (fun i => (hx.2 i).le)
    _ = 10 * ((d : ℝ) + 1) * r := by ring

private theorem kineticCsExteriorCubeHamLipschitzOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖GKEK.ham U x - GKEK.ham U y‖ ≤ L * dist x y := by
  have hqLip : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.fstL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.q] using hL
  have hpLip : LocallyLipschitz (fun x : GKEK.Phase d => x.p) := by
    let L : GKEK.Phase d →L[ℝ] GKEK.Pos d := WithLp.sndL 2 ℝ _ _
    have hL : LocallyLipschitz (fun x : GKEK.Phase d => L x) :=
      L.lipschitzWith.locallyLipschitz
    simpa [L, GKEK.Phase.p] using hL
  have hnorm : LipschitzWith 1 (fun p : GKEK.Pos d => ‖p‖) :=
    LipschitzWith.of_dist_le_mul fun p q => by
      rw [Real.dist_eq]
      simpa [dist_eq_norm] using abs_norm_sub_norm_le p q
  have hkineticLip : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hnormLip := hnorm.locallyLipschitz.comp hpLip
    have hsquare : ContDiff ℝ 1 (fun t : ℝ => t ^ 2) := by fun_prop
    have hdivide : ContDiff ℝ 1 (fun t : ℝ => t / 2) := by fun_prop
    simpa [Function.comp_def] using
      hdivide.locallyLipschitz.comp (hsquare.locallyLipschitz.comp hnormLip)
  have hhamLip : LocallyLipschitz (GKEK.ham U) := by
    change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUlip.comp hqLip).add hkineticLip
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    hhamLip.locallyLipschitzOn
  refine ⟨(L : ℝ), L.2, ?_⟩
  · intro x hx y hy
    have h := hL.dist_le_mul x hx y hy
    simpa only [Real.dist_eq, Real.norm_eq_abs] using h

private theorem kineticCsExteriorCubeSaddleBridgeCompact {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    IsCompact (closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) := by
  obtain ⟨r₀, g, G, ω, hr₀, _hgconv, _hGconv, _hgnonneg, _hGnonneg,
    _hgzero, _hGzero, hgbounded, hGbounded, _hHs, _hωmono, _hωnonneg,
    _hωzero, _hωlimit, _happrox, hrs, h4rs, _hωsmall, hIY, _hglobal, _hdefect⟩ :=
    hSaddle.profiles
  have h4r₀ : 4 * rstar < r₀ := h4rs
  have hIbounded : Bornology.IsBounded IY.1 := by
    rw [hIY]
    apply hgbounded.subset
    intro s hs
    change g s < 4 * rstar at hs
    exact hs.trans h4r₀
  have hYbounded : Bornology.IsBounded IY.2 := by
    rw [hIY]
    apply hGbounded.subset
    intro y hy
    change G y < rstar at hy
    exact hy.trans (by linarith [h4r₀])
  have hIcompact : IsCompact (closure IY.1) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hIbounded.closure⟩
  have hYcompact : IsCompact (closure IY.2) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hYbounded.closure⟩
  let f : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → GKEK.Phase d :=
    fun x => z + P (WithLp.toLp 2 x)
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_const.add (P.continuous.comp (WithLp.prod_continuous_toLp 2 ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))))
  have hK : IsCompact (f '' (closure IY.1 ×ˢ closure IY.2)) :=
    (hIcompact.prod hYcompact).image hf
  have hsubset : ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) ⊆
      f '' (closure IY.1 ×ˢ closure IY.2) := by
    rintro x ⟨c, ⟨xy, hxy, rfl⟩, rfl⟩
    rcases hxy with ⟨hs, hy⟩
    exact ⟨xy, ⟨subset_closure hs, subset_closure hy⟩, rfl⟩
  have hclosure := closure_minimal hsubset hK.isClosed
  exact hK.of_isClosed_subset isClosed_closure hclosure

private theorem kineticCsExteriorCubeTerminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (A : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam q A) : IsClosed A := by
  rcases hA.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  apply isClosed_le
  · have hq : Continuous (fun x : GKEK.Phase d => x.q - q) :=
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).sub continuous_const
    have hp : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).add
        ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq)
    exact (continuous_norm.comp hq).pow 2 |>.add ((continuous_norm.comp hp).pow 2)
  · exact continuous_const

private theorem kineticCsExteriorCubeCompactClearance {d : ℕ}
    (K F : Set (GKEK.Phase d)) (hK : IsCompact K) (hF : IsClosed F)
    (hKF : Disjoint K F) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ y ∈ F, ε ≤ dist x y := by
  obtain ⟨ε, hε, hsep⟩ := exists_pos_forall_lt_edist hK hF hKF
  refine ⟨ε, by exact_mod_cast hε, ?_⟩
  intro x hx y hy
  have h' : (ε : ENNReal) < ENNReal.ofReal (dist x y) := by
    simpa [edist_dist] using hsep x hx y hy
  have hreal : (ε : ℝ) < dist x y := ENNReal.coe_lt_ofReal.mp h'
  exact hreal.le

private theorem kineticCsExteriorCubeConnectedCoverChain {d : ℕ} {ι : Type*}
    (S : Set (GKEK.Phase d)) (Q : ι → Set (GKEK.Phase d))
    (hS : IsPreconnected S) (hQ : ∀ i, IsPreconnected (Q i))
    (hopen : ∀ i, IsOpen (Q i)) (hcover : S ⊆ ⋃ i, Q i)
    (hhit : ∀ i, (S ∩ Q i).Nonempty) (i j : ι)
    (hi : (Q i).Nonempty) (hj : (Q j).Nonempty) :
    Relation.TransGen (fun i j => (Q i ∩ Q j).Nonempty) i j := by
  let T : Option ι → Set (GKEK.Phase d) := fun o => o.elim S Q
  have hT : ∀ o, IsPreconnected (T o) := by
    intro o
    cases o with
    | none => exact hS
    | some i => exact hQ i
  have hrel : ∀ o p : Option ι,
      Relation.ReflTransGen (fun a b => (T a ∩ T b).Nonempty) o p := by
    intro o p
    cases o with
    | none =>
      cases p with
      | none => exact Relation.ReflTransGen.refl
      | some j => exact Relation.ReflTransGen.single (hhit j)
    | some i =>
      cases p with
      | none =>
        apply Relation.ReflTransGen.single
        simpa [T, Set.inter_comm] using hhit i
      | some j =>
        have hiS : (T (some i) ∩ T none).Nonempty := by
          simpa [T, Set.inter_comm] using hhit i
        have hSj : (T none ∩ T (some j)).Nonempty := by
          simpa [T] using hhit j
        exact (Relation.ReflTransGen.single hiS).trans (Relation.ReflTransGen.single hSj)
  have hbig : IsPreconnected (⋃ o : Option ι, T o) :=
    IsPreconnected.iUnion_of_reflTransGen hT hrel
  have hEq : (⋃ o : Option ι, T o) = ⋃ i, Q i := by
    ext x
    constructor
    · intro hx
      change x ∈ ⋃ o : Option ι, T o at hx
      obtain ⟨o, hx⟩ := Set.mem_iUnion.1 hx
      cases o with
      | none => exact hcover hx
      | some i => exact Set.mem_iUnion.2 ⟨i, hx⟩
    · intro hx
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨some i, hxi⟩
  have hU : IsPreconnected (⋃ i, Q i) := by rw [← hEq]; exact hbig
  exact hU.transGen_of_iUnion hopen i j hi hj

private theorem kineticCsExteriorCubeFiniteChainBound {α : Type*} [Fintype α]
    (R : α → α → Prop) (hR : ∀ {a b}, R a b → R b a) {a b : α}
    (hab : Relation.TransGen R a b) :
    ∃ m : ℕ, m ≤ Fintype.card α ∧
      ∃ chain : Fin (m + 1) → α,
        chain 0 = a ∧ chain ⟨m, Nat.lt_succ_self m⟩ = b ∧
        ∀ i : Fin m, R (chain i.castSucc) (chain i.succ) := by
  let G : SimpleGraph α := SimpleGraph.fromRel R
  have hreach : G.Reachable a b := by
    induction hab using Relation.TransGen.head_induction_on with
    | single h =>
      rename_i x
      by_cases heq : x = b
      · subst b
        exact ⟨(SimpleGraph.Walk.nil : G.Walk x x)⟩
      · have hadj : G.Adj x b := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨heq, Or.inl h⟩
        exact hadj.reachable
    | head hac hcb ih =>
      rename_i x y
      by_cases heq : x = y
      · subst_vars
        exact ih
      · have hadj : G.Adj x y := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨heq, Or.inl hac⟩
        exact hadj.reachable.trans ih
  obtain ⟨p, hp, _hpd⟩ := hreach.exists_path_of_dist
  refine ⟨p.length, ?_, ?_⟩
  · simpa [Nat.card_eq_fintype_card] using (hp.length_lt_natCard).le
  · let chain : Fin (p.length + 1) → α := fun i => p.getVert i.val
    refine ⟨chain, ?_, ?_, ?_⟩
    · simp [chain]
    · simp [chain]
    · intro i
      have hi := p.adj_getVert_succ (i := i.val) (i.isLt)
      have hRi : R (chain i.castSucc) (chain i.succ) := by
        rw [SimpleGraph.fromRel_adj] at hi
        rcases hi.2 with hdir | hdir
        · exact hdir
        · exact hR hdir
      simpa [chain] using hRi

private theorem kineticCsExteriorCubeConnectedCoverFiniteChain {d : ℕ} {ι : Type*}
    [Fintype ι] (S : Set (GKEK.Phase d)) (Q : ι → Set (GKEK.Phase d))
    (hS : IsPreconnected S) (hQ : ∀ i, IsPreconnected (Q i))
    (hopen : ∀ i, IsOpen (Q i)) (hcover : S ⊆ ⋃ i, Q i)
    (hhit : ∀ i, (S ∩ Q i).Nonempty) (i j : ι)
    (hi : (Q i).Nonempty) (hj : (Q j).Nonempty) :
    ∃ m : ℕ, m ≤ Fintype.card ι ∧
      ∃ chain : Fin (m + 1) → ι,
        chain 0 = i ∧ chain ⟨m, Nat.lt_succ_self m⟩ = j ∧
        ∀ k : Fin m, (Q (chain k.castSucc) ∩ Q (chain k.succ)).Nonempty := by
  have hsymm : ∀ {a b}, (Q a ∩ Q b).Nonempty → (Q b ∩ Q a).Nonempty := by
    intro a b h
    rcases h with ⟨x, hxa, hxb⟩
    exact ⟨x, hxb, hxa⟩
  obtain ⟨m, hm, chain, hstart, hfinish, hadj⟩ :=
    kineticCsExteriorCubeFiniteChainBound (fun a b => (Q a ∩ Q b).Nonempty)
      hsymm (kineticCsExteriorCubeConnectedCoverChain S Q hS hQ hopen hcover hhit i j hi hj)
  exact ⟨m, hm, chain, hstart, hfinish, hadj⟩

private theorem kineticCsExteriorCubeCurveRangePreconnected {d : ℕ}
    (σ : ℝ → GKEK.Phase d) (a b : ℝ)
    (hσ : ContinuousOn σ (Set.Icc a b)) :
    IsPreconnected (σ '' Set.Icc a b) :=
  isPreconnected_Icc.image σ hσ

private theorem kineticCsExteriorCubePathPrefixPreconnected {d : ℕ}
    (sigma : ℝ → GKEK.Phase d) (tauFace : ℝ)
    (hσ : AbsolutelyContinuousOnInterval sigma 0 1)
    (_htau : 0 ≤ tauFace) (htau' : tauFace ≤ 1) :
    IsPreconnected (sigma '' Set.Icc (0 : ℝ) tauFace) := by
  apply kineticCsExteriorCubeCurveRangePreconnected sigma 0 tauFace
  have hσcont : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) := by
    have h := hσ.continuousOn
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  exact hσcont.mono (by
    rintro t ⟨ht0, ht⟩
    exact ⟨ht0, ht.trans htau'⟩)

private theorem kineticCsExteriorCubeAttachedUnionPreconnected {d : ℕ} {ι : Type*}
    (R : Set (GKEK.Phase d)) (C : ι → Set (GKEK.Phase d))
    (hR : IsPreconnected R) (hC : ∀ i, IsPreconnected (C i))
    (hAttach : ∀ i, (R ∩ C i).Nonempty) :
    IsPreconnected (R ∪ ⋃ i, C i) := by
  let T : Option ι → Set (GKEK.Phase d) := fun o => o.elim R C
  have hT : ∀ o, IsPreconnected (T o) := by
    intro o
    cases o with
    | none => exact hR
    | some i => exact hC i
  have hrel : ∀ o p : Option ι,
      Relation.ReflTransGen (fun a b => (T a ∩ T b).Nonempty) o p := by
    intro o p
    cases o with
    | none =>
      cases p with
      | none => exact Relation.ReflTransGen.refl
      | some j => exact Relation.ReflTransGen.single (hAttach j)
    | some i =>
      cases p with
      | none =>
        apply Relation.ReflTransGen.single
        simpa [T, Set.inter_comm] using hAttach i
      | some j =>
        have hiR : (T (some i) ∩ T none).Nonempty := by
          simpa [T, Set.inter_comm] using hAttach i
        have hRj : (T none ∩ T (some j)).Nonempty := by
          simpa [T] using hAttach j
        exact (Relation.ReflTransGen.single hiR).trans
          (Relation.ReflTransGen.single hRj)
  have hbig : IsPreconnected (⋃ o : Option ι, T o) :=
    IsPreconnected.iUnion_of_reflTransGen hT hrel
  have hEq : (⋃ o : Option ι, T o) = R ∪ ⋃ i, C i := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inl ho
      | some i => exact Or.inr ⟨i, ho⟩
    · rintro (hx | ⟨i, hx⟩)
      · exact ⟨none, hx⟩
      · exact ⟨some i, hx⟩
  rw [← hEq]
  exact hbig

private theorem kineticCsExteriorCubeRoutePrefixUnionPreconnected {d : ℕ} {ι : Type*}
    (route : ℝ → GKEK.Phase d) (path : ι → ℝ → GKEK.Phase d)
    (tauFace : ι → ℝ)
    (hRoute : AbsolutelyContinuousOnInterval route 0 1)
    (hPath : ∀ i, AbsolutelyContinuousOnInterval (path i) 0 1)
    (hTau : ∀ i, 0 ≤ tauFace i ∧ tauFace i ≤ 1)
    (hAttach : ∀ i, path i (tauFace i) = route 0) :
    IsPreconnected (route '' Set.Icc (0 : ℝ) 1 ∪
      ⋃ i, path i '' Set.Icc (0 : ℝ) (tauFace i)) := by
  have hRouteCont : ContinuousOn route (Set.Icc (0 : ℝ) 1) := by
    have h := hRoute.continuousOn
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  apply kineticCsExteriorCubeAttachedUnionPreconnected
  · exact kineticCsExteriorCubeCurveRangePreconnected route 0 1 hRouteCont
  · intro i
    exact kineticCsExteriorCubePathPrefixPreconnected (path i) (tauFace i) (hPath i)
      (hTau i).1 (hTau i).2
  · intro i
    refine ⟨route 0, ?_, ?_⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    · exact ⟨tauFace i, ⟨(hTau i).1, le_rfl⟩, hAttach i⟩

private theorem kineticCsExteriorCubeAccessProfiles {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (φ₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G r Hstar
      I Y N A B φ₀ scMinus scPlus) :
    I = {s | g s < 4 * r} ∧ Y = {y | G y < r} ∧
      N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, _, _, _, _, _, hI, hIprofile,
    hYprofile, _, hN, _⟩
  exact ⟨hIprofile, hYprofile, hN⟩

-- Unfolding the chosen profile from the frozen 21-clause saddle field is expensive at the
-- default budget.
private theorem kineticCsExteriorCubeSaddleProfileFacts {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ConvexOn ℝ Set.univ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) ∧
      ConvexOn ℝ Set.univ (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) ∧
      (∀ s, 0 ≤ GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s) ∧
      (∀ y, 0 ≤ GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y) ∧
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle 0 = 0 ∧
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle 0 = 0 ∧
      IY = ({s | GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s < 4 * rstar},
        {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rstar}) := by
  let h₁ := Classical.choose_spec hSaddle.profiles
  let h₂ := Classical.choose_spec h₁
  let h₃ := Classical.choose_spec h₂
  let h₄ := Classical.choose_spec h₃
  rcases h₄ with ⟨hr₀, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero,
    _hgbounded, _hGbounded, _hHs, _hωmono, _hωnonneg, _hωzero, _hωlimit,
    _happrox, _hrs, _h4rs, _hωsmall, hIY, _hglobal, _hdefect⟩
  refine ⟨Classical.choose hSaddle.profiles,
    hr₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile] using hgconv
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleTransverseProfile] using hGconv
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile] using hgnonneg
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleTransverseProfile] using hGnonneg
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile] using hgzero
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleTransverseProfile] using hGzero
  · simpa only [GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile,
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile] using hIY

private theorem kineticCsExteriorCubePointInSaddleBridge {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hs : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s ≤
      4 * rtilde)
    (hy : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rtilde) :
    z + P (WithLp.toLp 2 (s, y)) ∈
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
  obtain ⟨r₀, hr₀, _hgconv, _hGconv, _hgnonneg, _hGnonneg, _hgzero, _hGzero, hIY⟩ :=
    kineticCsExteriorCubeSaddleProfileFacts hd hSaddle
  have hs' : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s <
      4 * rstar := by
    calc
      _ ≤ 4 * rtilde := hs
      _ < 4 * rstar := by nlinarith [hScale.2]
  have hy' : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rstar :=
    hy.trans (by nlinarith [hScale.2])
  rw [hIY]
  apply subset_closure
  refine ⟨WithLp.toLp 2 (s, y), ?_, rfl⟩
  refine ⟨(s, y), ?_, rfl⟩
  exact ⟨hs', hy'⟩

private theorem kineticCsExteriorCubeConvexScaleLe {m : ℕ}
    (G : EuclideanSpace ℝ (Fin m) → ℝ) (hG : ConvexOn ℝ Set.univ G)
    (hG0 : G 0 = 0) (hGnonneg : ∀ y, 0 ≤ G y) (y : EuclideanSpace ℝ (Fin m))
    {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) : G (θ • y) ≤ G y := by
  have hθ' : 0 ≤ 1 - θ := by linarith
  have hconv := hG.2 (Set.mem_univ y) (Set.mem_univ (0 : EuclideanSpace ℝ (Fin m)))
    hθ₀ hθ' (by ring : θ + (1 - θ) = 1)
  have heq : θ • y + (1 - θ) • (0 : EuclideanSpace ℝ (Fin m)) = θ • y := by simp
  have hconv' : G (θ • y) ≤ θ * G y := by
    simpa [heq, hG0, smul_eq_mul] using hconv
  have hscale : θ * G y ≤ G y := by
    calc
      θ * G y ≤ 1 * G y := mul_le_mul_of_nonneg_right hθ₁ (hGnonneg y)
      _ = G y := one_mul _
  exact hconv'.trans hscale

private theorem kineticCsExteriorCubeConvexChordBound
    (g : ℝ → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (a b R : ℝ)
    (ha : g a ≤ R) (hb : g b ≤ R) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    g (θ • a + (1 - θ) • b) ≤ R := by
  have hconv := hg.2 (Set.mem_univ a) (Set.mem_univ b) hθ₀
    (by linarith) (by ring : θ + (1 - θ) = 1)
  have hθ' : 0 ≤ 1 - θ := by linarith
  have h₁ : θ * g a ≤ θ * R := mul_le_mul_of_nonneg_left ha hθ₀
  have h₂ : (1 - θ) * g b ≤ (1 - θ) * R := mul_le_mul_of_nonneg_left hb hθ'
  have hsum : θ * R + (1 - θ) * R = R := by ring
  calc
    g (θ • a + (1 - θ) • b) ≤ θ * g a + (1 - θ) * g b := by
      simpa [smul_eq_mul] using hconv
    _ ≤ θ * R + (1 - θ) * R := add_le_add h₁ h₂
    _ = R := hsum

private theorem kineticCsExteriorCubeAccessLeftEndpointBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (φ₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G r Hstar
      I Y N A B φ₀ scMinus scPlus)
    (sMinus sPlus : ℝ) (hFaces : I = Set.Ioo sMinus sPlus ∧ sMinus < sPlus)
    (hg : ConvexOn ℝ Set.univ g) :
    g sMinus ≤ 4 * r := by
  obtain ⟨hIprofile, _, _⟩ := kineticCsExteriorCubeAccessProfiles U z P g G r Hstar
    I Y N A B φ₀ scMinus scPlus hAccess
  have hsmClosure : sMinus ∈ closure I := by
    rw [hFaces.1, closure_Ioo (ne_of_lt hFaces.2)]
    exact left_mem_Icc.mpr hFaces.2.le
  have hcont : Continuous g := by
    apply continuousOn_univ.mp
    exact hg.continuousOn isOpen_univ
  have hclosed : IsClosed {s | g s ≤ 4 * r} :=
    isClosed_le hcont continuous_const
  have hsubset : I ⊆ {s | g s ≤ 4 * r} := by
    rw [hIprofile]
    intro s hs
    change g s < 4 * r at hs
    exact hs.le
  have hclosure := closure_minimal hsubset hclosed
  exact hclosure hsmClosure

private theorem kineticCsExteriorCubePathPrefixInBridge {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle)
      rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (sMinus sPlus : ℝ)
    (hFaces : I = Set.Ioo sMinus sPlus ∧ sMinus < sPlus)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hs : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s ≤
      4 * rtilde)
    (hy : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rtilde)
    (tauFiber tauFace : ℝ)
    (htau : 0 < tauFiber ∧ tauFiber < tauFace)
    (sigma : ℝ → GKEK.Phase d)
    (hfirst : ∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
      sigma t = z + P (WithLp.toLp 2 (s + (sMinus - s) * t / tauFiber, y)))
    (hsecond : ∀ t ∈ Set.Icc tauFiber tauFace,
      sigma t = z + P (WithLp.toLp 2
        (sMinus, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y)))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) tauFace) :
    sigma t ∈ closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
  obtain ⟨r₀, _hr₀, hgconv, hGconv, hgnonneg, hGnonneg, _hgzero, hGzero, _hIY⟩ :=
    kineticCsExteriorCubeSaddleProfileFacts hd hSaddle
  have hgm := kineticCsExteriorCubeAccessLeftEndpointBound U z P
    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle)
    rtilde Hstar I Y N A B phi₀ scMinus scPlus hAccess sMinus sPlus hFaces
    hgconv
  by_cases htf : t ≤ tauFiber
  · have ht' : t ∈ Set.Icc (0 : ℝ) tauFiber := ⟨ht.1, htf⟩
    let theta := t / tauFiber
    have htheta0 : 0 ≤ theta := div_nonneg ht.1 htau.1.le
    have htheta1 : theta ≤ 1 := (div_le_one₀ htau.1).2 htf
    have hcoord : s + (sMinus - s) * t / tauFiber =
        theta • sMinus + (1 - theta) • s := by
      dsimp [theta]
      ring
    have hgbound : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
        (theta • sMinus + (1 - theta) • s) ≤ 4 * rtilde :=
      kineticCsExteriorCubeConvexChordBound _ hgconv sMinus s (4 * rtilde) hgm hs
        htheta0 htheta1
    rw [hfirst t ht']
    rw [hcoord]
    exact kineticCsExteriorCubePointInSaddleBridge hd hSaddle rtilde hScale _ y hgbound hy
  · have htf' : tauFiber ≤ t := le_of_not_ge htf
    have ht' : t ∈ Set.Icc tauFiber tauFace := ⟨htf', ht.2⟩
    let theta := 1 - (t - tauFiber) / (tauFace - tauFiber)
    have hden : 0 < tauFace - tauFiber := by linarith [htau.2]
    have hquot0 : 0 ≤ (t - tauFiber) / (tauFace - tauFiber) :=
      div_nonneg (by linarith [htf']) hden.le
    have hquot1 : (t - tauFiber) / (tauFace - tauFiber) ≤ 1 :=
      (div_le_one₀ hden).2 (by linarith [ht.2])
    have htheta0 : 0 ≤ theta := by dsimp [theta]; linarith
    have htheta1 : theta ≤ 1 := by dsimp [theta]; linarith
    have hGbound : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
        (theta • y) < rtilde := by
      exact (kineticCsExteriorCubeConvexScaleLe _ hGconv hGzero hGnonneg y
        htheta0 htheta1).trans_lt hy
    rw [hsecond t ht']
    exact kineticCsExteriorCubePointInSaddleBridge hd hSaddle rtilde hScale sMinus
      (theta • y) hgm hGbound

private theorem kineticCsExteriorCubeLayerLongitudinalBound {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (δ rtilde : ℝ) (hrtilde : 0 < rtilde) (hδ : δ ≤ rtilde) (s : ℝ)
    (hs : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s < 2 * δ) :
    GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s ≤ 4 * rtilde := by
  nlinarith [hs, hδ, hrtilde]

private theorem kineticCsExteriorCubeLayerPathPrefixInBridge {d : ℕ}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar : ℝ} {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde δ : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hδ : 0 < δ ∧ δ ≤ rtilde)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle)
      rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (sMinus sPlus : ℝ)
    (hFaces : I = Set.Ioo sMinus sPlus ∧ sMinus < sPlus)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hs : GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle s < 2 * δ)
    (hy : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y <
      (1 / 32 : ℝ) * δ)
    (tauFiber tauFace : ℝ) (htau : 0 < tauFiber ∧ tauFiber < tauFace)
    (sigma : ℝ → GKEK.Phase d)
    (hfirst : ∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
      sigma t = z + P (WithLp.toLp 2 (s + (sMinus - s) * t / tauFiber, y)))
    (hsecond : ∀ t ∈ Set.Icc tauFiber tauFace,
      sigma t = z + P (WithLp.toLp 2
        (sMinus, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y)))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) tauFace) :
    sigma t ∈ closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2))) := by
  have hs' := kineticCsExteriorCubeLayerLongitudinalBound hd hSaddle δ rtilde
    hScale.1 hδ.2 s hs
  have hy' : GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rtilde := by
    nlinarith [hy, hδ.2, hScale.1]
  exact kineticCsExteriorCubePathPrefixInBridge hd hSaddle rtilde hScale I Y N A B
    phi₀ scMinus scPlus hAccess sMinus sPlus hFaces s y hs' hy' tauFiber tauFace htau
    sigma hfirst hsecond t ht

private theorem kineticCsExteriorCubePathFaceEqualsRoute {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (sMinus _sPlus : ℝ)
    (hFace : Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
      z + P (WithLp.toLp 2 (sMinus, 0)))
    (tauFiber tauFace : ℝ) (htau : 0 < tauFiber ∧ tauFiber < tauFace)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (sigma : ℝ → GKEK.Phase d)
    (hsecond : ∀ t ∈ Set.Icc tauFiber tauFace,
      sigma t = z + P (WithLp.toLp 2
        (sMinus, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y))) :
    sigma tauFace = Ψ (WithLp.toLp 2 (sMinus, 0)) := by
  have hmem : tauFace ∈ Set.Icc tauFiber tauFace := ⟨htau.2.le, le_rfl⟩
  have hquot : (tauFace - tauFiber) / (tauFace - tauFiber) = 1 :=
    div_self (ne_of_gt (sub_pos.mpr htau.2))
  rw [hsecond tauFace hmem, hFace]
  rw [hquot]
  simp

private structure KineticCsExteriorCubePathData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Hstar bPath δ : ℝ) (K : Set (GKEK.Phase d)) (sFace : ℝ)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (x : GKEK.Phase d) where
  s : ℝ
  y : EuclideanSpace ℝ (Fin (2 * d - 1))
  sigma : ℝ → GKEK.Phase d
  tauFiber : ℝ
  tauFace : ℝ
  longitudinalBound : g s < 2 * δ
  transverseBound : G y < (1 / 32 : ℝ) * δ
  absolutelyContinuous : AbsolutelyContinuousOnInterval sigma 0 1
  startsAt : sigma 0 = x
  lowEnergy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    GKEK.ham U (sigma t) ≤ Hstar - bPath * δ
  staysInCompact : ∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K
  tauBounds : 0 < tauFiber ∧ tauFiber < tauFace ∧ tauFace < 1
  firstSegment : ∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
    sigma t = z + P (WithLp.toLp 2 (s + (sFace - s) * t / tauFiber, y))
  secondSegment : ∀ t ∈ Set.Icc tauFiber tauFace,
    sigma t = z + P (WithLp.toLp 2
      (sFace, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y))
  faceEqualsRoute : sigma tauFace = Ψ (WithLp.toLp 2 (sFace, 0))

private theorem kineticCsExteriorCubeChooseLayerPathData {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Hstar bPath δ : ℝ) (K : Set (GKEK.Phase d)) (sFace : ℝ)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (hFace : Ψ (WithLp.toLp 2 (sFace, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) =
      z + P (WithLp.toLp 2 (sFace, 0)))
    (Layer : Set (GKEK.Phase d))
    (hLayer : ∀ x ∈ Layer, ∃ s : ℝ, ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
      ∃ sigma : ℝ → GKEK.Phase d,
        x = z + P (WithLp.toLp 2 (s, y)) ∧ δ < g s ∧ g s < 2 * δ ∧
        G y < (1 / 32 : ℝ) * δ ∧ AbsolutelyContinuousOnInterval sigma 0 1 ∧
        sigma 0 = x ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
        ∃ tauFiber tauFace : ℝ,
          0 < tauFiber ∧ tauFiber < tauFace ∧ tauFace < 1 ∧
          (∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
            sigma t = z + P (WithLp.toLp 2 (s + (sFace - s) * t / tauFiber, y))) ∧
          (∀ t ∈ Set.Icc tauFiber tauFace,
            sigma t = z + P (WithLp.toLp 2
              (sFace, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y)))) :
    ∀ x ∈ Layer, Nonempty (KineticCsExteriorCubePathData U z P g G Hstar bPath δ
      K sFace Ψ x) := by
  intro x hx
  rcases hLayer x hx with
    ⟨s, y, sigma, _hx, _hδlo, hδhi, hG, hAC, hzero, henergy, hK,
      tauFiber, tauFace, htf, hface, hless, hfirst, hsecond⟩
  have hfaceEq := kineticCsExteriorCubePathFaceEqualsRoute z P Ψ sFace 0 hFace
    tauFiber tauFace ⟨htf, hface⟩ y sigma hsecond
  exact ⟨⟨s, y, sigma, tauFiber, tauFace, hδhi, hG, hAC, hzero,
    henergy, hK,
    ⟨htf, hface, hless⟩, hfirst, hsecond, hfaceEq⟩⟩

private theorem kineticCsExteriorCubePathFamilyPreconnected {d : ℕ} {ι : Type*}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Hstar bPath δ : ℝ) (K : Set (GKEK.Phase d)) (sFace : ℝ)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (x : ι → GKEK.Phase d)
    (path : ∀ i, KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sFace Ψ (x i))
    (route : ℝ → GKEK.Phase d) (hRoute : AbsolutelyContinuousOnInterval route 0 1)
    (hRouteStart : route 0 = Ψ (WithLp.toLp 2 (sFace, 0))) :
    IsPreconnected (route '' Set.Icc (0 : ℝ) 1 ∪
      ⋃ i, (path i).sigma '' Set.Icc (0 : ℝ) (path i).tauFace) ∧
    ∀ i, x i ∈ route '' Set.Icc (0 : ℝ) 1 ∪
      ⋃ i, (path i).sigma '' Set.Icc (0 : ℝ) (path i).tauFace := by
  refine ⟨?_, ?_⟩
  · apply kineticCsExteriorCubeRoutePrefixUnionPreconnected route
      (fun i => (path i).sigma) (fun i => (path i).tauFace) hRoute
      (fun i => (path i).absolutelyContinuous)
      (fun i => ⟨(path i).tauBounds.1.le.trans (path i).tauBounds.2.1.le,
        (path i).tauBounds.2.2.le⟩)
      (fun i => by rw [(path i).faceEqualsRoute, hRouteStart])
  · intro i
    apply Set.mem_union_right
    apply Set.mem_iUnion.2
    refine ⟨i, ?_⟩
    exact ⟨0, ⟨le_rfl, (path i).tauBounds.1.le.trans (path i).tauBounds.2.1.le⟩,
      (path i).startsAt⟩

private theorem kineticCsExteriorCubePathFamilyEnergyBound {d : ℕ} {ι : Type*}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (sFace : ℝ) (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (Hstar bPath b₀ δ rtilde : ℝ)
    (K : Set (GKEK.Phase d)) (x : ι → GKEK.Phase d)
    (path : ∀ i, KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sFace Ψ (x i))
    (route : ℝ → GKEK.Phase d)
    (hRouteEnergy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (route t) ≤ Hstar - rtilde / 2)
    (hb₀ : 0 < b₀) (hδ : 0 < δ)
    (hbPath : b₀ ≤ bPath) (hbRoute : b₀ ≤ rtilde / 2) (hδ₁ : δ ≤ 1) :
    ∀ y ∈ route '' Set.Icc (0 : ℝ) 1 ∪
      ⋃ i, (path i).sigma '' Set.Icc (0 : ℝ) (path i).tauFace,
      GKEK.ham U y ≤ Hstar - b₀ * δ ∧ y ∈ K ∪ Set.range route := by
  intro y hy
  rcases hy with hroute | hprefix
  · rcases hroute with ⟨t, ht, rfl⟩
    have hδb : b₀ * δ ≤ rtilde / 2 := by nlinarith [hb₀, hbRoute, hδ, hδ₁]
    exact ⟨(hRouteEnergy t ht).trans (by linarith), Or.inr ⟨t, rfl⟩⟩
  · obtain ⟨i, hyt⟩ := Set.mem_iUnion.mp hprefix
    obtain ⟨t', ht', rfl⟩ := hyt
    have htOne : t' ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht'.1, ht'.2.trans (path i).tauBounds.2.2.le⟩
    have hlow := (path i).lowEnergy t' htOne
    have hδb : b₀ * δ ≤ bPath * δ := by nlinarith [hbPath, hδ]
    exact ⟨by linarith, Or.inl ((path i).staysInCompact t' htOne)⟩

private theorem kineticCsExteriorCubePositionNeighborhood {d : ℕ}
    (O : Set (GKEK.Pos d)) (hO : IsOpen O) (c : GKEK.Pos d) (hc : c ∈ O) :
    ∃ r > 0, ∀ x : GKEK.Pos d,
      (∀ i : Fin d, |x i - c i| < r) → x ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hc)
  refine ⟨ε / (2 * ((d : ℝ) + 1)), by positivity, ?_⟩
  intro x hx
  have hnorm := kineticCsExteriorCubePositionNormBound (x - c)
    (by positivity : 0 ≤ ε / (2 * ((d : ℝ) + 1))) (fun i => by
      simpa using (hx i).le)
  have hdist : dist x c ≤ ε / 2 := by
    rw [dist_eq_norm]
    calc
      ‖x - c‖ ≤ ((d : ℝ) + 1) * (ε / (2 * ((d : ℝ) + 1))) := hnorm
      _ = ε / 2 := by field_simp
  apply hball
  exact Metric.mem_ball.mpr (hdist.trans_lt (by linarith))

private theorem kineticCsExteriorCubeAnchorNeighborhood {d : ℕ}
    (Oq Op : Set (GKEK.Pos d)) (hOq : IsOpen Oq) (hOp : IsOpen Op)
    (c : GKEK.Phase d) (hcq : c.q ∈ Oq) (hcp : c.p ∈ Op) :
    ∃ r > 0, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c r r,
      x.q ∈ Oq ∧ x.p ∈ Op := by
  obtain ⟨rq, hrq, hq⟩ := kineticCsExteriorCubePositionNeighborhood Oq hOq c.q hcq
  obtain ⟨rp, hrp, hp⟩ := kineticCsExteriorCubePositionNeighborhood Op hOp c.p hcp
  refine ⟨min rq rp, lt_min hrq hrp, ?_⟩
  intro x hx
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
  exact ⟨hq x.q (fun i => (hx.1 i).trans_le (min_le_left _ _)),
    hp x.p (fun i => (hx.2 i).trans_le (min_le_right _ _))⟩

private theorem kineticCsExteriorCubeFloorApprox {R ρ x : ℝ} (hρ : 0 < ρ)
    (hx : |x| ≤ R) :
    ∃ k : ℤ, |x - ρ * k| < ρ ∧
      |(k : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
  let k : ℤ := Int.floor (x / ρ)
  have hklo : (k : ℝ) ≤ x / ρ := by
    exact_mod_cast (Int.floor_le (x / ρ))
  have hkhi : x / ρ < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hklo' : (k : ℝ) * ρ ≤ x := (le_div_iff₀ hρ).mp hklo
  have hkhi' : x < ((k : ℝ) + 1) * ρ := (div_lt_iff₀ hρ).mp hkhi
  have hxlo : -R ≤ x := (abs_le.mp hx).1
  have hxhi : x ≤ R := (abs_le.mp hx).2
  have hceil : R / ρ ≤ (Nat.ceil (R / ρ) : ℝ) := Nat.le_ceil _
  have hklo'' : -(Nat.ceil (R / ρ) : ℝ) - 1 < (k : ℝ) := by
    have hdivlo := div_le_div_of_nonneg_right hxlo (le_of_lt hρ)
    rw [neg_div] at hdivlo
    nlinarith [hdivlo, hkhi, hceil]
  have hkhi'' : (k : ℝ) ≤ (Nat.ceil (R / ρ) : ℝ) := by
    calc
      (k : ℝ) ≤ x / ρ := hklo
      _ ≤ R / ρ := (div_le_div_of_nonneg_right hxhi (le_of_lt hρ))
      _ ≤ (Nat.ceil (R / ρ) : ℝ) := hceil
  have hkn : |(k : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
    rw [abs_le]
    constructor
    · rw [Nat.cast_add, Nat.cast_one]
      linarith [hklo'']
    · exact hkhi''.trans (by norm_num)
  refine ⟨k, ?_, hkn⟩
  have hleft : 0 ≤ x - ρ * (k : ℝ) := by nlinarith [hklo']
  have hright : x - ρ * (k : ℝ) < ρ := by nlinarith [hkhi']
  rw [abs_lt]
  constructor <;> linarith

private theorem kineticCsExteriorCubePositionGridApprox {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Pos d) (hbound : ∀ i, |x i| ≤ R) :
    ∃ k : Fin d → ℤ, (∀ i, |x i - ρ * (k i : ℝ)| < ρ) ∧
      ∀ i, |(k i : ℝ)| ≤ (Nat.ceil (R / ρ) + 1 : ℕ) := by
  classical
  choose k hk using fun i : Fin d =>
    kineticCsExteriorCubeFloorApprox hρ (hbound i)
  exact ⟨k, fun i => (hk i).1, fun i => (hk i).2⟩

private theorem kineticCsExteriorCubePositionFiniteGridCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Pos d) (hbound : ∀ i, |x i| ≤ R) :
    ∃ k : ∀ i ∈ Finset.univ, ℤ,
      k ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)) ∧
      ∀ i : Fin d, |x i - ρ * (k i (by simp) : ℝ)| < ρ := by
  classical
  obtain ⟨k, hkApprox, hkBound⟩ := kineticCsExteriorCubePositionGridApprox hρ x hbound
  refine ⟨fun i _ => k i, Finset.mem_pi.mpr (fun i _ => ?_), ?_⟩
  · have hk := abs_le.mp (hkBound i)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast hk.1
    · exact_mod_cast hk.2
  · simpa using hkApprox

private def kineticCsExteriorCubeGridPosition {d : ℕ} (ρ : ℝ)
    (k : ∀ i : Fin d, i ∈ (Finset.univ : Finset (Fin d)) → ℤ) : GKEK.Pos d :=
  WithLp.toLp 2 (fun i => ρ * (k i (by simp) : ℝ))

private theorem kineticCsExteriorCubeGridIndexCard {d N : ℕ} :
    (Finset.pi Finset.univ fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)).card =
      (2 * N + 1) ^ d := by
  simp only [Finset.card_pi, Int.card_Icc, sub_neg_eq_add, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hc : (N : ℤ) + 1 + N = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hc, Int.toNat_natCast]

private theorem kineticCsExteriorCubePhaseFiniteGridCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (x : GKEK.Phase d)
    (hqbound : ∀ i, |x.q i| ≤ R) (hpbound : ∀ i, |x.p i| ≤ R) :
    ∃ kq ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)),
      ∃ kp ∈ (Finset.pi Finset.univ fun _ : Fin d =>
        Finset.Icc (-(Nat.ceil (R / ρ) + 1 : ℕ) : ℤ)
          (Nat.ceil (R / ρ) + 1 : ℕ)),
      x ∈ GKEK.Internal.Wells.phaseProductCube
        (GKEK.Phase.mk (kineticCsExteriorCubeGridPosition ρ kq)
          (kineticCsExteriorCubeGridPosition ρ kp)) ρ ρ := by
  obtain ⟨kq, hkq, hq⟩ := kineticCsExteriorCubePositionFiniteGridCover hρ x.q hqbound
  obtain ⟨kp, hkp, hp⟩ := kineticCsExteriorCubePositionFiniteGridCover hρ x.p hpbound
  refine ⟨kq, hkq, kp, hkp, ?_⟩
  rw [GKEK.Internal.Wells.mem_phaseProductCube]
  constructor
  · intro i
    simpa [GKEK.Phase.q, GKEK.Phase.mk, kineticCsExteriorCubeGridPosition] using hq i
  · intro i
    simpa [GKEK.Phase.p, GKEK.Phase.mk, kineticCsExteriorCubeGridPosition] using hp i

-- The named local finite instance follows the module-wide instance naming rule.
set_option linter.style.haveILetI false in
private theorem kineticCsExteriorCubeFiniteGridSetCover {d : ℕ} {R ρ : ℝ}
    (hρ : 0 < ρ) (S : Set (GKEK.Phase d))
    (hqbound : ∀ x ∈ S, ∀ i, |x.q i| ≤ R)
    (hpbound : ∀ x ∈ S, ∀ i, |x.p i| ≤ R) :
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      (∀ c ∈ F, c.2.1 = 2 * ρ ∧ c.2.2 = 2 * ρ ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ).Nonempty ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 (2 * ρ) (2 * ρ)).Nonempty) ∧
      (∀ x ∈ S, ∃ c ∈ F,
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 (2 * ρ) (2 * ρ)) ∧
      (∀ c ∈ F, (∀ i, |c.1.q i| ≤ R + ρ) ∧ (∀ i, |c.1.p i| ≤ R + ρ)) ∧
      (F.card : ℕ) ≤ (2 * (Nat.ceil (R / ρ) + 1) + 1) ^ (2 * d) := by
  classical
  let N : ℕ := Nat.ceil (R / ρ) + 1
  let Jq : Finset (∀ i ∈ (Finset.univ : Finset (Fin d)), ℤ) :=
    Finset.pi Finset.univ fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)
  let α : Type := {k // k ∈ Jq}
  letI fintypeAlpha : Fintype α := Fintype.ofFinset Jq (fun _ => Iff.rfl)
  let center : α × α → GKEK.Phase d := fun k =>
    GKEK.Phase.mk (kineticCsExteriorCubeGridPosition ρ k.1.1)
      (kineticCsExteriorCubeGridPosition ρ k.2.1)
  let cube : α × α → Set (GKEK.Phase d) := fun k =>
    GKEK.Internal.Wells.phaseProductCube (center k) ρ ρ
  let selected : Finset (α × α) :=
    Finset.univ.filter fun k => (S ∩ cube k).Nonempty
  let F : Finset (GKEK.Phase d × ℝ × ℝ) :=
    selected.image fun k => (center k, (2 * ρ, 2 * ρ))
  have hsmallToLarge (k : α × α) : cube k ⊆
      GKEK.Internal.Wells.phaseProductCube (center k) (2 * ρ) (2 * ρ) := by
    intro x hx
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx ⊢
    exact ⟨fun i => (hx.1 i).trans_le (by linarith [hρ]),
      fun i => (hx.2 i).trans_le (by linarith [hρ])⟩
  have hαcard : Fintype.card α = (2 * N + 1) ^ d := by
    rw [Fintype.card_coe]
    exact kineticCsExteriorCubeGridIndexCard
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hk' : (S ∩ cube k).Nonempty := by
      simpa [selected] using (Finset.mem_filter.mp hk).2
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simpa [cube] using hk'
    rcases hk' with ⟨x, hxS, hx⟩
    exact ⟨x, hxS, hsmallToLarge k hx⟩
  · intro x hxS
    obtain ⟨kq, hkq, kp, hkp, hx⟩ :=
      kineticCsExteriorCubePhaseFiniteGridCover hρ x
        (fun i => hqbound x hxS i) (fun i => hpbound x hxS i)
    let k : α × α := (⟨kq, hkq⟩, ⟨kp, hkp⟩)
    have hk : k ∈ selected := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact ⟨x, hxS, by simpa [k, cube, center] using hx⟩
    refine ⟨(center k, (2 * ρ, 2 * ρ)), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
    · exact ⟨by simpa [cube, center] using hx,
        hsmallToLarge k (by simpa [cube, center] using hx)⟩
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    have hk' : (S ∩ cube k).Nonempty := by
      simpa [selected] using (Finset.mem_filter.mp hk).2
    rcases hk' with ⟨x, hxS, hx⟩
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
    refine ⟨?_, ?_⟩
    · intro i
      have hdist : |x.q i - (center k).q i| < ρ := hx.1 i
      have htri : |(center k).q i| ≤ |(center k).q i - x.q i| + |x.q i| := by
        calc
          |(center k).q i| = |((center k).q i - x.q i) + x.q i| := by congr 1; ring
          _ ≤ |(center k).q i - x.q i| + |x.q i| := abs_add_le _ _
      have hdist' : |(center k).q i - x.q i| < ρ := by
        simpa [abs_sub_comm] using hdist
      exact le_of_lt (by linarith [hqbound x hxS i, htri, hdist'])
    · intro i
      have hdist : |x.p i - (center k).p i| < ρ := hx.2 i
      have htri : |(center k).p i| ≤ |(center k).p i - x.p i| + |x.p i| := by
        calc
          |(center k).p i| = |((center k).p i - x.p i) + x.p i| := by congr 1; ring
          _ ≤ |(center k).p i - x.p i| + |x.p i| := abs_add_le _ _
      have hdist' : |(center k).p i - x.p i| < ρ := by
        simpa [abs_sub_comm] using hdist
      exact le_of_lt (by linarith [hpbound x hxS i, htri, hdist'])
  · calc
      F.card ≤ selected.card := Finset.card_image_le
      _ ≤ Fintype.card (α × α) := Finset.card_filter_le _ _
      _ = (2 * N + 1) ^ (2 * d) := by
        rw [Fintype.card_prod, hαcard]
        rw [← pow_add]
        congr 1
        omega

private theorem kineticCsExteriorCubeGridPolynomialBound {d : ℕ} {R c δ : ℝ}
    (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
      (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
  let n : ℕ := 2 * d
  have hceil : (Nat.ceil (R / (c * δ)) : ℝ) < R / (c * δ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hR (le_of_lt (mul_pos hc hδ)))
  have hceilMul : (Nat.ceil (R / (c * δ)) : ℝ) * δ ≤ R / c + δ := by
    calc
      (Nat.ceil (R / (c * δ)) : ℝ) * δ ≤ (R / (c * δ) + 1) * δ :=
        mul_le_mul_of_nonneg_right hceil.le hδ.le
      _ = R / c + δ := by field_simp
  have hbase :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ≤
        (2 * R / c + 5) / δ := by
    rw [le_div_iff₀ hδ]
    norm_num [Nat.cast_add, Nat.cast_one]
    have hceilMul₂ := mul_le_mul_of_nonneg_left hceilMul (by norm_num : 0 ≤ (2 : ℝ))
    calc
      _ = 2 * ((Nat.ceil (R / (c * δ)) : ℝ) * δ) + 3 * δ := by ring
      _ ≤ 2 * (R / c + δ) + 3 * δ := by linarith [hceilMul₂]
      _ = 2 * R / c + 5 * δ := by ring
      _ ≤ 2 * R / c + 5 := by nlinarith [hδ₁]
  have hpow :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ n ≤
        ((2 * R / c + 5) / δ) ^ n := by
    exact pow_le_pow_left₀ (by positivity) hbase n
  have hpow' :
      ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
        ((2 * R / c + 5) / δ) ^ (2 * d) := by simpa [n] using hpow
  calc
    ((2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℕ) : ℝ) ^ (2 * d) ≤
        ((2 * R / c + 5) / δ) ^ (2 * d) := hpow'
    _ = (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
      have hrpow : δ ^ (-(2 * (d : ℝ))) = (δ ^ (2 * d))⁻¹ := by
        rw [show -(2 * (d : ℝ)) = -((2 * d : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg (le_of_lt hδ), Real.rpow_natCast]
      rw [div_pow]
      simp [div_eq_mul_inv, hrpow]

private theorem kineticCsExteriorCubeFiniteGridSetCoverPolynomial {d : ℕ}
    {R c δ : ℝ} (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (S : Set (GKEK.Phase d))
    (hqbound : ∀ x ∈ S, ∀ i, |x.q i| ≤ R)
    (hpbound : ∀ x ∈ S, ∀ i, |x.p i| ≤ R) :
    ∃ F : Finset (GKEK.Phase d × ℝ × ℝ),
      (∀ c' ∈ F, c'.2.1 = 2 * (c * δ) ∧ c'.2.2 = 2 * (c * δ) ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c'.1 (c * δ) (c * δ)).Nonempty ∧
        (S ∩ GKEK.Internal.Wells.phaseProductCube c'.1 (2 * (c * δ)) (2 * (c * δ))).Nonempty) ∧
      (∀ x ∈ S, ∃ c' ∈ F,
        x ∈ GKEK.Internal.Wells.phaseProductCube c'.1 (c * δ) (c * δ) ∧
        x ∈ GKEK.Internal.Wells.phaseProductCube c'.1 (2 * (c * δ)) (2 * (c * δ))) ∧
      (∀ c' ∈ F, (∀ i, |c'.1.q i| ≤ R + c * δ) ∧
        (∀ i, |c'.1.p i| ≤ R + c * δ)) ∧
      (F.card : ℝ) ≤ (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
  obtain ⟨F, hF, hcover, hcenters, hcard⟩ :=
    kineticCsExteriorCubeFiniteGridSetCover (mul_pos hc hδ) S hqbound hpbound
  have hpoly := kineticCsExteriorCubeGridPolynomialBound (d := d) hR hc hδ hδ₁
  have hcard' : (F.card : ℝ) ≤
      (2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℝ) ^ (2 * d) := by
    exact_mod_cast hcard
  have hpoly' :
      (2 * (Nat.ceil (R / (c * δ)) + 1) + 1 : ℝ) ^ (2 * d) ≤
        (2 * R / c + 5) ^ (2 * d) * δ ^ (-(2 * (d : ℝ))) := by
    simpa [Nat.cast_add, Nat.cast_one] using hpoly
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact hF
  · exact hcover
  · exact hcenters
  · exact hcard'.trans hpoly'

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access):
coordinate product cubes in position space are open. -/
theorem kineticCsExteriorCubePositionOpen {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
  have hcoord (i : Fin d) : Continuous (fun x : GKEK.Pos d => x i) := by
    change Continuous (fun x : PiLp 2 (fun _ : Fin d => ℝ) => x.ofLp i)
    exact PiLp.continuous_apply 2 _ i
  have hi (i : Fin d) : IsOpen {x : GKEK.Pos d | |x i - c i| < r} :=
    isOpen_lt (continuous_abs.comp ((hcoord i).sub continuous_const)) continuous_const
  rw [show {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ⋂ i : Fin d, {x : GKEK.Pos d | |x i - c i| < r} by ext x; simp]
  exact isOpen_iInter_of_finite hi

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): phase
product cubes are open. -/
theorem kineticCsExteriorCubeOpen {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  let fq : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let fp : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : IsOpen (fq ⁻¹' {q : GKEK.Pos d | ∀ i, |q i - c.q i| < rq}) :=
    fq.continuous.isOpen_preimage _ (kineticCsExteriorCubePositionOpen c.q rq)
  have hp : IsOpen (fp ⁻¹' {p : GKEK.Pos d | ∀ i, |p i - c.p i| < rp}) :=
    fp.continuous.isOpen_preimage _ (kineticCsExteriorCubePositionOpen c.p rp)
  have heq : GKEK.Internal.Wells.phaseProductCube c rq rp =
      fq ⁻¹' {q : GKEK.Pos d | ∀ i, |q i - c.q i| < rq} ∩
        fp ⁻¹' {p : GKEK.Pos d | ∀ i, |p i - c.p i| < rp} := by
    ext x
    simp [GKEK.Internal.Wells.phaseProductCube, fq, fp, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.fstL, WithLp.sndL]
  rw [heq]
  exact hq.inter hp

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access):
closures of bounded coordinate product cubes in position space are compact. -/
theorem kineticCsExteriorCubePositionClosureCompact {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {x | ∀ i : Fin d, x i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro x hx
    change ∀ i : Fin d, (ePos x) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hx i)
    simpa [ePos] using (show c i - r ≤ x i ∧ x i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): the
volume of a positive-radius position product cube is the product of its coordinate widths. -/
theorem kineticCsExteriorCubePositionVolume {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} =
      ENNReal.ofReal (2 * r) ^ d := by
  let B : Set (Fin d → ℝ) := Set.pi Set.univ
    (fun i => Set.Ioo (c i - r) (c i + r))
  have hMP : MeasurePreserving (fun x : GKEK.Pos d => x.ofLp) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hpre : (fun x : GKEK.Pos d => x.ofLp) ⁻¹' B =
      {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Set.mem_pi,
      Set.mem_univ, true_implies]
    exact forall_congr' fun i => by
      simp only [Set.mem_Ioo]
      rw [abs_sub_lt_iff]
      constructor <;> intro h <;> constructor <;> linarith
  have hBmeas : MeasurableSet B :=
    MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ioo
  calc
    volume {x : GKEK.Pos d | ∀ i : Fin d, |x i - c i| < r} = volume B := by
      simpa [hpre] using hMP.measure_preimage hBmeas.nullMeasurableSet
    _ = ∏ i : Fin d, ENNReal.ofReal ((c i + r) - (c i - r)) := by
      simpa [B] using (Real.volume_pi_Ioo (a := fun i : Fin d => c i - r)
        (b := fun i : Fin d => c i + r))
    _ = ENNReal.ofReal (2 * r) ^ d := by
      simp_rw [show ∀ i : Fin d, (c i + r) - (c i - r) = 2 * r by
        intro i
        ring]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): the
volume of a positive-radius phase product cube is the product of its position and momentum
coordinate volumes. -/
theorem kineticCsExteriorCubeVolume {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) =
      ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - c.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c.p i| < rp}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun x => GKEK.Phase.mk x.1 x.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube c rq rp = Qq ×ˢ Qp := by
    ext x
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hcubeMeas : MeasurableSet (GKEK.Internal.Wells.phaseProductCube c rq rp) :=
    (kineticCsExteriorCubeOpen c rq rp).measurableSet
  calc
    volume (GKEK.Internal.Wells.phaseProductCube c rq rp) = volume (Qq ×ˢ Qp) := by
      simpa [hpre] using (hf.measure_preimage hcubeMeas.nullMeasurableSet).symm
    _ = volume Qq * volume Qp := Measure.prod_prod Qq Qp
    _ = ENNReal.ofReal (2 * rq) ^ d * ENNReal.ofReal (2 * rp) ^ d := by
      rw [kineticCsExteriorCubePositionVolume c.q rq,
        kineticCsExteriorCubePositionVolume c.p rp]

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): if
two centers differ by at most one side length in every coordinate, their doubled phase cubes contain
a common phase cube of that side length. -/
theorem kineticCsExteriorCubeOverlapLowerBound {d : ℕ} (c₁ c₂ : GKEK.Phase d)
    (r : ℝ) (hr : 0 < r)
    (hq : ∀ i : Fin d, |c₁.q i - c₂.q i| ≤ r)
    (hp : ∀ i : Fin d, |c₁.p i - c₂.p i| ≤ r) :
    ENNReal.ofReal (2 * r) ^ d * ENNReal.ofReal (2 * r) ^ d ≤
      volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)) := by
  let m : GKEK.Phase d :=
    GKEK.Phase.mk ((1 / 2 : ℝ) • (c₁.q + c₂.q)) ((1 / 2 : ℝ) • (c₁.p + c₂.p))
  have htriangle {a b c : ℝ} (hab : |a - b| < r) (hbc : |b - c| ≤ r / 2) :
      |a - c| < 2 * r := by
    calc
      |a - c| = |(a - b) + (b - c)| := by congr 1; ring
      _ ≤ |a - b| + |b - c| := abs_add_le _ _
      _ < r + r / 2 := add_lt_add_of_lt_of_le hab hbc
      _ < 2 * r := by nlinarith
  have hsub : GKEK.Internal.Wells.phaseProductCube m r r ⊆
      GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r) := by
    intro x hx
    rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx
    change x ∈ GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∧
      x ∈ GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)
    rcases hx with ⟨hxq, hxp⟩
    refine ⟨?_, ?_⟩
    · rw [GKEK.Internal.Wells.mem_phaseProductCube]
      constructor
      · intro i
        have hm : |m.q i - c₁.q i| ≤ r / 2 := by
          have hm' : m.q i - c₁.q i = (c₂.q i - c₁.q i) / 2 := by
            simp [m, GKEK.Phase.q, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using hq i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxq i) hm
      · intro i
        have hm : |m.p i - c₁.p i| ≤ r / 2 := by
          have hm' : m.p i - c₁.p i = (c₂.p i - c₁.p i) / 2 := by
            simp [m, GKEK.Phase.p, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using hp i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxp i) hm
    · rw [GKEK.Internal.Wells.mem_phaseProductCube]
      constructor
      · intro i
        have hm : |m.q i - c₂.q i| ≤ r / 2 := by
          have hm' : m.q i - c₂.q i = (c₁.q i - c₂.q i) / 2 := by
            simp [m, GKEK.Phase.q, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa using hq i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxq i) hm
      · intro i
        have hm : |m.p i - c₂.p i| ≤ r / 2 := by
          have hm' : m.p i - c₂.p i = (c₁.p i - c₂.p i) / 2 := by
            simp [m, GKEK.Phase.p, GKEK.Phase.mk]
            ring
          rw [hm', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (div_le_div_of_nonneg_right (by simpa using hp i)
            (by norm_num : (0 : ℝ) ≤ 2))
        exact htriangle (hxp i) hm
  calc
    ENNReal.ofReal (2 * r) ^ d * ENNReal.ofReal (2 * r) ^ d =
        volume (GKEK.Internal.Wells.phaseProductCube m r r) := by
          symm
          exact kineticCsExteriorCubeVolume m r r
    _ ≤ volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * r) (2 * r) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * r) (2 * r)) := measure_mono hsub

private theorem kineticCsExteriorCubeSmallCubeHitOverlap {d : ℕ}
    (c₁ c₂ : GKEK.Phase d) (ρ : ℝ) (hρ : 0 < ρ)
    (hinter : (GKEK.Internal.Wells.phaseProductCube c₁ ρ ρ ∩
      GKEK.Internal.Wells.phaseProductCube c₂ ρ ρ).Nonempty) :
    ENNReal.ofReal (2 * (2 * ρ)) ^ d * ENNReal.ofReal (2 * (2 * ρ)) ^ d ≤
      volume (GKEK.Internal.Wells.phaseProductCube c₁ (2 * (2 * ρ)) (2 * (2 * ρ)) ∩
        GKEK.Internal.Wells.phaseProductCube c₂ (2 * (2 * ρ)) (2 * (2 * ρ))) := by
  obtain ⟨x, hx⟩ := hinter
  rcases hx with ⟨hx₁, hx₂⟩
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx₁ hx₂
  have hq : ∀ i : Fin d, |c₁.q i - c₂.q i| ≤ 2 * ρ := by
    intro i
    have ha : |x.q i - c₁.q i| < ρ := hx₁.1 i
    have hb : |x.q i - c₂.q i| < ρ := hx₂.1 i
    have h := abs_add_le (c₁.q i - x.q i) (x.q i - c₂.q i)
    have ha' : |c₁.q i - x.q i| < ρ := by simpa [abs_sub_comm] using ha
    calc
      |c₁.q i - c₂.q i| = |(c₁.q i - x.q i) + (x.q i - c₂.q i)| := by
        congr 1
        ring
      _ ≤ |c₁.q i - x.q i| + |x.q i - c₂.q i| := h
      _ ≤ 2 * ρ := by linarith [ha', hb]
  have hp : ∀ i : Fin d, |c₁.p i - c₂.p i| ≤ 2 * ρ := by
    intro i
    have ha : |x.p i - c₁.p i| < ρ := hx₁.2 i
    have hb : |x.p i - c₂.p i| < ρ := hx₂.2 i
    have h := abs_add_le (c₁.p i - x.p i) (x.p i - c₂.p i)
    have ha' : |c₁.p i - x.p i| < ρ := by simpa [abs_sub_comm] using ha
    calc
      |c₁.p i - c₂.p i| = |(c₁.p i - x.p i) + (x.p i - c₂.p i)| := by
        congr 1
        ring
      _ ≤ |c₁.p i - x.p i| + |x.p i - c₂.p i| := h
      _ ≤ 2 * ρ := by linarith [ha', hb]
  exact kineticCsExteriorCubeOverlapLowerBound c₁ c₂ (2 * ρ) (by positivity)
    hq hp

private theorem kineticCsExteriorCubeOverlapScale {d : ℕ} (c δ : ℝ)
    (hc : 0 < c) (hδ : 0 < δ) :
    ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) =
      ENNReal.ofReal (2 * (2 * (c * δ))) ^ d *
        ENNReal.ofReal (2 * (2 * (c * δ))) ^ d := by
  have hExp : 2 * (d : ℝ) = ((2 * d : ℕ) : ℝ) := by push_cast; ring
  have hreal : (4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ)) =
      (4 * (c * δ)) ^ (2 * d) := by
    rw [hExp, Real.rpow_natCast]
    rw [← mul_pow]
    congr 1
    ring
  have hprod : ENNReal.ofReal (4 * (c * δ)) ^ d *
      ENNReal.ofReal (4 * (c * δ)) ^ d =
      ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) := by
    calc
      _ = ENNReal.ofReal (4 * (c * δ)) ^ (d + d) := by rw [← pow_add]
      _ = ENNReal.ofReal (4 * (c * δ)) ^ (2 * d) := by congr 1; omega
      _ = ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) :=
        (ENNReal.ofReal_pow (by positivity) (2 * d)).symm
  calc
    ENNReal.ofReal ((4 * c) ^ (2 * d) * δ ^ (2 * (d : ℝ))) =
        ENNReal.ofReal ((4 * (c * δ)) ^ (2 * d)) := by rw [hreal]
    _ = ENNReal.ofReal (4 * (c * δ)) ^ d * ENNReal.ofReal (4 * (c * δ)) ^ d :=
      hprod.symm
    _ = ENNReal.ofReal (2 * (2 * (c * δ))) ^ d *
        ENNReal.ofReal (2 * (2 * (c * δ))) ^ d := by congr 2 <;> ring

private theorem kineticCsExteriorCubeNetCubesSafe {d : ℕ}
    (U : GKEK.Pos d → ℝ) (Hstar b₀ δ ε L ρ : ℝ)
    (S T K : Set (GKEK.Phase d)) (F : Finset (GKEK.Phase d × ℝ × ℝ))
    (hSenergy : ∀ s ∈ S, GKEK.ham U s ≤ Hstar - b₀ * δ)
    (hClear : ∀ s ∈ S, ∀ t ∈ T, ε ≤ dist s t)
    (hLip : ∀ x ∈ K, ∀ y ∈ K,
      ‖GKEK.ham U x - GKEK.ham U y‖ ≤ L * dist x y)
    (hL : 0 ≤ L) (hKCubes : ∀ c ∈ F, ∀ x ∈
      GKEK.Internal.Wells.phaseProductCube c.1 (2 * (2 * ρ)) (2 * (2 * ρ)), x ∈ K)
    (hKS : S ⊆ K)
    (hF : ∀ c ∈ F, (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ).Nonempty)
    (hρ : 0 ≤ ρ)
    (hMeshHam : L * (25 * ((d : ℝ) + 1) * ρ) ≤ (b₀ / 2) * δ)
    (hMeshClear : 25 * ((d : ℝ) + 1) * ρ < ε) :
    ∀ c ∈ F, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1
      (2 * (2 * ρ)) (2 * (2 * ρ)),
      GKEK.ham U x ≤ Hstar - (b₀ / 2) * δ ∧ x ∉ T := by
  intro c hc x hx
  obtain ⟨s, hsS, hsCube⟩ := hF c hc
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hsCube
  have hq : ∀ i : Fin d, |c.1.q i - s.q i| ≤ ρ := by
    intro i
    have h := hsCube.1 i
    simpa only [abs_sub_comm] using h.le
  have hp : ∀ i : Fin d, |c.1.p i - s.p i| ≤ ρ := by
    intro i
    have h := hsCube.2 i
    simpa only [abs_sub_comm] using h.le
  have hsc : dist c.1 s ≤ 5 * ((d : ℝ) + 1) * ρ :=
    kineticCsExteriorCubePhaseDistanceBound c.1 s hρ hq hp
  have hxc : dist x c.1 ≤ 20 * ((d : ℝ) + 1) * ρ := by
    calc
      dist x c.1 ≤ 10 * ((d : ℝ) + 1) * (2 * ρ) :=
        kineticCsExteriorCubeDoubledMetricBound c.1 x (by positivity)
          (by simpa [two_mul] using hx)
      _ = 20 * ((d : ℝ) + 1) * ρ := by ring
  have hdist : dist x s ≤ 25 * ((d : ℝ) + 1) * ρ := by
    calc
      dist x s ≤ dist x c.1 + dist c.1 s := dist_triangle _ _ _
      _ ≤ 20 * ((d : ℝ) + 1) * ρ + 5 * ((d : ℝ) + 1) * ρ := add_le_add hxc hsc
      _ = 25 * ((d : ℝ) + 1) * ρ := by ring
  have hxK := hKCubes c hc x hx
  have hsK := hKS hsS
  have hLip' := hLip x hxK s hsK
  have hhamdiff : |GKEK.ham U x - GKEK.ham U s| ≤ L * dist x s := by
    simpa [Real.norm_eq_abs] using hLip'
  have hham : GKEK.ham U x ≤ Hstar - (b₀ / 2) * δ := by
    have hupper := (abs_le.mp hhamdiff).2
    have hsource := hSenergy s hsS
    nlinarith [hMeshHam, hdist]
  refine ⟨hham, ?_⟩
  intro hxt
  have hdistLower : ε ≤ dist x s := by
    simpa [dist_comm] using hClear s hsS x hxt
  linarith [hMeshClear, hdist]

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access):
closures of phase product cubes are compact. -/
theorem kineticCsExteriorCubeClosureCompact {d : ℕ} (c : GKEK.Phase d)
    (rq rp : ℝ) :
    IsCompact (closure (GKEK.Internal.Wells.phaseProductCube c rq rp)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - c.q i| < rq}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - c.p i| < rp}
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun y => GKEK.Phase.mk y.1 y.2
  have hcompact : IsCompact (F '' (closure Qq ×ˢ closure Qp)) := by
    apply (kineticCsExteriorCubePositionClosureCompact c.q rq).prod
      (kineticCsExteriorCubePositionClosureCompact c.p rp) |>.image
    change Continuous (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
    exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hsubset : GKEK.Internal.Wells.phaseProductCube c rq rp ⊆
      F '' (closure Qq ×ˢ closure Qp) := by
    intro x hx
    have hx' := (GKEK.Internal.Wells.mem_phaseProductCube c x rq rp).mp hx
    refine ⟨(x.q, x.p), ⟨subset_closure hx'.1, subset_closure hx'.2⟩, ?_⟩
    rfl
  have hclosure : closure (GKEK.Internal.Wells.phaseProductCube c rq rp) ⊆
      F '' (closure Qq ×ˢ closure Qp) :=
    closure_minimal hsubset hcompact.isClosed
  exact hcompact.of_isClosed_subset isClosed_closure hclosure

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): phase
product cubes are convex. -/
theorem kineticCsExteriorCubeConvex {d : ℕ} (c : GKEK.Phase d) (rq rp : ℝ) :
    Convex ℝ (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  rcases hz with ⟨t, u, ht, hu, htu, hxy⟩
  subst z
  rw [GKEK.Internal.Wells.mem_phaseProductCube] at hx hy ⊢
  rcases hx with ⟨hxq, hxp⟩
  rcases hy with ⟨hyq, hyp⟩
  refine ⟨?_, ?_⟩
  · intro i
    have hcoord : (t • x + u • y).q i - c.q i =
        t * (x.q i - c.q i) + u * (y.q i - c.q i) := by
      have hq : (t • x + u • y).q = t • x.q + u • y.q := by
        ext j
        simp [GKEK.Phase.q, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      rw [hq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c.q i) * htu
    have hxl := (abs_lt.mp (hxq i)).1
    have hxu := (abs_lt.mp (hxq i)).2
    have hyl := (abs_lt.mp (hyq i)).1
    have hyu := (abs_lt.mp (hyq i)).2
    have hlo : -rq < t * (x.q i - c.q i) + u * (y.q i - c.q i) := by
      by_cases htpos : 0 < t
      · have hmul := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxl htpos)
          (mul_le_mul_of_nonneg_left hyl.le hu)
        nlinarith [htu, hmul]
      · have hteq : t = 0 := le_antisymm (le_of_not_gt htpos) ht
        rw [hteq] at htu ⊢
        have hueq : u = 1 := by linarith
        simpa [hueq] using hyl
    have hhi : t * (x.q i - c.q i) + u * (y.q i - c.q i) < rq := by
      by_cases hupos : 0 < u
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxu.le ht)
          (mul_lt_mul_of_pos_left hyu hupos)
        nlinarith [htu, hmul]
      · have hueq : u = 0 := le_antisymm (le_of_not_gt hupos) hu
        rw [hueq] at htu ⊢
        have hteq : t = 1 := by linarith
        simpa [hteq] using hxu
    rw [hcoord, abs_lt]
    exact ⟨hlo, hhi⟩
  · intro i
    have hcoord : (t • x + u • y).p i - c.p i =
        t * (x.p i - c.p i) + u * (y.p i - c.p i) := by
      have hp : (t • x + u • y).p = t • x.p + u • y.p := by
        ext j
        simp [GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      rw [hp]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (c.p i) * htu
    have hxl := (abs_lt.mp (hxp i)).1
    have hxu := (abs_lt.mp (hxp i)).2
    have hyl := (abs_lt.mp (hyp i)).1
    have hyu := (abs_lt.mp (hyp i)).2
    have hlo : -rp < t * (x.p i - c.p i) + u * (y.p i - c.p i) := by
      by_cases htpos : 0 < t
      · have hmul := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxl htpos)
          (mul_le_mul_of_nonneg_left hyl.le hu)
        nlinarith [htu, hmul]
      · have hteq : t = 0 := le_antisymm (le_of_not_gt htpos) ht
        rw [hteq] at htu ⊢
        have hueq : u = 1 := by linarith
        simpa [hueq] using hyl
    have hhi : t * (x.p i - c.p i) + u * (y.p i - c.p i) < rp := by
      by_cases hupos : 0 < u
      · have hmul := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxu.le ht)
          (mul_lt_mul_of_pos_left hyu hupos)
        nlinarith [htu, hmul]
      · have hueq : u = 0 := le_antisymm (le_of_not_gt hupos) hu
        rw [hueq] at htu ⊢
        have hteq : t = 1 := by linarith
        simpa [hteq] using hxu
    rw [hcoord, abs_lt]
    exact ⟨hlo, hhi⟩

/-- Helper for the exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access):
positive-radius phase product cubes are connected. -/
theorem kineticCsExteriorCubeConnected {d : ℕ} (c : GKEK.Phase d)
    {rq rp : ℝ} (hrq : 0 < rq) (hrp : 0 < rp) :
    IsConnected (GKEK.Internal.Wells.phaseProductCube c rq rp) := by
  apply (kineticCsExteriorCubeConvex c rq rp).isConnected
  refine ⟨c, ?_⟩
  rw [GKEK.Internal.Wells.mem_phaseProductCube]
  exact ⟨fun _ => by simpa using hrq, fun _ => by simpa using hrp⟩


-- The named local finite instance follows the module-wide instance naming rule.
set_option linter.style.haveILetI false in
private theorem kineticCsExteriorCubeFiniteNetChains {d : ℕ}
    (S : Set (GKEK.Phase d)) (hS : IsPreconnected S)
    (ρ : ℝ)
    (F : Finset (GKEK.Phase d × ℝ × ℝ))
    (hF : ∀ c ∈ F, c.2.1 = 2 * ρ ∧ c.2.2 = 2 * ρ ∧
      (S ∩ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ).Nonempty)
    (hcover : ∀ x ∈ S, ∃ c ∈ F, x ∈ GKEK.Internal.Wells.phaseProductCube c.1 ρ ρ)
    (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ S) (hρ : 0 < ρ)
    (AnchorProperty : GKEK.Phase d → Prop)
    (hAnchor : ∀ x ∈ GKEK.Internal.Wells.phaseProductCube x₀ (2 * (2 * ρ))
      (2 * (2 * ρ)), AnchorProperty x) :
    ∃ C : Finset (GKEK.Phase d × ℝ × ℝ),
      (x₀, (2 * ρ, 2 * ρ)) ∈ C ∧ F ⊆ C ∧
      ∀ c ∈ C, ∃ m : ℕ, m ≤ F.card + 1 ∧
        ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
          chain 0 = (x₀, (2 * ρ, 2 * ρ)) ∧
          chain ⟨m, Nat.lt_succ_self m⟩ = c ∧
          (∀ i : Fin (m + 1), chain i ∈ C) ∧
          (∀ x ∈ GKEK.Internal.Wells.phaseProductCube (chain 0).1
            (2 * (chain 0).2.1) (2 * (chain 0).2.2), AnchorProperty x) ∧
          (∀ i : Fin m, ENNReal.ofReal (2 * (2 * ρ)) ^ d *
            ENNReal.ofReal (2 * (2 * ρ)) ^ d ≤
              volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
                GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                  (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2))) := by
  classical
  let anchor : GKEK.Phase d × ℝ × ℝ := (x₀, (2 * ρ, 2 * ρ))
  let C : Finset (GKEK.Phase d × ℝ × ℝ) := insert anchor F
  let α : Type := {c // c ∈ F}
  -- Keep the finite-type witness named to avoid an anonymous local instance.
  letI alphaFintype : Fintype α := Fintype.ofFinset F (fun _ => Iff.rfl)
  let cube : Option α → Set (GKEK.Phase d) := fun o =>
    o.elim (GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ)
      (fun c => GKEK.Internal.Wells.phaseProductCube c.1.1 ρ ρ)
  have hQpre : ∀ i, IsPreconnected (cube i) := by
    intro i
    cases i with
    | none => exact (kineticCsExteriorCubeConnected x₀ hρ hρ).isPreconnected
    | some c => exact (kineticCsExteriorCubeConnected c.1.1 hρ hρ).isPreconnected
  have hopen : ∀ i, IsOpen (cube i) := by
    intro i
    cases i with
    | none => exact kineticCsExteriorCubeOpen x₀ ρ ρ
    | some c => exact kineticCsExteriorCubeOpen c.1.1 ρ ρ
  have hhit : ∀ i, (S ∩ cube i).Nonempty := by
    intro i
    cases i with
    | none =>
      refine ⟨x₀, hx₀, ?_⟩
      change x₀ ∈ GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ
      rw [GKEK.Internal.Wells.mem_phaseProductCube]
      exact ⟨fun _ => by simpa using hρ, fun _ => by simpa using hρ⟩
    | some c => exact (hF c.1 c.2).2.2
  have hcover' : S ⊆ ⋃ i : Option α, cube i := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := hcover x hx
    exact Set.mem_iUnion.2 ⟨some ⟨c, hc⟩, by simpa [cube] using hxc⟩
  have hnone : (cube none).Nonempty := by
    refine ⟨x₀, ?_⟩
    change x₀ ∈ GKEK.Internal.Wells.phaseProductCube x₀ ρ ρ
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    exact ⟨fun _ => by simpa using hρ, fun _ => by simpa using hρ⟩
  have hsome : ∀ c : α, (cube (some c)).Nonempty := by
    intro c
    rcases (hF c.1 c.2).2.2 with ⟨x, _, hx⟩
    exact ⟨x, by simpa [cube] using hx⟩
  have hαcard : Fintype.card α = F.card := by rw [Fintype.card_coe]
  have hOptionCard : Fintype.card (Option α) = F.card + 1 := by simp [hαcard]
  have hAnchor' : ∀ x ∈ GKEK.Internal.Wells.phaseProductCube x₀ (2 * (2 * ρ))
      (2 * (2 * ρ)), AnchorProperty x := hAnchor
  refine ⟨C, ?_, ?_, ?_⟩
  · simp [C, anchor]
  · exact Finset.subset_insert _ _
  · intro c hc
    rcases Finset.mem_insert.mp (by simpa [C] using hc) with hca | hcf
    · subst c
      refine ⟨0, by simp, ?_⟩
      let chain : Fin (0 + 1) → GKEK.Phase d × ℝ × ℝ := fun _ => anchor
      refine ⟨chain, ?_, ?_, ?_, ?_, ?_⟩
      · simp [chain, anchor]
      · simp [chain, anchor]
      · intro i
        simp [chain, C, anchor]
      · simpa [chain, anchor] using hAnchor'
      · intro i
        exact Fin.elim0 i
    · have hcnonempty : (cube (some ⟨c, hcf⟩)).Nonempty := hsome ⟨c, hcf⟩
      obtain ⟨m, hm, chain, hstart, hfinish, hadj⟩ :=
        kineticCsExteriorCubeConnectedCoverFiniteChain S cube hS hQpre hopen hcover' hhit
          none (some ⟨c, hcf⟩) hnone hcnonempty
      have hm' : m ≤ F.card + 1 := by simpa [hOptionCard] using hm
      let toCube : Option α → GKEK.Phase d × ℝ × ℝ := fun o =>
        o.elim anchor fun c => c.1
      let chain' : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ := fun i => toCube (chain i)
      have hstart' : chain' 0 = anchor := by simp [chain', toCube, hstart, anchor]
      have hfinish' : chain' ⟨m, Nat.lt_succ_self m⟩ = c := by
        simp [chain', toCube, hfinish]
      have hcubeToCube : ∀ o, cube o =
          GKEK.Internal.Wells.phaseProductCube (toCube o).1 ρ ρ := by
        intro o
        cases o <;> rfl
      have hrad : ∀ o, (toCube o).2.1 = 2 * ρ ∧ (toCube o).2.2 = 2 * ρ := by
        intro o
        cases o with
        | none => exact ⟨rfl, rfl⟩
        | some c => exact ⟨(hF c.1 c.2).1, (hF c.1 c.2).2.1⟩
      refine ⟨m, hm', chain', ?_, ?_, ?_, ?_, ?_⟩
      · exact hstart'
      · exact hfinish'
      · intro i
        cases ho : chain i with
        | none => simp [chain', toCube, ho, C]
        | some c => simp [C, chain', toCube, ho, c.2]
      · intro x hx
        rw [hstart'] at hx
        exact hAnchor' x (by simpa [anchor] using hx)
      · intro i
        have hsmall : (GKEK.Internal.Wells.phaseProductCube
            (toCube (chain i.castSucc)).1 ρ ρ ∩
            GKEK.Internal.Wells.phaseProductCube (toCube (chain i.succ)).1 ρ ρ).Nonempty := by
          rw [← hcubeToCube (chain i.castSucc), ← hcubeToCube (chain i.succ)]
          exact hadj i
        have hvol := kineticCsExteriorCubeSmallCubeHitOverlap
          (toCube (chain i.castSucc)).1 (toCube (chain i.succ)).1 ρ hρ hsmall
        simpa [chain', hrad (chain i.castSucc), hrad (chain i.succ)] using hvol

private theorem kineticCsExteriorCubeFirstFiberAffine {s sFace t tau : ℝ}
    (hTau : 0 < tau) (ht : t ∈ Set.Icc (0 : ℝ) tau) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      s + (sFace - s) * t / tau = θ • sFace + (1 - θ) • s := by
  let θ : ℝ := t / tau
  have hθ0 : 0 ≤ θ := div_nonneg ht.1 hTau.le
  have hθ1 : θ ≤ 1 := (div_le_one₀ hTau).2 ht.2
  refine ⟨θ, hθ0, hθ1, ?_⟩
  dsimp [θ]
  ring

private theorem kineticCsExteriorCubeAccessPointInClosure {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hs : s ∈ closure I) (hy : y ∈ closure Y) :
    z + P (WithLp.toLp 2 (s, y)) ∈
      closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
  have hpair : (s, y) ∈ closure (I ×ˢ Y) := by
    rw [closure_prod_eq]
    exact ⟨hs, hy⟩
  have hcoord : WithLp.toLp 2 (s, y) ∈
      closure ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
    have hcont : Continuous
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => WithLp.toLp 2 p) := by
      fun_prop
    have hmaps : Set.MapsTo
        (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => WithLp.toLp 2 p)
        (I ×ˢ Y) ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
      intro p hp
      exact ⟨p, hp, rfl⟩
    exact map_mem_closure hcont hpair hmaps
  have hcont : Continuous (fun c : GKEK.Chart (2 * d - 1) => z + P c) := by
    fun_prop
  have hmaps : Set.MapsTo (fun c : GKEK.Chart (2 * d - 1) => z + P c)
      ((WithLp.toLp 2) '' (I ×ˢ Y))
      ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
    intro c hc
    exact ⟨c, hc, rfl⟩
  exact map_mem_closure (f := fun c : GKEK.Chart (2 * d - 1) => z + P c)
    hcont hcoord hmaps

/-- The two affine path segments before the chart face remain in the closure of the
access cylinder. The scalar first-fiber conversion is a separate checked lemma. -/
private theorem kineticCsExteriorCubeAccessPathPrefixClosure {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)))
    (hI : Convex ℝ (closure I)) (hY : Convex ℝ Y)
    (hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y)
    (s sFace : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hs : s ∈ closure I) (hFace : sFace ∈ closure I) (hy : y ∈ Y)
    (tauFiber tauFace : ℝ) (hTauFiber : 0 < tauFiber)
    (hTauFace : tauFiber < tauFace) (sigma : ℝ → GKEK.Phase d)
    (hfirst : ∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
      sigma t = z + P (WithLp.toLp 2 (s + (sFace - s) * t / tauFiber, y)))
    (hsecond : ∀ t ∈ Set.Icc tauFiber tauFace,
      sigma t = z + P (WithLp.toLp 2
        (sFace, (1 - (t - tauFiber) / (tauFace - tauFiber)) • y)))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) tauFace) : sigma t ∈ closure N := by
  by_cases hfirstTime : t ≤ tauFiber
  · have ht' : t ∈ Set.Icc (0 : ℝ) tauFiber := ⟨ht.1, hfirstTime⟩
    obtain ⟨θ, hθ0, hθ1, hcoord⟩ :=
      @kineticCsExteriorCubeFirstFiberAffine s sFace t tauFiber hTauFiber ht'
    have hs' : θ • sFace + (1 - θ) • s ∈ closure I :=
      hI hFace hs hθ0 (by linarith) (by ring)
    rw [hfirst t ht', hcoord]
    have hclosure := kineticCsExteriorCubeAccessPointInClosure z P I Y hs'
      (subset_closure hy)
    simpa [hN] using hclosure
  · have ht' : t ∈ Set.Icc tauFiber tauFace := ⟨le_of_not_ge hfirstTime, ht.2⟩
    have hden : 0 < tauFace - tauFiber := sub_pos.mpr hTauFace
    have hquot0 : 0 ≤ (t - tauFiber) / (tauFace - tauFiber) :=
      div_nonneg (by linarith [ht'.1]) hden.le
    have hquot1 : (t - tauFiber) / (tauFace - tauFiber) ≤ 1 :=
      (div_le_one₀ hden).2 (by linarith [ht'.2])
    let θ : ℝ := 1 - (t - tauFiber) / (tauFace - tauFiber)
    have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
    have hy' : θ • y ∈ Y := by
      have hconv := hY hy hYzero hθ0 (by linarith) (by ring : θ + (1 - θ) = 1)
      have heq : θ • y + (1 - θ) • (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) =
          θ • y := by simp
      simpa [heq] using hconv
    rw [hsecond t ht']
    have hclosure := kineticCsExteriorCubeAccessPointInClosure z P I Y hFace
      (subset_closure hy')
    simpa [hN] using hclosure

private theorem kineticCsExteriorCubePathDataPrefix {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (Hstar bPath δ : ℝ) (K : Set (GKEK.Phase d)) (sFace : ℝ)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (x : GKEK.Phase d)
    (pd : KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sFace Ψ x)
    (rtilde : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N : Set (GKEK.Phase d))
    (hProfiles : I = {s | g s < 4 * rtilde} ∧ Y = {y | G y < rtilde} ∧
      N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)))
    (hFace : sFace ∈ closure I)
    (hI : Convex ℝ (closure I)) (hY : Convex ℝ Y)
    (hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y)
    (hrtilde : 0 < rtilde) (hδ : δ ≤ rtilde)
    (D : Set (GKEK.Phase d)) (hBridge : K ∩ closure N ⊆ D)
    (height : GKEK.Phase d → ℝ)
    (level : ℝ) (routeStart : GKEK.Phase d)
    (hFaceRoute : Ψ (WithLp.toLp 2 (sFace, (0 : EuclideanSpace ℝ
      (Fin (2 * d - 1))))) = routeStart)
    (hSigma : ContinuousOn pd.sigma (Set.Icc (0 : ℝ) 1))
    (hValues : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pd.sigma t ∈ K ∧ height (pd.sigma t) ≤ level) :
    ∃ tau : ℝ, ∃ path : ℝ → GKEK.Phase d,
      0 ≤ tau ∧ ContinuousOn path (Set.Icc (0 : ℝ) tau) ∧ path 0 = x ∧
      path tau = routeStart ∧ ∀ t ∈ Set.Icc (0 : ℝ) tau,
        path t ∈ D ∧ height (path t) ≤ level := by
  have hsI : pd.s ∈ closure I := by
    apply subset_closure
    rw [hProfiles.1]
    change g pd.s < 4 * rtilde
    calc
      g pd.s < 2 * δ := pd.longitudinalBound
      _ ≤ 2 * rtilde := mul_le_mul_of_nonneg_left hδ (by norm_num)
      _ < 4 * rtilde := by linarith [hrtilde]
  have hyY : pd.y ∈ Y := by
    rw [hProfiles.2.1]
    change G pd.y < rtilde
    nlinarith [pd.transverseBound, hδ, hrtilde]
  refine ⟨pd.tauFace, pd.sigma,
    (pd.tauBounds.1.trans pd.tauBounds.2.1).le,
    hSigma.mono (Set.Icc_subset_Icc le_rfl pd.tauBounds.2.2.le), pd.startsAt, ?_, ?_⟩
  · calc
      pd.sigma pd.tauFace = Ψ (WithLp.toLp 2 (sFace, 0)) := pd.faceEqualsRoute
      _ = routeStart := hFaceRoute
  · intro t ht
    have htone : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans pd.tauBounds.2.2.le⟩
    have hvalue := hValues t htone
    have hclosure := kineticCsExteriorCubeAccessPathPrefixClosure z P I Y N
      hProfiles.2.2 hI hY hYzero pd.s sFace pd.y hsI hFace
      hyY pd.tauFiber pd.tauFace pd.tauBounds.1 pd.tauBounds.2.1 pd.sigma
      pd.firstSegment pd.secondSegment t ht
    exact ⟨hBridge ⟨hvalue.1, hclosure⟩, hvalue.2⟩

private theorem kineticCsExteriorCubeAccessTerminalDisjoint {d : ℕ}
    (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G r Hstar I Y N A B
      phi₀ scMinus scPlus) : Disjoint (closure N) (A ∪ B) := by
  rcases hAccess with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hAvoid, _, _⟩
  rw [Set.disjoint_left]
  intro x hxN hxT
  have hx : x ∈ (A ∪ B) ∩ closure N := ⟨hxT, hxN⟩
  rw [hAvoid] at hx
  simp at hx

private theorem kineticCsExteriorCubeChainConstruction {d : ℕ}
    (U : GKEK.Pos d → ℝ) (A B : Set (GKEK.Phase d))
    (OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (Hstar rstar : ℝ)
    (hAnchorLowMinus : ∀ q ∈ OqMinus, ∀ p ∈ OpMinus,
      GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2)
    (hAnchorLowPlus : ∀ q ∈ OqPlus, ∀ p ∈ OpPlus,
      GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2)
    (xMinus xPlus : GKEK.Phase d)
    (Kcenters T : Set (GKEK.Phase d))
    (R c δ C cScale cOverlap b b₀ : ℝ)
    (hOverlap : cOverlap = (4 * c) ^ (2 * d))
    (hR : 0 ≤ R) (hc : 0 < c) (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hScaleLower : cScale ≤ 2 * c) (hScaleUpper : 2 * c ≤ C)
    (hCountBase : 2 * ((2 * R / c + 5) ^ (2 * d) + 1) ≤ C)
    (hbδrstar : b * δ ≤ rstar / 2) (hb : b = b₀ / 2)
    (hTerminalSub : A ∪ B ⊆ T)
    (Sminus Splus : Set (GKEK.Phase d))
    (hSminus : IsPreconnected Sminus) (hSplus : IsPreconnected Splus)
    (hBoundMinus : ∀ x ∈ Sminus,
      (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (hBoundPlus : ∀ x ∈ Splus,
      (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (hxMinus : xMinus ∈ Sminus) (hxPlus : xPlus ∈ Splus)
    (hLowMinus : ∀ y ∈ Sminus, GKEK.ham U y ≤ Hstar - b₀ * δ)
    (hLowPlus : ∀ y ∈ Splus, GKEK.ham U y ≤ Hstar - b₀ * δ)
    (hPlacementMinus : ∀ a y : GKEK.Phase d,
      y ∈ Sminus → y ∈ GKEK.Internal.Wells.phaseProductCube a (c * δ) (c * δ) →
      let Q := GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (c * δ)))
        (2 * (2 * (c * δ)))
      a ∈ Kcenters ∧ IsCompact (closure Q) ∧ closure Q ⊆ Tᶜ ∧
        ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ)
    (hPlacementPlus : ∀ a y : GKEK.Phase d,
      y ∈ Splus → y ∈ GKEK.Internal.Wells.phaseProductCube a (c * δ) (c * δ) →
      let Q := GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (c * δ)))
        (2 * (2 * (c * δ)))
      a ∈ Kcenters ∧ IsCompact (closure Q) ∧ closure Q ⊆ Tᶜ ∧
        ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ)
    (hAnchorCubeMinus : ∀ x ∈
      GKEK.Internal.Wells.phaseProductCube xMinus (4 * (c * δ)) (4 * (c * δ)),
      x.q ∈ OqMinus ∧ x.p ∈ OextMinus)
    (hAnchorCubePlus : ∀ x ∈
      GKEK.Internal.Wells.phaseProductCube xPlus (4 * (c * δ)) (4 * (c * δ)),
      x.q ∈ OqPlus ∧ x.p ∈ OextPlus)
    (layerMinus layerPlus : Set (GKEK.Phase d))
    (hLayerSubMinus : layerMinus ⊆ Sminus) (hLayerSubPlus : layerPlus ⊆ Splus) :
    ∃ Fminus Fplus : Finset (GKEK.Phase d × ℝ × ℝ),
      ∃ cminus ∈ Fminus, ∃ cplus ∈ Fplus,
      cminus.1 = xMinus ∧ cplus.1 = xPlus ∧
      (∀ c ∈ Fminus, c.1 ∈ Kcenters) ∧ (∀ c ∈ Fplus, c.1 ∈ Kcenters) ∧
      (∀ x ∈ GKEK.Internal.Wells.phaseProductCube cminus.1
        (2 * cminus.2.1) (2 * cminus.2.2), x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
      (∀ x ∈ GKEK.Internal.Wells.phaseProductCube cplus.1
        (2 * cplus.2.1) (2 * cplus.2.2), x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
      ((Fminus.card + Fplus.card : ℕ) : ℝ) ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
      (∀ c ∈ Fminus, cScale * δ ≤ c.2.1 ∧ c.2.1 ≤ C * δ ∧
        cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
      (∀ c ∈ Fplus, cScale * δ ≤ c.2.1 ∧ c.2.1 ≤ C * δ ∧
        cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
      (∀ x ∈ layerMinus, ∃ c ∈ Fminus,
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 c.2.1 c.2.2) ∧
      (∀ x ∈ layerPlus, ∃ c ∈ Fplus,
        x ∈ GKEK.Internal.Wells.phaseProductCube c.1 c.2.1 c.2.2) ∧
      (∀ c ∈ Fminus, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1
        (2 * c.2.1) (2 * c.2.2), Disjoint
          (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
          GKEK.ham U x ≤ Hstar - b * δ) ∧
      (∀ c ∈ Fplus, ∀ x ∈ GKEK.Internal.Wells.phaseProductCube c.1
        (2 * c.2.1) (2 * c.2.2), Disjoint
          (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) (A ∪ B) ∧
          GKEK.ham U x ≤ Hstar - b * δ) ∧
      (∀ c ∈ Fminus, IsCompact (closure (GKEK.Internal.Wells.phaseProductCube c.1
        (2 * c.2.1) (2 * c.2.2))) ∧
        closure (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ⊆ (A ∪ B)ᶜ) ∧
      (∀ c ∈ Fplus, IsCompact (closure (GKEK.Internal.Wells.phaseProductCube c.1
        (2 * c.2.1) (2 * c.2.2))) ∧
        closure (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1) (2 * c.2.2)) ⊆ (A ∪ B)ᶜ) ∧
      (∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
      (∀ q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
      (∀ c ∈ Fminus, ∃ m : ℕ, m ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
        ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
          chain 0 = cminus ∧ chain ⟨m, Nat.lt_succ_self m⟩ = c ∧
          (∀ i : Fin (m + 1), chain i ∈ Fminus) ∧
          (∀ x ∈ GKEK.Internal.Wells.phaseProductCube (chain 0).1
            (2 * (chain 0).2.1) (2 * (chain 0).2.2), x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
          ∀ i : Fin m, ENNReal.ofReal (cOverlap * δ ^ (2 * (d : ℝ))) ≤
            volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
              GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2))) ∧
      (∀ c ∈ Fplus, ∃ m : ℕ, m ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
        ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
          chain 0 = cplus ∧ chain ⟨m, Nat.lt_succ_self m⟩ = c ∧
          (∀ i : Fin (m + 1), chain i ∈ Fplus) ∧
          (∀ x ∈ GKEK.Internal.Wells.phaseProductCube (chain 0).1
            (2 * (chain 0).2.1) (2 * (chain 0).2.2), x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
          ∀ i : Fin m, ENNReal.ofReal (cOverlap * δ ^ (2 * (d : ℝ))) ≤
            volume (GKEK.Internal.Wells.phaseProductCube (chain i.castSucc).1
                (2 * (chain i.castSucc).2.1) (2 * (chain i.castSucc).2.2) ∩
              GKEK.Internal.Wells.phaseProductCube (chain i.succ).1
                (2 * (chain i.succ).2.1) (2 * (chain i.succ).2.2))) := by
  classical
  let countBase : ℝ := (2 * R / c + 5) ^ (2 * d) + 1
  let ρ : ℝ := c * δ
  have hρ : 0 < ρ := mul_pos hc hδ
  have hCoeffBound : countBase * δ ^ (-(2 * (d : ℝ))) ≤
      C * δ ^ (-(2 * (d : ℝ))) :=
    mul_le_mul_of_nonneg_right (by
      dsimp [countBase]
      nlinarith [hCountBase]) (by positivity)
  obtain ⟨Fminus, hAnchorMemMinus, hCardMinus, hRadiiMinus, hCoverMinus,
      hCubesMinus, hChainsMinus⟩ :=
    kineticCsExteriorAnchoredCover R c δ hR hc hδ hδone Sminus hSminus hBoundMinus
      xMinus hxMinus (GKEK.ham U) (Hstar - b₀ * δ) (b₀ / 2 * δ)
      Kcenters T hLowMinus hPlacementMinus
  obtain ⟨Fplus, hAnchorMemPlus, hCardPlus, hRadiiPlus, hCoverPlus,
      hCubesPlus, hChainsPlus⟩ :=
    kineticCsExteriorAnchoredCover R c δ hR hc hδ hδone Splus hSplus hBoundPlus
      xPlus hxPlus (GKEK.ham U) (Hstar - b₀ * δ) (b₀ / 2 * δ)
      Kcenters T hLowPlus hPlacementPlus
  let cminus : GKEK.Phase d × ℝ × ℝ := (xMinus, (2 * ρ, 2 * ρ))
  let cplus : GKEK.Phase d × ℝ × ℝ := (xPlus, (2 * ρ, 2 * ρ))
  have hAnchorMemMinus' : cminus ∈ Fminus := by simpa [cminus, ρ] using hAnchorMemMinus
  have hAnchorMemPlus' : cplus ∈ Fplus := by simpa [cplus, ρ] using hAnchorMemPlus
  have hCardMinus' : (Fminus.card : ℝ) ≤ countBase * δ ^ (-(2 * (d : ℝ))) := by
    simpa [countBase] using hCardMinus
  have hCardPlus' : (Fplus.card : ℝ) ≤ countBase * δ ^ (-(2 * (d : ℝ))) := by
    simpa [countBase] using hCardPlus
  have hCountTotal : ((Fminus.card + Fplus.card : ℕ) : ℝ) ≤
      C * δ ^ (-(2 * (d : ℝ))) := by
    rw [Nat.cast_add]
    calc
      (Fminus.card : ℝ) + (Fplus.card : ℝ) ≤
          countBase * δ ^ (-(2 * (d : ℝ))) + countBase * δ ^ (-(2 * (d : ℝ))) :=
        add_le_add hCardMinus' hCardPlus'
      _ = (2 * countBase) * δ ^ (-(2 * (d : ℝ))) := by ring
      _ ≤ C * δ ^ (-(2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right (by nlinarith [hCountBase]) (by positivity)
  have hRadius : 2 * (2 * (c * δ)) = 4 * (c * δ) := by ring
  have hAnchorCubeMinus' : ∀ x ∈ GKEK.Internal.Wells.phaseProductCube cminus.1
      (2 * cminus.2.1) (2 * cminus.2.2), x.q ∈ OqMinus ∧ x.p ∈ OextMinus := by
    intro x hx
    have hmem : x ∈ GKEK.Internal.Wells.phaseProductCube xMinus
        (4 * (c * δ)) (4 * (c * δ)) := by simpa [cminus, ρ, hRadius] using hx
    exact hAnchorCubeMinus x hmem
  have hAnchorCubePlus' : ∀ x ∈ GKEK.Internal.Wells.phaseProductCube cplus.1
      (2 * cplus.2.1) (2 * cplus.2.2), x.q ∈ OqPlus ∧ x.p ∈ OextPlus := by
    intro x hx
    have hmem : x ∈ GKEK.Internal.Wells.phaseProductCube xPlus
        (4 * (c * δ)) (4 * (c * δ)) := by simpa [cplus, ρ, hRadius] using hx
    exact hAnchorCubePlus x hmem
  have hbδ : b * δ ≤ rstar / 2 := hbδrstar
  have hlevel : Hstar - b₀ * δ + (b₀ / 2) * δ = Hstar - b * δ := by
    rw [hb]
    ring
  refine ⟨Fminus, Fplus, cminus, hAnchorMemMinus', cplus, hAnchorMemPlus', rfl, rfl,
    ?_, ?_, hAnchorCubeMinus', hAnchorCubePlus', hCountTotal, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c' hc'
    exact (hCubesMinus c' hc').1
  · intro c' hc'
    exact (hCubesPlus c' hc').1
  · intro c' hc'
    rcases hRadiiMinus c' hc' with ⟨hrq, hrp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrq]
      calc
        cScale * δ ≤ (2 * c) * δ := mul_le_mul_of_nonneg_right hScaleLower hδ.le
        _ = 2 * (c * δ) := by ring
    · rw [hrq]
      calc
        2 * (c * δ) = (2 * c) * δ := by ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right hScaleUpper hδ.le
    · rw [hrp]
      calc
        cScale * δ ≤ (2 * c) * δ := mul_le_mul_of_nonneg_right hScaleLower hδ.le
        _ = 2 * (c * δ) := by ring
    · rw [hrp]
      calc
        2 * (c * δ) = (2 * c) * δ := by ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right hScaleUpper hδ.le
  · intro c' hc'
    rcases hRadiiPlus c' hc' with ⟨hrq, hrp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrq]
      calc
        cScale * δ ≤ (2 * c) * δ := mul_le_mul_of_nonneg_right hScaleLower hδ.le
        _ = 2 * (c * δ) := by ring
    · rw [hrq]
      calc
        2 * (c * δ) = (2 * c) * δ := by ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right hScaleUpper hδ.le
    · rw [hrp]
      calc
        cScale * δ ≤ (2 * c) * δ := mul_le_mul_of_nonneg_right hScaleLower hδ.le
        _ = 2 * (c * δ) := by ring
    · rw [hrp]
      calc
        2 * (c * δ) = (2 * c) * δ := by ring
        _ ≤ C * δ := mul_le_mul_of_nonneg_right hScaleUpper hδ.le
  · intro x hx
    exact hCoverMinus x (hLayerSubMinus hx)
  · intro x hx
    exact hCoverPlus x (hLayerSubPlus hx)
  · intro c' hc' x hx
    rcases hCubesMinus c' hc' with ⟨_, _, _, hforall⟩
    rcases hforall x hx with ⟨hdisj, henergy⟩
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left] at hdisj ⊢
      intro y hy hyAB
      exact hdisj hy (hTerminalSub hyAB)
    rw [← hlevel]
    exact henergy
  · intro c' hc' x hx
    rcases hCubesPlus c' hc' with ⟨_, _, _, hforall⟩
    rcases hforall x hx with ⟨hdisj, henergy⟩
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left] at hdisj ⊢
      intro y hy hyAB
      exact hdisj hy (hTerminalSub hyAB)
    rw [← hlevel]
    exact henergy
  · intro c' hc'
    rcases hCubesMinus c' hc' with ⟨_, hcompact, hclosure, _⟩
    refine ⟨hcompact, ?_⟩
    intro y hy hyAB
    exact hclosure hy (hTerminalSub hyAB)
  · intro c' hc'
    rcases hCubesPlus c' hc' with ⟨_, hcompact, hclosure, _⟩
    refine ⟨hcompact, ?_⟩
    intro y hy hyAB
    exact hclosure hy (hTerminalSub hyAB)
  · intro q hq p hp
    have hlow := hAnchorLowMinus q hq p hp
    have hlevel : Hstar - rstar / 2 ≤ Hstar - b * δ := by linarith [hbδ]
    exact le_of_lt (lt_of_lt_of_le hlow hlevel)
  · intro q hq p hp
    have hlow := hAnchorLowPlus q hq p hp
    have hlevel : Hstar - rstar / 2 ≤ Hstar - b * δ := by linarith [hbδ]
    exact le_of_lt (lt_of_lt_of_le hlow hlevel)
  · intro c' hc'
    rcases hChainsMinus c' hc' with ⟨m, hm, chain, hstart, hfinish, hchain, hoverlap⟩
    refine ⟨m, hm.trans hCoeffBound, chain, ?_, hfinish, hchain, ?_, ?_⟩
    · simpa [cminus] using hstart
    · intro x hx
      have hstart' : chain 0 = (xMinus, (2 * (c * δ), 2 * (c * δ))) := by
        simpa [cminus, ρ] using hstart
      have hx' : x ∈ GKEK.Internal.Wells.phaseProductCube xMinus
          (4 * (c * δ)) (4 * (c * δ)) := by
        simpa [hstart', hRadius] using hx
      exact hAnchorCubeMinus x hx'
    · simpa [hOverlap] using hoverlap
  · intro c' hc'
    rcases hChainsPlus c' hc' with ⟨m, hm, chain, hstart, hfinish, hchain, hoverlap⟩
    refine ⟨m, hm.trans hCoeffBound, chain, ?_, hfinish, hchain, ?_, ?_⟩
    · simpa [cplus] using hstart
    · intro x hx
      have hstart' : chain 0 = (xPlus, (2 * (c * δ), 2 * (c * δ))) := by
        simpa [cplus, ρ] using hstart
      have hx' : x ∈ GKEK.Internal.Wells.phaseProductCube xPlus
          (4 * (c * δ)) (4 * (c * δ)) := by
        simpa [hstart', hRadius] using hx
      exact hAnchorCubePlus x hx'
    · simpa [hOverlap] using hoverlap

/-- Per-scale connected path, mesh, and anchor data for the final finite-chain assembly. -/
private theorem kineticCsExteriorCubeChainsScaleSetup {d : ℕ} (U : GKEK.Pos d → ℝ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (Hstar bPath rtilde : ℝ) (hrtilde : 0 < rtilde)
    (δ : ℝ) (hδ : 0 < δ) (K : Set (GKEK.Phase d)) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (N : Set (GKEK.Phase d))
    (hAccessProfiles :
      I = {s | g s < 4 * rtilde} ∧
        Y = {y | G y < rtilde} ∧ N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)))
    (hIconvex : Convex ℝ (closure I)) (hYconvex : Convex ℝ Y)
    (hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y) (hδRtilde : δ ≤ rtilde)
    (D T : Set (GKEK.Phase d)) (hBridge : K ∩ closure N ⊆ D) (b₀ : ℝ) (hb₀Path : b₀ ≤ bPath)
    (sMinus sPlus : ℝ) (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (hFaceMinusClosure : sMinus ∈ closure I) (hFacePlusClosure : sPlus ∈ closure I)
    (xMinus xPlus : GKEK.Phase d) (sigmaMinus sigmaPlus : ℝ → GKEK.Phase d)
    (hRouteContMinus : ContinuousOn sigmaMinus (Set.Icc (0 : ℝ) 1))
    (hRouteContPlus : ContinuousOn sigmaPlus (Set.Icc (0 : ℝ) 1))
    (hRouteStartMinus : sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0)))
    (hRouteStartPlus : sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)))
    (hRouteEndMinus : sigmaMinus 1 = xMinus) (hRouteEndPlus : sigmaPlus 1 = xPlus)
    (hRouteValuesMinus :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaMinus t ∈ D ∧ GKEK.ham U (sigmaMinus t) ≤ Hstar - b₀ * δ)
    (hRouteValuesPlus :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaPlus t ∈ D ∧ GKEK.ham U (sigmaPlus t) ≤ Hstar - b₀ * δ)
    (layerMinus layerPlus : Set (GKEK.Phase d))
    (pathMinus :
      ∀ x : { x : GKEK.Phase d // x ∈ layerMinus },
        KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sMinus Ψ x.1)
    (pathPlus :
      ∀ x : { x : GKEK.Phase d // x ∈ layerPlus },
        KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sPlus Ψ x.1)
    (Kcenters : Set (GKEK.Phase d)) (R cmesh : ℝ)
    (hCoordinates : ∀ x ∈ D, (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (OqMinus OqPlus OextMinus OextPlus : Set (GKEK.Pos d)) (Ominus Oplus : Set (GKEK.Phase d))
    (hOminusChar : ∀ x ∈ Ominus, x.q ∈ OqMinus ∧ x.p ∈ OextMinus)
    (hOplusChar : ∀ x ∈ Oplus, x.q ∈ OqPlus ∧ x.p ∈ OextPlus)
    (hMeshAtScale :
      GKEK.Internal.Wells.phaseProductCube xMinus (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ))) ⊆
          Ominus ∧
        GKEK.Internal.Wells.phaseProductCube xPlus (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ))) ⊆
            Oplus ∧
          ∀ a y : GKEK.Phase d,
            y ∈ D →
              y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
                a ∈ Kcenters ∧
                  IsCompact
                      (closure
                        (GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ)))
                          (2 * (2 * (cmesh * δ))))) ∧
                    closure
                          (GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ)))
                            (2 * (2 * (cmesh * δ)))) ⊆
                        Tᶜ ∧
                      ∀
                        x ∈
                          GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ)))
                            (2 * (2 * (cmesh * δ))),
                        GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ) :
    ∃ Sminus Splus : Set (GKEK.Phase d),
      IsPreconnected Sminus ∧
        IsPreconnected Splus ∧
          xMinus ∈ Sminus ∧
            xPlus ∈ Splus ∧
              layerMinus ⊆ Sminus ∧
                layerPlus ⊆ Splus ∧
                  (∀ y ∈ Sminus, GKEK.ham U y ≤ Hstar - b₀ * δ) ∧
                    (∀ y ∈ Splus, GKEK.ham U y ≤ Hstar - b₀ * δ) ∧
                      (∀ y ∈ Sminus, (∀ i : Fin d, |y.q i| ≤ R) ∧ (∀ i : Fin d, |y.p i| ≤ R)) ∧
                        (∀ y ∈ Splus, (∀ i : Fin d, |y.q i| ≤ R) ∧ (∀ i : Fin d, |y.p i| ≤ R)) ∧
                          (∀ a y : GKEK.Phase d,
                              y ∈ Sminus →
                                y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
                                  let Q :=
                                    GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ)))
                                      (2 * (2 * (cmesh * δ)))
                                  a ∈ Kcenters ∧
                                    IsCompact (closure Q) ∧
                                      closure Q ⊆ Tᶜ ∧
                                        ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ) ∧
                            (∀ a y : GKEK.Phase d,
                                y ∈ Splus →
                                  y ∈
                                      GKEK.Internal.Wells.phaseProductCube a (cmesh * δ)
                                        (cmesh * δ) →
                                    let Q :=
                                      GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ)))
                                        (2 * (2 * (cmesh * δ)))
                                    a ∈ Kcenters ∧
                                      IsCompact (closure Q) ∧
                                        closure Q ⊆ Tᶜ ∧
                                          ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ) ∧
                              (∀
                                  x ∈
                                    GKEK.Internal.Wells.phaseProductCube xMinus (4 * (cmesh * δ))
                                      (4 * (cmesh * δ)),
                                  x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                                (∀
                                  x ∈
                                    GKEK.Internal.Wells.phaseProductCube xPlus (4 * (cmesh * δ))
                                      (4 * (cmesh * δ)),
                                  x.q ∈ OqPlus ∧ x.p ∈ OextPlus) :=
  by
  classical
  have hPrefixesMinus :
    ∀ x ∈ layerMinus,
      ∃ tau : ℝ,
        ∃ path : ℝ → GKEK.Phase d,
          0 ≤ tau ∧
            ContinuousOn path (Set.Icc (0 : ℝ) tau) ∧
              path 0 = x ∧
                path tau = sigmaMinus 0 ∧
                  ∀ t ∈ Set.Icc (0 : ℝ) tau, path t ∈ D ∧ GKEK.ham U (path t) ≤ Hstar - b₀ * δ :=
    by
    intro x hx
    let pd := pathMinus ⟨x, hx⟩
    have hSigmaCont : ContinuousOn pd.sigma (Set.Icc (0 : ℝ) 1) :=
      by
      have h := pd.absolutelyContinuous.continuousOn
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    have hbcomp : Hstar - bPath * δ ≤ Hstar - b₀ * δ := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hb₀Path hδ.le) Hstar
    have hValues :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, pd.sigma t ∈ K ∧ GKEK.ham U (pd.sigma t) ≤ Hstar - b₀ * δ :=
      by
      intro t ht
      exact ⟨pd.staysInCompact t ht, (pd.lowEnergy t ht).trans hbcomp⟩
    have hFaceRoute :
      Ψ (WithLp.toLp 2 (sMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = sigmaMinus 0 :=
      hRouteStartMinus.symm
    exact
      kineticCsExteriorCubePathDataPrefix U z P g G Hstar bPath δ K sMinus Ψ x pd rtilde I Y N
        hAccessProfiles hFaceMinusClosure hIconvex hYconvex hYzero hrtilde hδRtilde D hBridge
        (GKEK.ham U) (Hstar - b₀ * δ) (sigmaMinus 0) hFaceRoute hSigmaCont hValues
  have hPrefixesPlus :
    ∀ x ∈ layerPlus,
      ∃ tau : ℝ,
        ∃ path : ℝ → GKEK.Phase d,
          0 ≤ tau ∧
            ContinuousOn path (Set.Icc (0 : ℝ) tau) ∧
              path 0 = x ∧
                path tau = sigmaPlus 0 ∧
                  ∀ t ∈ Set.Icc (0 : ℝ) tau, path t ∈ D ∧ GKEK.ham U (path t) ≤ Hstar - b₀ * δ :=
    by
    intro x hx
    let pd := pathPlus ⟨x, hx⟩
    have hSigmaCont : ContinuousOn pd.sigma (Set.Icc (0 : ℝ) 1) :=
      by
      have h := pd.absolutelyContinuous.continuousOn
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
      exact h
    have hbcomp : Hstar - bPath * δ ≤ Hstar - b₀ * δ := by
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right hb₀Path hδ.le) Hstar
    have hValues :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, pd.sigma t ∈ K ∧ GKEK.ham U (pd.sigma t) ≤ Hstar - b₀ * δ :=
      by
      intro t ht
      exact ⟨pd.staysInCompact t ht, (pd.lowEnergy t ht).trans hbcomp⟩
    have hFaceRoute :
      Ψ (WithLp.toLp 2 (sPlus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = sigmaPlus 0 :=
      hRouteStartPlus.symm
    exact
      kineticCsExteriorCubePathDataPrefix U z P g G Hstar bPath δ K sPlus Ψ x pd rtilde I Y N
        hAccessProfiles hFacePlusClosure hIconvex hYconvex hYzero hrtilde hδRtilde D hBridge
        (GKEK.ham U) (Hstar - b₀ * δ) (sigmaPlus 0) hFaceRoute hSigmaCont hValues
  obtain ⟨Sminus, hSminus, hRouteEndInMinus, hLayerSubMinus, hSminusD, hLowMinus⟩ :=
    kineticCsExteriorConnectedPathSet (GKEK.ham U) (Hstar - b₀ * δ) D layerMinus sigmaMinus
      hRouteContMinus hRouteValuesMinus hPrefixesMinus
  obtain ⟨Splus, hSplus, hRouteEndInPlus, hLayerSubPlus, hSplusD, hLowPlus⟩ :=
    kineticCsExteriorConnectedPathSet (GKEK.ham U) (Hstar - b₀ * δ) D layerPlus sigmaPlus
      hRouteContPlus hRouteValuesPlus hPrefixesPlus
  have hxMinusS : xMinus ∈ Sminus := by rw [← hRouteEndMinus]; exact hRouteEndInMinus
  have hxPlusS : xPlus ∈ Splus := by rw [← hRouteEndPlus]; exact hRouteEndInPlus
  have hBoundMinus : ∀ x ∈ Sminus, (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R) :=
    by
    intro x hx
    exact hCoordinates x (hSminusD hx)
  have hBoundPlus : ∀ x ∈ Splus, (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R) :=
    by
    intro x hx
    exact hCoordinates x (hSplusD hx)
  have hMeshδ := hMeshAtScale
  let ρ : ℝ := cmesh * δ
  have hRadius : 2 * (2 * (cmesh * δ)) = 4 * (cmesh * δ) := by ring
  have hPlacementMinus :
    ∀ a y : GKEK.Phase d,
      y ∈ Sminus →
        y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
          let Q :=
            GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ)))
          a ∈ Kcenters ∧
            IsCompact (closure Q) ∧
              closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ :=
    by
    intro a' y hyS hycube
    have hyD := hSminusD hyS
    obtain ⟨ha, hcompact, hclear, henergy⟩ := hMeshδ.2.2 a' y hyD (by simpa [ρ] using hycube)
    exact ⟨ha, hcompact, hclear, fun x hx => by simpa [ρ] using henergy x hx⟩
  have hPlacementPlus :
    ∀ a y : GKEK.Phase d,
      y ∈ Splus →
        y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
          let Q :=
            GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ)))
          a ∈ Kcenters ∧
            IsCompact (closure Q) ∧
              closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ :=
    by
    intro a' y hyS hycube
    have hyD := hSplusD hyS
    obtain ⟨ha, hcompact, hclear, henergy⟩ := hMeshδ.2.2 a' y hyD (by simpa [ρ] using hycube)
    exact ⟨ha, hcompact, hclear, fun x hx => by simpa [ρ] using henergy x hx⟩
  have hAnchorCubeMinus :
    ∀ x ∈ GKEK.Internal.Wells.phaseProductCube xMinus (4 * (cmesh * δ)) (4 * (cmesh * δ)),
      x.q ∈ OqMinus ∧ x.p ∈ OextMinus :=
    by
    intro x hx
    have hmem := hMeshδ.1 (by simpa [ρ, hRadius] using hx)
    exact hOminusChar x hmem
  have hAnchorCubePlus :
    ∀ x ∈ GKEK.Internal.Wells.phaseProductCube xPlus (4 * (cmesh * δ)) (4 * (cmesh * δ)),
      x.q ∈ OqPlus ∧ x.p ∈ OextPlus :=
    by
    intro x hx
    have hmem := hMeshδ.2.1 (by simpa [ρ, hRadius] using hx)
    exact hOplusChar x hmem
  refine
    ⟨Sminus, Splus, hSminus, hSplus, hxMinusS, hxPlusS, ?_, ?_, hLowMinus, hLowPlus, hBoundMinus,
      hBoundPlus, ?_, ?_, hAnchorCubeMinus, hAnchorCubePlus⟩
  · exact hLayerSubMinus
  · exact hLayerSubPlus
  · exact hPlacementMinus
  · exact hPlacementPlus

-- The source's fixed conclusion is a long conjunction; Lean's formatter preserves deep indentation.
set_option linter.style.longLine false in
private theorem kineticCsExteriorCubeChainsPreparation {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ)
    (_hγ : 0 < γ) (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (_hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (_hAB : Disjoint A B)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a rstar Hstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (_hTerminalPlacement :
      Disjoint (A ∪ B) (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus : ℝ)
    (hAccess :
      GKEK.Internal.Diffusive.AccessGeometry U z P
        (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
        (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B
        phi₀ scMinus scPlus)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (sMinus sPlus uMinus uPlus : ℝ)
    (hFaces :
      I = Set.Ioo sMinus sPlus ∧
        sMinus < sPlus ∧
          Ψ (WithLp.toLp 2 (sMinus, 0)) = z + P (WithLp.toLp 2 (sMinus, 0)) ∧
            Ψ (WithLp.toLp 2 (sPlus, 0)) = z + P (WithLp.toLp 2 (sPlus, 0)))
    (bPath δPath L : ℝ) (hPathScales : 0 < bPath ∧ 0 < δPath ∧ 0 < L) (K : Set (GKEK.Phase d))
    (hK : IsCompact K)
    (hLayerPaths :
      ∀ δ,
        0 < δ →
          δ ≤ δPath →
            (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerMinus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        s < 0 ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uMinus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sMinus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sMinus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc uMinus sMinus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))) ∧
              (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerPlus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        0 < s ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uPlus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sPlus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sPlus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc sPlus uPlus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))))
    (OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (hAnchorOpen :
      IsOpen OqMinus ∧
        IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧ IsOpen OextMinus ∧ IsOpen OextPlus)
    (_hAnchorBounded :
      Bornology.IsBounded OqMinus ∧
        Bornology.IsBounded OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus)
    (hExteriorFactors :
      OextMinus ⊆ OpMinus ∧
        OextPlus ⊆ OpPlus ∧
          (∀ q ∈ OqMinus, ∀ p ∈ OextMinus, GKEK.Phase.mk q p ∉ A ∪ B) ∧
            (∀ q ∈ OqPlus, ∀ p ∈ OextPlus, GKEK.Phase.mk q p ∉ A ∪ B))
    (hAnchorLow :
      (∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2))
    (xMinus xPlus : GKEK.Phase d)
    (hAnchorPoints :
      xMinus.q ∈ OqMinus ∧ xMinus.p ∈ OextMinus ∧ xPlus.q ∈ OqPlus ∧ xPlus.p ∈ OextPlus)
    (sigmaMinus sigmaPlus : ℝ → GKEK.Phase d)
    (hRoutes :
      AbsolutelyContinuousOnInterval sigmaMinus 0 1 ∧
        AbsolutelyContinuousOnInterval sigmaPlus 0 1 ∧
          sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0)) ∧
            sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)) ∧
              sigmaMinus 1 = xMinus ∧
                sigmaPlus 1 = xPlus ∧
                  (∀ t ∈ Set.Icc (0 : ℝ) 1,
                      GKEK.ham U (sigmaMinus t) ≤ Hstar - rtilde / 2 ∧
                        GKEK.ham U (sigmaPlus t) ≤ Hstar - rtilde / 2) ∧
                    IsCompact (Set.range sigmaMinus) ∧ IsCompact (Set.range sigmaPlus))
    (hRouteClearance :
      (∃ ρMinus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaMinus t) ρMinus ∩ (A ∪ B) = ∅) ∧
        (∃ ρPlus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaPlus t) ρPlus ∩ (A ∪ B) = ∅)) :
    ∃ Kcenters : Set (GKEK.Phase d),
      ∃ R cmesh b₀ δ₁ : ℝ,
        IsCompact Kcenters ∧
          0 ≤ R ∧
            0 < cmesh ∧
              0 < b₀ ∧
                b₀ ≤ bPath ∧
                  b₀ ≤ rtilde / 2 ∧
                    0 < δ₁ ∧
                      δ₁ ≤ δPath ∧
                        δ₁ ≤ 1 ∧
                          (b₀ / 2) * δ₁ ≤ rstar ∧
                            ∀ δ,
                              0 < δ →
                                δ ≤ δ₁ →
                                  ∃ Sminus Splus : Set (GKEK.Phase d),
                                    IsPreconnected Sminus ∧
                                      IsPreconnected Splus ∧
                                        xMinus ∈ Sminus ∧
                                          xPlus ∈ Splus ∧
                                            GKEK.Internal.Diffusive.kineticCsLayerMinus z P
                                                  (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                    hSaddle)
                                                  (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                    hSaddle)
                                                  δ ⊆
                                                Sminus ∧
                                              GKEK.Internal.Diffusive.kineticCsLayerPlus z P
                                                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                      hSaddle)
                                                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                      hSaddle)
                                                    δ ⊆
                                                  Splus ∧
                                                (∀ y ∈ Sminus, GKEK.ham U y ≤ Hstar - b₀ * δ) ∧
                                                  (∀ y ∈ Splus, GKEK.ham U y ≤ Hstar - b₀ * δ) ∧
                                                    (∀ y ∈ Sminus,
                                                        (∀ i : Fin d, |y.q i| ≤ R) ∧
                                                          (∀ i : Fin d, |y.p i| ≤ R)) ∧
                                                      (∀ y ∈ Splus,
                                                          (∀ i : Fin d, |y.q i| ≤ R) ∧
                                                            (∀ i : Fin d, |y.p i| ≤ R)) ∧
                                                        (∀ a y : GKEK.Phase d,
                                                            y ∈ Sminus →
                                                              y ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    a (cmesh * δ) (cmesh * δ) →
                                                                let Q :=
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    a (2 * (2 * (cmesh * δ)))
                                                                    (2 * (2 * (cmesh * δ)))
                                                                a ∈ Kcenters ∧
                                                                  IsCompact (closure Q) ∧
                                                                    closure Q ⊆ (A ∪ B)ᶜ ∧
                                                                      ∀ x ∈ Q,
                                                                        GKEK.ham U x ≤
                                                                          GKEK.ham U y +
                                                                            (b₀ / 2) * δ) ∧
                                                          (∀ a y : GKEK.Phase d,
                                                              y ∈ Splus →
                                                                y ∈
                                                                    GKEK.Internal.Wells.phaseProductCube
                                                                      a (cmesh * δ) (cmesh * δ) →
                                                                  let Q :=
                                                                    GKEK.Internal.Wells.phaseProductCube
                                                                      a (2 * (2 * (cmesh * δ)))
                                                                      (2 * (2 * (cmesh * δ)))
                                                                  a ∈ Kcenters ∧
                                                                    IsCompact (closure Q) ∧
                                                                      closure Q ⊆ (A ∪ B)ᶜ ∧
                                                                        ∀ x ∈ Q,
                                                                          GKEK.ham U x ≤
                                                                            GKEK.ham U y +
                                                                              (b₀ / 2) * δ) ∧
                                                            (∀
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    xMinus (4 * (cmesh * δ))
                                                                    (4 * (cmesh * δ)),
                                                                x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                                                              (∀
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    xPlus (4 * (cmesh * δ))
                                                                    (4 * (cmesh * δ)),
                                                                x.q ∈ OqPlus ∧ x.p ∈ OextPlus) :=
  by
  classical
  let g : ℝ → ℝ := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle
  let bridge : Set (GKEK.Phase d) := N
  let T : Set (GKEK.Phase d) := A ∪ B
  let Ominus : Set (GKEK.Phase d) := {x | x.q ∈ OqMinus ∧ x.p ∈ OextMinus}
  let Oplus : Set (GKEK.Phase d) := {x | x.q ∈ OqPlus ∧ x.p ∈ OextPlus}
  rcases hAnchorOpen with ⟨hOqMinus, hOqPlus, hOpMinus, hOpPlus, hOextMinus, hOextPlus⟩
  rcases hExteriorFactors with ⟨hOextMinusOp, hOextPlusOp, hNoTermMinus, hNoTermPlus⟩
  rcases hAnchorLow with ⟨hAnchorLowMinus, hAnchorLowPlus⟩
  rcases hAnchorPoints with ⟨hxqMinus, hxpMinus, hxqPlus, hxpPlus⟩
  have hAccessProfiles :=
    kineticCsExteriorCubeAccessProfiles U z P g G rtilde Hstar I Y N A B phi₀ scMinus scPlus hAccess
  have hqCont : Continuous (fun x : GKEK.Phase d => x.q) := by
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpCont : Continuous (fun x : GKEK.Phase d => x.p) := by
    exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hOminus : IsOpen Ominus :=
    by
    change
      IsOpen
        ((fun x : GKEK.Phase d => x.q) ⁻¹' OqMinus ∩ (fun x : GKEK.Phase d => x.p) ⁻¹' OextMinus)
    exact (hqCont.isOpen_preimage _ hOqMinus).inter (hpCont.isOpen_preimage _ hOextMinus)
  have hOplus : IsOpen Oplus :=
    by
    change
      IsOpen ((fun x : GKEK.Phase d => x.q) ⁻¹' OqPlus ∩ (fun x : GKEK.Phase d => x.p) ⁻¹' OextPlus)
    exact (hqCont.isOpen_preimage _ hOqPlus).inter (hpCont.isOpen_preimage _ hOextPlus)
  have hxOminus : xMinus ∈ Ominus := ⟨hxqMinus, hxpMinus⟩
  have hxOplus : xPlus ∈ Oplus := ⟨hxqPlus, hxpPlus⟩
  have hBridgeDisjoint : Disjoint (closure bridge) T := by
    simpa [bridge, T] using
      (kineticCsExteriorCubeAccessTerminalDisjoint U z P g G rtilde Hstar I Y N A B phi₀ scMinus
        scPlus hAccess)
  have hRouteACMinus := hRoutes.1
  have hRouteACPlus := hRoutes.2.1
  have hRouteStartMinus := hRoutes.2.2.1
  have hRouteStartPlus := hRoutes.2.2.2.1
  have hRouteEndMinus := hRoutes.2.2.2.2.1
  have hRouteEndPlus := hRoutes.2.2.2.2.2.1
  have hRouteEnergy := hRoutes.2.2.2.2.2.2.1
  have hRouteContMinus : ContinuousOn sigmaMinus (Set.Icc (0 : ℝ) 1) :=
    by
    have h := hRouteACMinus.continuousOn
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  have hRouteContPlus : ContinuousOn sigmaPlus (Set.Icc (0 : ℝ) 1) :=
    by
    have h := hRouteACPlus.continuousOn
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
    exact h
  obtain ⟨rhoMinus, hrhoMinus, hClearMinus⟩ := hRouteClearance.1
  obtain ⟨rhoPlus, hrhoPlus, hClearPlus⟩ := hRouteClearance.2
  have hDomain :=
    kineticCsExteriorCompactPathDomain K bridge T hK hBridgeDisjoint sigmaMinus sigmaPlus
      hRouteContMinus hRouteContPlus ⟨rhoMinus, hrhoMinus, hClearMinus⟩
      ⟨rhoPlus, hrhoPlus, hClearPlus⟩
  let D : Set (GKEK.Phase d) :=
    (K ∩ closure bridge) ∪ (sigmaMinus '' Set.Icc (0 : ℝ) 1 ∪ sigmaPlus '' Set.Icc (0 : ℝ) 1)
  change IsCompact D ∧ Disjoint D T at hDomain
  have hDcompact : IsCompact D := hDomain.1
  have hDT : Disjoint D T := hDomain.2
  have hTclosed : IsClosed T :=
    kineticCsExteriorCubeTerminalClosed U lam qa A hA |>.union
      (kineticCsExteriorCubeTerminalClosed U lam qb B hB)
  obtain ⟨_, _, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, _⟩ :=
    kineticCsExteriorCubeSaddleProfileFacts hd hSaddle
  have hIconvex : Convex ℝ (closure I) :=
    by
    rw [hFaces.1, closure_Ioo (ne_of_lt hFaces.2.1)]
    exact convex_Icc _ _
  have hYconvex : Convex ℝ Y := by
    rw [hAccessProfiles.2.1]
    change Convex ℝ {y | GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle y < rtilde}
    simpa only [Set.mem_univ, true_and] using hGconv.convex_lt rtilde
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y :=
    by
    rw [hAccessProfiles.2.1]
    change G 0 < rtilde
    dsimp [G]
    rw [hGzero]
    exact hScale.1
  have hFaceMinusClosure : sMinus ∈ closure I :=
    by
    rw [hFaces.1, closure_Ioo (ne_of_lt hFaces.2.1)]
    exact left_mem_Icc.mpr hFaces.2.1.le
  have hFacePlusClosure : sPlus ∈ closure I :=
    by
    rw [hFaces.1, closure_Ioo (ne_of_lt hFaces.2.1)]
    exact right_mem_Icc.mpr hFaces.2.1.le
  let b₀ : ℝ := min bPath (rtilde / 2)
  have hb₀ : 0 < b₀ := lt_min hPathScales.1 (by linarith [hScale.1])
  have hb₀Path : b₀ ≤ bPath := min_le_left _ _
  have hb₀Route : b₀ ≤ rtilde / 2 := min_le_right _ _
  let δ₁ : ℝ := min δPath (min rtilde 1)
  have hδ₁ : 0 < δ₁ := lt_min hPathScales.2.1 (lt_min hScale.1 zero_lt_one)
  have hδ₁Path : δ₁ ≤ δPath := min_le_left _ _
  have hδ₁Rtilde : δ₁ ≤ rtilde := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁One : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hHeightLip : LocallyLipschitz (GKEK.ham U) :=
    kineticCsExteriorHamiltonianLipschitz U hStanding.lip
  obtain ⟨Kcenters, R, cmesh, hKcenters, hR, hcmesh, hCoordinates, hMesh⟩ :=
    kineticCsExteriorMesh (GKEK.ham U) hHeightLip D T Ominus Oplus hDcompact hTclosed hDT hOminus
      hOplus xMinus xPlus hxOminus hxOplus b₀ hb₀
  have hbδ₁ : (b₀ / 2) * δ₁ ≤ rstar :=
    by
    have hbsmall : b₀ / 2 ≤ rtilde / 4 := by
      dsimp [b₀]
      linarith [min_le_right bPath (rtilde / 2)]
    have hrstar : 100 * rtilde < rstar := hScale.2
    nlinarith [hδ₁One, hScale.1, hbsmall, hrstar]
  refine
    ⟨Kcenters, R, cmesh, b₀, δ₁, hKcenters, hR, hcmesh, hb₀, hb₀Path, hb₀Route, hδ₁, hδ₁Path,
      hδ₁One, hbδ₁, ?_⟩
  intro δ hδ hδle
  have hδone : δ ≤ 1 := hδle.trans hδ₁One
  have hδRtilde : δ ≤ rtilde := hδle.trans hδ₁Rtilde
  let layerMinus : Set (GKEK.Phase d) := GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G δ
  let layerPlus : Set (GKEK.Phase d) := GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G δ
  have hMinusWitness :
    ∀ x ∈ layerMinus,
      ∃ s : ℝ,
        ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
          ∃ sigma : ℝ → GKEK.Phase d,
            x = z + P (WithLp.toLp 2 (s, y)) ∧
              δ < g s ∧
                g s < 2 * δ ∧
                  G y < (1 / 32 : ℝ) * δ ∧
                    AbsolutelyContinuousOnInterval sigma 0 1 ∧
                      sigma 0 = x ∧
                        (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                          (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                            ∃ tauFiber tauFace : ℝ,
                              0 < tauFiber ∧
                                tauFiber < tauFace ∧
                                  tauFace < 1 ∧
                                    (∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
                                        sigma t =
                                          z +
                                            P
                                              (WithLp.toLp 2
                                                (s + (sMinus - s) * t / tauFiber, y))) ∧
                                      (∀ t ∈ Set.Icc tauFiber tauFace,
                                        sigma t =
                                          z +
                                            P
                                              (WithLp.toLp 2
                                                (sMinus,
                                                  (1 - (t - tauFiber) / (tauFace - tauFiber)) •
                                                    y))) :=
    by
    intro x hx
    rcases (hLayerPaths δ hδ (hδle.trans hδ₁Path)).1 x (by simpa [layerMinus] using hx) with
      ⟨s, y, sigma, hxs, _hs, hδlo, hδhi, hGy, hAC, hstart, _hend, henergy, hcompact, _havoid,
        _hlength, htail⟩
    rcases htail with ⟨tauFiber, tauFace, htf, hface, hlt, hfirst, hsecond, _htail⟩
    exact
      ⟨s, y, sigma, hxs, hδlo, hδhi, hGy, hAC, hstart, henergy, hcompact, tauFiber, tauFace, htf,
        hface, hlt, hfirst, hsecond⟩
  have hPlusWitness :
    ∀ x ∈ layerPlus,
      ∃ s : ℝ,
        ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
          ∃ sigma : ℝ → GKEK.Phase d,
            x = z + P (WithLp.toLp 2 (s, y)) ∧
              δ < g s ∧
                g s < 2 * δ ∧
                  G y < (1 / 32 : ℝ) * δ ∧
                    AbsolutelyContinuousOnInterval sigma 0 1 ∧
                      sigma 0 = x ∧
                        (∀ t ∈ Set.Icc (0 : ℝ) 1, GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                          (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                            ∃ tauFiber tauFace : ℝ,
                              0 < tauFiber ∧
                                tauFiber < tauFace ∧
                                  tauFace < 1 ∧
                                    (∀ t ∈ Set.Icc (0 : ℝ) tauFiber,
                                        sigma t =
                                          z +
                                            P (WithLp.toLp 2 (s + (sPlus - s) * t / tauFiber, y))) ∧
                                      (∀ t ∈ Set.Icc tauFiber tauFace,
                                        sigma t =
                                          z +
                                            P
                                              (WithLp.toLp 2
                                                (sPlus,
                                                  (1 - (t - tauFiber) / (tauFace - tauFiber)) •
                                                    y))) :=
    by
    intro x hx
    rcases (hLayerPaths δ hδ (hδle.trans hδ₁Path)).2 x (by simpa [layerPlus] using hx) with
      ⟨s, y, sigma, hxs, _hs, hδlo, hδhi, hGy, hAC, hstart, _hend, henergy, hcompact, _havoid,
        _hlength, htail⟩
    rcases htail with ⟨tauFiber, tauFace, htf, hface, hlt, hfirst, hsecond, _htail⟩
    exact
      ⟨s, y, sigma, hxs, hδlo, hδhi, hGy, hAC, hstart, henergy, hcompact, tauFiber, tauFace, htf,
        hface, hlt, hfirst, hsecond⟩
  have hPathDataMinus :=
    kineticCsExteriorCubeChooseLayerPathData U z P g G Hstar bPath δ K sMinus Ψ hFaces.2.2.1
      layerMinus hMinusWitness
  have hPathDataPlus :=
    kineticCsExteriorCubeChooseLayerPathData U z P g G Hstar bPath δ K sPlus Ψ hFaces.2.2.2
      layerPlus hPlusWitness
  let pathMinus :
    ∀ x : { x : GKEK.Phase d // x ∈ layerMinus },
      KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sMinus Ψ x.1 :=
    fun x => Classical.choice (hPathDataMinus x.1 x.2)
  let pathPlus :
    ∀ x : { x : GKEK.Phase d // x ∈ layerPlus },
      KineticCsExteriorCubePathData U z P g G Hstar bPath δ K sPlus Ψ x.1 :=
    fun x => Classical.choice (hPathDataPlus x.1 x.2)
  have hBridge : K ∩ closure N ⊆ D := by
    intro x hx
    exact Or.inl ⟨hx.1, hx.2⟩
  have hOminusChar : ∀ x ∈ Ominus, x.q ∈ OqMinus ∧ x.p ∈ OextMinus :=
    by
    intro x hx
    exact hx
  have hOplusChar : ∀ x ∈ Oplus, x.q ∈ OqPlus ∧ x.p ∈ OextPlus :=
    by
    intro x hx
    exact hx
  have hRouteValuesMinus :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaMinus t ∈ D ∧ GKEK.ham U (sigmaMinus t) ≤ Hstar - b₀ * δ :=
    by
    intro t ht
    refine ⟨Or.inr (Or.inl ⟨t, ht, rfl⟩), ?_⟩
    have hbδ : b₀ * δ ≤ rtilde / 2 := by
      calc
        b₀ * δ ≤ (rtilde / 2) * δ := mul_le_mul_of_nonneg_right hb₀Route hδ.le
        _ ≤ rtilde / 2 := by
          calc
            (rtilde / 2) * δ ≤ (rtilde / 2) * 1 :=
              mul_le_mul_of_nonneg_left hδone
                (by exact div_nonneg (le_of_lt hScale.1) (by norm_num))
            _ = rtilde / 2 := by ring
    have hEnergyScale : Hstar - rtilde / 2 ≤ Hstar - b₀ * δ := by linarith [hbδ]
    exact (hRouteEnergy t ht).1.trans hEnergyScale
  have hRouteValuesPlus :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, sigmaPlus t ∈ D ∧ GKEK.ham U (sigmaPlus t) ≤ Hstar - b₀ * δ :=
    by
    intro t ht
    refine ⟨Or.inr (Or.inr ⟨t, ht, rfl⟩), ?_⟩
    have hbδ : b₀ * δ ≤ rtilde / 2 := by
      calc
        b₀ * δ ≤ (rtilde / 2) * δ := mul_le_mul_of_nonneg_right hb₀Route hδ.le
        _ ≤ rtilde / 2 := by
          calc
            (rtilde / 2) * δ ≤ (rtilde / 2) * 1 :=
              mul_le_mul_of_nonneg_left hδone
                (by exact div_nonneg (le_of_lt hScale.1) (by norm_num))
            _ = rtilde / 2 := by ring
    have hEnergyScale : Hstar - rtilde / 2 ≤ Hstar - b₀ * δ := by linarith [hbδ]
    exact (hRouteEnergy t ht).2.trans hEnergyScale
  have hMeshAtScale := hMesh δ hδ hδone
  exact
    kineticCsExteriorCubeChainsScaleSetup U z P g G Hstar bPath rtilde hScale.1 δ hδ K I Y N
      hAccessProfiles hIconvex hYconvex hYzero hδRtilde D T hBridge b₀ hb₀Path sMinus sPlus Ψ
      hFaceMinusClosure hFacePlusClosure xMinus xPlus sigmaMinus sigmaPlus hRouteContMinus
      hRouteContPlus hRouteStartMinus hRouteStartPlus hRouteEndMinus hRouteEndPlus hRouteValuesMinus
      hRouteValuesPlus layerMinus layerPlus pathMinus pathPlus Kcenters R cmesh hCoordinates OqMinus
      OqPlus OextMinus OextPlus Ominus Oplus hOminusChar hOplusChar hMeshAtScale

set_option linter.style.longLine false in
private theorem kineticCsExteriorCubeChainsScaleFromPrepared {d : ℕ} (U : GKEK.Pos d → ℝ)
    (A B : Set (GKEK.Phase d)) (OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (Hstar rstar : ℝ)
    (hAnchorLowMinus :
      ∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2)
    (hAnchorLowPlus :
      ∀ q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2)
    (xMinus xPlus : GKEK.Phase d) (Kcenters T : Set (GKEK.Phase d))
    (R c δ C cScale cOverlap b b₀ : ℝ) (hOverlap : cOverlap = (4 * c) ^ (2 * d)) (hR : 0 ≤ R)
    (hc : 0 < c) (hδ : 0 < δ) (hδone : δ ≤ 1) (hScaleLower : cScale ≤ 2 * c)
    (hScaleUpper : 2 * c ≤ C) (hCountBase : 2 * ((2 * R / c + 5) ^ (2 * d) + 1) ≤ C)
    (hbδrstar : b * δ ≤ rstar / 2) (hbHalf : b = b₀ / 2) (hTerminalSub : A ∪ B ⊆ T)
    (Sminus Splus : Set (GKEK.Phase d)) (hSminus : IsPreconnected Sminus)
    (hSplus : IsPreconnected Splus)
    (hBoundMinus : ∀ x ∈ Sminus, (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (hBoundPlus : ∀ x ∈ Splus, (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R))
    (hxMinus : xMinus ∈ Sminus) (hxPlus : xPlus ∈ Splus)
    (hLowMinus : ∀ y ∈ Sminus, GKEK.ham U y ≤ Hstar - b₀ * δ)
    (hLowPlus : ∀ y ∈ Splus, GKEK.ham U y ≤ Hstar - b₀ * δ)
    (hPlacementMinus :
      ∀ a y : GKEK.Phase d,
        y ∈ Sminus →
          y ∈ GKEK.Internal.Wells.phaseProductCube a (c * δ) (c * δ) →
            let Q := GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (c * δ))) (2 * (2 * (c * δ)))
            a ∈ Kcenters ∧
              IsCompact (closure Q) ∧
                closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ)
    (hPlacementPlus :
      ∀ a y : GKEK.Phase d,
        y ∈ Splus →
          y ∈ GKEK.Internal.Wells.phaseProductCube a (c * δ) (c * δ) →
            let Q := GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (c * δ))) (2 * (2 * (c * δ)))
            a ∈ Kcenters ∧
              IsCompact (closure Q) ∧
                closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ)
    (hAnchorCubeMinus :
      ∀ x ∈ GKEK.Internal.Wells.phaseProductCube xMinus (4 * (c * δ)) (4 * (c * δ)),
        x.q ∈ OqMinus ∧ x.p ∈ OextMinus)
    (hAnchorCubePlus :
      ∀ x ∈ GKEK.Internal.Wells.phaseProductCube xPlus (4 * (c * δ)) (4 * (c * δ)),
        x.q ∈ OqPlus ∧ x.p ∈ OextPlus)
    (layerMinus layerPlus : Set (GKEK.Phase d)) (hLayerSubMinus : layerMinus ⊆ Sminus)
    (hLayerSubPlus : layerPlus ⊆ Splus) :
    ∃ Fminus Fplus : Finset (GKEK.Phase d × ℝ × ℝ),
      ∃ cminus ∈ Fminus,
        ∃ cplus ∈ Fplus,
          cminus.1 = xMinus ∧
            cplus.1 = xPlus ∧
              (∀ c ∈ Fminus, c.1 ∈ Kcenters) ∧
                (∀ c ∈ Fplus, c.1 ∈ Kcenters) ∧
                  (∀
                      x ∈
                        GKEK.Internal.Wells.phaseProductCube cminus.1 (2 * cminus.2.1)
                          (2 * cminus.2.2),
                      x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                    (∀
                        x ∈
                          GKEK.Internal.Wells.phaseProductCube cplus.1 (2 * cplus.2.1)
                            (2 * cplus.2.2),
                        x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
                      ((Fminus.card + Fplus.card : ℕ) : ℝ) ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
                        (∀ c ∈ Fminus,
                            cScale * δ ≤ c.2.1 ∧
                              c.2.1 ≤ C * δ ∧ cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                          (∀ c ∈ Fplus,
                              cScale * δ ≤ c.2.1 ∧
                                c.2.1 ≤ C * δ ∧ cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                            (∀ x ∈ layerMinus,
                                ∃ c ∈ Fminus,
                                  x ∈ GKEK.Internal.Wells.phaseProductCube c.1 c.2.1 c.2.2) ∧
                              (∀ x ∈ layerPlus,
                                  ∃ c ∈ Fplus,
                                    x ∈ GKEK.Internal.Wells.phaseProductCube c.1 c.2.1 c.2.2) ∧
                                (∀ c ∈ Fminus,
                                    ∀
                                      x ∈
                                        GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                          (2 * c.2.2),
                                      Disjoint
                                          (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                            (2 * c.2.2))
                                          (A ∪ B) ∧
                                        GKEK.ham U x ≤ Hstar - b * δ) ∧
                                  (∀ c ∈ Fplus,
                                      ∀
                                        x ∈
                                          GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                            (2 * c.2.2),
                                        Disjoint
                                            (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                              (2 * c.2.2))
                                            (A ∪ B) ∧
                                          GKEK.ham U x ≤ Hstar - b * δ) ∧
                                    (∀ c ∈ Fminus,
                                        IsCompact
                                            (closure
                                              (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                                (2 * c.2.2))) ∧
                                          closure
                                              (GKEK.Internal.Wells.phaseProductCube c.1 (2 * c.2.1)
                                                (2 * c.2.2)) ⊆
                                            (A ∪ B)ᶜ) ∧
                                      (∀ c ∈ Fplus,
                                          IsCompact
                                              (closure
                                                (GKEK.Internal.Wells.phaseProductCube c.1
                                                  (2 * c.2.1) (2 * c.2.2))) ∧
                                            closure
                                                (GKEK.Internal.Wells.phaseProductCube c.1
                                                  (2 * c.2.1) (2 * c.2.2)) ⊆
                                              (A ∪ B)ᶜ) ∧
                                        (∀ q ∈ OqMinus,
                                            ∀ p ∈ OpMinus,
                                              GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
                                          (∀ q ∈ OqPlus,
                                              ∀ p ∈ OpPlus,
                                                GKEK.ham U (GKEK.Phase.mk q p) ≤ Hstar - b * δ) ∧
                                            (∀ c ∈ Fminus,
                                                ∃ m : ℕ,
                                                  m ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
                                                    ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
                                                      chain 0 = cminus ∧
                                                        chain ⟨m, Nat.lt_succ_self m⟩ = c ∧
                                                          (∀ i : Fin (m + 1), chain i ∈ Fminus) ∧
                                                            (∀
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    (chain 0).1 (2 * (chain 0).2.1)
                                                                    (2 * (chain 0).2.2),
                                                                x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                                                              ∀ i : Fin m,
                                                                ENNReal.ofReal
                                                                    (cOverlap * δ ^ (2 * (d : ℝ))) ≤
                                                                  volume
                                                                    (GKEK.Internal.Wells.phaseProductCube
                                                                        (chain i.castSucc).1
                                                                        (2 * (chain i.castSucc).2.1)
                                                                        (2 *
                                                                          (chain i.castSucc).2.2) ∩
                                                                      GKEK.Internal.Wells.phaseProductCube
                                                                        (chain i.succ).1
                                                                        (2 * (chain i.succ).2.1)
                                                                        (2 * (chain i.succ).2.2))) ∧
                                              (∀ c ∈ Fplus,
                                                ∃ m : ℕ,
                                                  m ≤ C * δ ^ (-(2 * (d : ℝ))) ∧
                                                    ∃ chain : Fin (m + 1) → GKEK.Phase d × ℝ × ℝ,
                                                      chain 0 = cplus ∧
                                                        chain ⟨m, Nat.lt_succ_self m⟩ = c ∧
                                                          (∀ i : Fin (m + 1), chain i ∈ Fplus) ∧
                                                            (∀
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    (chain 0).1 (2 * (chain 0).2.1)
                                                                    (2 * (chain 0).2.2),
                                                                x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
                                                              ∀ i : Fin m,
                                                                ENNReal.ofReal
                                                                    (cOverlap * δ ^ (2 * (d : ℝ))) ≤
                                                                  volume
                                                                    (GKEK.Internal.Wells.phaseProductCube
                                                                        (chain i.castSucc).1
                                                                        (2 * (chain i.castSucc).2.1)
                                                                        (2 *
                                                                          (chain i.castSucc).2.2) ∩
                                                                      GKEK.Internal.Wells.phaseProductCube
                                                                        (chain i.succ).1
                                                                        (2 * (chain i.succ).2.1)
                                                                        (2 *
                                                                          (chain i.succ).2.2))) :=
  by
  exact
    kineticCsExteriorCubeChainConstruction U A B OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus
      Hstar rstar hAnchorLowMinus hAnchorLowPlus xMinus xPlus Kcenters T R c δ C cScale cOverlap b
      b₀ hOverlap hR hc hδ hδone hScaleLower hScaleUpper hCountBase hbδrstar hbHalf hTerminalSub
      Sminus Splus hSminus hSplus hBoundMinus hBoundPlus hxMinus hxPlus hLowMinus hLowPlus
      hPlacementMinus hPlacementPlus hAnchorCubeMinus hAnchorCubePlus layerMinus layerPlus
      hLayerSubMinus hLayerSubPlus

set_option linter.style.longLine false in
/-- Final composition of the checked setup and per-scale chain lemmas. -/
private theorem kineticCsExteriorCubeChainsFinalize {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a rstar Hstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement :
      Disjoint (A ∪ B) (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus : ℝ)
    (hAccess :
      GKEK.Internal.Diffusive.AccessGeometry U z P
        (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
        (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B
        phi₀ scMinus scPlus)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (sMinus sPlus uMinus uPlus : ℝ)
    (hFaces :
      I = Set.Ioo sMinus sPlus ∧
        sMinus < sPlus ∧
          Ψ (WithLp.toLp 2 (sMinus, 0)) = z + P (WithLp.toLp 2 (sMinus, 0)) ∧
            Ψ (WithLp.toLp 2 (sPlus, 0)) = z + P (WithLp.toLp 2 (sPlus, 0)))
    (bPath δPath L : ℝ) (hPathScales : 0 < bPath ∧ 0 < δPath ∧ 0 < L) (K : Set (GKEK.Phase d))
    (hK : IsCompact K)
    (hLayerPaths :
      ∀ δ,
        0 < δ →
          δ ≤ δPath →
            (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerMinus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        s < 0 ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uMinus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sMinus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sMinus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc uMinus sMinus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))) ∧
              (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerPlus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        0 < s ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uPlus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sPlus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sPlus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc sPlus uPlus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))))
    (OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (hAnchorOpen :
      IsOpen OqMinus ∧
        IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧ IsOpen OextMinus ∧ IsOpen OextPlus)
    (hAnchorBounded :
      Bornology.IsBounded OqMinus ∧
        Bornology.IsBounded OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus)
    (hExteriorFactors :
      OextMinus ⊆ OpMinus ∧
        OextPlus ⊆ OpPlus ∧
          (∀ q ∈ OqMinus, ∀ p ∈ OextMinus, GKEK.Phase.mk q p ∉ A ∪ B) ∧
            (∀ q ∈ OqPlus, ∀ p ∈ OextPlus, GKEK.Phase.mk q p ∉ A ∪ B))
    (hAnchorLow :
      (∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2))
    (xMinus xPlus : GKEK.Phase d)
    (hAnchorPoints :
      xMinus.q ∈ OqMinus ∧ xMinus.p ∈ OextMinus ∧ xPlus.q ∈ OqPlus ∧ xPlus.p ∈ OextPlus)
    (sigmaMinus sigmaPlus : ℝ → GKEK.Phase d)
    (hRoutes :
      AbsolutelyContinuousOnInterval sigmaMinus 0 1 ∧
        AbsolutelyContinuousOnInterval sigmaPlus 0 1 ∧
          sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0)) ∧
            sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)) ∧
              sigmaMinus 1 = xMinus ∧
                sigmaPlus 1 = xPlus ∧
                  (∀ t ∈ Set.Icc (0 : ℝ) 1,
                      GKEK.ham U (sigmaMinus t) ≤ Hstar - rtilde / 2 ∧
                        GKEK.ham U (sigmaPlus t) ≤ Hstar - rtilde / 2) ∧
                    IsCompact (Set.range sigmaMinus) ∧ IsCompact (Set.range sigmaPlus))
    (hRouteClearance :
      (∃ ρMinus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaMinus t) ρMinus ∩ (A ∪ B) = ∅) ∧
        (∃ ρPlus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaPlus t) ρPlus ∩ (A ∪ B) = ∅)) :
    ∃ Kcenters : Set (GKEK.Phase d),
      IsCompact Kcenters ∧
        ∃ C cScale cOverlap b δ₁ : ℝ,
          0 < C ∧
            0 < cScale ∧
              0 < cOverlap ∧
                cScale ≤ C ∧
                  0 < b ∧
                    0 < δ₁ ∧
                      δ₁ ≤ δPath ∧
                        b * δ₁ ≤ rstar ∧
                          ∀ δ,
                            0 < δ →
                              δ ≤ δ₁ →
                                ∃ Cminus Cplus : Finset (GKEK.Phase d × ℝ × ℝ),
                                  ∃ cminus ∈ Cminus,
                                    ∃ cplus ∈ Cplus,
                                      cminus.1 = xMinus ∧
                                        cplus.1 = xPlus ∧
                                          (∀ c ∈ Cminus, c.1 ∈ Kcenters) ∧
                                            (∀ c ∈ Cplus, c.1 ∈ Kcenters) ∧
                                              (∀
                                                  x ∈
                                                    GKEK.Internal.Wells.phaseProductCube cminus.1
                                                      (2 * cminus.2.1) (2 * cminus.2.2),
                                                  x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                                                (∀
                                                    x ∈
                                                      GKEK.Internal.Wells.phaseProductCube cplus.1
                                                        (2 * cplus.2.1) (2 * cplus.2.2),
                                                    x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
                                                  ((Cminus.card + Cplus.card : ℕ) : ℝ) ≤
                                                      C * δ ^ (-(2 * (d : ℝ))) ∧
                                                    (∀ c ∈ Cminus,
                                                        cScale * δ ≤ c.2.1 ∧
                                                          c.2.1 ≤ C * δ ∧
                                                            cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                                                      (∀ c ∈ Cplus,
                                                          cScale * δ ≤ c.2.1 ∧
                                                            c.2.1 ≤ C * δ ∧
                                                              cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                                                        (∀
                                                            x ∈
                                                              GKEK.Internal.Diffusive.kineticCsLayerMinus
                                                                z P
                                                                (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                                  hSaddle)
                                                                (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                                  hSaddle)
                                                                δ,
                                                            ∃ c ∈ Cminus,
                                                              x ∈
                                                                GKEK.Internal.Wells.phaseProductCube
                                                                  c.1 c.2.1 c.2.2) ∧
                                                          (∀
                                                              x ∈
                                                                GKEK.Internal.Diffusive.kineticCsLayerPlus
                                                                  z P
                                                                  (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                                    hSaddle)
                                                                  (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                                    hSaddle)
                                                                  δ,
                                                              ∃ c ∈ Cplus,
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    c.1 c.2.1 c.2.2) ∧
                                                            (∀ c ∈ Cminus,
                                                                ∀
                                                                  x ∈
                                                                    GKEK.Internal.Wells.phaseProductCube
                                                                      c.1 (2 * c.2.1) (2 * c.2.2),
                                                                  Disjoint
                                                                      (GKEK.Internal.Wells.phaseProductCube
                                                                        c.1 (2 * c.2.1) (2 * c.2.2))
                                                                      (A ∪ B) ∧
                                                                    GKEK.ham U x ≤ Hstar - b * δ) ∧
                                                              (∀ c ∈ Cplus,
                                                                  ∀
                                                                    x ∈
                                                                      GKEK.Internal.Wells.phaseProductCube
                                                                        c.1 (2 * c.2.1) (2 * c.2.2),
                                                                    Disjoint
                                                                        (GKEK.Internal.Wells.phaseProductCube
                                                                          c.1 (2 * c.2.1)
                                                                          (2 * c.2.2))
                                                                        (A ∪ B) ∧
                                                                      GKEK.ham U x ≤
                                                                        Hstar - b * δ) ∧
                                                                (∀ c ∈ Cminus,
                                                                    IsCompact
                                                                        (closure
                                                                          (GKEK.Internal.Wells.phaseProductCube
                                                                            c.1 (2 * c.2.1)
                                                                            (2 * c.2.2))) ∧
                                                                      closure
                                                                          (GKEK.Internal.Wells.phaseProductCube
                                                                            c.1 (2 * c.2.1)
                                                                            (2 * c.2.2)) ⊆
                                                                        (A ∪ B)ᶜ) ∧
                                                                  (∀ c ∈ Cplus,
                                                                      IsCompact
                                                                          (closure
                                                                            (GKEK.Internal.Wells.phaseProductCube
                                                                              c.1 (2 * c.2.1)
                                                                              (2 * c.2.2))) ∧
                                                                        closure
                                                                            (GKEK.Internal.Wells.phaseProductCube
                                                                              c.1 (2 * c.2.1)
                                                                              (2 * c.2.2)) ⊆
                                                                          (A ∪ B)ᶜ) ∧
                                                                    (∀ q ∈ OqMinus,
                                                                        ∀ p ∈ OpMinus,
                                                                          GKEK.ham U
                                                                              (GKEK.Phase.mk q p) ≤
                                                                            Hstar - b * δ) ∧
                                                                      (∀ q ∈ OqPlus,
                                                                          ∀ p ∈ OpPlus,
                                                                            GKEK.ham U
                                                                                (GKEK.Phase.mk q
                                                                                  p) ≤
                                                                              Hstar - b * δ) ∧
                                                                        (∀ c ∈ Cminus,
                                                                            ∃ m : ℕ,
                                                                              m ≤
                                                                                  C *
                                                                                    δ ^
                                                                                      (-(2 *
                                                                                          (d :
                                                                                            ℝ))) ∧
                                                                                ∃ chain :
                                                                                  Fin (m + 1) →
                                                                                    GKEK.Phase d ×
                                                                                      ℝ × ℝ,
                                                                                  chain 0 = cminus ∧
                                                                                    chain
                                                                                          ⟨m,
                                                                                            Nat.lt_succ_self
                                                                                              m⟩ =
                                                                                        c ∧
                                                                                      (∀ i :
                                                                                          Fin
                                                                                            (m + 1),
                                                                                          chain i ∈
                                                                                            Cminus) ∧
                                                                                        (∀
                                                                                            x ∈
                                                                                              GKEK.Internal.Wells.phaseProductCube
                                                                                                (chain
                                                                                                    0).1
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.1)
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.2),
                                                                                            x.q ∈
                                                                                                OqMinus ∧
                                                                                              x.p ∈
                                                                                                OextMinus) ∧
                                                                                          ∀ i :
                                                                                            Fin m,
                                                                                            ENNReal.ofReal
                                                                                                (cOverlap *
                                                                                                  δ ^
                                                                                                    (2 *
                                                                                                      (d :
                                                                                                        ℝ))) ≤
                                                                                              volume
                                                                                                ((GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.castSucc).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.2)) ∩
                                                                                                  (GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.succ).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.2)))) ∧
                                                                          (∀ c ∈ Cplus,
                                                                            ∃ m : ℕ,
                                                                              m ≤
                                                                                  C *
                                                                                    δ ^
                                                                                      (-(2 *
                                                                                          (d :
                                                                                            ℝ))) ∧
                                                                                ∃ chain :
                                                                                  Fin (m + 1) →
                                                                                    GKEK.Phase d ×
                                                                                      ℝ × ℝ,
                                                                                  chain 0 = cplus ∧
                                                                                    chain
                                                                                          ⟨m,
                                                                                            Nat.lt_succ_self
                                                                                              m⟩ =
                                                                                        c ∧
                                                                                      (∀ i :
                                                                                          Fin
                                                                                            (m + 1),
                                                                                          chain i ∈
                                                                                            Cplus) ∧
                                                                                        (∀
                                                                                            x ∈
                                                                                              GKEK.Internal.Wells.phaseProductCube
                                                                                                (chain
                                                                                                    0).1
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.1)
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.2),
                                                                                            x.q ∈
                                                                                                OqPlus ∧
                                                                                              x.p ∈
                                                                                                OextPlus) ∧
                                                                                          ∀ i :
                                                                                            Fin m,
                                                                                            ENNReal.ofReal
                                                                                                (cOverlap *
                                                                                                  δ ^
                                                                                                    (2 *
                                                                                                      (d :
                                                                                                        ℝ))) ≤
                                                                                              volume
                                                                                                ((GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.castSucc).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.2)) ∩
                                                                                                  (GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.succ).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.2)))) :=
  by
  classical
  rcases
    (kineticCsExteriorCubeChainsPreparation U γ hγ qa qb hStanding lam hLevel A B hA hB hAB hd z n E
      P a rstar Hstar IY hSaddle hTerminalPlacement rtilde hScale I Y N phi₀ scMinus scPlus hAccess
      Ψ sMinus sPlus uMinus uPlus hFaces bPath δPath L hPathScales K hK hLayerPaths OqMinus OqPlus
      OpMinus OpPlus OextMinus OextPlus hAnchorOpen hAnchorBounded hExteriorFactors hAnchorLow
      xMinus xPlus hAnchorPoints sigmaMinus sigmaPlus hRoutes hRouteClearance) with
    ⟨Kcenters, R, cmesh, b₀, δ₁, hKcenters, hR, hcmesh, hb₀, hb₀Path, hb₀Route, hδ₁, hδ₁Path,
      hδ₁One, hbδ₁, hPreparedScale⟩
  let countBase : ℝ := (2 * R / cmesh + 5) ^ (2 * d) + 1
  let C : ℝ := max (2 * cmesh) (2 * countBase)
  let cScale : ℝ := cmesh
  let cOverlap : ℝ := (4 * cmesh) ^ (2 * d)
  let b : ℝ := b₀ / 2
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity : 0 < 2 * cmesh) (le_max_left _ _)
  have hcScale : 0 < cScale := hcmesh
  have hcOverlap : 0 < cOverlap := by positivity
  have hcScaleC : cScale ≤ C := by
    dsimp [cScale]
    exact le_trans (by linarith [hcmesh]) (le_max_left _ _)
  have hb : 0 < b := by dsimp [b]; positivity
  refine
    ⟨Kcenters, hKcenters, C, cScale, cOverlap, b, δ₁, hCpos, hcScale, hcOverlap, hcScaleC, hb, hδ₁,
      hδ₁Path, hbδ₁, ?_⟩
  intro δ hδ hδle
  have hδone : δ ≤ 1 := hδle.trans hδ₁One
  rcases hPreparedScale δ hδ hδle with
    ⟨Sminus, Splus, hSminus, hSplus, hxMinusS, hxPlusS, hLayerSubMinus, hLayerSubPlus, hLowMinus,
      hLowPlus, hBoundMinus, hBoundPlus, hPlacementMinus0, hPlacementPlus0, hAnchorCubeMinus,
      hAnchorCubePlus⟩
  have hScaleLower : cScale ≤ 2 * cmesh := by
    dsimp [cScale]
    linarith [hcmesh]
  have hScaleUpper : 2 * cmesh ≤ C := by
    dsimp [C]
    exact le_max_left _ _
  have hCountBase : 2 * ((2 * R / cmesh + 5) ^ (2 * d) + 1) ≤ C :=
    by
    dsimp [C, countBase]
    exact le_max_right _ _
  have hbδrstar : b * δ ≤ rstar / 2 :=
    by
    have hbsmall : b ≤ rtilde / 4 := by
      dsimp [b]
      linarith [hb₀Route]
    have hbd : b * δ ≤ rtilde / 4 := by
      calc
        b * δ ≤ (rtilde / 4) * δ := mul_le_mul_of_nonneg_right hbsmall hδ.le
        _ ≤ rtilde / 4 := by
          calc
            (rtilde / 4) * δ ≤ (rtilde / 4) * 1 :=
              mul_le_mul_of_nonneg_left hδone
                (by exact div_nonneg (le_of_lt hScale.1) (by norm_num))
            _ = rtilde / 4 := by ring
    have hr : rtilde / 4 ≤ rstar / 2 := by linarith [hScale.2]
    exact hbd.trans hr
  have hbHalf : b = b₀ / 2 := rfl
  let T : Set (GKEK.Phase d) := A ∪ B
  have hTerminalSub : A ∪ B ⊆ T := by
    intro y hy
    exact hy
  have hPlacementMinus :
    ∀ a y : GKEK.Phase d,
      y ∈ Sminus →
        y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
          let Q :=
            GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ)))
          a ∈ Kcenters ∧
            IsCompact (closure Q) ∧
              closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ :=
    by simpa [T] using hPlacementMinus0
  have hPlacementPlus :
    ∀ a y : GKEK.Phase d,
      y ∈ Splus →
        y ∈ GKEK.Internal.Wells.phaseProductCube a (cmesh * δ) (cmesh * δ) →
          let Q :=
            GKEK.Internal.Wells.phaseProductCube a (2 * (2 * (cmesh * δ))) (2 * (2 * (cmesh * δ)))
          a ∈ Kcenters ∧
            IsCompact (closure Q) ∧
              closure Q ⊆ Tᶜ ∧ ∀ x ∈ Q, GKEK.ham U x ≤ GKEK.ham U y + (b₀ / 2) * δ :=
    by simpa [T] using hPlacementPlus0
  exact
    kineticCsExteriorCubeChainsScaleFromPrepared U A B OqMinus OqPlus OpMinus OpPlus OextMinus
      OextPlus Hstar rstar hAnchorLow.1 hAnchorLow.2 xMinus xPlus Kcenters T R cmesh δ C cScale
      cOverlap b b₀ rfl hR hcmesh hδ hδone hScaleLower hScaleUpper hCountBase hbδrstar hbHalf
      hTerminalSub Sminus Splus hSminus hSplus hBoundMinus hBoundPlus hxMinusS hxPlusS hLowMinus
      hLowPlus hPlacementMinus hPlacementPlus hAnchorCubeMinus hAnchorCubePlus
      (GKEK.Internal.Diffusive.kineticCsLayerMinus z P
        (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
        (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ)
      (GKEK.Internal.Diffusive.kineticCsLayerPlus z P
        (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
        (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ)
      hLayerSubMinus hLayerSubPlus

set_option linter.style.longLine false in
/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access). -/
theorem kineticCsExteriorCubeChains {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a rstar Hstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (hTerminalPlacement :
      Disjoint (A ∪ B) (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus : ℝ)
    (hAccess :
      GKEK.Internal.Diffusive.AccessGeometry U z P
        (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
        (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B
        phi₀ scMinus scPlus)
    (Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) (sMinus sPlus uMinus uPlus : ℝ)
    (hFaces :
      I = Set.Ioo sMinus sPlus ∧
        sMinus < sPlus ∧
          Ψ (WithLp.toLp 2 (sMinus, 0)) = z + P (WithLp.toLp 2 (sMinus, 0)) ∧
            Ψ (WithLp.toLp 2 (sPlus, 0)) = z + P (WithLp.toLp 2 (sPlus, 0)))
    (bPath δPath L : ℝ) (hPathScales : 0 < bPath ∧ 0 < δPath ∧ 0 < L) (K : Set (GKEK.Phase d))
    (hK : IsCompact K)
    (hLayerPaths :
      ∀ δ,
        0 < δ →
          δ ≤ δPath →
            (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerMinus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        s < 0 ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uMinus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sMinus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sMinus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc uMinus sMinus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))) ∧
              (∀
                x ∈
                  GKEK.Internal.Diffusive.kineticCsLayerPlus z P
                    (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                    (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) δ,
                ∃ s : ℝ,
                  ∃ y : EuclideanSpace ℝ (Fin (2 * d - 1)),
                    ∃ sigma : ℝ → GKEK.Phase d,
                      x = z + P (WithLp.toLp 2 (s, y)) ∧
                        0 < s ∧
                          δ <
                              (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle)
                                s ∧
                            (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s <
                                2 * δ ∧
                              (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y <
                                  (1 / 32 : ℝ) * δ ∧
                                AbsolutelyContinuousOnInterval sigma 0 1 ∧
                                  sigma 0 = x ∧
                                    sigma 1 = Ψ (WithLp.toLp 2 (uPlus, 0)) ∧
                                      (∀ t ∈ Set.Icc (0 : ℝ) 1,
                                          GKEK.ham U (sigma t) ≤ Hstar - bPath * δ) ∧
                                        (∀ t ∈ Set.Icc (0 : ℝ) 1, sigma t ∈ K) ∧
                                          (∀ t, t < 1 → sigma t ∉ A ∪ B) ∧
                                            ∫ t in Set.Icc (0 : ℝ) 1, ‖deriv sigma t‖ ≤ L ∧
                                              ∃ τfiber τface : ℝ,
                                                0 < τfiber ∧
                                                  τfiber < τface ∧
                                                    τface < 1 ∧
                                                      (∀ t ∈ Set.Icc (0 : ℝ) τfiber,
                                                          sigma t =
                                                            z +
                                                              P
                                                                (WithLp.toLp 2
                                                                  (s + (sPlus - s) * t / τfiber,
                                                                    y))) ∧
                                                        (∀ t ∈ Set.Icc τfiber τface,
                                                            sigma t =
                                                              z +
                                                                P
                                                                  (WithLp.toLp 2
                                                                    (sPlus,
                                                                      (1 -
                                                                          (t - τfiber) /
                                                                            (τface - τfiber)) •
                                                                        y))) ∧
                                                          (∀ t ∈ Set.Icc τface 1,
                                                            ∃ u ∈ Set.Icc sPlus uPlus,
                                                              sigma t = Ψ (WithLp.toLp 2 (u, 0)))))
    (OqMinus OqPlus OpMinus OpPlus OextMinus OextPlus : Set (GKEK.Pos d))
    (hAnchorOpen :
      IsOpen OqMinus ∧
        IsOpen OqPlus ∧ IsOpen OpMinus ∧ IsOpen OpPlus ∧ IsOpen OextMinus ∧ IsOpen OextPlus)
    (hAnchorBounded :
      Bornology.IsBounded OqMinus ∧
        Bornology.IsBounded OqPlus ∧ Bornology.IsBounded OpMinus ∧ Bornology.IsBounded OpPlus)
    (hExteriorFactors :
      OextMinus ⊆ OpMinus ∧
        OextPlus ⊆ OpPlus ∧
          (∀ q ∈ OqMinus, ∀ p ∈ OextMinus, GKEK.Phase.mk q p ∉ A ∪ B) ∧
            (∀ q ∈ OqPlus, ∀ p ∈ OextPlus, GKEK.Phase.mk q p ∉ A ∪ B))
    (hAnchorLow :
      (∀ q ∈ OqMinus, ∀ p ∈ OpMinus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2) ∧
        (∀ q ∈ OqPlus, ∀ p ∈ OpPlus, GKEK.ham U (GKEK.Phase.mk q p) < Hstar - rstar / 2))
    (xMinus xPlus : GKEK.Phase d)
    (hAnchorPoints :
      xMinus.q ∈ OqMinus ∧ xMinus.p ∈ OextMinus ∧ xPlus.q ∈ OqPlus ∧ xPlus.p ∈ OextPlus)
    (sigmaMinus sigmaPlus : ℝ → GKEK.Phase d)
    (hRoutes :
      AbsolutelyContinuousOnInterval sigmaMinus 0 1 ∧
        AbsolutelyContinuousOnInterval sigmaPlus 0 1 ∧
          sigmaMinus 0 = Ψ (WithLp.toLp 2 (sMinus, 0)) ∧
            sigmaPlus 0 = Ψ (WithLp.toLp 2 (sPlus, 0)) ∧
              sigmaMinus 1 = xMinus ∧
                sigmaPlus 1 = xPlus ∧
                  (∀ t ∈ Set.Icc (0 : ℝ) 1,
                      GKEK.ham U (sigmaMinus t) ≤ Hstar - rtilde / 2 ∧
                        GKEK.ham U (sigmaPlus t) ≤ Hstar - rtilde / 2) ∧
                    IsCompact (Set.range sigmaMinus) ∧ IsCompact (Set.range sigmaPlus))
    (hRouteClearance :
      (∃ ρMinus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaMinus t) ρMinus ∩ (A ∪ B) = ∅) ∧
        (∃ ρPlus > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (sigmaPlus t) ρPlus ∩ (A ∪ B) = ∅)) :
    ∃ Kcenters : Set (GKEK.Phase d),
      IsCompact Kcenters ∧
        ∃ C cScale cOverlap b δ₁ : ℝ,
          0 < C ∧
            0 < cScale ∧
              0 < cOverlap ∧
                cScale ≤ C ∧
                  0 < b ∧
                    0 < δ₁ ∧
                      δ₁ ≤ δPath ∧
                        b * δ₁ ≤ rstar ∧
                          ∀ δ,
                            0 < δ →
                              δ ≤ δ₁ →
                                ∃ Cminus Cplus : Finset (GKEK.Phase d × ℝ × ℝ),
                                  ∃ cminus ∈ Cminus,
                                    ∃ cplus ∈ Cplus,
                                      cminus.1 = xMinus ∧
                                        cplus.1 = xPlus ∧
                                          (∀ c ∈ Cminus, c.1 ∈ Kcenters) ∧
                                            (∀ c ∈ Cplus, c.1 ∈ Kcenters) ∧
                                              (∀
                                                  x ∈
                                                    GKEK.Internal.Wells.phaseProductCube cminus.1
                                                      (2 * cminus.2.1) (2 * cminus.2.2),
                                                  x.q ∈ OqMinus ∧ x.p ∈ OextMinus) ∧
                                                (∀
                                                    x ∈
                                                      GKEK.Internal.Wells.phaseProductCube cplus.1
                                                        (2 * cplus.2.1) (2 * cplus.2.2),
                                                    x.q ∈ OqPlus ∧ x.p ∈ OextPlus) ∧
                                                  ((Cminus.card + Cplus.card : ℕ) : ℝ) ≤
                                                      C * δ ^ (-(2 * (d : ℝ))) ∧
                                                    (∀ c ∈ Cminus,
                                                        cScale * δ ≤ c.2.1 ∧
                                                          c.2.1 ≤ C * δ ∧
                                                            cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                                                      (∀ c ∈ Cplus,
                                                          cScale * δ ≤ c.2.1 ∧
                                                            c.2.1 ≤ C * δ ∧
                                                              cScale * δ ≤ c.2.2 ∧ c.2.2 ≤ C * δ) ∧
                                                        (∀
                                                            x ∈
                                                              GKEK.Internal.Diffusive.kineticCsLayerMinus
                                                                z P
                                                                (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                                  hSaddle)
                                                                (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                                  hSaddle)
                                                                δ,
                                                            ∃ c ∈ Cminus,
                                                              x ∈
                                                                GKEK.Internal.Wells.phaseProductCube
                                                                  c.1 c.2.1 c.2.2) ∧
                                                          (∀
                                                              x ∈
                                                                GKEK.Internal.Diffusive.kineticCsLayerPlus
                                                                  z P
                                                                  (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
                                                                    hSaddle)
                                                                  (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
                                                                    hSaddle)
                                                                  δ,
                                                              ∃ c ∈ Cplus,
                                                                x ∈
                                                                  GKEK.Internal.Wells.phaseProductCube
                                                                    c.1 c.2.1 c.2.2) ∧
                                                            (∀ c ∈ Cminus,
                                                                ∀
                                                                  x ∈
                                                                    GKEK.Internal.Wells.phaseProductCube
                                                                      c.1 (2 * c.2.1) (2 * c.2.2),
                                                                  Disjoint
                                                                      (GKEK.Internal.Wells.phaseProductCube
                                                                        c.1 (2 * c.2.1) (2 * c.2.2))
                                                                      (A ∪ B) ∧
                                                                    GKEK.ham U x ≤ Hstar - b * δ) ∧
                                                              (∀ c ∈ Cplus,
                                                                  ∀
                                                                    x ∈
                                                                      GKEK.Internal.Wells.phaseProductCube
                                                                        c.1 (2 * c.2.1) (2 * c.2.2),
                                                                    Disjoint
                                                                        (GKEK.Internal.Wells.phaseProductCube
                                                                          c.1 (2 * c.2.1)
                                                                          (2 * c.2.2))
                                                                        (A ∪ B) ∧
                                                                      GKEK.ham U x ≤
                                                                        Hstar - b * δ) ∧
                                                                (∀ c ∈ Cminus,
                                                                    IsCompact
                                                                        (closure
                                                                          (GKEK.Internal.Wells.phaseProductCube
                                                                            c.1 (2 * c.2.1)
                                                                            (2 * c.2.2))) ∧
                                                                      closure
                                                                          (GKEK.Internal.Wells.phaseProductCube
                                                                            c.1 (2 * c.2.1)
                                                                            (2 * c.2.2)) ⊆
                                                                        (A ∪ B)ᶜ) ∧
                                                                  (∀ c ∈ Cplus,
                                                                      IsCompact
                                                                          (closure
                                                                            (GKEK.Internal.Wells.phaseProductCube
                                                                              c.1 (2 * c.2.1)
                                                                              (2 * c.2.2))) ∧
                                                                        closure
                                                                            (GKEK.Internal.Wells.phaseProductCube
                                                                              c.1 (2 * c.2.1)
                                                                              (2 * c.2.2)) ⊆
                                                                          (A ∪ B)ᶜ) ∧
                                                                    (∀ q ∈ OqMinus,
                                                                        ∀ p ∈ OpMinus,
                                                                          GKEK.ham U
                                                                              (GKEK.Phase.mk q p) ≤
                                                                            Hstar - b * δ) ∧
                                                                      (∀ q ∈ OqPlus,
                                                                          ∀ p ∈ OpPlus,
                                                                            GKEK.ham U
                                                                                (GKEK.Phase.mk q
                                                                                  p) ≤
                                                                              Hstar - b * δ) ∧
                                                                        (∀ c ∈ Cminus,
                                                                            ∃ m : ℕ,
                                                                              m ≤
                                                                                  C *
                                                                                    δ ^
                                                                                      (-(2 *
                                                                                          (d :
                                                                                            ℝ))) ∧
                                                                                ∃ chain :
                                                                                  Fin (m + 1) →
                                                                                    GKEK.Phase d ×
                                                                                      ℝ × ℝ,
                                                                                  chain 0 = cminus ∧
                                                                                    chain
                                                                                          ⟨m,
                                                                                            Nat.lt_succ_self
                                                                                              m⟩ =
                                                                                        c ∧
                                                                                      (∀ i :
                                                                                          Fin
                                                                                            (m + 1),
                                                                                          chain i ∈
                                                                                            Cminus) ∧
                                                                                        (∀
                                                                                            x ∈
                                                                                              GKEK.Internal.Wells.phaseProductCube
                                                                                                (chain
                                                                                                    0).1
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.1)
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.2),
                                                                                            x.q ∈
                                                                                                OqMinus ∧
                                                                                              x.p ∈
                                                                                                OextMinus) ∧
                                                                                          ∀ i :
                                                                                            Fin m,
                                                                                            ENNReal.ofReal
                                                                                                (cOverlap *
                                                                                                  δ ^
                                                                                                    (2 *
                                                                                                      (d :
                                                                                                        ℝ))) ≤
                                                                                              volume
                                                                                                ((GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.castSucc).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.2)) ∩
                                                                                                  (GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.succ).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.2)))) ∧
                                                                          (∀ c ∈ Cplus,
                                                                            ∃ m : ℕ,
                                                                              m ≤
                                                                                  C *
                                                                                    δ ^
                                                                                      (-(2 *
                                                                                          (d :
                                                                                            ℝ))) ∧
                                                                                ∃ chain :
                                                                                  Fin (m + 1) →
                                                                                    GKEK.Phase d ×
                                                                                      ℝ × ℝ,
                                                                                  chain 0 = cplus ∧
                                                                                    chain
                                                                                          ⟨m,
                                                                                            Nat.lt_succ_self
                                                                                              m⟩ =
                                                                                        c ∧
                                                                                      (∀ i :
                                                                                          Fin
                                                                                            (m + 1),
                                                                                          chain i ∈
                                                                                            Cplus) ∧
                                                                                        (∀
                                                                                            x ∈
                                                                                              GKEK.Internal.Wells.phaseProductCube
                                                                                                (chain
                                                                                                    0).1
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.1)
                                                                                                (2 *
                                                                                                  (chain
                                                                                                        0).2.2),
                                                                                            x.q ∈
                                                                                                OqPlus ∧
                                                                                              x.p ∈
                                                                                                OextPlus) ∧
                                                                                          ∀ i :
                                                                                            Fin m,
                                                                                            ENNReal.ofReal
                                                                                                (cOverlap *
                                                                                                  δ ^
                                                                                                    (2 *
                                                                                                      (d :
                                                                                                        ℝ))) ≤
                                                                                              volume
                                                                                                ((GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.castSucc).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.castSucc).2.2)) ∩
                                                                                                  (GKEK.Internal.Wells.phaseProductCube
                                                                                                    (chain
                                                                                                        i.succ).1
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.1)
                                                                                                    (2 *
                                                                                                      (chain
                                                                                                            i.succ).2.2)))) :=
  by apply kineticCsExteriorCubeChainsFinalize <;> assumption

end GKEK.Internal.Diffusive

end



