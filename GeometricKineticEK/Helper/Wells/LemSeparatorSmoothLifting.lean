/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemSeparatorClosedComponents
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Smooth compactly supported separator lifting
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open Set Topology
open scoped ContDiff Topology

private theorem connected_subset_of_partition {α : Type*} [TopologicalSpace α]
    {S A B T : Set α} (hAclosed : IsClosed A) (hBclosed : IsClosed B)
    (hdisj : Disjoint A B) (hunion : A ∪ B = S) (hT : T ⊆ S)
    (hTconn : IsConnected T) (hmeet : (T ∩ A).Nonempty) : T ⊆ A := by
  let T' : Set S := (Subtype.val : S → α) ⁻¹' T
  let A' : Set S := (Subtype.val : S → α) ⁻¹' A
  have hT'image : (Subtype.val : S → α) '' T' = T := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hT]
  have hT'pre : IsPreconnected T' := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [hT'image]
    exact hTconn.isPreconnected
  have hA'closed : IsClosed A' := hAclosed.preimage continuous_subtype_val
  have hA'compl : A'ᶜ = (Subtype.val : S → α) ⁻¹' B := by
    ext x
    constructor
    · intro hx
      have hxA : (x : α) ∉ A := hx
      have hxS : (x : α) ∈ S := x.property
      have hxAB : (x : α) ∈ A ∪ B := hunion.symm ▸ hxS
      rcases mem_or_mem_of_mem_union hxAB with hxAB | hxAB
      · exact (hxA hxAB).elim
      · exact hxAB
    · intro hx hxA
      exact (Set.disjoint_left.mp hdisj) hxA hx
  have hA'open : IsOpen A' := by
    have hA'complementClosed : IsClosed A'ᶜ := by
      rw [hA'compl]
      exact hBclosed.preimage continuous_subtype_val
    simpa using hA'complementClosed.isOpen_compl
  have hA'clopen : IsClopen A' := ⟨hA'closed, hA'open⟩
  have hT'meet : (T' ∩ A').Nonempty := by
    rcases hmeet with ⟨x, hxT, hxA⟩
    refine ⟨⟨x, hT hxT⟩, hxT, hxA⟩
  have hT'sub : T' ⊆ A' := hT'pre.subset_isClopen hA'clopen hT'meet
  intro x hx
  exact hT'sub (show (⟨x, hT hx⟩ : S) ∈ T' from hx)

private theorem exists_smooth_cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A B : Set E} (hA : IsCompact A)
    (r : ℝ) (hr : 0 < r) (hsep : ∀ x ∈ A, ∀ y ∈ B, r < dist x y) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∃ Ua Ub : Set E, IsOpen Ua ∧ IsOpen Ub ∧ A ⊆ Ua ∧ B ⊆ Ub ∧
        (∀ x ∈ Ua, f x = 1) ∧ (∀ x ∈ Ub, f x = 0) := by
  classical
  let innerR : ℝ := r / 4
  let outerR : ℝ := r / 2
  have hinner : 0 < innerR := by dsimp [innerR]; linarith
  have houter : 0 < outerR := by dsimp [outerR]; linarith
  have hinner_lt_outer : innerR < outerR := by dsimp [innerR, outerR]; linarith
  let bump : ∀ x : A, ContDiffBump (x : E) := fun _ =>
    ⟨innerR, outerR, hinner, hinner_lt_outer⟩
  obtain ⟨t, htcover⟩ := hA.elim_finite_subcover
    (fun x : A => Metric.ball (x : E) innerR)
    (fun _ => Metric.isOpen_ball)
    (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hinner⟩)
  let f : E → ℝ := fun z => 1 - t.prod (fun x => 1 - bump x z)
  have hprod_smooth : ContDiff ℝ ∞ (fun z : E => t.prod (fun x => 1 - bump x z)) := by
    apply contDiff_prod
    intro x hx
    exact contDiff_const.sub (bump x).contDiff
  have hf_smooth : ContDiff ℝ ∞ f := by
    exact contDiff_const.sub hprod_smooth
  have hprod_nonneg (z : E) : 0 ≤ t.prod (fun x => 1 - bump x z) := by
    apply Finset.prod_nonneg
    intro x hx
    exact sub_nonneg.mpr (bump x).le_one
  have hprod_le_one (z : E) : t.prod (fun x => 1 - bump x z) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro x hx
      exact sub_nonneg.mpr (bump x).le_one
    · intro x hx
      exact sub_le_self 1 (bump x).nonneg
  have hf_range (z : E) : 0 ≤ f z ∧ f z ≤ 1 := by
    constructor
    · dsimp [f]
      linarith [hprod_le_one z]
    · dsimp [f]
      linarith [hprod_nonneg z]
  let U : Set E := ⋃ x ∈ t, Metric.ball (x : E) innerR
  let V : Set E := ⋃ y ∈ B, Metric.ball y innerR
  have hUopen : IsOpen U := by
    dsimp [U]
    apply isOpen_iUnion
    intro x
    apply isOpen_iUnion
    intro _
    exact Metric.isOpen_ball
  have hVopen : IsOpen V := by
    dsimp [V]
    apply isOpen_iUnion
    intro y
    apply isOpen_iUnion
    intro _
    exact Metric.isOpen_ball
  have hAsubU : A ⊆ U := by
    intro x hx
    exact htcover hx
  have hBsubV : B ⊆ V := by
    intro y hy
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hinner⟩
  have hfone : ∀ x ∈ U, f x = 1 := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨x, hx, hball⟩
    have hbump : bump x z = 1 :=
      (bump x).one_of_mem_closedBall (Metric.ball_subset_closedBall hball)
    have hprod : t.prod (fun x => 1 - bump x z) = 0 :=
      Finset.prod_eq_zero hx (by simp [hbump])
    simp [f, hprod]
  have hfbzero : ∀ z ∈ V, f z = 0 := by
    intro z hz
    rcases mem_iUnion₂.mp hz with ⟨y, hy, hball⟩
    have hzero : ∀ x ∈ t, bump x z = 0 := by
      intro x hx
      by_contra hne
      have hzsupport : z ∈ Function.support (bump x) := by
        simpa [Function.mem_support] using hne
      have hzouter : dist z (x : E) < outerR := by
        rw [(bump x).support_eq] at hzsupport
        exact Metric.mem_ball.mp hzsupport
      have hzouter' : dist (x : E) z < outerR := by simpa [dist_comm] using hzouter
      have hinner' : dist z y < innerR := Metric.mem_ball.mp hball
      have htriangle : dist (x : E) y ≤ dist (x : E) z + dist z y := dist_triangle _ _ _
      have hsep' := hsep (x : E) x.property y hy
      dsimp [innerR, outerR] at *
      linarith
    have hprod : t.prod (fun x => 1 - bump x z) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      simp [hzero x hx]
    simp [f, hprod]
  let K₀ : Set E := ⋃ x ∈ t, Metric.closedBall (x : E) outerR
  have hK₀compact : IsCompact K₀ := by
    dsimp [K₀]
    apply t.isCompact_biUnion
    intro x hx
    exact isCompact_closedBall _ _
  have hfsupport : Function.support f ⊆ ⋃ x ∈ t, Metric.ball (x : E) outerR := by
    intro z hz
    by_contra hnot
    have hzero : ∀ x ∈ t, bump x z = 0 := by
      intro x hx
      have hnotball : z ∉ Metric.ball (x : E) outerR := by
        intro hzball
        exact hnot (mem_iUnion₂.mpr ⟨x, hx, hzball⟩)
      have hdist : outerR ≤ dist z x := by
        apply le_of_not_gt
        intro hlt
        exact hnotball (Metric.mem_ball.mpr hlt)
      exact (bump x).zero_of_le_dist (by simpa [bump] using hdist)
    have hprod : t.prod (fun x => 1 - bump x z) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      simp [hzero x hx]
    have hval : f z = 0 := by simp [f, hprod]
    have hz' : f z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hz' hval
  have hfsupportK : Function.support f ⊆ K₀ := by
    intro z hz
    rcases mem_iUnion₂.mp (hfsupport hz) with ⟨x, hx, hball⟩
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.ball_subset_closedBall hball⟩
  have hftsupp : tsupport f ⊆ K₀ := by
    rw [tsupport]
    exact closure_minimal hfsupportK hK₀compact.isClosed
  have hf_compact : HasCompactSupport f :=
    hK₀compact.of_isClosed_subset (isClosed_tsupport f) hftsupp
  exact ⟨f, hf_smooth, hf_compact, hf_range, U, V, hUopen, hVopen,
    hAsubU, hBsubV, hfone, hfbzero⟩

private theorem iteratedFDeriv_zero_of_eventually_eq_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (n : ℕ) (hn : 0 < n) (a : ℝ) (hf : f =ᶠ[𝓝 x] fun _ => a) :
    iteratedFDeriv ℝ n f x = 0 := by
  have hconst : ∀ m : ℕ, iteratedFDeriv ℝ (m + 1) (fun _ : E => a) = 0 := by
    intro m
    induction m with
    | zero =>
      have h0 : iteratedFDeriv ℝ 0 (fun _ : E => a) =
          fun _ : E => (continuousMultilinearCurryFin0 ℝ E ℝ).symm a := by
        rw [iteratedFDeriv_zero_eq_comp]
        rfl
      funext y
      rw [iteratedFDeriv_succ_eq_comp_left]
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) ℝ).symm
        (fderiv ℝ (iteratedFDeriv ℝ 0 (fun _ : E => a)) y) = 0
      rw [h0, fderiv_const_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => E) ℝ).symm.map_zero
    | succ m ih =>
      funext y
      rw [iteratedFDeriv_succ_eq_comp_left]
      rw [ih]
      rw [fderiv_zero]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 2) => E) ℝ).symm.map_zero
  cases n with
  | zero => omega
  | succ m =>
    have hiter := (hf.iteratedFDeriv ℝ (m + 1)).eq_of_nhds
    rw [hconst m] at hiter
    exact hiter

/-- The smooth lifting step in the proof of Lemma (lem:separator): choose an intermediate level,
separate its two compact components by positive distance, and construct a smooth compactly supported
lifting whose positive-order derivatives are supported above the source level. -/
theorem separator_smooth_lifting {d : ℕ} (_hd : 0 < d)
    (H : ContinuousMap (GKEK.Phase d) ℝ)
    (hsublevels_compact : ∀ t : ℝ, IsCompact {x : GKEK.Phase d | H x ≤ t})
    (x_a x_b : GKEK.Phase d) (hxab : x_a ≠ x_b)
    (hminima : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b)
    (hxa_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_a < r → x ≠ x_a → H x_a < H x)
    (hxb_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_b < r → x ≠ x_b → H x_b < H x)
    (lam : ℝ)
    (hlam : max (H x_a) (H x_b) < lam ∧
      lam < GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b) :
    ∃ c : ℝ, lam < c ∧ c < GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b ∧
      ∃ ρ : ℝ, 0 < ρ ∧
        (∀ x ∈ connectedComponentIn {x : GKEK.Phase d | H x ≤ c} x_a,
          ∀ y ∈ connectedComponentIn {x : GKEK.Phase d | H x ≤ c} x_b,
            4 * ρ < dist x y) ∧
        ∃ f : GKEK.Phase d → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
          (∃ Ua Ub : Set (GKEK.Phase d), IsOpen Ua ∧ IsOpen Ub ∧
            connectedComponentIn {x : GKEK.Phase d | H x ≤ lam} x_a ⊆ Ua ∧
            connectedComponentIn {x : GKEK.Phase d | H x ≤ lam} x_b ⊆ Ub ∧
            (∀ x ∈ Ua, f x = 1) ∧ (∀ x ∈ Ub, f x = 0)) ∧
          ∃ K : Set (GKEK.Phase d), IsCompact K ∧ K ⊆ {x | lam < H x} ∧
            ∀ n : ℕ, 0 < n →
              tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ K := by
  classical
  let Slam : Set (GKEK.Phase d) := {x | H x ≤ lam}
  obtain ⟨c, hlam_lt_c, hcHeight, tLam, htLam, htLamAnti, htLamlim, hlamData⟩ :=
    GKEK.Internal.Wells.separator_closed_components H hsublevels_compact x_a x_b hxab
      hminima hxa_strict hxb_strict lam hlam
  let FlamA : Set (GKEK.Phase d) :=
    ⋂ n, closure (connectedComponentIn {x | H x < tLam n} x_a)
  let FlamB : Set (GKEK.Phase d) :=
    ⋂ n, closure (connectedComponentIn {x | H x < tLam n} x_b)
  have hlamData' :
      IsCompact FlamA ∧ IsCompact FlamB ∧ IsConnected FlamA ∧ IsConnected FlamB ∧
      x_a ∈ FlamA ∧ x_b ∈ FlamB ∧ Disjoint FlamA FlamB ∧ FlamA ∪ FlamB = Slam := by
    dsimp [FlamA, FlamB, Slam] at *
    exact hlamData
  rcases hlamData' with
    ⟨hFlamAcompact, hFlamBcompact, hFlamAconn, hFlamBconn,
      hxaFlamA, hxbFlamB, hlamDisjoint, hlamUnion⟩
  have hmax_lt_c : max (H x_a) (H x_b) < c := hlam.1.trans hlam_lt_c
  obtain ⟨c₂, hc_c₂, hc₂Height, t₂, ht₂, ht₂Anti, ht₂lim, hCData⟩ :=
    GKEK.Internal.Wells.separator_closed_components H hsublevels_compact x_a x_b hxab
      hminima hxa_strict hxb_strict c ⟨hmax_lt_c, hcHeight⟩
  let Sc : Set (GKEK.Phase d) := {x | H x ≤ c}
  let Fca : Set (GKEK.Phase d) :=
    ⋂ n, closure (connectedComponentIn {x | H x < t₂ n} x_a)
  let Fcb : Set (GKEK.Phase d) :=
    ⋂ n, closure (connectedComponentIn {x | H x < t₂ n} x_b)
  have hCData' : IsCompact Fca ∧ IsCompact Fcb ∧ IsConnected Fca ∧ IsConnected Fcb ∧
      x_a ∈ Fca ∧ x_b ∈ Fcb ∧ Disjoint Fca Fcb ∧ Fca ∪ Fcb = Sc := by
    dsimp [Fca, Fcb, Sc]
    exact hCData
  rcases hCData' with
    ⟨hFcacompact, hFcbcompact, hFcaconn, hFcbconn,
      hxaFca, hxbFcb, hCdisj, hCunion⟩
  have hFlamASc : FlamA ⊆ Sc := by
    intro x hx
    have hxlam : x ∈ Slam := by rw [← hlamUnion]; exact Or.inl hx
    exact le_trans hxlam (le_of_lt hlam_lt_c)
  have hFlamBSc : FlamB ⊆ Sc := by
    intro x hx
    have hxlam : x ∈ Slam := by rw [← hlamUnion]; exact Or.inr hx
    exact le_trans hxlam (le_of_lt hlam_lt_c)
  have hFlamAFca : FlamA ⊆ Fca :=
    connected_subset_of_partition hFcacompact.isClosed hFcbcompact.isClosed hCdisj hCunion
      hFlamASc hFlamAconn ⟨x_a, hxaFlamA, hxaFca⟩
  have hFlamBFcb : FlamB ⊆ Fcb :=
    connected_subset_of_partition hFcbcompact.isClosed hFcacompact.isClosed hCdisj.symm
      (by rw [union_comm]; exact hCunion)
      hFlamBSc hFlamBconn ⟨x_b, hxbFlamB, hxbFcb⟩
  have hFcaSc : Fca ⊆ Sc := by
    intro x hx
    rw [← hCunion]
    exact Or.inl hx
  have hFcbSc : Fcb ⊆ Sc := by
    intro x hx
    rw [← hCunion]
    exact Or.inr hx
  have hxaSlam : x_a ∈ Slam := by
    change H x_a ≤ lam
    exact (le_max_left _ _).trans hlam.1.le
  have hxbSlam : x_b ∈ Slam := by
    change H x_b ≤ lam
    exact (le_max_right _ _).trans hlam.1.le
  have hCaLamConn : IsConnected (connectedComponentIn Slam x_a) :=
    isConnected_connectedComponentIn_iff.mpr hxaSlam
  have hCbLamConn : IsConnected (connectedComponentIn Slam x_b) :=
    isConnected_connectedComponentIn_iff.mpr hxbSlam
  have hCaLamFlamA : connectedComponentIn Slam x_a ⊆ FlamA :=
    connected_subset_of_partition hFlamAcompact.isClosed hFlamBcompact.isClosed
      hlamDisjoint hlamUnion
      (connectedComponentIn_subset Slam x_a) hCaLamConn
      ⟨x_a, mem_connectedComponentIn hxaSlam, hxaFlamA⟩
  have hCbLamFlamB : connectedComponentIn Slam x_b ⊆ FlamB :=
    connected_subset_of_partition hFlamBcompact.isClosed hFlamAcompact.isClosed hlamDisjoint.symm
      (by rw [union_comm]; exact hlamUnion)
      (connectedComponentIn_subset Slam x_b) hCbLamConn
      ⟨x_b, mem_connectedComponentIn hxbSlam, hxbFlamB⟩
  obtain ⟨rNN, hrNN, hrEdist⟩ :=
    Metric.exists_pos_forall_lt_edist hFcacompact hFcbcompact.isClosed hCdisj
  let r : ℝ := rNN
  have hr : 0 < r := by dsimp [r]; exact NNReal.coe_pos.mpr hrNN
  have hrsep : ∀ x ∈ Fca, ∀ y ∈ Fcb, r < dist x y := by
    intro x hx y hy
    have h := hrEdist x hx y hy
    rw [edist_dist] at h
    rw [ENNReal.coe_nnreal_eq] at h
    have h' : ENNReal.ofReal r < ENNReal.ofReal (dist x y) := by simpa [r] using h
    exact (ENNReal.ofReal_lt_ofReal_iff').mp h' |>.1
  have hxaSc : x_a ∈ Sc := hFcaSc hxaFca
  have hxbSc : x_b ∈ Sc := hFcbSc hxbFcb
  have hCxaConn : IsConnected (connectedComponentIn Sc x_a) :=
    isConnected_connectedComponentIn_iff.mpr hxaSc
  have hCxbConn : IsConnected (connectedComponentIn Sc x_b) :=
    isConnected_connectedComponentIn_iff.mpr hxbSc
  have hCxaSubset : connectedComponentIn Sc x_a ⊆ Fca :=
    connected_subset_of_partition hFcacompact.isClosed hFcbcompact.isClosed hCdisj hCunion
      (connectedComponentIn_subset Sc x_a) hCxaConn
      ⟨x_a, mem_connectedComponentIn hxaSc, hxaFca⟩
  have hCxbSubset : connectedComponentIn Sc x_b ⊆ Fcb :=
    connected_subset_of_partition hFcbcompact.isClosed hFcacompact.isClosed hCdisj.symm
      (by rw [union_comm]; exact hCunion)
      (connectedComponentIn_subset Sc x_b) hCxbConn
      ⟨x_b, mem_connectedComponentIn hxbSc, hxbFcb⟩
  let ρ : ℝ := r / 8
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have h4ρ : 4 * ρ < r := by dsimp [ρ]; linarith
  obtain ⟨f, hf_smooth, hf_compact, hf_range, Ua, Ub,
      hUaOpen, hUbOpen, hFcaUa, hFcbUb, hf_one, hf_zero⟩ :=
    exists_smooth_cutoff hFcacompact r hr hrsep
  have hCaLam : connectedComponentIn Slam x_a ⊆ Ua :=
    hCaLamFlamA.trans hFlamAFca |>.trans hFcaUa
  have hCbLam : connectedComponentIn Slam x_b ⊆ Ub :=
    hCbLamFlamB.trans hFlamBFcb |>.trans hFcbUb
  have hlow_at_derivative (n : ℕ) (hn : 0 < n) (x : GKEK.Phase d)
      (hlow : H x < c) : iteratedFDeriv ℝ n f x = 0 := by
    have hxSc : x ∈ Sc := le_of_lt hlow
    have hxparts : x ∈ Fca ∪ Fcb := by rw [hCunion]; exact hxSc
    rcases hxparts with hxA | hxB
    · have heq : f =ᶠ[𝓝 x] fun _ : GKEK.Phase d => (1 : ℝ) := by
        filter_upwards [hUaOpen.mem_nhds (hFcaUa hxA)] with y hy
        exact hf_one y hy
      exact iteratedFDeriv_zero_of_eventually_eq_const n hn 1 heq
    · have heq : f =ᶠ[𝓝 x] fun _ : GKEK.Phase d => (0 : ℝ) := by
        filter_upwards [hUbOpen.mem_nhds (hFcbUb hxB)] with y hy
        exact hf_zero y hy
      exact iteratedFDeriv_zero_of_eventually_eq_const n hn 0 heq
  refine ⟨c, hlam_lt_c, hcHeight, ρ, hρ, ?_, f, hf_smooth, hf_compact, hf_range, ?_, ?_⟩
  · intro x hx y hy
    exact lt_trans h4ρ (hrsep x (hCxaSubset hx) y (hCxbSubset hy))
  · exact ⟨Ua, Ub, hUaOpen, hUbOpen, hCaLam, hCbLam, hf_one, hf_zero⟩
  · let K : Set (GKEK.Phase d) := tsupport f ∩ {x | c ≤ H x}
    have hKcompact : IsCompact K := by
      dsimp [K]
      exact hf_compact.inter_right (isClosed_le continuous_const H.continuous)
    have hKsubset : K ⊆ {x | lam < H x} := by
      intro x hx
      exact (lt_of_lt_of_le hlam_lt_c hx.2)
    refine ⟨K, hKcompact, hKsubset, ?_⟩
    intro n hn x hx
    have hderiv_support :
        Function.support (iteratedFDeriv ℝ n f) ⊆ {x | c ≤ H x} := by
      intro y hy
      by_contra hnot
      have hzero := hlow_at_derivative n hn y (lt_of_not_ge hnot)
      have hyne : iteratedFDeriv ℝ n f y ≠ 0 := by
        simpa [Function.mem_support] using hy
      exact hyne hzero
    have hderiv_tsupport :
        tsupport (iteratedFDeriv ℝ n f) ⊆ {x | c ≤ H x} := by
      rw [tsupport]
      exact closure_minimal hderiv_support (isClosed_le continuous_const H.continuous)
    exact ⟨tsupport_iteratedFDeriv_subset n hx, hderiv_tsupport hx⟩

end GKEK.Internal.Wells

end
