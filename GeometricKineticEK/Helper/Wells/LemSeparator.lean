/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.LemSeparatorStrictHeightGap
public import GeometricKineticEK.Helper.Wells.LemSeparatorClosedComponents
public import GeometricKineticEK.Helper.Wells.LemSeparatorSmoothLifting
public import GeometricKineticEK.Helper.Wells.LemSeparatorOperatorSupport
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Communication-height sublevel separator
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory Set Topology
open scoped ContDiff

private theorem separator_connected_subset_of_partition {α : Type*} [TopologicalSpace α]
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
    exact ⟨⟨x, hT hxT⟩, hxT, hxA⟩
  have hT'sub : T' ⊆ A' := hT'pre.subset_isClopen hA'clopen hT'meet
  intro x hx
  exact hT'sub (show (⟨x, hT hx⟩ : S) ∈ T' from hx)

/-- Lemma (lem:separator): combine the strict communication-height gap, closed-component
decomposition, a fixed smooth lifting and its uniform operator bound. -/
theorem separator {d : ℕ} (hd : 0 < d)
    (H : ContinuousMap (GKEK.Phase d) ℝ)
    (hHcompact : ∀ c : ℝ, IsCompact {x | H x ≤ c})
    (xa xb : GKEK.Phase d) (hxab : xa ≠ xb)
    (hxa_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x xa < r → x ≠ xa → H xa < H x)
    (hxb_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x xb < r → x ≠ xb → H xb < H x)
    (hminima : ∀ x, IsLocalMin H x → x = xa ∨ x = xb) :
    GKEK.Internal.Wells.phaseCommunicationHeight H xa xb > max (H xa) (H xb) ∧
      ∀ lam : ℝ, max (H xa) (H xb) < lam →
        lam < GKEK.Internal.Wells.phaseCommunicationHeight H xa xb →
        let Ka := connectedComponentIn {x : GKEK.Phase d | H x ≤ lam} xa
        let Kb := connectedComponentIn {x : GKEK.Phase d | H x ≤ lam} xb
        IsCompact Ka ∧ IsCompact Kb ∧ IsConnected Ka ∧ IsConnected Kb ∧
          xa ∈ Ka ∧ xb ∈ Kb ∧ Disjoint Ka Kb ∧
            Ka ∪ Kb = {x | H x ≤ lam} ∧
              ∃ c : ℝ,
                lam < c ∧ c < GKEK.Internal.Wells.phaseCommunicationHeight H xa xb ∧
                  ∃ ρ : ℝ,
                    0 < ρ ∧
                      (∀ x ∈ connectedComponentIn {x : GKEK.Phase d | H x ≤ c} xa,
                        ∀ y ∈ connectedComponentIn {x : GKEK.Phase d | H x ≤ c} xb,
                          4 * ρ < dist x y) ∧
                      ∃ f : GKEK.Phase d → ℝ,
                        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
                          (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
                            (∀ x ∈ Ka, f x = 1) ∧ (∀ x ∈ Kb, f x = 0) ∧
                              ∃ K₀ : Set (GKEK.Phase d),
                                IsCompact K₀ ∧ K₀ ⊆ {x | lam < H x} ∧
                                  (∀ n : ℕ,
                                    0 < n →
                                      tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ K₀) ∧
                                  ∀ (U : GKEK.Pos d → ℝ),
                                    LocallyLipschitz U →
                                      (∀ x, H x = GKEK.ham U x) →
                                        ∀ γ : ℝ,
                                          0 < γ →
                                            ∃ C : ℝ,
                                              0 ≤ C ∧
                                                ∀ ε : ℝ,
                                                  0 < ε → ε ≤ 1 →
                                                    ∀ᵐ x ∂volume,
                                                      |GKEK.generator U γ ε
                                                          (fun z => f z.2) (0, x)| +
                                                          |GKEK.adjOp U γ ε
                                                            (fun z => f z.2) (0, x)| ≤
                                                        C * K₀.indicator
                                                          (fun _ => (1 : ℝ)) x := by
  classical
  let height := GKEK.Internal.Wells.phaseCommunicationHeight H xa xb
  have hgap :=
    GKEK.Internal.Wells.separator_strict_height_gap H xa xb hxab hxa_strict hxb_strict
  refine ⟨hgap, ?_⟩
  intro lam hlam_lo hlam_hi
  dsimp only
  let Ka : Set (GKEK.Phase d) := connectedComponentIn {x | H x ≤ lam} xa
  let Kb : Set (GKEK.Phase d) := connectedComponentIn {x | H x ≤ lam} xb
  have hlam : max (H xa) (H xb) < lam ∧ lam < height := ⟨hlam_lo, hlam_hi⟩
  obtain ⟨_, _, _, t, _, _, _, hdata⟩ :=
    GKEK.Internal.Wells.separator_closed_components H hHcompact xa xb hxab hminima
      hxa_strict hxb_strict lam hlam
  let Ca : ℕ → Set (GKEK.Phase d) := fun n =>
    connectedComponentIn {x | H x < t n} xa
  let Cb : ℕ → Set (GKEK.Phase d) := fun n =>
    connectedComponentIn {x | H x < t n} xb
  let Fa : Set (GKEK.Phase d) := ⋂ n, closure (Ca n)
  let Fb : Set (GKEK.Phase d) := ⋂ n, closure (Cb n)
  have hpartition : IsCompact Fa ∧ IsCompact Fb ∧ IsConnected Fa ∧ IsConnected Fb ∧
      xa ∈ Fa ∧ xb ∈ Fb ∧ Disjoint Fa Fb ∧ Fa ∪ Fb = {x | H x ≤ lam} := by
    simpa only [Ca, Cb, Fa, Fb] using hdata
  rcases hpartition with
    ⟨hFa_compact, hFb_compact, hFa_connected, hFb_connected,
      hxa_Fa, hxb_Fb, hFaFb_disjoint, hFaFb_union⟩
  let Slam : Set (GKEK.Phase d) := {x | H x ≤ lam}
  have hFa_sublevel : Fa ⊆ Slam := by
    intro x hx
    change x ∈ {x | H x ≤ lam}
    exact hFaFb_union ▸ Or.inl hx
  have hFb_sublevel : Fb ⊆ Slam := by
    intro x hx
    change x ∈ {x | H x ≤ lam}
    exact hFaFb_union ▸ Or.inr hx
  have hxa_sublevel : xa ∈ Slam := by
    change H xa ≤ lam
    exact (le_max_left _ _).trans hlam_lo.le
  have hxb_sublevel : xb ∈ Slam := by
    change H xb ≤ lam
    exact (le_max_right _ _).trans hlam_lo.le
  have hKa_connected : IsConnected Ka :=
    isConnected_connectedComponentIn_iff.mpr hxa_sublevel
  have hKb_connected : IsConnected Kb :=
    isConnected_connectedComponentIn_iff.mpr hxb_sublevel
  have hKa_sublevel : Ka ⊆ Slam := connectedComponentIn_subset Slam xa
  have hKb_sublevel : Kb ⊆ Slam := connectedComponentIn_subset Slam xb
  have hKa_sub_Fa : Ka ⊆ Fa :=
    separator_connected_subset_of_partition hFa_compact.isClosed hFb_compact.isClosed
      hFaFb_disjoint hFaFb_union hKa_sublevel hKa_connected
      ⟨xa, mem_connectedComponentIn hxa_sublevel, hxa_Fa⟩
  have hKb_sub_Fb : Kb ⊆ Fb :=
    separator_connected_subset_of_partition hFb_compact.isClosed hFa_compact.isClosed
      hFaFb_disjoint.symm (by rw [union_comm]; exact hFaFb_union)
      hKb_sublevel hKb_connected
      ⟨xb, mem_connectedComponentIn hxb_sublevel, hxb_Fb⟩
  have hFa_sub_Ka : Fa ⊆ Ka :=
    hFa_connected.isPreconnected.subset_connectedComponentIn hxa_Fa hFa_sublevel
  have hFb_sub_Kb : Fb ⊆ Kb :=
    hFb_connected.isPreconnected.subset_connectedComponentIn hxb_Fb hFb_sublevel
  have hKa_eq_Fa : Ka = Fa := Set.Subset.antisymm hKa_sub_Fa hFa_sub_Ka
  have hKb_eq_Fb : Kb = Fb := Set.Subset.antisymm hKb_sub_Fb hFb_sub_Kb
  have hKa_compact : IsCompact Ka := hKa_eq_Fa ▸ hFa_compact
  have hKb_compact : IsCompact Kb := hKb_eq_Fb ▸ hFb_compact
  have hKa_connected' : IsConnected Ka := hKa_eq_Fa ▸ hFa_connected
  have hKb_connected' : IsConnected Kb := hKb_eq_Fb ▸ hFb_connected
  have hKaKb_disjoint : Disjoint Ka Kb := by
    rw [hKa_eq_Fa, hKb_eq_Fb]
    exact hFaFb_disjoint
  have hKaKb_union : Ka ∪ Kb = Slam := by
    rw [hKa_eq_Fa, hKb_eq_Fb]
    exact hFaFb_union
  obtain ⟨c, hc_lo, hc_hi, rho, hrho, hrho_sep, f, hf_smooth, hf_compact, hf_range,
      hneighborhoods, K, hK_compact, hK_high, hK_deriv_support⟩ :=
    GKEK.Internal.Wells.separator_smooth_lifting hd H hHcompact xa xb hxab hminima
      hxa_strict hxb_strict lam hlam
  obtain ⟨Ua, Ub, hUa_open, hUb_open, hKa_Ua, hKb_Ub, hf_one, hf_zero⟩ := hneighborhoods
  have hf_Ka : ∀ x ∈ Ka, f x = 1 := fun x hx => hf_one x (hKa_Ua hx)
  have hf_Kb : ∀ x ∈ Kb, f x = 0 := fun x hx => hf_zero x (hKb_Ub hx)
  refine ⟨hKa_compact, hKb_compact, hKa_connected', hKb_connected',
    mem_connectedComponentIn hxa_sublevel, mem_connectedComponentIn hxb_sublevel,
    hKaKb_disjoint, hKaKb_union, ?_⟩
  refine ⟨c, hc_lo, hc_hi, rho, hrho, hrho_sep, f, hf_smooth, hf_compact,
    hf_range, hf_Ka, hf_Kb, K, hK_compact, hK_high, hK_deriv_support, ?_⟩
  intro U hU_lip hHham gamma hgamma
  have hderiv_zero : ∀ x, x ∉ K →
        fderiv ℝ f x = 0 ∧ iteratedFDeriv ℝ 2 f x = 0 := by
      intro x hxK
      constructor
      · have hts := hK_deriv_support 1 (by norm_num : 0 < (1 : ℕ))
        have hnot_support :
            x ∉ Function.support (fun y => iteratedFDeriv ℝ 1 f y) := by
          intro hmem
          exact hxK (hts (subset_tsupport _ hmem))
        have hzero : iteratedFDeriv ℝ 1 f x = 0 := by
          by_contra hne
          exact hnot_support (Function.mem_support.mpr hne)
        have hnorm : ‖fderiv ℝ f x‖ = 0 := by
          rw [← norm_iteratedFDeriv_one]
          rw [hzero]
          simp
        exact norm_eq_zero.mp hnorm
      · have hts := hK_deriv_support 2 (by norm_num : 0 < (2 : ℕ))
        have hnot_support :
            x ∉ Function.support (fun y => iteratedFDeriv ℝ 2 f y) := by
          intro hmem
          exact hxK (hts (subset_tsupport _ hmem))
        by_contra hne
        exact hnot_support (Function.mem_support.mpr hne)
  obtain ⟨C, hC_nonneg, hoperator_bound⟩ :=
    GKEK.Internal.Wells.separator_operator_support_on U hU_lip gamma hgamma
      f hf_smooth K hK_compact hderiv_zero
  exact ⟨C, hC_nonneg, hoperator_bound⟩


end GKEK.Internal.Wells

end
