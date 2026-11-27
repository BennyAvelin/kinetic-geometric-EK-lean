/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.LemSublevelAccess
public import GeometricKineticEK.Helper.Std.StdOpenConnectedPolygonal

/-!
# The two open sublevel components below the communication height
-/

@[expose] public noncomputable section

open Set
open scoped unitInterval

namespace GKEK.Internal.Wells

/-- The open sublevel below the communication height has exactly the two components containing the
strict minima (the open components step in the proof of Lemma (lem:separator)). -/
theorem separator_open_components {d : ℕ} (H : ContinuousMap (GKEK.Phase d) ℝ)
    (hsublevels_compact : ∀ t : ℝ,
      IsCompact {x : GKEK.Phase d | H x ≤ t})
    (x_a x_b : GKEK.Phase d) (hxab : x_a ≠ x_b)
    (hminima : ∀ x, IsLocalMin H x → x = x_a ∨ x = x_b)
    (hxa_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_a < r → x ≠ x_a → H x_a < H x)
    (hxb_strict : ∃ r : ℝ, 0 < r ∧ ∀ x, dist x x_b < r → x ≠ x_b → H x_b < H x)
    (t : ℝ) (htlo : max (H x_a) (H x_b) < t)
    (hthi : t < GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b) :
    let C_a := connectedComponentIn {x : GKEK.Phase d | H x < t} x_a
    let C_b := connectedComponentIn {x : GKEK.Phase d | H x < t} x_b
    C_a ∪ C_b = {x | H x < t} ∧ Disjoint C_a C_b ∧ x_a ∈ C_a ∧ x_b ∈ C_b := by
  have hxa_min : IsLocalMin (fun x : GKEK.Phase d => H x) x_a := by
    obtain ⟨r, hr, hstrict⟩ := hxa_strict
    refine IsMinOn.isLocalMin ?_ (Metric.ball_mem_nhds x_a hr)
    intro x hx
    by_cases hxx : x = x_a
    · simp [hxx]
    · exact le_of_lt (hstrict x hx hxx)
  have hxb_min : IsLocalMin (fun x : GKEK.Phase d => H x) x_b := by
    obtain ⟨r, hr, hstrict⟩ := hxb_strict
    refine IsMinOn.isLocalMin ?_ (Metric.ball_mem_nhds x_b hr)
    intro x hx
    by_cases hxx : x = x_b
    · simp [hxx]
    · exact le_of_lt (hstrict x hx hxx)
  have haccess :=
    (GKEK.Internal.Wells.sublevel_access (H : GKEK.Phase d → ℝ) H.continuous
      hsublevels_compact x_a x_b hxa_min hxb_min hxab hminima).1
  let S : Set (GKEK.Phase d) := {x | H x < t}
  let C_a : Set (GKEK.Phase d) := connectedComponentIn S x_a
  let C_b : Set (GKEK.Phase d) := connectedComponentIn S x_b
  change C_a ∪ C_b = S ∧ Disjoint C_a C_b ∧ x_a ∈ C_a ∧ x_b ∈ C_b
  have hxaS : x_a ∈ S := by
    change H x_a < t
    exact lt_of_le_of_lt (le_max_left _ _) htlo
  have hxbS : x_b ∈ S := by
    change H x_b < t
    exact lt_of_le_of_lt (le_max_right _ _) htlo
  have hxaC : x_a ∈ C_a := mem_connectedComponentIn hxaS
  have hxbC : x_b ∈ C_b := mem_connectedComponentIn hxbS
  have hC_a_subset : C_a ⊆ S := connectedComponentIn_subset S x_a
  have hC_b_subset : C_b ⊆ S := connectedComponentIn_subset S x_b
  have hSopen : IsOpen S := isOpen_lt H.continuous continuous_const
  have hC_a_open : IsOpen C_a := by
    dsimp [C_a]
    exact hSopen.connectedComponentIn
  have hC_a_connected : IsConnected C_a :=
    (isConnected_connectedComponentIn_iff).2 hxaS
  have hC_a_pathConnected : IsPathConnected C_a :=
    hC_a_open.isConnected_iff_isPathConnected.mp hC_a_connected
  have hunion : C_a ∪ C_b = S := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact hC_a_subset hx
      · exact hC_b_subset hx
    · intro x hx
      obtain ⟨y, hycomponent, hymin⟩ := haccess t x hx
      have hcomponent_eq : connectedComponentIn S x = connectedComponentIn S y :=
        connectedComponentIn_eq hycomponent
      have hxself : x ∈ connectedComponentIn S x := mem_connectedComponentIn hx
      have hxycomponent : x ∈ connectedComponentIn S y := by
        rw [← hcomponent_eq]
        exact hxself
      rcases hymin with hyxa | hyxb
      · left
        simpa only [hyxa] using hxycomponent
      · right
        simpa only [hyxb] using hxycomponent
  have hdisjoint : Disjoint C_a C_b := by
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hCaEq : C_a = connectedComponentIn S x := connectedComponentIn_eq hxa
    have hCbEq : C_b = connectedComponentIn S x := connectedComponentIn_eq hxb
    have hCaCb : C_a = C_b := hCaEq.trans hCbEq.symm
    have hxbCa : x_b ∈ C_a := by
      rw [hCaCb]
      exact hxbC
    let pathIn : JoinedIn C_a x_a x_b :=
      hC_a_pathConnected.joinedIn x_a hxaC x_b hxbCa
    let pathWitness : {τ : ContinuousMap unitInterval (GKEK.Phase d) //
        τ 0 = x_a ∧ τ 1 = x_b} :=
      ⟨pathIn.somePath.toContinuousMap,
        ⟨pathIn.somePath.source', pathIn.somePath.target'⟩⟩
    have hpath_mem : ∀ s : unitInterval, pathWitness.1 s ∈ C_a := by
      intro s
      change pathIn.somePath s ∈ C_a
      exact pathIn.somePath_mem s
    have hpath_sub : ∀ s : unitInterval, H (pathWitness.1 s) < t := by
      intro s
      exact hC_a_subset (hpath_mem s)
    have hpath_continuous : Continuous (fun s : unitInterval => H (pathWitness.1 s)) :=
      H.continuous.comp pathWitness.1.continuous_toFun
    have hsup_lt : (⨆ s : unitInterval, H (pathWitness.1 s)) < t := by
      change sSup (Set.range (fun s : unitInterval => H (pathWitness.1 s))) < t
      rw [← Set.image_univ]
      exact (isCompact_univ.sSup_lt_iff_of_continuous Set.univ_nonempty
        hpath_continuous.continuousOn t).2 (fun s _ => hpath_sub s)
    have hheight_le : GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b ≤
        ⨆ s : unitInterval, H (pathWitness.1 s) := by
      let Paths := {τ : ContinuousMap unitInterval (GKEK.Phase d) //
        τ 0 = x_a ∧ τ 1 = x_b}
      let pathHeight : Paths → ℝ := fun τ => ⨆ s : unitInterval, H (τ.1 s)
      have hpathHeight_lower : BddBelow (Set.range pathHeight) := by
        refine ⟨H x_a, ?_⟩
        rintro z ⟨τ, rfl⟩
        have hτ_continuous : Continuous (fun s : unitInterval => H (τ.1 s)) :=
          H.continuous.comp τ.1.continuous_toFun
        have hτ_bdd : BddAbove (Set.range (fun s : unitInterval => H (τ.1 s))) := by
          have hτ_compact : IsCompact
              ((fun s : unitInterval => H (τ.1 s)) '' (Set.univ : Set unitInterval)) :=
            isCompact_univ.image_of_continuousOn hτ_continuous.continuousOn
          simpa only [Set.image_univ] using hτ_compact.bddAbove
        have hstart : H x_a ∈ Set.range (fun s : unitInterval => H (τ.1 s)) := by
          refine ⟨0, ?_⟩
          exact congrArg H τ.2.1
        exact le_csSup hτ_bdd hstart
      unfold GKEK.Internal.Wells.phaseCommunicationHeight
      change sInf (Set.range pathHeight) ≤
        sSup (Set.range (fun s : unitInterval => H (pathWitness.1 s)))
      exact csInf_le hpathHeight_lower ⟨pathWitness, rfl⟩
    have hheight_lt : GKEK.Internal.Wells.phaseCommunicationHeight H x_a x_b < t :=
      lt_of_le_of_lt hheight_le hsup_lt
    exact (not_lt_of_ge hthi.le) hheight_lt
  exact ⟨hunion, hdisjoint, hxaC, hxbC⟩

end GKEK.Internal.Wells

end
