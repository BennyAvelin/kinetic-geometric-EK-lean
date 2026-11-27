/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Neighborhoods
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Local diffeomorphisms for tapered access tubes

The positive taper is locally modeled by a smooth transverse rescaling on the affine overlap and
by the thin framed map outside the taper window.
-/

@[expose] public section

open scoped ContDiff Manifold
open Set

namespace GKEK.Internal.Diffusive

private theorem accessTubePositiveScaleLocalDiffeomorph {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (scale : ℝ → ℝ)
    (hscale : ContDiff ℝ ∞ scale) (hpos : ∀ t, 0 < scale t) (p : ℝ × H) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, ℝ × H)) (⊤ : ℕ∞)
      (fun q : ℝ × H => (q.1, scale q.1 • q.2)) p := by
  let D : ℝ × H → ℝ × H := fun q => (q.1, scale q.1 • q.2)
  let scaleInv : ℝ → ℝ := fun t => (scale t)⁻¹
  let Dinv : ℝ × H → ℝ × H := fun q => (q.1, scaleInv q.1 • q.2)
  have hscaleInv : ContDiff ℝ ∞ (fun t => (scale t)⁻¹) :=
    hscale.inv fun t => (hpos t).ne'
  have hscaleInv' : ContDiff ℝ ∞ scaleInv := by
    simpa [scaleInv] using hscaleInv
  have hD : ContDiff ℝ ∞ D := by
    dsimp [D]
    fun_prop
  have hDinv : ContDiff ℝ ∞ Dinv := by
    have hInv : ContDiff ℝ ∞ (fun q : ℝ × H => scaleInv q.1) :=
      hscaleInv'.comp contDiff_fst
    dsimp [Dinv]
    fun_prop
  let e : (ℝ × H) ≃ₜ (ℝ × H) :=
    { toFun := D
      invFun := Dinv
      left_inv := by
        rintro ⟨t, y⟩
        simp [D, Dinv, scaleInv, smul_smul, (hpos t).ne']
      right_inv := by
        rintro ⟨t, y⟩
        simp [D, Dinv, scaleInv, smul_smul, (hpos t).ne']
      continuous_toFun := hD.continuous
      continuous_invFun := hDinv.continuous }
  have hDOn : ContDiffOn ℝ ∞ D e.toOpenPartialHomeomorph.source := by
    simpa using hD.contDiffOn
  have hDinvOn : ContDiffOn ℝ ∞ Dinv e.toOpenPartialHomeomorph.target := by
    simpa using hDinv.contDiffOn
  let Φ := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph e.toOpenPartialHomeomorph
    hDOn hDinvOn
  have hpartial : Φ.toPartialEquiv = e.toOpenPartialHomeomorph.toPartialEquiv :=
    TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv
      e.toOpenPartialHomeomorph hDOn hDinvOn
  have hp : p ∈ Φ.source := by
    rw [hpartial]
    simp
  have hEq : EqOn D Φ Φ.source := by
    intro q hq
    rw [hpartial]
    rfl
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ) hp hEq

private theorem accessTubeAffineLocalDiffeomorph {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (p : ℝ × H) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞)
      (fun q : ℝ × H => z + L q) p := by
  let A : ℝ × H → F := fun q => z + L q
  let Ainv : F → ℝ × H := fun x => L.symm (x - z)
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A]
    fun_prop
  have hAinv : ContDiff ℝ ∞ Ainv := by
    dsimp [Ainv]
    fun_prop
  let e : (ℝ × H) ≃ₜ F :=
    { toFun := A
      invFun := Ainv
      left_inv := by intro q; simp [A, Ainv]
      right_inv := by intro x; simp [A, Ainv]
      continuous_toFun := hA.continuous
      continuous_invFun := hAinv.continuous }
  have hAOn : ContDiffOn ℝ ∞ A e.toOpenPartialHomeomorph.source := by
    simpa using hA.contDiffOn
  have hAinvOn : ContDiffOn ℝ ∞ Ainv e.toOpenPartialHomeomorph.target := by
    simpa using hAinv.contDiffOn
  let Φ := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph
    e.toOpenPartialHomeomorph hAOn hAinvOn
  have hpartial : Φ.toPartialEquiv = e.toOpenPartialHomeomorph.toPartialEquiv :=
    TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv
      e.toOpenPartialHomeomorph hAOn hAinvOn
  have hp : p ∈ Φ.source := by
    rw [hpartial]
    simp
  have hEq : EqOn A Φ Φ.source := by
    intro q hq
    rw [hpartial]
    rfl
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ) hp hEq

private noncomputable def accessTubeRestrictPartialDiffeomorph {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, Y)) X Y (⊤ : ℕ∞))
    (s : Set X) (hs : IsOpen s) :
    PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, Y)) X Y (⊤ : ℕ∞) := by
  let Ψ := Φ.toOpenPartialHomeomorph.restrOpen s hs
  have hForward : ContDiffOn ℝ ∞ (Ψ : X → Y) Ψ.source := by
    have hΦ : ContDiffOn ℝ ∞ (Φ : X → Y) Φ.source :=
      (contMDiffOn_iff_contDiffOn).mp Φ.contMDiffOn_toFun
    have hsource : Ψ.source ⊆ Φ.source := by
      change (Φ.toOpenPartialHomeomorph.restrOpen s hs).source ⊆ Φ.source
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact Set.inter_subset_left
    convert hΦ.mono hsource using 1; simp [Ψ]
  have hInverse : ContDiffOn ℝ ∞ (Ψ.symm : Y → X) Ψ.target := by
    have hΦ : ContDiffOn ℝ ∞ (Φ.symm : Y → X) Φ.target :=
      (contMDiffOn_iff_contDiffOn).mp Φ.symm.contMDiffOn_toFun
    have htarget : Ψ.target ⊆ Φ.target := by
      change Φ.target ∩ _ ⊆ Φ.target
      exact Set.inter_subset_left
    convert hΦ.mono htarget using 1; simp [Ψ]
  exact TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph Ψ hForward hInverse

private theorem accessTubeRestrictPartialDiffeomorph_source {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, Y)) X Y (⊤ : ℕ∞))
    (s : Set X) (hs : IsOpen s) :
    (accessTubeRestrictPartialDiffeomorph Φ s hs).source = Φ.source ∩ s := by
  simp [accessTubeRestrictPartialDiffeomorph]

private theorem accessTubeLocalDiffeomorph_congr_open {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f g : X → Y} {x : X}
    (hg : IsLocalDiffeomorphAt (𝓘(ℝ, X)) (𝓘(ℝ, Y)) (⊤ : ℕ∞) g x)
    (s : Set X) (hs : IsOpen s) (hx : x ∈ s) (hfg : EqOn f g s) :
    IsLocalDiffeomorphAt (𝓘(ℝ, X)) (𝓘(ℝ, Y)) (⊤ : ℕ∞) f x := by
  let ℓ := hg.localInverse
  have hsource : g x ∈ ℓ.source := hg.localInverse_mem_source
  have htarget : x ∈ ℓ.target := hg.localInverse_mem_target
  have hpre : g ⁻¹' ℓ.source ∈ nhds x :=
    hg.contMDiffAt.continuousAt.preimage_mem_nhds (ℓ.open_source.mem_nhds hsource)
  obtain ⟨V, hVsub, hVopen, hxV⟩ := mem_nhds_iff.mp hpre
  let s' := s ∩ V ∩ ℓ.target
  have hs' : IsOpen s' := (hs.inter hVopen).inter ℓ.open_target
  have hx' : x ∈ s' := ⟨⟨hx, hxV⟩, htarget⟩
  let R : PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, Y)) X Y (⊤ : ℕ∞) := ℓ.symm
  let Φ' := accessTubeRestrictPartialDiffeomorph R s' hs'
  have hxΦ' : x ∈ Φ'.source := by
    rw [accessTubeRestrictPartialDiffeomorph_source]
    change x ∈ ℓ.target ∩ s'
    exact ⟨htarget, hx'⟩
  have hEq : EqOn f Φ' Φ'.source := by
    intro y hy
    have hy' : y ∈ R.source ∩ s' := by
      rw [← accessTubeRestrictPartialDiffeomorph_source]
      exact hy
    rcases hy'.2 with ⟨⟨hys, hyV⟩, hyT⟩
    have hgy : g y ∈ ℓ.source := hVsub hyV
    have hleft : ℓ.symm (ℓ (g y)) = g y := ℓ.left_inv hgy
    rw [hg.localInverse_left_inv hyT] at hleft
    calc
      f y = g y := hfg hys
      _ = ℓ.symm y := hleft.symm
      _ = Φ' y := by
        rw [show Φ'.toPartialEquiv = R.toPartialEquiv.restr s' by
          simp [Φ', accessTubeRestrictPartialDiffeomorph]]
        simp [R]
  exact TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Φ') hxΦ' hEq

/-- The access tube step in the proof of Lemma (cg:lem:component-access): a positive smooth taper
preserves the local diffeomorphism property of the framed tube. -/
theorem accessTubeTaperLocalDiffeomorph {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c d e f b : ℝ) (hcd : c < d) (hef : e < f)
    (K : Set H) (C : ℝ → F) (frame : ℝ → H →L[ℝ] F)
    (hax : EqOn C (fun s => z + L (s, 0)) (Icc c f))
    (hframe : ∀ t ∈ Icc c f, ∀ y, frame t y = L (0, y))
    (scale : ℝ → ℝ) (hscale : ContDiff ℝ ∞ scale) (hpos : ∀ x, 0 < scale x)
    (ε : ℝ) (hε : 0 < ε) (hthin : ∀ x ∉ Icc d e, scale x = ε)
    (hThin : ∀ p ∈ Icc a b ×ˢ K,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞)
        (fun q : ℝ × H => C q.1 + frame q.1 q.2) (p.1, ε • p.2)) :
    ∀ p ∈ Icc a b ×ˢ K,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞)
        (fun q : ℝ × H => C q.1 + frame q.1 (scale q.1 • q.2)) p := by
  intro p hp
  rcases p with ⟨t, y⟩
  change t ∈ Icc a b ∧ y ∈ K at hp
  by_cases ht : t ∈ Icc d e
  · have htcf : t ∈ Icc c f := ⟨le_trans hcd.le ht.1, le_trans ht.2 hef.le⟩
    let D : ℝ × H → ℝ × H := fun q => (q.1, scale q.1 • q.2)
    let A : ℝ × H → F := fun q => z + L q
    let T : ℝ × H → F := fun q => C q.1 + frame q.1 (scale q.1 • q.2)
    have hD : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, ℝ × H))
        (⊤ : ℕ∞) D (t, y) := by
      simpa [D] using accessTubePositiveScaleLocalDiffeomorph scale hscale hpos (t, y)
    have hA : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F))
        (⊤ : ℕ∞) A (D (t, y)) := by
      simpa [A] using accessTubeAffineLocalDiffeomorph L z (D (t, y))
    have hcomp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F))
        (⊤ : ℕ∞) (A ∘ D) (t, y) := hD.comp (hg := hA)
    apply accessTubeLocalDiffeomorph_congr_open hcomp (Set.Ioo c f ×ˢ (Set.univ : Set H))
      (isOpen_Ioo.prod isOpen_univ) ?_ ?_
    · change t ∈ Ioo c f ∧ y ∈ (Set.univ : Set H)
      exact ⟨⟨lt_of_lt_of_le hcd ht.1, lt_of_le_of_lt ht.2 hef⟩, Set.mem_univ y⟩
    · intro q hq
      rcases q with ⟨s, v⟩
      change s ∈ Ioo c f ∧ v ∈ (Set.univ : Set H) at hq
      have hscf : s ∈ Icc c f := Ioo_subset_Icc_self hq.1
      have hC := hax hscf
      have hFrame := hframe s hscf (scale s • v)
      dsimp [T, A, D]
      calc
        C s + frame s (scale s • v) = (z + L (s, 0)) + L (0, scale s • v) := by
          rw [hC, hFrame]
        _ = z + (L (s, 0) + L (0, scale s • v)) := by rw [add_assoc]
        _ = z + L ((s, 0) + (0, scale s • v)) := by
          exact congrArg (fun w : F => z + w)
            (L.toLinearEquiv.map_add (s, 0) (0, scale s • v)).symm
        _ = z + L (s, scale s • v) := by
          rw [show (s, 0) + (0, scale s • v) = (s, scale s • v) by ext <;> simp]
        _ = (fun q : ℝ × H => z + L q) (D (s, v)) := rfl
        _ = (A ∘ D) (s, v) := rfl
  · have hnot : t ∉ Icc d e := ht
    let scaleε : ℝ → ℝ := fun _ => ε
    have hscaleε : ContDiff ℝ ∞ scaleε := contDiff_const
    have hposε : ∀ s, 0 < scaleε s := fun _ => hε
    let Dε : ℝ × H → ℝ × H := fun q => (q.1, scaleε q.1 • q.2)
    let thin : ℝ × H → F := fun q => C q.1 + frame q.1 q.2
    let T : ℝ × H → F := fun q => C q.1 + frame q.1 (scale q.1 • q.2)
    have hDε : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, ℝ × H))
        (⊤ : ℕ∞) Dε (t, y) := by
      simpa [Dε] using accessTubePositiveScaleLocalDiffeomorph scaleε hscaleε hposε (t, y)
    have hThin' := hThin (t, y) hp
    have hcomp : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F))
        (⊤ : ℕ∞) (thin ∘ Dε) (t, y) := hDε.comp (hg := by
          simpa [Dε] using hThin')
    apply accessTubeLocalDiffeomorph_congr_open hcomp
      (({q : ℝ × H | q.1 ∉ Icc d e}) : Set (ℝ × H))
      (isClosed_Icc.isOpen_compl.preimage continuous_fst) ?_ ?_
    · change t ∉ Icc d e
      exact hnot
    · intro q hq
      have hscaleq : scale q.1 = ε := hthin q.1 hq
      dsimp [T, thin, Dε, scaleε]
      rw [hscaleq]

end GKEK.Internal.Diffusive
