/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeThinRadius
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTaperInjective
public import GeometricKineticEK.Helper.Diffusive.CgLemComponentAccessAccessTube.AccessTubeTaperLocalDiffeomorph
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smoothly taper a thin framed tube onto its affine core. -/

@[expose] public section

open Set
open scoped ContDiff Manifold

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): construct a smooth framed
tube that agrees with the affine chart on the bridge, is injective and locally a diffeomorphism on
the compact parameter product, and preserves the collar, terminal, and height bounds. -/
theorem accessTubeTaperedMap
    {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H]
    (L : (ℝ × H) ≃L[ℝ] F) (z : F) (a c d l u e f b : ℝ)
    (hac : a < c) (hcd : c < d) (hdl : d < l) (hlu : l < u) (hue : u < e)
    (hef : e < f) (hfb : f < b) (K : Set H) (hK : IsCompact K)
    (hScale : ∀ y ∈ K, ∀ k ∈ Icc (0 : ℝ) 1, k • y ∈ K)
    (C : ℝ → F) (hC : ContDiff ℝ ∞ C) (hInj : InjOn C (Icc a b))
    (hax : EqOn C (fun s => z + L (s, 0)) (Icc c f))
    (frame : ℝ → H →L[ℝ] F) (hframe : ContDiff ℝ ∞ frame)
    (hAnchor : ∀ t ∈ Icc c f, ∀ y, frame t y = L (0, y))
    (htrans : ∀ t ∈ Icc a b, ∃ B : (ℝ × H) ≃L[ℝ] F,
      ∀ w y, B (w, y) = w • deriv C t + frame t y)
    (hAvoid : ∀ t ∈ Icc a c ∪ Icc f b,
      C t ∉ (fun p : ℝ × H => z + L p) '' (Icc d e ×ˢ K))
    (Hfun : F → ℝ) (hHfun : Continuous Hfun) (height : ℝ)
    (hCenterHeight : ∀ t ∈ Icc a l ∪ Icc u b, Hfun (C t) < height)
    (hCollarHeight : ∀ t ∈ Icc d l ∪ Icc u e, ∀ y ∈ K,
      Hfun (z + L (t, y)) ≤ height)
    (A B : Set F) (hA : IsOpen A) (hB : IsOpen B)
    (ha : C a ∈ A) (hb : C b ∈ B) :
    ∃ T : ℝ × H → F, ContDiff ℝ ∞ T ∧ InjOn T (Icc a b ×ˢ K) ∧
      (∀ p ∈ Icc a b ×ˢ K,
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞) T p) ∧
      EqOn T (fun p => z + L p) (Icc l u ×ˢ K) ∧
      (∀ y ∈ K, T (a, y) ∈ A ∧ T (b, y) ∈ B) ∧
      (∀ t ∈ Icc a l ∪ Icc u b, ∀ y ∈ K, Hfun (T (t, y)) ≤ height) := by
  let core : Set F := (fun p : ℝ × H => z + L p) '' (Icc d e ×ˢ K)
  have hcoreCompact : IsCompact core := by
    apply IsCompact.image ?_ (continuous_const.add L.continuous)
    exact isCompact_Icc.prod hK
  have hcoreClosed : IsClosed core := hcoreCompact.isClosed
  have hca : a ≤ b := by linarith
  obtain ⟨ρ, hρ, N, hNopen, hbase, hInjN, hLocalN, hAvoidN, hHeightN, hEndsN⟩ :=
    accessTubeThinRadius a l u b hca C hC hInj frame hframe htrans core hcoreClosed c f
      hAvoid Hfun hHfun height hCenterHeight A B hA hB ha hb
  obtain ⟨M, hMpos, hM⟩ := hK.isBounded.exists_pos_norm_le
  let ε : ℝ := min (1 / 2) (ρ / (M + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεone : ε < 1 := by
    dsimp [ε]
    have : (1 / 2 : ℝ) < 1 := by norm_num
    exact lt_of_le_of_lt (min_le_left _ _) this
  have hεradius : ∀ y ∈ K, ‖ε • y‖ ≤ ρ := by
    intro y hy
    have hεbound : ε ≤ ρ / (M + 1) := min_le_right _ _
    have hMbound := hM y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc
      ε * ‖y‖ ≤ (ρ / (M + 1)) * M := by
        exact mul_le_mul hεbound hMbound (norm_nonneg _) (by positivity)
      _ ≤ ρ := by
        rw [div_mul_eq_mul_div]
        have hMnonneg : 0 ≤ M := le_of_lt hMpos
        have hden : 0 < M + 1 := by linarith
        rw [div_le_iff₀ hden]
        nlinarith
  have hsub : Icc l u ⊆ Ioo d e := by
    intro t ht
    exact ⟨lt_of_lt_of_le hdl ht.1, lt_of_le_of_lt ht.2 hue⟩
  obtain ⟨χ, hχsmooth, hχrange, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff isOpen_Ioo isClosed_Icc hsub
  let scale : ℝ → ℝ := fun t => ε + (1 - ε) * χ t
  have hscaleSmooth : ContDiff ℝ ∞ scale := by
    dsimp [scale]
    exact contDiff_const.add (contDiff_const.sub contDiff_const |>.mul hχsmooth)
  have hχbounds (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 := by
    have ht := hχrange (Set.mem_range_self t)
    exact ht
  have hpos : ∀ t, 0 < scale t := by
    intro t
    have := hχbounds t
    dsimp [scale]
    nlinarith [hε, hεone]
  have hle : ∀ t, scale t ≤ 1 := by
    intro t
    have := hχbounds t
    dsimp [scale]
    nlinarith [hε, hεone]
  have hthin : ∀ t ∉ Icc d e, scale t = ε := by
    intro t ht
    have htIoo : t ∉ Ioo d e := fun h => ht (Ioo_subset_Icc_self h)
    have htSupport : t ∉ Function.support χ := by simpa [hχsupport] using htIoo
    have hχzero : χ t = 0 := by
      by_contra hne
      exact htSupport (by change χ t ≠ 0; exact hne)
    simp [scale, hχzero]
  have hone : ∀ t ∈ Icc l u, scale t = 1 := by
    intro t ht
    have hχone' := (hχone t).1 ht
    simp [scale, hχone']
  let thin : ℝ × H → F := fun p => C p.1 + frame p.1 (ε • p.2)
  have hthinInN : ∀ t ∈ Icc a b, ∀ y ∈ K, (t, ε • y) ∈ N := by
    intro t ht y hy
    exact hbase ⟨ht, hεradius y hy⟩
  have hThinInj : InjOn thin (Icc a b ×ˢ K) := by
    intro p hp q hq hpq
    rcases p with ⟨s, y⟩
    rcases q with ⟨t, y'⟩
    change s ∈ Icc a b ∧ y ∈ K at hp
    change t ∈ Icc a b ∧ y' ∈ K at hq
    have hN₁ := hthinInN s hp.1 y hp.2
    have hN₂ := hthinInN t hq.1 y' hq.2
    have hEq := hInjN hN₁ hN₂ hpq
    have hst : s = t := congrArg Prod.fst hEq
    have hscaled : ε • y = ε • y' := congrArg Prod.snd hEq
    have hy : y = y' := smul_right_injective H hε.ne' hscaled
    exact Prod.ext hst hy
  have hAvoidThin : ∀ t ∈ Icc a c ∪ Icc f b, ∀ y ∈ K, thin (t, y) ∉ core := by
    intro t ht y hy
    have hnear := hAvoidN t ht (ε • y) (hεradius y hy)
    simpa [thin, core] using hnear
  have hLocalThin : ∀ p ∈ Icc a b ×ˢ K,
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × H)) (𝓘(ℝ, F)) (⊤ : ℕ∞)
        (fun q : ℝ × H => C q.1 + frame q.1 q.2) (p.1, ε • p.2) := by
    intro p hp
    rcases p with ⟨t, y⟩
    change t ∈ Icc a b ∧ y ∈ K at hp
    exact hLocalN ⟨(t, ε • y), hthinInN t hp.1 y hp.2⟩
  let T : ℝ × H → F := fun p => C p.1 + frame p.1 (scale p.1 • p.2)
  have hT : ContDiff ℝ ∞ T := by
    have hCprod : ContDiff ℝ ∞ (fun p : ℝ × H => C p.1) := hC.comp contDiff_fst
    have hframeprod : ContDiff ℝ ∞ (fun p : ℝ × H => frame p.1) :=
      hframe.comp contDiff_fst
    have hscaled : ContDiff ℝ ∞ (fun p : ℝ × H => scale p.1 • p.2) :=
      (hscaleSmooth.comp contDiff_fst).smul contDiff_snd
    have hEval := hframeprod.clm_apply hscaled
    simpa [T] using hCprod.add hEval
  have hAffine (t : ℝ) (y : H) (ht : t ∈ Icc c f) :
      C t + frame t y = z + L (t, y) := by
    rw [hAnchor t ht y]
    calc
      C t + L (0, y) = (z + L (t, 0)) + L (0, y) := by rw [hax ht]
      _ = z + (L (t, 0) + L (0, y)) := by abel
      _ = z + L ((t, 0) + (0, y)) := by
        exact congrArg (fun w : F => z + w)
          (L.toLinearEquiv.map_add (t, 0) (0, y)).symm
      _ = z + L (t, y) := by simp
  have hTinj := accessTubeTaperInjective L z a c d e f b hcd hef K hScale C frame hax
    hAnchor scale ε hpos hle hthin thin (by intro p; rfl) hThinInj hAvoidThin
  have hTlocal := accessTubeTaperLocalDiffeomorph L z a c d e f b hcd hef K C frame hax
    hAnchor scale hscaleSmooth hpos ε hε hthin hLocalThin
  have hTexact : EqOn T (fun p => z + L p) (Icc l u ×ˢ K) := by
    intro p hp
    rcases p with ⟨t, y⟩
    change t ∈ Icc l u ∧ y ∈ K at hp
    have htc : t ∈ Icc c f :=
      ⟨(le_of_lt (lt_trans hcd hdl)).trans hp.1.1,
        hp.1.2.trans (le_of_lt (lt_trans hue hef))⟩
    change C t + frame t (scale t • y) = z + L (t, y)
    rw [hone t hp.1]
    simpa only [one_smul] using hAffine t y htc
  have hTends : ∀ y ∈ K, T (a, y) ∈ A ∧ T (b, y) ∈ B := by
    intro y hy
    have haThin := hthin a (by intro h; linarith [h.1, hac, hcd])
    have hbThin := hthin b (by intro h; linarith [h.2, hef, hfb])
    have hEnds := hEndsN (ε • y) (hεradius y hy)
    have hAnear := hEnds.1
    have hBnear := hEnds.2
    constructor
    · simpa [T, haThin] using hAnear
    · simpa [T, hbThin] using hBnear
  have hTheight : ∀ t ∈ Icc a l ∪ Icc u b, ∀ y ∈ K,
      Hfun (T (t, y)) ≤ height := by
    intro t ht y hy
    by_cases htCollar : t ∈ Icc d l ∪ Icc u e
    · rcases htCollar with htLeft | htRight
      · have htc : t ∈ Icc c f :=
          ⟨hcd.le.trans htLeft.1,
            htLeft.2.trans (hlu.le.trans (hue.le.trans hef.le))⟩
        have hyscale : scale t • y ∈ K :=
          hScale y hy (scale t) ⟨le_of_lt (hpos t), hle t⟩
        have hvalue : T (t, y) = z + L (t, scale t • y) := by
          change C t + frame t (scale t • y) = z + L (t, scale t • y)
          exact hAffine t (scale t • y) htc
        rw [hvalue]
        exact hCollarHeight t (Or.inl htLeft) (scale t • y) hyscale
      · have htc : t ∈ Icc c f :=
          ⟨hcd.le.trans (hdl.le.trans (hlu.le.trans htRight.1)),
            htRight.2.trans hef.le⟩
        have hyscale : scale t • y ∈ K :=
          hScale y hy (scale t) ⟨le_of_lt (hpos t), hle t⟩
        have hvalue : T (t, y) = z + L (t, scale t • y) := by
          change C t + frame t (scale t • y) = z + L (t, scale t • y)
          exact hAffine t (scale t • y) htc
        rw [hvalue]
        exact hCollarHeight t (Or.inr htRight) (scale t • y) hyscale
    · have htNotInner : t ∉ Icc d e := by
        intro htde
        rcases ht with htLeft | htRight
        · exact htCollar (Or.inl ⟨htde.1, htLeft.2⟩)
        · exact htCollar (Or.inr ⟨htRight.1, htde.2⟩)
      have htEnergy := hHeightN t ht (ε • y) (hεradius y hy)
      have hthinT : T (t, y) = thin (t, y) := by
        simp [T, thin, hthin t htNotInner]
      rw [hthinT]
      exact le_of_lt htEnergy
  refine ⟨T, hT, hTinj, ?_, hTexact, hTends, hTheight⟩
  intro p hp
  exact hTlocal p hp

end GKEK.Internal.Diffusive
