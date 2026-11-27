/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Diffusive.CgEqComponentLateralGap
public import GeometricKineticEK.Helper.Assembly.EqEkNeckLongitudinalCutoff

/-!
# A low path crosses the central bridge
-/

@[expose] public section

open Set Topology
open scoped Gradient

namespace GKEK.Internal.Diffusive

private theorem scalarPathCrossingInterval {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hrange : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : f 0 = 1) (h1 : f 1 = 0) :
    ∃ t0 t1 : ℝ, t0 ∈ Set.Icc (0 : ℝ) 1 ∧ t1 ∈ Set.Icc (0 : ℝ) 1 ∧
      t0 < t1 ∧ f t0 = 1 ∧ f t1 = 0 ∧
      ∀ t ∈ Set.Ioo t0 t1, f t ∈ Set.Ioo (0 : ℝ) 1 := by
  let Z : Set ℝ := Set.Icc 0 1 ∩ f ⁻¹' {0}
  have hZclosed : IsClosed Z := by
    simpa [Z] using hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset hZclosed inter_subset_left
  have hZne : Z.Nonempty := ⟨1, by simp [Z, h1]⟩
  obtain ⟨t1, ht1least⟩ := hZcompact.exists_isLeast hZne
  have ht1Z : t1 ∈ Z := ht1least.1
  have ht1I : t1 ∈ Set.Icc (0 : ℝ) 1 := ht1Z.1
  have ht1zero : f t1 = 0 := by simpa [Z] using ht1Z.2
  let O : Set ℝ := Set.Icc 0 t1 ∩ f ⁻¹' {1}
  have hfO : ContinuousOn f (Set.Icc (0 : ℝ) t1) := hf.mono (by
    intro t ht
    exact ⟨ht.1, ht.2.trans ht1I.2⟩)
  have hOclosed : IsClosed O := by
    simpa [O] using hfO.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hOcompact : IsCompact O := isCompact_Icc.of_isClosed_subset hOclosed inter_subset_left
  have hOne : O.Nonempty := ⟨0, ⟨⟨le_rfl, ht1I.1⟩, by simp [h0]⟩⟩
  obtain ⟨t0, ht0greatest⟩ := hOcompact.exists_isGreatest hOne
  have ht0O : t0 ∈ O := ht0greatest.1
  have ht0I : t0 ∈ Set.Icc (0 : ℝ) t1 := ht0O.1
  have ht0one : f t0 = 1 := by simpa [O] using ht0O.2
  have ht0I01 : t0 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht0I.1, ht0I.2.trans ht1I.2⟩
  have hlt : t0 < t1 := by
    by_contra hnot
    have : t0 = t1 := le_antisymm ht0I.2 (le_of_not_gt hnot)
    subst t0
    rw [ht0one] at ht1zero
    norm_num at ht1zero
  refine ⟨t0, t1, ht0I01, ht1I, hlt, ht0one, ht1zero, ?_⟩
  intro t ht
  have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans ht0I01.1 ht.1.le, le_trans ht.2.le ht1I.2⟩
  have hft := hrange t htI
  constructor
  · by_contra hnot
    have hzero : f t = 0 := le_antisymm (le_of_not_gt hnot) hft.1
    have htZ : t ∈ Z := ⟨htI, hzero⟩
    have := ht1least.2 htZ
    linarith [ht.2]
  · by_contra hnot
    have hone : f t = 1 := le_antisymm hft.2 (le_of_not_gt hnot)
    have htO : t ∈ O := ⟨⟨ht0I01.1.trans ht.1.le, ht.2.le⟩, hone⟩
    have := ht0greatest.2 htO
    linarith [ht.1]

private theorem phase_chart_coord_mem_iff {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) (x : GKEK.Phase d) :
    x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' S) ↔
      WithLp.ofLp (P.symm (x - z)) ∈ S := by
  constructor
  · rintro ⟨c, ⟨p, hp, rfl⟩, hxp⟩
    change z + P (WithLp.toLp 2 p) = x at hxp
    have hsub : x - z = P (WithLp.toLp 2 p) := by
      rw [← hxp]
      abel
    have hcoord : P.symm (x - z) = WithLp.toLp 2 p := by
      rw [hsub, P.symm_apply_apply]
    have hpair : WithLp.ofLp (P.symm (x - z)) = p := by
      rw [hcoord]
    rw [hpair]
    exact hp
  · intro hx
    refine ⟨WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z))), ?_, ?_⟩
    · exact ⟨WithLp.ofLp (P.symm (x - z)), hx, rfl⟩
    · have hsub : x - z = P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) := by
        simp
      calc
        z + P (WithLp.toLp 2 (WithLp.ofLp (P.symm (x - z)))) = z + (x - z) := by
          rw [← hsub]
        _ = x := by abel

/-- The low path crossing step in the proof of Proposition (cg:prop:global-geometry): a low path
crosses the reduced central bridge between its opposite longitudinal faces. -/
theorem globalLowPathCrossing {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ)
    (scMinus scPlus rstar Hstar : ℝ) (sigma : ℝ → GKEK.Phase d)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar I Y N A B
      phi₀ scMinus scPlus)
    (hProfiles : ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0)
    (hPath : ContinuousOn sigma (Set.Icc (0 : ℝ) 1) ∧ sigma 0 ∈ A ∧ sigma 1 ∈ B)
    (hLateral : ∀ s y, g s ≤ rtilde / 8 → G y = rtilde →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≥ Hstar + 47 * rtilde / 64)
    (hLow : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      GKEK.ham U (sigma t) < Hstar + rtilde / 4) :
    ∃ t0 t1, t0 ∈ Set.Icc (0 : ℝ) 1 ∧ t1 ∈ Set.Icc (0 : ℝ) 1 ∧ t0 < t1 ∧
      sigma t0 ∈ (fun c => z + P c) ''
        (WithLp.toLp 2 '' ({scMinus} ×ˢ closure Y)) ∧
      sigma t1 ∈ (fun c => z + P c) ''
        (WithLp.toLp 2 '' ({scPlus} ×ˢ closure Y)) ∧
      ∀ t ∈ Set.Ioo t0 t1,
        sigma t ∈ (fun c => z + P c) ''
          (WithLp.toLp 2 '' ({s | g s < rtilde / 8} ×ˢ Y)) := by
  classical
  let _ := hUlip
  rcases hProfiles with ⟨hgConv, hGConv, hgNonneg, hGNonneg, hgZero, hGZero⟩
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, _, _, _, _, _, hIEnds,
    hIcut, hYcut, hScCut, hN, hPhiSmooth, hPhiRange, hPhiLeft, hPhiRight,
    hPhiStrict, hPhiZero, _, _, _, hTail⟩
  rcases hTail with ⟨Ψ, Ψinv, O, V, ζ, hTermSep, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hZetaCompact, hZetaSmooth, hZetaRange, hZetaBridge,
    hZetaSupport, hZetaRegular⟩
  rcases hTermSep with ⟨OA, OB, _, _, hAOA, hBOB, _, hZetaOA, hZetaOB⟩
  let f : ℝ → ℝ := fun t => ζ (sigma t)
  have hfcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    dsimp [f]
    exact hZetaSmooth.continuousOn.comp hPath.1 (by intro t ht; simp)
  have hfrange : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact hZetaRange (sigma t)
  have hf0 : f 0 = 1 := hZetaOA (sigma 0) (hAOA hPath.2.1)
  have hf1 : f 1 = 0 := hZetaOB (sigma 1) (hBOB hPath.2.2)
  obtain ⟨t0, t1, ht0I, ht1I, ht01, hf_t0, hf_t1, hfInterior⟩ :=
    scalarPathCrossingInterval hfcont hfrange hf0 hf1
  let chartCoord : ℝ → ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun t => WithLp.ofLp (P.symm (sigma t - z))
  have hCoordCont : ContinuousOn chartCoord (Set.Icc (0 : ℝ) 1) := by
    have hsub : ContinuousOn (fun t => sigma t - z) (Set.Icc (0 : ℝ) 1) :=
      hPath.1.sub continuousOn_const
    have hP : ContinuousOn P.symm Set.univ := P.symm.continuous.continuousOn
    have hchart : ContinuousOn (fun t => P.symm (sigma t - z))
        (Set.Icc (0 : ℝ) 1) :=
      hP.comp hsub (by intro t ht; exact Set.mem_univ _)
    change ContinuousOn (fun t => WithLp.ofLp (P.symm (sigma t - z))) _
    exact (WithLp.prod_continuous_ofLp 2 ℝ _).continuousOn.comp hchart
      (by intro t ht; exact Set.mem_univ _)
  let sCoord : ℝ → ℝ := fun t => (chartCoord t).1
  let yCoord : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) := fun t => (chartCoord t).2
  have hsCoordCont : ContinuousOn sCoord (Set.Icc (0 : ℝ) 1) := by
    dsimp [sCoord]
    exact continuous_fst.continuousOn.comp hCoordCont (by intro t ht; exact Set.mem_univ _)
  have hyCoordCont : ContinuousOn yCoord (Set.Icc (0 : ℝ) 1) := by
    dsimp [yCoord]
    exact continuous_snd.continuousOn.comp hCoordCont (by intro t ht; exact Set.mem_univ _)
  let gu : ℝ → ℝ := fun t => g (sCoord t)
  let gv : ℝ → ℝ := fun t => G (yCoord t)
  have hgCont : ContinuousOn g Set.univ := hgConv.continuousOn isOpen_univ
  have hGCont : ContinuousOn G Set.univ := hGConv.continuousOn isOpen_univ
  have hguCont : ContinuousOn gu (Set.Icc (0 : ℝ) 1) := by
    dsimp [gu]
    exact hgCont.comp hsCoordCont (by intro t ht; simp)
  have hgvCont : ContinuousOn gv (Set.Icc (0 : ℝ) 1) := by
    dsimp [gv]
    exact hGCont.comp hyCoordCont (by intro t ht; simp)
  have hEqChart : ∀ t, sigma t = z + P (WithLp.toLp 2 (chartCoord t)) := by
    intro t
    calc
      sigma t = z + (sigma t - z) := by abel
      _ = z + P (P.symm (sigma t - z)) := by rw [P.apply_symm_apply]
      _ = z + P (WithLp.toLp 2 (chartCoord t)) := by simp [chartCoord]
  have hfNegCont : ContinuousOn (fun t => -f t) (Set.Icc t0 t1) :=
    hfcont.mono (by
      intro t ht
      exact ⟨ht0I.1.trans ht.1, ht.2.trans ht1I.2⟩) |>.neg
  have hhalfImage : (-1 / 2 : ℝ) ∈ (fun t => -f t) '' Set.Icc t0 t1 := by
    apply intermediate_value_Icc ht01.le hfNegCont
    rw [hf_t0, hf_t1]
    norm_num
  rcases hhalfImage with ⟨tm, htmI, hfmNeg⟩
  have hfm : f tm = 1 / 2 := by linarith
  have htmI01 : tm ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ht0I.1.trans htmI.1, htmI.2.trans ht1I.2⟩
  have htmJ : tm ∈ Set.Ioo t0 t1 := by
    constructor
    · by_contra hnot
      have heq : tm = t0 := le_antisymm (le_of_not_gt hnot) htmI.1
      have hval := congrArg f heq
      rw [hfm, hf_t0] at hval
      norm_num at hval
    · by_contra hnot
      have heq : tm = t1 := le_antisymm htmI.2 (le_of_not_gt hnot)
      have hval := congrArg f heq
      rw [hfm, hf_t1] at hval
      norm_num at hval
  have hgrad : gradient ζ (sigma tm) ≠ 0 := by
    intro hz
    have hdual := congrArg (InnerProductSpace.toDual ℝ (GKEK.Phase d)) hz
    have hfd : fderiv ℝ ζ (sigma tm) = 0 := by simpa using hdual
    exact (hZetaRegular (sigma tm) (by simpa [f] using hfm)) hfd
  have hgradSupport : sigma tm ∈ tsupport (gradient ζ) :=
    subset_tsupport (gradient ζ) (Function.mem_support.mpr hgrad)
  have htmN : sigma tm ∈ N := by
    by_contra hnot
    have hhigh := hZetaSupport ⟨hgradSupport, hnot⟩
    have hlow := hLow tm htmI01
    change Hstar + rtilde / 4 ≤ GKEK.ham U (sigma tm) at hhigh
    linarith [hScale.1]
  have hcoordN : chartCoord tm ∈ I ×ˢ Y := by
    apply (phase_chart_coord_mem_iff z P (I ×ˢ Y) (sigma tm)).1
    simpa [hN] using htmN
  have hsN : (chartCoord tm).1 ∈ I := hcoordN.1
  have hyN : (chartCoord tm).2 ∈ Y := hcoordN.2
  have hphi : phi₀ (chartCoord tm).1 = 1 / 2 := by
    have hhalf : ζ (sigma tm) = 1 / 2 := by simpa [f] using hfm
    rw [hEqChart tm, hZetaBridge _ hsN _ hyN] at hhalf
    exact hhalf
  have hscMinusZero : scMinus < 0 := by
    by_contra hnot
    have hleft := hPhiLeft 0 (le_of_not_gt hnot)
    rw [hPhiZero] at hleft
    norm_num at hleft
  have hzeroScPlus : 0 < scPlus := by
    by_contra hnot
    have hright := hPhiRight 0 (le_of_not_gt hnot)
    rw [hPhiZero] at hright
    norm_num at hright
  have hzeroCentral : (0 : ℝ) ∈ Set.Ioo scMinus scPlus :=
    ⟨hscMinusZero, hzeroScPlus⟩
  have hsCentral : (chartCoord tm).1 ∈ Set.Ioo scMinus scPlus := by
    constructor
    · by_contra hnot
      have hleft := hPhiLeft (chartCoord tm).1 (le_of_not_gt hnot)
      rw [hphi] at hleft
      norm_num at hleft
    · by_contra hnot
      have hright := hPhiRight (chartCoord tm).1 (le_of_not_gt hnot)
      rw [hphi] at hright
      norm_num at hright
  have hsZero : (chartCoord tm).1 = 0 := by
    by_contra hnot
    rcases lt_or_gt_of_ne hnot with hsneg | hspos
    · have hstrict := hPhiStrict hsCentral hzeroCentral hsneg
      rw [hphi, hPhiZero] at hstrict
      exact (lt_irrefl _ hstrict)
    · have hstrict := hPhiStrict hzeroCentral hsCentral hspos
      rw [hphi, hPhiZero] at hstrict
      exact (lt_irrefl _ hstrict)
  have htmCentralCoord : chartCoord tm ∈ {s | g s < rtilde / 8} ×ˢ Y := by
    refine ⟨?_, hyN⟩
    change g (chartCoord tm).1 < rtilde / 8
    rw [hsZero, hgZero]
    exact by linarith [hScale.1]
  have htmCentral : sigma tm ∈ (fun c => z + P c) ''
      (WithLp.toLp 2 '' ({s | g s < rtilde / 8} ×ˢ Y)) := by
    apply (phase_chart_coord_mem_iff z P _ (sigma tm)).2
    simpa [chartCoord] using htmCentralCoord
  let J : Set ℝ := Set.Ioo t0 t1
  have hJsubsetIcc : J ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht0I.1.trans ht.1.le, ht.2.le.trans ht1I.2⟩
  let uJ : J → ℝ := fun t => gu t
  let vJ : J → ℝ := fun t => gv t
  have huJ : Continuous uJ := by
    change Continuous (J.domRestrict gu)
    exact (hguCont.mono hJsubsetIcc).domRestrict
  have hvJ : Continuous vJ := by
    change Continuous (J.domRestrict gv)
    exact (hgvCont.mono hJsubsetIcc).domRestrict
  let E : Set J := {t | uJ t < rtilde / 8 ∧ vJ t < rtilde}
  have hEopen : IsOpen E := by
    change IsOpen (uJ ⁻¹' Set.Iio (rtilde / 8) ∩ vJ ⁻¹' Set.Iio rtilde)
    exact (isOpen_Iio.preimage huJ).inter (isOpen_Iio.preimage hvJ)
  let C : Set J := {t | uJ t ≤ rtilde / 8 ∧ vJ t ≤ rtilde}
  have hCclosed : IsClosed C := by
    change IsClosed (uJ ⁻¹' Set.Iic (rtilde / 8) ∩ vJ ⁻¹' Set.Iic rtilde)
    exact (isClosed_Iic.preimage huJ).inter (isClosed_Iic.preimage hvJ)
  have hEsubC : E ⊆ C := by
    intro t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hclosureC : closure E ⊆ C := closure_minimal hEsubC hCclosed
  have hEclosed : IsClosed E := isClosed_of_closure_subset (by
    intro t ht
    rcases hclosureC ht with ⟨huBound, hvBound⟩
    let s := sCoord t.1
    let y := yCoord t.1
    have hguBound : gu t.1 ≤ rtilde / 8 := by simpa [uJ] using huBound
    have hgvBound : gv t.1 ≤ rtilde := by simpa [vJ] using hvBound
    have hlow : GKEK.ham U (sigma t.1) < Hstar + rtilde / 4 :=
      hLow t.1 (hJsubsetIcc t.2)
    by_cases hgvlt : gv t.1 < rtilde
    · by_cases hgult : gu t.1 < rtilde / 8
      · exact ⟨hgult, hgvlt⟩
      · have hgueq : gu t.1 = rtilde / 8 :=
          le_antisymm hguBound (le_of_not_gt hgult)
        have hgs : g s = rtilde / 8 := by simpa [s, gu] using hgueq
        have hGy : G y < rtilde := by simpa [y, gv] using hgvlt
        have hY : y ∈ Y := by rw [hYcut]; exact hGy
        have hI : s ∈ I := by
          rw [hIcut]
          change g s < 4 * rtilde
          rw [hgs]
          nlinarith [hScale.1]
        have hphi : f t.1 = phi₀ s := by
          dsimp [f]
          rw [hEqChart t.1]
          exact hZetaBridge s hI y hY
        have hsnot : s ∉ Set.Ioo scMinus scPlus := by
          intro hs
          have hs' : s ∈ {a | g a < rtilde / 8} := by rw [hScCut]; exact hs
          change g s < rtilde / 8 at hs'
          rw [hgs] at hs'
          norm_num at hs'
        have hstail : s ≤ scMinus ∨ scPlus ≤ s := by
          by_contra h
          push Not at h
          exact hsnot ⟨h.1, h.2⟩
        have hfval := hfInterior t.1 t.2
        rcases hstail with hleft | hright
        · have hleftval := hPhiLeft s hleft
          rw [hphi, hleftval] at hfval
          norm_num at hfval
        · have hrightval := hPhiRight s hright
          rw [hphi, hrightval] at hfval
          norm_num at hfval
    · have hGyeq : gv t.1 = rtilde := le_antisymm hgvBound (le_of_not_gt hgvlt)
      have hgap := hLateral s y (by simpa [s, gu] using hguBound)
        (by simpa [y, gv] using hGyeq)
      have hlow' : GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) <
          Hstar + rtilde / 4 := by
        rw [← hEqChart t.1]
        simpa [s, y, sCoord, yCoord, chartCoord] using hlow
      linarith [hScale.1]
    )
  have htmE : (⟨tm, htmJ⟩ : J) ∈ E := by
    change gu tm < rtilde / 8 ∧ gv tm < rtilde
    constructor
    · simpa [gu, sCoord, chartCoord] using htmCentralCoord.1
    · have hy : (chartCoord tm).2 ∈ Y := htmCentralCoord.2
      rw [hYcut] at hy
      simpa [gv, yCoord, chartCoord] using hy
  have hJpre : IsPreconnected J := by
    simpa [J] using (isPreconnected_Ioo : IsPreconnected (Set.Ioo t0 t1))
  have hJPreSpace : PreconnectedSpace J :=
    isPreconnected_iff_preconnectedSpace.mp hJpre
  have hEall : E = Set.univ := by
    rcases (@isClopen_iff J _ hJPreSpace E).mp ⟨hEclosed, hEopen⟩ with hEmpty | hUniv
    · exact False.elim (by simp [hEmpty] at htmE)
    · exact hUniv
  have hCentralAll : ∀ t ∈ Set.Ioo t0 t1,
      sigma t ∈ (fun c => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < rtilde / 8} ×ˢ Y)) := by
    intro t ht
    have htE : (⟨t, ht⟩ : J) ∈ E := by simp [hEall]
    have hcoord : chartCoord t ∈ {s | g s < rtilde / 8} ×ˢ Y := by
      constructor
      · change g (chartCoord t).1 < rtilde / 8
        simpa [gu, sCoord] using htE.1
      · have hy : yCoord t ∈ Y := by
          rw [hYcut]
          change G (yCoord t) < rtilde
          simpa [gv] using htE.2
        exact hy
    apply (phase_chart_coord_mem_iff z P _ (sigma t)).2
    simpa [chartCoord] using hcoord
  have htransverseLt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      gu t ≤ rtilde / 8 → gv t ≤ rtilde → gv t < rtilde := by
    intro t ht hgu hgv
    by_contra hnot
    have hGyeq : gv t = rtilde := le_antisymm hgv (le_of_not_gt hnot)
    have hgap := hLateral (sCoord t) (yCoord t)
      (by simpa [gu] using hgu) (by simpa [gv] using hGyeq)
    have hlow := hLow t ht
    rw [hEqChart t] at hlow
    have hlow' : GKEK.ham U (z + P (WithLp.toLp 2 (sCoord t, yCoord t))) <
        Hstar + rtilde / 4 := by
      simpa [sCoord, yCoord] using hlow
    nlinarith [hgap, hlow', hScale.1]
  let Cglobal : Set ℝ :=
    (Set.Icc (0 : ℝ) 1 ∩ gu ⁻¹' Set.Iic (rtilde / 8)) ∩
      (Set.Icc (0 : ℝ) 1 ∩ gv ⁻¹' Set.Iic rtilde)
  have hCglobalClosed : IsClosed Cglobal := by
    have hguClosed := hguCont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := rtilde / 8))
    have hgvClosed := hgvCont.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := rtilde))
    exact hguClosed.inter hgvClosed
  have hJsubsetCglobal : J ⊆ Cglobal := by
    intro t ht
    have hcent := hCentralAll t ht
    have hcoord : chartCoord t ∈ {s | g s < rtilde / 8} ×ˢ Y := by
      apply (phase_chart_coord_mem_iff z P _ (sigma t)).1
      simpa [chartCoord] using hcent
    have hguLt : gu t < rtilde / 8 := by
      simpa [gu, sCoord, chartCoord] using hcoord.1
    have hgvLt : gv t < rtilde := by
      simpa [gv, yCoord, chartCoord, hYcut] using hcoord.2
    exact ⟨⟨hJsubsetIcc ht, hguLt.le⟩, ⟨hJsubsetIcc ht, hgvLt.le⟩⟩
  have hJclosure : closure J = Set.Icc t0 t1 := by
    dsimp [J]
    exact closure_Ioo ht01.ne
  have ht0Closure : t0 ∈ closure J := by
    rw [hJclosure]
    exact ⟨le_rfl, ht01.le⟩
  have ht1Closure : t1 ∈ closure J := by
    rw [hJclosure]
    exact ⟨ht01.le, le_rfl⟩
  have hT0bounds : t0 ∈ Cglobal := closure_minimal hJsubsetCglobal hCglobalClosed ht0Closure
  have hT1bounds : t1 ∈ Cglobal := closure_minimal hJsubsetCglobal hCglobalClosed ht1Closure
  rcases hT0bounds with ⟨⟨_, hguT0⟩, ⟨_, hgvT0⟩⟩
  rcases hT1bounds with ⟨⟨_, hguT1⟩, ⟨_, hgvT1⟩⟩
  have hScLeftClosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ sCoord ⁻¹' Set.Ici scMinus) :=
    hsCoordCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hScRightClosed : IsClosed (Set.Icc (0 : ℝ) 1 ∩ sCoord ⁻¹' Set.Iic scPlus) :=
    hsCoordCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hJleft : J ⊆ Set.Icc (0 : ℝ) 1 ∩ sCoord ⁻¹' Set.Ici scMinus := by
    intro t ht
    have hcent := hCentralAll t ht
    have hcoord : chartCoord t ∈ {s | g s < rtilde / 8} ×ˢ Y := by
      apply (phase_chart_coord_mem_iff z P _ (sigma t)).1
      simpa [chartCoord] using hcent
    have hsIoo : sCoord t ∈ Set.Ioo scMinus scPlus := by
      rw [← hScCut]
      simpa [sCoord, chartCoord] using hcoord.1
    exact ⟨hJsubsetIcc ht, hsIoo.1.le⟩
  have hJright : J ⊆ Set.Icc (0 : ℝ) 1 ∩ sCoord ⁻¹' Set.Iic scPlus := by
    intro t ht
    have hcent := hCentralAll t ht
    have hcoord : chartCoord t ∈ {s | g s < rtilde / 8} ×ˢ Y := by
      apply (phase_chart_coord_mem_iff z P _ (sigma t)).1
      simpa [chartCoord] using hcent
    have hsIoo : sCoord t ∈ Set.Ioo scMinus scPlus := by
      rw [← hScCut]
      simpa [sCoord, chartCoord] using hcoord.1
    exact ⟨hJsubsetIcc ht, hsIoo.2.le⟩
  have hScLeftClosure := closure_minimal hJleft hScLeftClosed
  have hScRightClosure := closure_minimal hJright hScRightClosed
  have hscT0Lower : scMinus ≤ sCoord t0 := (hScLeftClosure ht0Closure).2
  have hscT1Upper : sCoord t1 ≤ scPlus := (hScRightClosure ht1Closure).2
  have hgvT0 : gv t0 < rtilde := htransverseLt t0 ht0I hguT0 hgvT0
  have hgvT1 : gv t1 < rtilde := htransverseLt t1 ht1I hguT1 hgvT1
  have hyT0 : yCoord t0 ∈ Y := by rw [hYcut]; exact hgvT0
  have hyT1 : yCoord t1 ∈ Y := by rw [hYcut]; exact hgvT1
  have hsIT0 : sCoord t0 ∈ I := by
    rw [hIcut]
    change g (sCoord t0) < 4 * rtilde
    have hbound : g (sCoord t0) ≤ rtilde / 8 := by simpa [gu] using hguT0
    nlinarith [hScale.1]
  have hsIT1 : sCoord t1 ∈ I := by
    rw [hIcut]
    change g (sCoord t1) < 4 * rtilde
    have hbound : g (sCoord t1) ≤ rtilde / 8 := by simpa [gu] using hguT1
    nlinarith [hScale.1]
  have hphiT0 : phi₀ (sCoord t0) = 1 := by
    have hzeta : ζ (sigma t0) = 1 := by simpa [f] using hf_t0
    rw [hEqChart t0, hZetaBridge (sCoord t0) hsIT0 (yCoord t0) hyT0] at hzeta
    exact hzeta
  have hphiT1 : phi₀ (sCoord t1) = 0 := by
    have hzeta : ζ (sigma t1) = 0 := by simpa [f] using hf_t1
    rw [hEqChart t1, hZetaBridge (sCoord t1) hsIT1 (yCoord t1) hyT1] at hzeta
    exact hzeta
  have hphiOneLeft : ∀ s, phi₀ s = 1 → s ≤ scMinus := by
    intro s hs
    by_contra hnot
    have hsm : scMinus < s := lt_of_not_ge hnot
    rcases lt_or_ge s scPlus with hslt | hsright
    · let m := (scMinus + s) / 2
      have hm : m ∈ Set.Ioo scMinus scPlus := by
        constructor <;> dsimp [m] <;> linarith
      have hms : m < s := by dsimp [m]; linarith
      have hanti := hPhiStrict hm ⟨hsm, hslt⟩ hms
      have hupper := (hPhiRange m).2
      linarith
    · have hright := hPhiRight s hsright
      linarith
  have hphiZeroRight : ∀ s, phi₀ s = 0 → scPlus ≤ s := by
    intro s hs
    by_contra hnot
    have hslt : s < scPlus := lt_of_not_ge hnot
    by_cases hsleft : s ≤ scMinus
    · have hleft := hPhiLeft s hsleft
      linarith
    · have hsm : scMinus < s := lt_of_not_ge hsleft
      let m := (s + scPlus) / 2
      have hm : m ∈ Set.Ioo scMinus scPlus := by
        constructor <;> dsimp [m] <;> linarith
      have hsm' : s < m := by dsimp [m]; linarith
      have hanti := hPhiStrict ⟨hsm, hslt⟩ hm hsm'
      have hlower := (hPhiRange m).1
      linarith
  have hscT0Upper : sCoord t0 ≤ scMinus := hphiOneLeft _ hphiT0
  have hscT1Lower : scPlus ≤ sCoord t1 := hphiZeroRight _ hphiT1
  have hscT0 : sCoord t0 = scMinus := le_antisymm hscT0Upper hscT0Lower
  have hscT1 : sCoord t1 = scPlus := le_antisymm hscT1Upper hscT1Lower
  have hfaceT0Coord : chartCoord t0 ∈ {scMinus} ×ˢ closure Y := by
    change (chartCoord t0).1 = scMinus ∧ (chartCoord t0).2 ∈ closure Y
    exact ⟨hscT0, subset_closure hyT0⟩
  have hfaceT1Coord : chartCoord t1 ∈ {scPlus} ×ˢ closure Y := by
    change (chartCoord t1).1 = scPlus ∧ (chartCoord t1).2 ∈ closure Y
    exact ⟨hscT1, subset_closure hyT1⟩
  have hfaceT0 : sigma t0 ∈ (fun c => z + P c) ''
      (WithLp.toLp 2 '' ({scMinus} ×ˢ closure Y)) := by
    apply (phase_chart_coord_mem_iff z P _ (sigma t0)).2
    change chartCoord t0 ∈ {scMinus} ×ˢ closure Y
    exact hfaceT0Coord
  have hfaceT1 : sigma t1 ∈ (fun c => z + P c) ''
      (WithLp.toLp 2 '' ({scPlus} ×ˢ closure Y)) := by
    apply (phase_chart_coord_mem_iff z P _ (sigma t1)).2
    change chartCoord t1 ∈ {scPlus} ×ˢ closure Y
    exact hfaceT1Coord
  refine ⟨t0, t1, ht0I, ht1I, ht01, hfaceT0, hfaceT1, ?_⟩
  exact hCentralAll

end GKEK.Internal.Diffusive

end
