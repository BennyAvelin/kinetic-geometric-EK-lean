/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence.SpacetimeMollifiedGradient
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-! # Convergence on the compact slab for the local chain rule -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainENNRealTendsto {δ : ℕ → {s : ℝ // 0 < s}}
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (F : {s : ℝ // 0 < s} → ℝ≥0∞)
    (hsmall : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ → F s < ENNReal.ofReal η) :
    Tendsto (fun n => F (δ n)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact False.elim (not_lt_of_ge bot_le ha)
  · intro a ha
    by_cases htop : a = (∞ : ℝ≥0∞)
    · obtain ⟨δ₀, hδ₀, hF⟩ := hsmall 1 (by norm_num)
      have hev : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδ.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hev] with n hn
      have hlt := hF (δ n) hn
      rw [htop]
      exact lt_top_iff_ne_top.mpr (ne_top_of_lt hlt)
    · have hreal : 0 < a.toReal := ENNReal.toReal_pos ha.ne' htop
      let η : ℝ := a.toReal / 2
      have hη : 0 < η := by dsimp [η]; positivity
      have hηa : ENNReal.ofReal η < a := by
        rw [ENNReal.ofReal_lt_iff_lt_toReal hη.le htop]
        dsimp [η]
        linarith
      obtain ⟨δ₀, hδ₀, hF⟩ := hsmall η hη
      have hev : ∀ᶠ n in atTop, (δ n).1 < δ₀ :=
        hδ.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hev] with n hn
      exact (hF (δ n) hn).trans hηa

private theorem lionsLocalChainGibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ (volume : Measure (Phase d)) := by
  have hρ : ∀ x : Phase d, GKEK.gibbsDensity U ε x ≤ 1 := by
    intro x
    rw [GKEK.gibbsDensity]
    have hham : 0 ≤ GKEK.ham U x := by
      simp only [GKEK.ham]
      exact add_nonneg (hU0 x.q) (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
  calc
    GKEK.gibbs U ε = volume.withDensity
        (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
      rfl
    _ ≤ volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply MeasureTheory.withDensity_mono
      exact ae_of_all _ (fun x => ENNReal.ofReal_le_one.mpr (hρ x))
    _ = volume := by simp

set_option linter.style.haveILetI false in
private theorem lionsLocalChainVecMollifyAEM {d : ℕ}
    (T : ℝ) (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (K : Set (Phase d)) :
    AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, phaseMollifier φ δ y • G (z.1, z.2-y) ∂(volume : Measure (Phase d)))
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  letI instCauchySlabLimitsPhaseNegInvariant :
      Measure.IsNegInvariant (volume : Measure (Phase d)) := by
    refine ⟨?_⟩
    change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
    have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
      (r := -1) (by norm_num)
    have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
      funext x
      simp
    rw [← hfun, hmap]
    simp
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := volume.restrict K
  let μ : Measure (ℝ × Phase d) := μt.prod μK
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hGAEM : AEStronglyMeasurable G (μt.prod (volume : Measure (Phase d))) := by
    rw [hmeasure]
    exact hG.2.1
  have hsub : QuasiMeasurePreserving
      (fun xy : Phase d × Phase d => xy.1-xy.2)
      (μK.prod (volume : Measure (Phase d))) (volume : Measure (Phase d)) := by
    apply (quasiMeasurePreserving_sub_of_right_invariant
      (μ := (volume : Measure (Phase d))) (ν := (volume : Measure (Phase d)))).mono_left
    have hle : μK.prod (volume : Measure (Phase d)) ≤
        (volume : Measure (Phase d)).prod volume :=
      Measure.prod_mono Measure.restrict_le_self le_rfl
    exact Measure.absolutelyContinuous_of_le hle
  have hmap : QuasiMeasurePreserving
      (Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1-xy.2))
      (μt.prod (μK.prod (volume : Measure (Phase d))))
      (μt.prod (volume : Measure (Phase d))) :=
    (QuasiMeasurePreserving.id μt).prodMap hsub
  have hassoc : QuasiMeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ
        ℝ × (Phase d × Phase d))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (μK.prod (volume : Measure (Phase d)))) :=
    (measurePreserving_prodAssoc μt μK (volume : Measure (Phase d))).quasiMeasurePreserving
  have hpull : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d))) := by
    have hcomp := hmap.comp hassoc
    change QuasiMeasurePreserving
      ((Prod.map (id : ℝ → ℝ) (fun xy : Phase d × Phase d => xy.1-xy.2)) ∘
        MeasurableEquiv.prodAssoc)
      ((μt.prod μK).prod (volume : Measure (Phase d)))
      (μt.prod (volume : Measure (Phase d)))
    exact hcomp
  have hkcont : Continuous (phaseMollifier φ δ) := by
    exact (GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
  have hkAEM : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => phaseMollifier φ δ z.2)
      ((μt.prod μK).prod (volume : Measure (Phase d))) :=
    (hkcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hGpull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => G (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) :=
    hGAEM.comp_quasiMeasurePreserving hpull
  have hint : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d =>
        phaseMollifier φ δ z.2 • G (z.1.1, z.1.2-z.2))
      ((μt.prod μK).prod (volume : Measure (Phase d))) := hkAEM.smul hGpull
  change AEStronglyMeasurable
    (fun z : ℝ × Phase d =>
      ∫ y, phaseMollifier φ δ y • G (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ
  exact hint.integral_prod_right'

private theorem lionsLocalChainGradPEqOfSliceEq {d : ℕ}
    (v w : ℝ × Phase d → ℝ) (t : ℝ)
    (h : ∀ x, v (t, x) = w (t, x)) (x : Phase d) :
    GKEK.gradP v (t, x) = GKEK.gradP w (t, x) := by
  unfold GKEK.gradP
  congr 1
  funext p
  exact h (Phase.mk x.q p)

private theorem lionsLocalChainLpNormSubLe {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) :
    eLpNorm (fun x => f x-g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
  calc
    eLpNorm (fun x => f x-g x) 2 μ = eLpNorm (fun x => f x + -g x) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [] with x
      ring
    _ ≤ eLpNorm f 2 μ + eLpNorm (fun x => -g x) 2 μ :=
      eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
    _ = eLpNorm f 2 μ + eLpNorm g 2 μ := by
      congr 1
      exact eLpNorm_neg g 2 μ

set_option linter.style.haveILetI false in
/-- The three mollification limits needed for the local chain rule hold on each compact slab under
the Gibbs measure (a step in the proof of the localized initial-value chain rule). -/
theorem lionsLocalChainSlabLimits {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {s : ℝ // 0 < s})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (K : Set (Phase d)) (hK : IsCompact K)
    (v : ℕ → ℝ × Phase d → ℝ)
    (hSlice : ∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
      v n (t, x) = spacetimePhaseMollify φ (δ n) (Function.uncurry u) t x) :
    let μ := (volume.restrict (Ioo 0 T)).prod ((GKEK.gibbs U ε).restrict K)
    let b : ℕ → ℝ × Phase d → ℝ := fun n z =>
      spacetimePhaseMollify φ (δ n) r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
    Tendsto (fun n => eLpNorm (v n - Function.uncurry u) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (GKEK.gradP (v n) - G) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (b n - r) 2 μ) atTop (𝓝 0) := by
  let K₁ : Set (Phase d) := Metric.cthickening 1 K
  have hK₁ : IsCompact K₁ := by
    change IsCompact (Metric.cthickening 1 K)
    exact hK.cthickening
  have hKsub : K ⊆ interior K₁ := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x, hx, ?_⟩
    norm_num [K₁]
  have hKsub' : K ⊆ K₁ := Metric.self_subset_cthickening K
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  let μLeb : Measure (ℝ × Phase d) := μt.prod (volume.restrict K₁)
  let μ : Measure (ℝ × Phase d) := μt.prod μK
  have hspace : μK ≤ volume.restrict K₁ := by
    calc
      μK ≤ (volume : Measure (Phase d)).restrict K :=
        Measure.restrict_mono_measure (lionsLocalChainGibbsLeVolume U ε hε hU0) K
      _ ≤ volume.restrict K₁ := Measure.restrict_mono_set volume hKsub'
  have hμLeb : μ ≤ μLeb := by
    dsimp [μ, μLeb, μt]
    exact Measure.prod_mono le_rfl hspace
  have hsmall : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ s (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) 2 μLeb < ENNReal.ofReal η ∧
        eLpNorm (fun z => ‖GKEK.gradP
          (fun y => spacetimePhaseMollify φ s (Function.uncurry u) y.1 y.2) z - G z‖)
          2 μLeb < ENNReal.ofReal η ∧
        eLpNorm (fun z => spacetimePhaseMollify φ s r z.1 z.2 - r z) 2 μLeb <
          ENNReal.ofReal η ∧
        eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ s z.1 z.2) 2 μLeb <
          ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, hlim⟩ := GKEK.Internal.Cauchy.lionsFullSlabConvergence
      U γ ε T hγ hε hT hLip u r G hgraph hG hr φ hφ K K₁ hK hK₁ hKsub η hη
    refine ⟨δ₀, hδ₀, ?_⟩
    intro s hs
    obtain ⟨hU, hG, hR, hC, _hF⟩ := hlim s hs
    exact ⟨hU, hG, hR, hC⟩
  have hsmallU : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ s (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) 2 μLeb < ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, h⟩ := hsmall η hη
    exact ⟨δ₀, hδ₀, fun s hs => (h s hs).1⟩
  have hsmallG : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ →
        eLpNorm (fun z => ‖GKEK.gradP
          (fun y => spacetimePhaseMollify φ s (Function.uncurry u) y.1 y.2) z - G z‖)
          2 μLeb < ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, h⟩ := hsmall η hη
    exact ⟨δ₀, hδ₀, fun s hs => (h s hs).2.1⟩
  have hsmallR : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ →
        eLpNorm (fun z => spacetimePhaseMollify φ s r z.1 z.2 - r z) 2 μLeb <
          ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, h⟩ := hsmall η hη
    exact ⟨δ₀, hδ₀, fun s hs => (h s hs).2.2.1⟩
  have hsmallC : ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ s : {s : ℝ // 0 < s}, s.1 < δ₀ →
        eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ s z.1 z.2) 2 μLeb <
          ENNReal.ofReal η := by
    intro η hη
    obtain ⟨δ₀, hδ₀, h⟩ := hsmall η hη
    exact ⟨δ₀, hδ₀, fun s hs => (h s hs).2.2.2⟩
  have hULeb : Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2 -
        Function.uncurry u z) 2 μLeb) atTop (𝓝 0) :=
    lionsLocalChainENNRealTendsto hδ _ hsmallU
  have hGLeb : Tendsto (fun n => eLpNorm (fun z => ‖GKEK.gradP
      (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖)
      2 μLeb) atTop (𝓝 0) := lionsLocalChainENNRealTendsto hδ _ hsmallG
  have hRLeb : Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z) 2 μLeb)
      atTop (𝓝 0) := lionsLocalChainENNRealTendsto hδ _ hsmallR
  have hCLeb : Tendsto (fun n => eLpNorm
      (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) 2 μLeb)
      atTop (𝓝 0) := lionsLocalChainENNRealTendsto hδ _ hsmallC
  have hSliceAllLeb (n : ℕ) : ∀ᵐ z ∂μLeb, ∀ x,
      v n (z.1,x) = spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 x := by
    exact (Measure.quasiMeasurePreserving_fst
      (μ := μt) (ν := volume.restrict K₁)).ae (hSlice n)
  have hSliceLeb (n : ℕ) :
      (fun z => v n z) =ᵐ[μLeb]
        (fun z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2) := by
    have hgood := hSliceAllLeb n
    filter_upwards [hgood] with z hz
    exact hz z.2
  have hSliceμ (n : ℕ) := ae_mono hμLeb (hSliceLeb n)
  have hUae (n : ℕ) :
      (fun z => v n z - Function.uncurry u z) =ᵐ[μ]
        (fun z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2 -
          Function.uncurry u z) := by
    filter_upwards [hSliceμ n] with z hz
    rw [hz]
  have hUbound : ∀ n, eLpNorm (v n - Function.uncurry u) 2 μ ≤
      eLpNorm (fun z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2 -
        Function.uncurry u z) 2 μLeb := by
    intro n
    change eLpNorm (fun z => v n z - Function.uncurry u z) 2 μ ≤ _
    rw [eLpNorm_congr_ae (hUae n)]
    exact eLpNorm_mono_measure _ hμLeb
  have hUμ : Tendsto (fun n => eLpNorm (v n - Function.uncurry u) 2 μ)
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hULeb
      (Filter.Eventually.of_forall fun _ => bot_le) (Filter.Eventually.of_forall hUbound)
  have hgradTime := GKEK.Internal.Cauchy.lionsSpacetimePhaseMollifyGradP
    T (Function.uncurry u) G hG φ hφ
  have hgradAllLeb (n : ℕ) : ∀ᵐ z ∂μLeb, ∀ x,
      GKEK.gradP (fun y => spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) y.1 y.2) (z.1,x) =
        ∫ y, phaseMollifier φ (δ n) y • G (z.1,x-y) ∂volume := by
    exact (Measure.quasiMeasurePreserving_fst
      (μ := μt) (ν := volume.restrict K₁)).ae (hgradTime (δ n))
  have hgradLeb (n : ℕ) :
      (fun z => GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z) =ᵐ[μLeb]
      (fun z => ∫ y, phaseMollifier φ (δ n) y • G (z.1,z.2-y) ∂volume) := by
    have hgood := hgradAllLeb n
    filter_upwards [hgood] with z hz
    exact hz z.2
  have hgradvLeb (n : ℕ) :
      GKEK.gradP (v n) =ᵐ[μLeb]
        (fun z => GKEK.gradP
          (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z) := by
    filter_upwards [hSliceAllLeb n] with z hz
    exact (lionsLocalChainGradPEqOfSliceEq (v n)
      (fun z => spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2)
      z.1 (fun x => hz x) z.2)
  have hGAEM : AEStronglyMeasurable G (μt.prod (volume : Measure (Phase d))) := by
    have hmeasure : μt.prod (volume : Measure (Phase d)) =
        (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ Set.univ) := by
      dsimp [μt]
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hmeasure]
    exact hG.2.1
  have hGLebMeas : AEStronglyMeasurable G μLeb := by
    apply hGAEM.mono_measure
    dsimp [μLeb, μt]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hgradMolAEM (n : ℕ) : AEStronglyMeasurable
      (fun z => GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z) μLeb := by
    have hconvAEM := lionsLocalChainVecMollifyAEM T (Function.uncurry u) G hG φ hφ (δ n) K₁
    exact hconvAEM.congr (hgradLeb n).symm
  have hgradMolμ (n : ℕ) : AEStronglyMeasurable
      (fun z => GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z) μ :=
    (hgradMolAEM n).mono_measure hμLeb
  have hGμ : AEStronglyMeasurable G μ := hGLebMeas.mono_measure hμLeb
  have hgradvμ (n : ℕ) : AEStronglyMeasurable (GKEK.gradP (v n)) μ :=
    (hgradMolμ n).congr (ae_mono hμLeb (hgradvLeb n).symm)
  have hgradVecμ (n : ℕ) : AEStronglyMeasurable (GKEK.gradP (v n) - G) μ :=
    (hgradvμ n).sub hGμ
  have hgradNormBound (n : ℕ) : eLpNorm (GKEK.gradP (v n) - G) 2 μ ≤
      eLpNorm (fun z => ‖GKEK.gradP
        (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖)
        2 μLeb := by
    have hnormAE : (fun z => ‖GKEK.gradP (v n) z - G z‖) =ᵐ[μ]
        (fun z => ‖GKEK.gradP
          (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖) := by
      filter_upwards [ae_mono hμLeb (hgradvLeb n)] with z hz
      rw [hz]
    calc
      eLpNorm (GKEK.gradP (v n) - G) 2 μ =
          eLpNorm (fun z => ‖GKEK.gradP (v n) z - G z‖) 2 μ := by
            change eLpNorm (GKEK.gradP (v n) - G) 2 μ =
              eLpNorm (fun z => ‖(GKEK.gradP (v n) - G) z‖) 2 μ
            exact (eLpNorm_norm (GKEK.gradP (v n) - G) (hgradVecμ n)).symm
      _ = eLpNorm (fun z => ‖GKEK.gradP
            (fun y => spacetimePhaseMollify φ (δ n) (Function.uncurry u) y.1 y.2) z - G z‖)
            2 μ := eLpNorm_congr_ae hnormAE
      _ ≤ _ := eLpNorm_mono_measure _ hμLeb
  have hGμ' : Tendsto (fun n => eLpNorm (GKEK.gradP (v n) - G) 2 μ)
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hGLeb
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hgradNormBound)
  have hRμ : Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z) 2 μ)
      atTop (𝓝 0) := by
    have hbound n := eLpNorm_mono_measure (p := (2 : ℝ≥0∞))
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 - r z) hμLeb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRLeb
      (Filter.Eventually.of_forall fun _ => bot_le) (Filter.Eventually.of_forall hbound)
  have hCμ : Tendsto (fun n => eLpNorm
      (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) 2 μ)
      atTop (𝓝 0) := by
    have hbound n := eLpNorm_mono_measure (p := (2 : ℝ≥0∞))
      (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) hμLeb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hCLeb
      (Filter.Eventually.of_forall fun _ => bot_le) (Filter.Eventually.of_forall hbound)
  have hBμ : Tendsto (fun n => eLpNorm
      (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2 - r z) 2 μ)
      atTop (𝓝 0) := by
    have hbound n : eLpNorm
        (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 -
          commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2 - r z) 2 μ ≤
        eLpNorm (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2-r z) 2 μ +
          eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) 2 μ := by
      calc
        _ = eLpNorm (fun z => (spacetimePhaseMollify φ (δ n) r z.1 z.2-r z) -
              commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) 2 μ := by
              apply eLpNorm_congr_ae
              filter_upwards [] with z
              ring
        _ ≤ _ := lionsLocalChainLpNormSubLe μ
          (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2-r z)
          (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2)
    have hupper : Tendsto
        (fun n => eLpNorm (fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2-r z) 2 μ +
          eLpNorm (fun z => commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) 2 μ)
        atTop (𝓝 0) := by
      simpa using hRμ.add hCμ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hupper (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hbound)
  dsimp [μ, μK, μt]
  refine ⟨hUμ, hGμ', ?_⟩
  have hBμ' : Tendsto (fun n => eLpNorm
      ((fun z => spacetimePhaseMollify φ (δ n) r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2) - r) 2 μ)
      atTop (𝓝 0) := by
    apply hBμ.congr'
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  simpa [μ, μK, μt] using hBμ'

end GKEK.Internal.Cauchy

end
