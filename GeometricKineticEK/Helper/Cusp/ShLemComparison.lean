/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux
public import GeometricKineticEK.Helper.Cusp.ShLemComparisonZeroExtension

/-! # Weak comparison on positive-momentum slabs -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cusp

private theorem cuspWeakComparisonLongitudinalOpenMap {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    IsOpenMap (fun x : Phase d => (WithLp.ofLp (Ψ x.q)).1) := by
  have hchart : IsOpenMap (fun c : Chart (d - 1) => (WithLp.ofLp c).1) := by
    change IsOpenMap ((fun c : ℝ × EuclideanSpace ℝ (Fin (d - 1)) => c.1) ∘
      (WithLp.ofLp : Chart (d - 1) → ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 ℝ (EuclideanSpace ℝ (Fin (d - 1)))).isOpenMap
  have hposition : IsOpenMap (fun q : Pos d => (WithLp.ofLp (Ψ q)).1) := by
    change IsOpenMap ((fun c : Chart (d - 1) => (WithLp.ofLp c).1) ∘ Ψ)
    exact hchart.comp Ψ.toHomeomorph.isOpenMap
  have hphase : IsOpenMap (Phase.q (d := d)) := by
    change IsOpenMap ((fun p : Pos d × Pos d => p.1) ∘
      (WithLp.ofLp : Phase d → Pos d × Pos d))
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  change IsOpenMap ((fun q : Pos d => (WithLp.ofLp (Ψ q)).1) ∘ Phase.q)
  exact hposition.comp hphase

private theorem cuspWeakComparisonAboveLowerFace {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (Ω : Set (Phase d)) (hΩ : IsOpen Ω)
    (ζ : ℝ)
    (hslab : ∀ x ∈ closure Ω,
      ζ ≤ (WithLp.ofLp (Ψ x.q)).1) :
    ∀ x ∈ Ω, ζ < (WithLp.ofLp (Ψ x.q)).1 := by
  let q₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  have hopen : IsOpen (q₁ '' Ω) :=
    cuspWeakComparisonLongitudinalOpenMap Ψ Ω hΩ
  have hsubset : q₁ '' Ω ⊆ Ici ζ := by
    rintro y ⟨x, hx, rfl⟩
    change ζ ≤ (WithLp.ofLp (Ψ x.q)).1
    exact hslab x (subset_closure hx)
  intro x hx
  have himage : q₁ x ∈ q₁ '' Ω := ⟨x, hx, rfl⟩
  by_contra hnot
  have heq : q₁ x = ζ := le_antisymm (le_of_not_gt hnot) (hsubset himage)
  have himageζ : ζ ∈ q₁ '' Ω := by rw [← heq]; exact himage
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ζ himageζ
  let y : ℝ := ζ - r / 2
  have hyball : y ∈ Metric.ball ζ r := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp [y]
    have : 0 < r / 2 := by linarith
    rw [abs_of_neg (by linarith : ζ - r / 2 - ζ < 0)]
    linarith
  obtain ⟨x', hx', hq'⟩ := hball hyball
  have hx'lower := hslab x' (subset_closure hx')
  change ζ ≤ q₁ x' at hx'lower
  rw [hq'] at hx'lower
  dsimp [y] at hx'lower
  linarith

private theorem cuspWeakComparisonSliceFluxPos {d : ℕ}
    (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (ε ζ s : ℝ) (hs : ζ < s)
    (u : Phase d → ℝ)
    (hcont : ContinuousOn u {x | ζ < (WithLp.ofLp (Ψ x.q)).1})
    (hbounded : ∀ x, 0 ≤ u x)
    (hpositive : ∀ x,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 ≤ 0 → u x = 0)
    (hcommon : ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi ζ →
      ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
        EuclideanSpace ℝ (Fin (d - 1))),
        IsCompact K ∧ ∀ x,
          (WithLp.ofLp (Ψ x.q)).1 ∈ I →
          ((WithLp.ofLp (Ψ x.q)).2,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
            (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) ∉ K → u x = 0)
    (A : ℝ → ℝ)
    (hA : ∀ t, ζ < t → A t =
      ∫ y, (∫ p₁, (∫ p', p₁ * u (cuspChartPhase Ψ t y p₁ p') *
        GKEK.gibbsDensity U ε (cuspChartPhase Ψ t y p₁ p') ∂volume)
        ∂volume) ∂volume)
    (x : Phase d) (hxq : (WithLp.ofLp (Ψ x.q)).1 = s)
    (hxp : 0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    (hxu : 0 < u x) :
    0 < A s := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let T := E × (ℝ × E)
  let χ : T → Phase d := fun w => cuspChartPhase Ψ s w.1 w.2.1 w.2.2
  let g : T → ℝ := fun w => w.2.1 * u (χ w) * GKEK.gibbsDensity U ε (χ w)
  have hχcont : Continuous χ := by
    change Continuous (WithLp.toLp 2 ∘ fun w : T =>
      (Ψ.symm (WithLp.toLp 2 (s, w.1)),
        Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (w.2.1, w.2.2))))
    have hto : Continuous (WithLp.toLp 2 : Pos d × Pos d → Phase d) :=
      WithLp.prod_continuous_toLp (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d)
    have htoChart : Continuous (WithLp.toLp 2 : ℝ × E → Chart (d - 1)) :=
      WithLp.prod_continuous_toLp (p := (2 : ℝ≥0∞)) (α := ℝ) (β := E)
    have hq : Continuous (fun w : T => Ψ.symm (WithLp.toLp 2 (s, w.1))) :=
      Ψ.symm.continuous.comp (htoChart.comp (continuous_const.prodMk continuous_fst))
    have hp : Continuous (fun w : T =>
        Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (w.2.1, w.2.2))) :=
      Ψ.linearIsometryEquiv.symm.continuous.comp (htoChart.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))
    exact hto.comp (hq.prodMk hp)
  have hqχ (w : T) : (WithLp.ofLp (Ψ (χ w).q)).1 = s := by
    simp [χ, cuspChartPhase, GKEK.Phase.q, GKEK.Phase.mk]
  have hpχ (w : T) :
      (WithLp.ofLp (Ψ.linearIsometryEquiv (χ w).p)).1 = w.2.1 := by
    simp [χ, cuspChartPhase, GKEK.Phase.p, GKEK.Phase.mk]
  have hucomp : Continuous (fun w : T => u (χ w)) :=
    hcont.comp_continuous hχcont (fun w => by
      change ζ < (WithLp.ofLp (Ψ (χ w).q)).1
      rw [hqχ w]
      exact hs)
  have hq : Continuous (Phase.q (d := d)) := WithLp.continuous_fst 2 _ _
  have hp : Continuous (Phase.p (d := d)) := WithLp.continuous_snd 2 _ _
  have hham : Continuous (fun y : Phase d => U y.q + ‖y.p‖ ^ 2 / 2) := by
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun y => Real.exp (-GKEK.ham U y / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρpos : ∀ y, 0 < GKEK.gibbsDensity U ε y := by
    intro y
    change 0 < Real.exp (-GKEK.ham U y / ε)
    exact Real.exp_pos _
  have hρcomp : Continuous (fun w : T => GKEK.gibbsDensity U ε (χ w)) :=
    hρ.comp hχcont
  have hpcont : Continuous (fun w : T => w.2.1) :=
    continuous_fst.comp continuous_snd
  have hg : Continuous g := by
    dsimp [g]
    exact (hpcont.mul hucomp).mul hρcomp
  have hgNonneg : ∀ w, 0 ≤ g w := by
    intro w
    by_cases hp : w.2.1 ≤ 0
    · have hu0 := hpositive (χ w) (by rw [hpχ w]; exact hp)
      simp [g, hu0]
    · have hp' : 0 < w.2.1 := lt_of_not_ge hp
      exact mul_nonneg (mul_nonneg hp'.le (hbounded (χ w))) (hρpos (χ w)).le
  obtain ⟨K, hK, hKzero⟩ := hcommon {s} isCompact_singleton (by
    intro t ht
    simp only [Set.mem_singleton_iff] at ht
    simpa [ht] using hs)
  have hgZeroOutside : ∀ w, w ∉ K → g w = 0 := by
    intro w hw
    have hq : (WithLp.ofLp (Ψ (χ w).q)).1 ∈ ({s} : Set ℝ) := by
      rw [hqχ w]
      simp
    have hq' (w : T) : (WithLp.ofLp (Ψ (χ w).q)).2 = w.1 := by
      simp [χ, cuspChartPhase, GKEK.Phase.q, GKEK.Phase.mk]
    have hp' (w : T) :
        (WithLp.ofLp (Ψ.linearIsometryEquiv (χ w).p)).2 = w.2.2 := by
      simp [χ, cuspChartPhase, GKEK.Phase.p, GKEK.Phase.mk]
    have htrans :
        ((WithLp.ofLp (Ψ (χ w).q)).2,
          (WithLp.ofLp (Ψ.linearIsometryEquiv (χ w).p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv (χ w).p)).2) ∉ K := by
      rw [hq' w, hpχ w, hp' w]
      exact hw
    change w.2.1 * u (χ w) * GKEK.gibbsDensity U ε (χ w) = 0
    rw [hKzero (χ w) hq htrans]
    ring
  have hts : tsupport g ⊆ K := by
    intro w hw
    by_contra hwK
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hw
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hwK] with w' hw'
    exact hgZeroOutside w' hw'
  have hgCompact : HasCompactSupport g := by
    change IsCompact (tsupport g)
    exact hK.of_isClosed_subset (isClosed_tsupport _) hts
  have hgAt : 0 < g ((WithLp.ofLp (Ψ x.q)).2,
      ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2)) := by
    let w : T := ((WithLp.ofLp (Ψ x.q)).2,
      ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2))
    have hqChart : WithLp.toLp 2 (s, (WithLp.ofLp (Ψ x.q)).2) = Ψ x.q := by
      apply WithLp.ofLp_injective
      change (s, (WithLp.ofLp (Ψ x.q)).2) = WithLp.ofLp (Ψ x.q)
      exact Prod.ext hxq.symm rfl
    have hpChart : WithLp.toLp 2
        ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) = Ψ.linearIsometryEquiv x.p := by
      apply WithLp.ofLp_injective
      change ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) =
        WithLp.ofLp (Ψ.linearIsometryEquiv x.p)
      exact Prod.ext rfl rfl
    have hqBack : Ψ.symm (WithLp.toLp 2 (s, (WithLp.ofLp (Ψ x.q)).2)) = x.q := by
      rw [hqChart]
      simp
    have hpBack : Ψ.linearIsometryEquiv.symm (WithLp.toLp 2
        ((WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2)) = x.p := by
      rw [hpChart]
      simp
    have hχx : χ w = x := by
      change cuspChartPhase Ψ s (WithLp.ofLp (Ψ x.q)).2
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2 = x
      rw [cuspChartPhase, hqBack, hpBack]
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    change 0 < w.2.1 * u (χ w) * GKEK.gibbsDensity U ε (χ w)
    rw [hχx]
    exact mul_pos (mul_pos hxp hxu) (hρpos x)
  have hgInt : Integrable g (volume : Measure T) := hg.integrable_of_hasCompactSupport hgCompact
  have hgProdInt : Integrable g (volume.prod (volume.prod volume)) := by
    change Integrable g (volume : Measure T)
    exact hgInt
  have hsectionCompact (y : E) : HasCompactSupport (fun v : ℝ × E => g (y, v)) := by
    have hKproj : IsCompact (Prod.snd '' K) := hK.image continuous_snd
    have hts' : tsupport (fun v : ℝ × E => g (y, v)) ⊆ Prod.snd '' K := by
      intro v hv
      by_contra hvK
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hv
      filter_upwards [hKproj.isClosed.isOpen_compl.mem_nhds hvK] with v' hv'
      apply hgZeroOutside (y, v')
      intro hyvK
      exact hv' ⟨(y, v'), hyvK, rfl⟩
    change IsCompact (tsupport (fun v : ℝ × E => g (y, v)))
    exact hKproj.of_isClosed_subset (isClosed_tsupport _) hts'
  have hsectionInt (y : E) : Integrable (fun v : ℝ × E => g (y, v)) (volume.prod volume) := by
    have hsecCont : Continuous (fun v : ℝ × E => g (y, v)) := by
      exact hg.comp (continuous_const.prodMk continuous_id)
    have hsecVol : Integrable (fun v : ℝ × E => g (y, v)) volume :=
      hsecCont.integrable_of_hasCompactSupport (hsectionCompact y)
    simpa only [← Measure.volume_eq_prod] using hsecVol
  have hvol : (volume.prod (volume.prod volume) : Measure T) =
      (volume : Measure T) := by
    change ((volume : Measure E).prod (volume : Measure (ℝ × E))) = volume
    exact (Measure.volume_eq_prod E (ℝ × E)).symm
  have houter := integral_prod g hgProdInt
  have hinner (y : E) := integral_prod (fun v : ℝ × E => g (y, v)) (hsectionInt y)
  have hiter : (∫ y, (∫ p₁, (∫ p', g (y, (p₁, p')) ∂volume)
      ∂volume) ∂volume) = ∫ w, g w ∂(volume : Measure T) := by
    calc
      (∫ y, (∫ p₁, (∫ p', g (y, (p₁, p')) ∂volume) ∂volume) ∂volume) =
          ∫ y, ∫ v, g (y, v) ∂volume ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with y
            calc
              (∫ p₁, (∫ p', g (y, (p₁, p')) ∂volume) ∂volume) =
                  ∫ v, g (y, v) ∂(volume.prod volume) := by
                    exact (hinner y).symm
              _ = ∫ v, g (y, v) ∂volume := by
                rw [← Measure.volume_eq_prod]
      _ = ∫ w, g w ∂(volume.prod (volume.prod volume)) := houter.symm
      _ = ∫ w, g w ∂(volume : Measure T) := by
        rw [hvol]
  have hAs := hA s hs
  change A s = ∫ y, (∫ p₁, (∫ p', g (y, (p₁, p')) ∂volume) ∂volume) ∂volume at hAs
  rw [hAs, hiter]
  exact hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgCompact hgNonneg
    (ne_of_gt hgAt)

/-- Lemma (sh:lem:comparison); weak comparison on a compact positive-momentum slab. -/
theorem cuspWeakComparison {d : ℕ} (U : Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (γ ε ζ δ : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hζδ : ζ < δ)
    (Ω V : Set (Phase d)) (hΩ : IsOpen Ω) (hcompact : IsCompact (closure Ω))
    (hV : IsOpen V) (hclosure : closure Ω ⊆ V)
    (hslab : ∀ x ∈ closure Ω,
      ζ ≤ (WithLp.ofLp (Ψ x.q)).1 ∧
        (WithLp.ofLp (Ψ x.q)).1 ≤ δ ∧
        0 < (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1)
    (z f : Phase d → ℝ) (G : Phase d → Pos d)
    (hgrad : GKEK.HasWeakMomentumGradientOn V z G)
    (hcont : ContinuousOn z V)
    (hsource : GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z (-f))
    (hf : GKEK.LocallyMemLpOn volume Ω f)
    (hfnn : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ f x)
    (hboundary : ∀ x ∈ frontier Ω,
      ζ < (WithLp.ofLp (Ψ x.q)).1 → z x ≤ 0) :
    ∀ x ∈ Ω, z x ≤ 0 := by
  let q₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ x.q)).1
  let p₁ : Phase d → ℝ := fun x => (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1
  have hΩabove : ∀ x ∈ Ω, ζ < q₁ x := by
    apply cuspWeakComparisonAboveLowerFace Ψ Ω hΩ ζ
    intro x hx
    exact (hslab x hx).1
  intro x hxΩ
  by_contra hnot
  have hzpos : 0 < z x := lt_of_not_ge hnot
  let k : ℝ := z x / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hzk : k < z x := by dsimp [k]; linarith
  obtain ⟨B, hBcd, hBconv, hBmono, hBkzero, hBkpos,
      u, Q, Gext, huΩ, huOutside, hQΩ, hQOutside, huNN,
      hQloc, hQnn, hGext, hucont, huEq, hcollar, hcommon⟩ :=
    cuspZeroExtension U hUlip Ψ γ ε ζ δ hγ hε hζδ Ω V hΩ hcompact hV
      hclosure hslab z f G hgrad hcont hsource hf hfnn hboundary k hk
  have hzero : ∀ y, q₁ y ≤ ζ → u y = 0 ∧ Q y = 0 := by
    intro y hy
    by_cases hyΩ : y ∈ Ω
    · exact False.elim ((not_lt_of_ge hy) (hΩabove y hyΩ))
    · exact ⟨huOutside y hyΩ, hQOutside y hyΩ⟩
  have hpositive : ∀ y, p₁ y ≤ 0 → u y = 0 ∧ Q y = 0 := by
    intro y hyp
    by_cases hyΩ : y ∈ Ω
    · have hpy := (hslab y (subset_closure hyΩ)).2.2
      exact False.elim ((not_lt_of_ge hyp) hpy)
    · exact ⟨huOutside y hyΩ, hQOutside y hyΩ⟩
  obtain ⟨A, hAcont, hRloc, hAformula, hAweak, hAmono, hAcollar⟩ :=
    cuspPositiveFluxMonotonicity U hUlip γ ε ζ δ hγ hε hζδ Ψ u Q
      (by simpa [q₁] using hzero) hcollar hucont huNN Gext hGext huEq hQloc hQnn
      (by simpa [p₁] using hpositive) hcommon
  let s : ℝ := q₁ x
  have hs : ζ < s := by simpa [s, q₁] using hΩabove x hxΩ
  have hxq : q₁ x = s := rfl
  have hxp : 0 < p₁ x := (hslab x (subset_closure hxΩ)).2.2
  have hxu : 0 < u x := by
    rw [huΩ x hxΩ]
    exact hBkpos (z x) hzk
  have hcommonU : ∀ I : Set ℝ, IsCompact I → I ⊆ Ioi ζ →
      ∃ K : Set (EuclideanSpace ℝ (Fin (d - 1)) × ℝ ×
        EuclideanSpace ℝ (Fin (d - 1))), IsCompact K ∧ ∀ y,
        q₁ y ∈ I →
        ((WithLp.ofLp (Ψ y.q)).2,
          (WithLp.ofLp (Ψ.linearIsometryEquiv y.p)).1,
          (WithLp.ofLp (Ψ.linearIsometryEquiv y.p)).2) ∉ K → u y = 0 := by
    intro I hI hIζ
    obtain ⟨K, hK, hvanish⟩ := hcommon I hI hIζ
    refine ⟨K, hK, ?_⟩
    intro y hyI hyK
    exact (hvanish y (by simpa [q₁] using hyI) hyK).1
  have hAformula' : ∀ t, ζ < t → A t =
      ∫ y, (∫ p₂, (∫ p', p₂ * u (cuspChartPhase Ψ t y p₂ p') *
        GKEK.gibbsDensity U ε (cuspChartPhase Ψ t y p₂ p') ∂volume)
        ∂volume) ∂volume := by
    intro t ht
    simpa [GKEK.gibbsDensity] using hAformula t ht
  have hApos := cuspWeakComparisonSliceFluxPos U hUlip Ψ ε ζ s hs u hucont
    huNN (by simpa [p₁] using fun y hy => (hpositive y hy).1) hcommonU A
    hAformula' x (by simpa [q₁] using hxq) (by simpa [p₁] using hxp) hxu
  obtain ⟨ρ, hρ, hExit, hAexit⟩ := hAcollar
  let t := max (s + 1) (δ - ρ)
  have hst : s < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hζt : ζ < t := lt_trans hs hst
  have hAt : A t = 0 := hAexit t (le_max_right _ _)
  have hAsle : A s ≤ 0 := by
    have hmon := hAmono hs hζt (le_of_lt hst)
    rw [hAt] at hmon
    exact hmon
  linarith

end GKEK.Internal.Cusp

end
