/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqCauchyEnergy
public import GeometricKineticEK.Helper.Assembly.EqEkKilledEvolution

/-! # Cauchy energy with killing -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Assembly

private instance instAssemblyPenaltyKilledGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

/-- A terminal set in equation (eq:ek-penalty-killed-energy) is measurable. -/
theorem penaltyKilledEnergyTerminalMeasurable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (q : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam q B) : MeasurableSet B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq]
  change MeasurableSet {x : GKEK.Phase d |
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2}
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fst (p := (2 : ℝ≥0∞)))
    exact WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)))
    exact WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
  have hleft : Continuous (fun x : GKEK.Phase d => ‖x.q - q‖ ^ 2) :=
    (continuous_norm.comp (hq.sub continuous_const)).pow 2
  have hqsub : Continuous (fun x : GKEK.Phase d => x.q - q) :=
    hq.sub continuous_const
  have hpshear : Continuous (fun x : GKEK.Phase d => θ • (x.q - q)) :=
    (continuous_const : Continuous (fun _ : GKEK.Phase d => θ)).smul hqsub
  have hrightInner : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add hpshear
  have hright : Continuous (fun x : GKEK.Phase d => ‖x.p + θ • (x.q - q)‖ ^ 2) :=
    (continuous_norm.comp hrightInner).pow 2
  exact (isClosed_le (hleft.add hright) continuous_const).measurableSet

private theorem penaltyKilledEnergyDifferentialCongr {d : ℕ}
    (ψ φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hEq : ψ =ᶠ[𝓝 z] φ) :
    GKEK.dT ψ z = GKEK.dT φ z ∧ GKEK.gradQ ψ z = GKEK.gradQ φ z ∧
      GKEK.gradP ψ z = GKEK.gradP φ z ∧ GKEK.lapP ψ z = GKEK.lapP φ z := by
  have ht : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => φ (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    exact hEq.comp_tendsto (by simpa using hc.tendsto)
  have hq : (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => φ (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hc.tendsto
    exact hEq.comp_tendsto hm
  have hp : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      have hmk : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
        apply WithLp.ofLp_injective
        rfl
      simpa [hmk] using hc.tendsto
    exact hEq.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => ψ (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem penaltyKilledEnergy_adjOpCongr {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (ψ φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hEq : ψ =ᶠ[𝓝 z] φ) :
    GKEK.adjOp U γ ε ψ z = GKEK.adjOp U γ ε φ z := by
  have hcongr := penaltyKilledEnergyDifferentialCongr ψ φ z hEq
  unfold GKEK.adjOp
  rw [hcongr.2.1, hcongr.2.2.1, hcongr.2.2.2]

private theorem penaltyKilledEnergy_dT_tsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) : tsupport (GKEK.dT ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := penaltyKilledEnergyDifferentialCongr ψ 0 z hlocal
    have hzero : GKEK.dT (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
      simp [GKEK.dT]
    have hne : GKEK.dT ψ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (hcongr.1.trans hzero)
  · exact isClosed_tsupport (f := ψ)

private theorem penaltyKilledEnergy_adjOp_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × GKEK.Phase d → ℝ) :
    tsupport (GKEK.adjOp U γ ε ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.adjOp U γ ε ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hlocal : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hcongr := penaltyKilledEnergyDifferentialCongr ψ 0 z hlocal
    have hzero : GKEK.adjOp U γ ε (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
      simp [GKEK.adjOp, GKEK.gradQ, GKEK.gradP, GKEK.lapP, gradient]
    have hne : GKEK.adjOp U γ ε ψ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    apply hne
    have hq := hcongr.2.1
    change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q =
      gradient (fun q : GKEK.Pos d => 0) z.2.q at hq
    have hp := hcongr.2.2.1
    change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      gradient (fun p : GKEK.Pos d => 0) z.2.p at hp
    have hlap := hcongr.2.2.2
    change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      Δ (fun p : GKEK.Pos d => (0 : ℝ)) z.2.p at hlap
    have hfun : (0 : ℝ × GKEK.Phase d → ℝ) = fun _ => 0 := by
      funext y
      simp
    calc
      GKEK.adjOp U γ ε ψ z = GKEK.adjOp U γ ε (0 : ℝ × GKEK.Phase d → ℝ) z := by
        unfold GKEK.adjOp GKEK.gradQ GKEK.gradP GKEK.lapP
        rw [hq, hp, hlap]
        simp
      _ = GKEK.adjOp U γ ε (fun _ => (0 : ℝ)) z := by rw [hfun]
      _ = 0 := by simpa using hzero
  · exact isClosed_tsupport (f := ψ)

private theorem penaltyKilledEnergy_cutoff {d : ℕ} (T : ℝ)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (havoid : Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ φ : ℝ × GKEK.Phase d → ℝ,
      GKEK.IsTest φ ∧
      (∀ z, z.1 < T → φ z = ψ z) ∧
      (∀ z, T ≤ z.1 → φ z = 0) ∧
      (∀ z, T ≤ z.1 → φ =ᶠ[𝓝 z] 0) ∧
      tsupport φ ⊆ tsupport ψ := by
  let φ : ℝ × GKEK.Phase d → ℝ := fun z => if z.1 < T then ψ z else 0
  have hzeroAt (x : GKEK.Phase d) : ψ =ᶠ[𝓝 (T, x)] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hz
    exact (Set.disjoint_left.mp havoid hz ⟨rfl, Set.mem_univ _⟩)
  have hcontDiff : ContDiff ℝ ∞ φ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 < T
    · have hopen : {y : ℝ × GKEK.Phase d | y.1 < T} ∈ 𝓝 z :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hz
      have heq : φ =ᶠ[𝓝 z] ψ := by
        filter_upwards [hopen] with y hy
        simp [φ, hy]
      exact hψ.1.contDiffAt.congr_of_eventuallyEq heq
    · have hTz : T ≤ z.1 := le_of_not_gt hz
      by_cases hstrict : T < z.1
      · have hopen : {y : ℝ × GKEK.Phase d | T < y.1} ∈ 𝓝 z :=
          (isOpen_lt continuous_const continuous_fst).mem_nhds hstrict
        have heq : φ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
          filter_upwards [hopen] with y hy
          simp [φ, le_of_lt hy]
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq
      · have hEq : z.1 = T := le_antisymm (le_of_not_gt hstrict) hTz
        rcases z with ⟨t, x⟩
        change t = T at hEq
        subst t
        have heq : φ =ᶠ[𝓝 (T, x)] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
          filter_upwards [hzeroAt x] with y hy
          by_cases hyt : y.1 < T
          · simp [φ, hyt, hy]
          · simp [φ, hyt]
        exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq
  have hsupp : Function.support φ ⊆ tsupport ψ := by
    intro z hz
    by_cases hzt : z.1 < T
    · have hψz : ψ z ≠ 0 := by simpa [φ, hzt, Function.mem_support] using hz
      exact subset_tsupport ψ (Function.mem_support.mpr hψz)
    · simp [φ, hzt, Function.mem_support] at hz
  have htsupp : tsupport φ ⊆ tsupport ψ := by
    change closure (Function.support φ) ⊆ tsupport ψ
    exact closure_minimal hsupp (isClosed_tsupport (f := ψ))
  have hcompact : HasCompactSupport φ :=
    hψ.2.of_isClosed_subset (isClosed_tsupport (f := φ)) htsupp
  have hzeroNear (z : ℝ × GKEK.Phase d) (hz : T ≤ z.1) :
      φ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    by_cases hstrict : T < z.1
    · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hstrict] with y hy
      simp [φ, le_of_lt hy]
    · have hEq : z.1 = T := le_antisymm (le_of_not_gt hstrict) hz
      rcases z with ⟨t, x⟩
      change t = T at hEq
      subst t
      filter_upwards [hzeroAt x] with y hy
      by_cases hyt : y.1 < T
      · simp [φ, hyt, hy]
      · simp [φ, hyt]
  refine ⟨φ, ⟨hcontDiff, hcompact⟩, ?_, ?_, hzeroNear, htsupp⟩
  · intro z hz
    simp [φ, hz]
  · intro z hz
    simp [φ, not_lt.mpr hz]

private theorem penaltyKilledEnergy_gradPCoord {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem penaltyKilledEnergy_gradPComponent {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
      z.2.p i = _
  exact (penaltyKilledEnergy_gradPCoord
    (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i).symm

private theorem penaltyKilledEnergy_gradPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hpair : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => WithLp.ofLp z.2) :=
      WithLp.contDiff_ofLp.comp contDiff_snd
    exact hpair.snd
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hp contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact penaltyKilledEnergy_gradPCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem penaltyKilledEnergy_gradPZeroOff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.gradP ψ z = 0 := by
  have hlocal : ψ =ᶠ[𝓝 z] (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := penaltyKilledEnergyDifferentialCongr ψ 0 z hlocal
  have hzero : GKEK.gradP (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z = 0 := by
    simp [GKEK.gradP]
  exact hcongr.2.2.1.trans hzero

private theorem penaltyKilledEnergy_gradPTsupport {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) : tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := by
  change closure (Function.support (GKEK.gradP ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hzero := penaltyKilledEnergy_gradPZeroOff ψ z hnot
    have hne : GKEK.gradP ψ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := ψ)

set_option linter.style.haveILetI false in
private theorem penaltyKilledEnergy_locallyIntegrableOfLocallyMemLp {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (f : ℝ × GKEK.Phase d → β) (hf : GKEK.LocallyMemLpOn volume D f) :
    LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  letI instAssemblyPenaltyKilledEnergyFiniteRestrict :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

private theorem penaltyKilledEnergy_weakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (w : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hwlocal : GKEK.LocallyMemLpOn volume D w)
    (hGlocal : GKEK.LocallyMemLpOn volume D G)
    (hGmeas : AEStronglyMeasurable G (volume.restrict D))
    (hFrozen : ∀ ψ, GKEK.IsTest ψ → tsupport ψ ⊆ D →
      ∫ z, w z • GKEK.gradP ψ z ∂volume = -∫ z, ψ z • G z ∂volume) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D w G := by
  refine ⟨hD, hGmeas, hwlocal, hGlocal, ?_⟩
  intro ψ hψ hψD i
  let K : Set (ℝ × GKEK.Phase d) := tsupport ψ
  have hK : IsCompact K := hψ.2
  have hgradSmooth : ContDiff ℝ ∞ (GKEK.gradP ψ) :=
    penaltyKilledEnergy_gradPSmooth ψ hψ.1
  have hgradCont : Continuous (GKEK.gradP ψ) := hgradSmooth.continuous
  have hgradSupport : tsupport (GKEK.gradP ψ) ⊆ K :=
    penaltyKilledEnergy_gradPTsupport ψ
  have hψzero : ∀ z ∉ D, ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD hz'))
  have hgradzero : ∀ z ∉ D, GKEK.gradP ψ z = 0 := by
    intro z hz
    exact image_eq_zero_of_notMem_tsupport (fun hz' => hz (hψD (hgradSupport hz')))
  have hwLI := penaltyKilledEnergy_locallyIntegrableOfLocallyMemLp D hD w hwlocal
  have hGLI := penaltyKilledEnergy_locallyIntegrableOfLocallyMemLp D hD G hGlocal
  have hleftLI : LocallyIntegrableOn
      (fun z => w z • GKEK.gradP ψ z) D volume :=
    LocallyIntegrableOn.smul_continuousOn hD.isLocallyClosed hwLI
      hgradCont.continuousOn
  have hrightLI : LocallyIntegrableOn (fun z => ψ z • G z) D volume :=
    LocallyIntegrableOn.continuousOn_smul hD.isLocallyClosed hGLI
      hψ.1.continuous.continuousOn
  have hleftOn : IntegrableOn (fun z => w z • GKEK.gradP ψ z) K volume :=
    hleftLI.integrableOn_compact_subset hψD hK
  have hrightOn : IntegrableOn (fun z => ψ z • G z) K volume :=
    hrightLI.integrableOn_compact_subset hψD hK
  have hleftSupport : Function.support (fun z => w z • GKEK.gradP ψ z) ⊆ K :=
    (subset_tsupport _).trans
      (tsupport_smul_subset_right w (GKEK.gradP ψ) |>.trans hgradSupport)
  have hrightSupport : Function.support (fun z => ψ z • G z) ⊆ K :=
    (subset_tsupport _).trans (tsupport_smul_subset_left ψ G)
  have hleftInt : Integrable (fun z => w z • GKEK.gradP ψ z) volume :=
    (integrableOn_iff_integrable_of_support_subset hleftSupport).mp hleftOn
  have hrightInt : Integrable (fun z => ψ z • G z) volume :=
    (integrableOn_iff_integrable_of_support_subset hrightSupport).mp hrightOn
  have hvec := hFrozen ψ ⟨hψ.1, hψ.2⟩ hψD
  have hcoord : ∫ z, w z * GKEK.gradP ψ z i ∂volume =
      -∫ z, ψ z * G z i ∂volume := by
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) i) hvec
    rw [map_neg, ← ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hleftInt,
      ← ContinuousLinearMap.integral_comp_comm
        (EuclideanSpace.proj (𝕜 := ℝ) i) hrightInt] at hproj
    simpa [EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hleftD : ∫ z, w z * GKEK.gradP ψ z i ∂volume =
      ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
    calc
      ∫ z, w z * GKEK.gradP ψ z i ∂volume =
          ∫ z in D, w z * GKEK.gradP ψ z i ∂volume := by
            symm
            apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
            intro z hz
            simp [hgradzero z hz]
      _ = ∫ z in D, w z * GKEK.spacetimeMomentumPartial ψ i z ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            exact congrArg (fun a : ℝ => w z * a) (penaltyKilledEnergy_gradPComponent ψ z i)
  have hrightD : ∫ z, ψ z * G z i ∂volume =
      ∫ z in D, G z i * ψ z ∂volume := by
    calc
      ∫ z, ψ z * G z i ∂volume = ∫ z, G z i * ψ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with z
        ring
      _ = ∫ z in D, G z i * ψ z ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        intro z hz
        simp [hψzero z hz]
  rw [hleftD, hrightD] at hcoord
  simpa only [smul_eq_mul, mul_comm] using hcoord

private theorem penaltyKilledEnergy_dimension_pos {d : ℕ}
    (qa qb : GKEK.Pos d) (hqa : qa ≠ qb) : 0 < d := by
  by_contra h
  have hd : d = 0 := Nat.eq_zero_of_not_pos h
  subst d
  exact hqa (Subsingleton.elim qa qb)

private theorem penaltyKilledEnergy_confinement {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) :
    GKEK.Internal.Cauchy.QuadraticallyConfined U := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

private theorem penaltyKilledEnergy_cauchyData {d : ℕ}
    (B : Set (GKEK.Phase d)) (hBmeas : MeasurableSet B)
    (k : ℝ) (hk : 0 < k) :
    ∀ T : ℝ, 0 < T →
      GKEK.IsBoundedKineticCauchyData T (Bᶜ.indicator (fun _ => 1))
        (fun _ => 0) (fun x => k * B.indicator (fun _ => 1) x) := by
  have hInitialMeasurable : Measurable
      (Bᶜ.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) :=
    Measurable.indicator measurable_const hBmeas.compl
  have hSourceMeasurable : Measurable
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := measurable_const
  have hAbsorptionMeasurable : Measurable
      (fun x => k * B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x) :=
    measurable_const.mul (Measurable.indicator measurable_const hBmeas)
  intro T hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · change MemLp (Bᶜ.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) ⊤
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hInitialMeasurable.aestronglyMeasurable 1
    filter_upwards with x
    by_cases hx : x ∈ Bᶜ <;> simp [hx]
  · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
      (volume.restrict (Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    apply memLp_top_of_bound hSourceMeasurable.aestronglyMeasurable 0
    exact ae_of_all _ (fun _ => by simp)
  · change MemLp (fun x => k * B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x) ⊤
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hAbsorptionMeasurable.aestronglyMeasurable k
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [hx, abs_of_pos hk]
    · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]
      exact hk.le
  · filter_upwards with x
    by_cases hx : x ∈ B
    · simpa [hx] using hk.le
    · simp [hx]

set_option linter.style.haveILetI false in
private theorem penaltyKilledEnergy_finiteStripAdapter {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (_hγ : 0 < γ) (hε : 0 < ε)
    (B : Set (GKEK.Phase d)) (hBmeas : MeasurableSet B)
    (k : ℝ) (hk : 0 < k) (w : ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k w)
    (T : ℝ) (hT : 0 < T) :
    ∃ H : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.IsKineticCauchySolution .forward U γ ε T
        (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
        (fun x => k * B.indicator (fun _ => 1) x) w ∧
      MemLp H (2 : ℝ≥0∞)
        ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn
        (Set.Ioo 0 T ×ˢ Set.univ) (Function.uncurry w) H ∧
      H =ᵐ[volume.restrict (Set.Ioo 0 T ×ˢ Set.univ)]
        (fun z => (Classical.choose hw.grad) z.1 z.2) := by
  classical
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  let G₀ : ℝ → GKEK.Phase d → GKEK.Pos d := Classical.choose hw.grad
  let G : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ z.1 z.2
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let μT : Measure (ℝ × GKEK.Phase d) := μt.prod (GKEK.gibbs U ε)
  let μbase : Measure (ℝ × GKEK.Phase d) := μt.prod volume
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  have hgrad := Classical.choose_spec hw.grad
  have hd0 : 0 < d := penaltyKilledEnergy_dimension_pos qa qb hU.ne
  have hd : 1 ≤ d := Nat.succ_le_iff.mpr hd0
  have hconf := penaltyKilledEnergy_confinement U qa qb hU
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
      hU.lip hU.nonneg hconf).1
  have hdata := penaltyKilledEnergy_cauchyData B hBmeas k hk T hT
  rcases hw.bdd with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hbound (t : ℝ) (ht : 0 ≤ t) (x : GKEK.Phase d) :
      ‖w t x‖ ≤ C' := by
    have h := hC t ht x
    dsimp [C']
    simpa only [Real.norm_eq_abs] using le_trans h (le_max_left C 0)
  have hGmeas : Measurable G := by
    change Measurable (Function.uncurry G₀)
    exact hgrad.1
  have hGae : AEStronglyMeasurable G μT := hGmeas.aestronglyMeasurable
  have hGlin : ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂μT < ⊤ := by
    have hTonelli :
        ∫⁻ z, ‖G z‖ₑ ^ (2 : ℕ) ∂μT =
          ∫⁻ t in Set.Ioo 0 T,
            ∫⁻ x, ‖G₀ t x‖ₑ ^ (2 : ℕ) ∂GKEK.gibbs U ε ∂volume := by
      simpa [μT, μt, G, G₀, ENNReal.toReal_ofNat] using
        (MeasureTheory.lintegral_prod
          (μ := volume.restrict (Set.Ioo 0 T))
          (ν := GKEK.gibbs U ε)
          (fun z : ℝ × GKEK.Phase d => ‖G z‖ₑ ^ (2 : ℕ))
          (hGae.eNorm.pow_const (2 : ℕ)))
    have htime : volume.restrict (Set.Ioo 0 T) ≤ volume.restrict (Set.Icc 0 T) :=
      Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨(mem_Ioo.mp ht).1.le, (mem_Ioo.mp ht).2.le⟩)
    rw [hTonelli]
    apply lt_of_le_of_lt (lintegral_mono' htime le_rfl)
    exact hgrad.2.1 T hT.le
  have hGmem : MemLp G 2 μT := by
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hGae]
    simpa [ENNReal.toReal_ofNat] using hGlin
  letI instAssemblyPenaltyKilledGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using hmass⟩
  letI instAssemblyPenaltyKilledTimeFinite : IsFiniteMeasure μt := ⟨by simp [μt]⟩
  letI instAssemblyPenaltyKilledProductFinite : IsFiniteMeasure μT := inferInstance
  have hUae : AEStronglyMeasurable (Function.uncurry w) μT :=
    hw.meas.aestronglyMeasurable
  have htimeAE : ∀ᵐ z ∂μT, z.1 ∈ Set.Ioo 0 T := by
    rw [Measure.ae_prod_iff_ae_ae
      (measurableSet_preimage measurable_fst measurableSet_Ioo)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Filter.Eventually.of_forall fun _ => ht
  have hUmem : MemLp (Function.uncurry w) 2 μT := by
    apply MemLp.of_bound hUae C'
    filter_upwards [htimeAE] with z hz
    exact hbound z.1 (mem_Ioo.mp hz).1.le z.2
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hbase : μbase = volume.restrict D := by
    dsimp [μbase, μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hUcont : Continuous (GKEK.ham U) := by
      have hUcont : Continuous U := hU.lip.continuous
      have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
        change Continuous (WithLp.fst (p := (2 : ℝ≥0∞)))
        exact WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
      have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
        change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)))
        exact WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)
      change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hUcont.neg.div_const ε)
  have hρphase : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρcont.measurable
  have hρphaseExp : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    simpa [GKEK.gibbsDensity] using hρphase
  have hμG : μT = μbase.withDensity
      (fun z : ℝ × GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)) := by
    dsimp [μT, μbase, μt]
    rw [GKEK.gibbs, MeasureTheory.prod_withDensity_right hρphaseExp]
    rfl
  have hKmeas : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K → MeasurableSet K :=
    fun K hK => hK.measurableSet
  have hGlocal : GKEK.LocallyMemLpOn volume D G := by
    intro K hK hKD
    have hKm := hKmeas K hK
    have hKbase : μbase.restrict K = volume.restrict K := by
      rw [hbase, Measure.restrict_restrict hKm]
      congr 1
      rw [Set.inter_comm]
      exact Set.inter_eq_right.mpr hKD
    let Kp : Set (GKEK.Phase d) := Prod.snd '' K
    have hKp : IsCompact Kp := hK.image continuous_snd
    obtain ⟨a, b, ha, _, hρlower⟩ :=
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
        hU.lip hU.nonneg hconf).2 Kp hKp
    have hweight : ENNReal.ofReal a • volume.restrict K ≤ μT.restrict K := by
      rw [← hKbase, ← MeasureTheory.withDensity_const (ENNReal.ofReal a), hμG,
        MeasureTheory.restrict_withDensity hKm]
      apply MeasureTheory.withDensity_mono
      filter_upwards [ae_restrict_mem hKm] with z hz
      exact ENNReal.ofReal_le_ofReal (hρlower z.2 ⟨z, hz, rfl⟩).1
    have haENN : ENNReal.ofReal a ≠ 0 := by
      exact ne_of_gt (ENNReal.ofReal_pos.mpr ha)
    have haTop : ENNReal.ofReal a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hdom : volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ • μT.restrict K := by
      calc
        volume.restrict K = (ENNReal.ofReal a)⁻¹ •
            (ENNReal.ofReal a • volume.restrict K) := by
          rw [smul_smul]
          rw [ENNReal.inv_mul_cancel haENN haTop, one_smul]
        _ ≤ (ENNReal.ofReal a)⁻¹ • μT.restrict K := by
          gcongr
    have hinvTop : (ENNReal.ofReal a)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr haENN
    exact MemLp.of_measure_le_smul (c := (ENNReal.ofReal a)⁻¹) hinvTop hdom
      (hGmem.mono_measure Measure.restrict_le_self)
  have hwlocal : GKEK.LocallyMemLpOn volume D (Function.uncurry w) := by
    intro K hK hKD
    letI instAssemblyPenaltyKilledLocalFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    apply MemLp.of_bound
      (hw.meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C'
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hbound z.1 (hKD hz).1.1.le z.2
  have hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D
      (Function.uncurry w) G := by
    apply penaltyKilledEnergy_weakGradient D hDopen (Function.uncurry w) G
      hwlocal hGlocal (hGmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    intro ψ hψ hψD
    have hpositive : tsupport ψ ⊆ Set.Ioi 0 ×ˢ Set.univ := by
      intro z hz
      exact ⟨(hψD hz).1.1, Set.mem_univ _⟩
    exact hgrad.2.2 ψ hψ hpositive
  have hmeasStrip : GKEK.EssentiallyBoundedOn volume
      (Set.Icc 0 T ×ˢ Set.univ) (Function.uncurry w) := by
    change MemLp (Function.uncurry w) ⊤
      (volume.restrict (Set.Icc 0 T ×ˢ Set.univ))
    apply memLp_top_of_bound
      (hw.meas.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C'
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with z hz
    exact hbound z.1 hz.1.1 z.2
  have hslice : ∀ t ∈ Set.Icc (0 : ℝ) T,
      MemLp (w t) 2 (GKEK.gibbs U ε) := by
    intro t ht
    have hwtmeas : Measurable (w t) := by
      have hmap : Measurable (fun x : GKEK.Phase d => (t, x)) := by fun_prop
      exact hw.meas.comp hmap
    apply MemLp.of_bound hwtmeas.aestronglyMeasurable C'
    exact ae_of_all _ (fun x => hbound t ht.1 x)
  have hcontL2 : ∀ t₀ ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    intro t ht
    exact (hw.cont_L2 t ht.1).mono_left
      (nhdsWithin_mono _ (by intro s hs; exact hs.1))
  have hweakCauchy : GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ w := by
    intro ψ hψ
    obtain ⟨φ, hφtest, hbelow, habove, hzeroNear, hφsupp⟩ :=
      penaltyKilledEnergy_cutoff T ψ hψ.1 hψ.2
    let A : ℝ × GKEK.Phase d → ℝ := fun z =>
      -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + κ z.2 * φ z
    let F : ℝ → ℝ := fun t =>
      ∫ x, w t x * A (t, x) ∂GKEK.gibbs U ε
    have htail : ∀ t, T ≤ t → F t = 0 := by
      intro t ht
      have hAzero : ∀ x, A (t, x) = 0 := by
        intro x
        have hz : (t, x) ∉ tsupport φ := by
          apply notMem_tsupport_iff_eventuallyEq.mpr
          exact hzeroNear (t, x) ht
        have hφzero : φ (t, x) = 0 := by
          exact habove (t, x) ht
        have hdtzero : GKEK.dT φ (t, x) = 0 := by
          by_contra hne
          exact hz (penaltyKilledEnergy_dT_tsupport φ
            (subset_tsupport (GKEK.dT φ) (Function.mem_support.mpr hne)))
        have hopzero : GKEK.adjOp U γ ε φ (t, x) = 0 := by
          by_contra hne
          exact hz (penaltyKilledEnergy_adjOp_tsupport U γ ε φ
            (subset_tsupport (GKEK.adjOp U γ ε φ) (Function.mem_support.mpr hne)))
        simp [A, hφzero, hdtzero, hopzero]
      simp only [F]
      have heq : (fun x => w t x * A (t, x)) = fun _ => 0 := by
        funext x
        simp [hAzero x]
      rw [heq]
      simp
    have htimeEq : ∫ t in Set.Ioi 0, F t ∂volume =
        ∫ t in Set.Ioo 0 T, F t ∂volume := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      apply integral_congr_ae
      filter_upwards [] with t
      by_cases ht0 : 0 < t
      · by_cases htT : t < T
        · simp [Set.indicator, ht0, htT]
        · have hTt : T ≤ t := le_of_not_gt htT
          simp [Set.indicator, ht0, not_lt.mpr hTt, htail t hTt]
      · have htle : t ≤ 0 := le_of_not_gt ht0
        simp [Set.indicator, not_lt.mpr htle]
    have hwhole := hw.weak φ hφtest
    have hfinite : ∫ t in Set.Ioo 0 T,
        ∫ x, w t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
          + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
        ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
      have htime : ∫ t in Set.Ioi 0, F t ∂volume =
          ∫ t in Set.Ioo 0 T, F t ∂volume := htimeEq
      have hF : ∫ t in Set.Ioo 0 T, F t ∂volume =
          ∫ t in Set.Ioo 0 T,
            ∫ x, w t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards [] with x
        have hzlt : (t, x).1 < T := ht.2
        have hlocal : φ =ᶠ[𝓝 (t, x)] ψ := by
          filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hzlt] with z hz
          exact hbelow z hz
        have hdiff := penaltyKilledEnergyDifferentialCongr φ ψ (t, x) hlocal
        have hadj := penaltyKilledEnergy_adjOpCongr U γ ε φ ψ (t, x) hlocal
        simp only [A]
        rw [hdiff.1, hadj, hbelow (t, x) ht.2]
      have hzeroInit : ∀ x, φ (0, x) = ψ (0, x) := by
        intro x
        exact hbelow (0, x) hT
      calc
        _ = ∫ t in Set.Ioo 0 T, F t ∂volume := hF.symm
        _ = ∫ t in Set.Ioi 0, F t ∂volume := htime.symm
        _ = ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε := hwhole
        _ = ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [hzeroInit x]
    simpa [GKEK.gibbsAdjointTestOperator,
      GKEK.KineticOperatorDirection.forward, f, g] using hfinite
  refine ⟨G, ?_, hGmem, hweak, ae_of_all _ (fun z => rfl)⟩
  refine ⟨⟨hT, hdata⟩, hmeasStrip, ?_, ?_, hslice, hcontL2, hweakCauchy⟩
  · exact hw.init
  · exact ⟨G, hUmem, hGmem, hweak⟩

private theorem penaltyKilledEnergy_partialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e = _
  rw [← hline.deriv]
  rfl

private theorem penaltyKilledEnergy_coordinateLocallyMemLp {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun z => G z i) := by
  intro K hK hKD
  let coord : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoord := (hG K hK hKD).continuousLinearMap_comp coord
  simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcoord

private theorem penaltyKilledEnergy_weakMomentumLine {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u) (hG : GKEK.LocallyMemLpOn volume D G)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u (fun z => G z i)
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have huLoc := penaltyKilledEnergy_locallyIntegrableOfLocallyMemLp D hD u hu
  have hGCoordMem := penaltyKilledEnergy_coordinateLocallyMemLp D G hG i
  have hGCoordLoc := penaltyKilledEnergy_locallyIntegrableOfLocallyMemLp D hD
    (fun z => G z i) hGCoordMem
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction (μ := volume)
    (Ω := ⟨D, hD⟩) (u := u) (u' := fun z => G z i)
    (v := (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))).2)
  refine ⟨inferInstance, huLoc, hGCoordLoc, ?_⟩
  intro ψ
  have hψ : GKEK.IsSmoothCompactTimePhaseTest (ψ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨ψ.contDiff, ψ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 ψ hψ ψ.tsupport_subset i
  have hid' :
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
        -∫ z in D, ψ z * G z i ∂volume := by
    calc
      ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        have hpart := penaltyKilledEnergy_partialEqLineDeriv
          (ψ : ℝ × GKEK.Phase d → ℝ) ψ.contDiff i z
        change lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * u z =
          u z * GKEK.spacetimeMomentumPartial
            (ψ : ℝ × GKEK.Phase d → ℝ) i z
        rw [← hpart]
        ring
      _ = -∫ z in D, G z i * ψ z ∂volume := hid
      _ = -∫ z in D, ψ z * G z i ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        ring
  calc
    ∫ z, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume =
        ∫ z in D, lineDeriv ℝ (ψ : ℝ × GKEK.Phase d → ℝ) z
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) • u z ∂volume := by
      symm
      exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
        ψ (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    _ = -∫ z in D, ψ z • (G z i) ∂volume := by
      simpa only [smul_eq_mul] using hid'
    _ = -∫ z, ψ z • (G z i) ∂volume := by
      apply congrArg Neg.neg
      exact TauCeti.setIntegral_smul_eq_integral_smul
        (μ := volume) (Ω := ⟨D, hD⟩) (w := fun z => G z i) ψ

private theorem penaltyKilledEnergy_weakGradientAeEq {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D)
    (u : ℝ × GKEK.Phase d → ℝ) (G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume D u)
    (hG₁ : GKEK.LocallyMemLpOn volume D G₁)
    (hG₂ : GKEK.LocallyMemLpOn volume D G₂)
    (hweak₁ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₁)
    (hweak₂ : GKEK.HasWeakMomentumGradientSpacetimeOn D u G₂) :
    G₁ =ᵐ[volume.restrict D] G₂ := by
  have hcoord : ∀ i : Fin d,
      (fun z => G₁ z i) =ᵐ[volume.restrict D] (fun z => G₂ z i) := by
    intro i
    exact (penaltyKilledEnergy_weakMomentumLine D hD u G₁ hu hG₁ hweak₁ i).ae_eq
      (penaltyKilledEnergy_weakMomentumLine D hD u G₂ hu hG₂ hweak₂ i)
  filter_upwards [ae_all_iff.2 hcoord] with z hz
  ext i
  exact hz i

private theorem penaltyKilledEnergy_gibbsAbsolutelyContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
  rw [GKEK.gibbs]
  exact MeasureTheory.withDensity_absolutelyContinuous volume _

private theorem penaltyKilledEnergy_gibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ (volume : Measure (GKEK.Phase d)) := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply MeasureTheory.withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact MeasureTheory.withDensity_one

private theorem penaltyKilledEnergy_volumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h

private theorem penaltyKilledEnergy_cauchyDataMeasurableOnUniv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f) :
    GKEK.MeasurableOnDomain Set.univ f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1)
  exact hf.comp measurable_subtype_coe

private theorem penaltyKilledEnergy_cauchyDataMeasurableOnPositiveStrip {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : Measurable f) :
    GKEK.MeasurableOnDomain (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) f := by
  change Measurable (fun z : {z : ℝ × GKEK.Phase d //
    z ∈ Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => f z.1)
  exact hf.comp measurable_subtype_coe

set_option linter.style.haveILetI false in
/-- Equation (eq:ek-penalty-killed-energy): the fixed frozen gradient has finite energy on every
finite interval, and the killed Cauchy energy identity holds with its exact initial mass and
terminal penalty. -/
theorem penaltyKilledEnergy {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (k T : ℝ) (hk : 0 < k) (hT : 0 < T)
    (w : ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k w) :
    let G := Classical.choose hw.grad
    (∀ T ≥ 0,
      ∫⁻ t in Set.Icc (0 : ℝ) T,
        ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂GKEK.gibbs U ε < ⊤) ∧
    (1 / 2) * ∫ x, (w T x) ^ 2 ∂GKEK.gibbs U ε +
      (γ * ε) * (∫ t in Set.Icc (0 : ℝ) T,
        ∫ x, ‖G t x‖ ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ t in Set.Icc (0 : ℝ) T,
        ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) =
        (1 / 2 : ℝ) * ((GKEK.gibbs U ε) Bᶜ).toReal := by
  classical
  have _hlevel : GKEK.IsLevel U qa qb lam := hlevel
  let G₀ : ℝ → GKEK.Phase d → GKEK.Pos d := Classical.choose hw.grad
  let Gz : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => G₀ z.1 z.2
  let f : GKEK.Phase d → ℝ := Bᶜ.indicator (fun _ => 1)
  let g : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let κ : GKEK.Phase d → ℝ := fun x => k * B.indicator (fun _ => 1) x
  have hgrad := Classical.choose_spec hw.grad
  have hBmeas := penaltyKilledEnergyTerminalMeasurable U lam qb B hB
  have hd0 : 0 < d := penaltyKilledEnergy_dimension_pos qa qb hU.ne
  have hd : 1 ≤ d := Nat.succ_le_iff.mpr hd0
  have hconf := penaltyKilledEnergy_confinement U qa qb hU
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε
      hU.lip hU.nonneg hconf).1
  have hdata : ∀ S : ℝ, 0 < S →
      GKEK.IsBoundedKineticCauchyData S f g κ := by
    intro S hS
    simpa [f, g, κ] using penaltyKilledEnergy_cauchyData B hBmeas k hk S hS
  have hfmeas : Measurable f := by
    dsimp [f]
    exact Measurable.indicator measurable_const hBmeas.compl
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul (Measurable.indicator measurable_const hBmeas)
  have hdataOne := hdata 1 (by norm_num)
  rcases hdataOne with ⟨hfBound, _hgBound, hκBound, hκNonneg⟩
  have hwhole : GKEK.Internal.Wells.kineticCauchySolution .forward U
      hU.lip hU.nonneg hconf γ hγ ε hε f g κ w := by
    refine ⟨penaltyKilledEnergy_cauchyDataMeasurableOnUniv f hfmeas,
      penaltyKilledEnergy_cauchyDataMeasurableOnUniv κ hκmeas,
      penaltyKilledEnergy_cauchyDataMeasurableOnPositiveStrip g measurable_const,
      hfBound, hκBound, ?_, hκNonneg, ?_⟩
    · change MemLp g (⊤ : ℝ≥0∞)
        (volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero
    · intro S hS
      exact (Classical.choose_spec (penaltyKilledEnergy_finiteStripAdapter
        U qa qb hU γ ε hγ hε B hBmeas k hk w hw S hS)).1
  have hcauchy := GKEK.Internal.Wells.cauchy_energy hd .forward U
    hU.lip hU.nonneg hconf γ ε hγ hε f g κ w hwhole
  obtain ⟨Gc, _hWmemC, hGcMem, hGcWeak, hEnergy⟩ := hcauchy T hT
  obtain ⟨H, hstrip, hHmem, hHweak, hHEq⟩ :=
    penaltyKilledEnergy_finiteStripAdapter U qa qb hU γ ε hγ hε
      B hBmeas k hk w hw T hT
  let μt : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  let μT : Measure (ℝ × GKEK.Phase d) := μt.prod (GKEK.gibbs U ε)
  let μbase : Measure (ℝ × GKEK.Phase d) := μt.prod volume
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioo 0 T ×ˢ Set.univ
  letI instAssemblyPenaltyKilledEnergyGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) := ⟨by
        simpa [GKEK.gibbsTotalMass] using hmass⟩
  letI instAssemblyPenaltyKilledEnergyTimeFinite : IsFiniteMeasure μt := by
    dsimp [μt]
    infer_instance
  letI instAssemblyPenaltyKilledEnergyProductFinite : IsFiniteMeasure μT := inferInstance
  have hbase : μbase = volume.restrict D := by
    dsimp [μbase, μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hprodAC : μT ≪ volume.restrict D := by
    dsimp [μT, μbase]
    rw [← hbase]
    exact Measure.AbsolutelyContinuous.prod
      (Measure.AbsolutelyContinuous.refl _) (penaltyKilledEnergy_gibbsAbsolutelyContinuous U ε)
  have hHEq' : H =ᵐ[volume.restrict D] Gz := by
    simpa [G₀, Gz] using hHEq
  have hG0mem : MemLp Gz (2 : ℝ≥0∞) μT := by
    have hEq := hprodAC.ae_eq hHEq'
    exact (memLp_congr_ae hEq).mp hHmem
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hEqHGc := penaltyKilledEnergy_weakGradientAeEq D hDopen
    (Function.uncurry w) H Gc hHweak.2.2.1
    hHweak.2.2.2.1 hGcWeak.2.2.2.1 hHweak hGcWeak
  have hEqGcG0 : Gc =ᵐ[volume.restrict D] Gz := hEqHGc.symm.trans hHEq'
  let GcRep : ℝ × GKEK.Phase d → GKEK.Pos d :=
    AEStronglyMeasurable.mk Gc hGcWeak.2.1
  have hGcAE : Gc =ᵐ[volume.restrict D] GcRep := hGcWeak.2.1.ae_eq_mk
  have hRepEq : GcRep =ᵐ[volume.restrict D] Gz := hGcAE.symm.trans hEqGcG0
  have hGcAEprod : Gc =ᵐ[μbase] GcRep := by
    simpa only [hbase] using hGcAE
  have hRepEqProd : GcRep =ᵐ[μbase] Gz := by
    simpa only [hbase] using hRepEq
  have hGcSlices := Measure.ae_ae_eq_curry_of_prod hGcAEprod
  have hRepSlices := Measure.ae_ae_eq_curry_of_prod hRepEqProd
  have hGibbsAC := penaltyKilledEnergy_gibbsAbsolutelyContinuous U ε
  have hGradientSlices : ∀ᵐ t ∂μt,
      (fun x => Gc (t, x)) =ᵐ[GKEK.gibbs U ε] (fun x => G₀ t x) := by
    filter_upwards [hGcSlices, hRepSlices] with t hGcSlice hRepSlice
    have hGcSlice' := hGibbsAC.ae_eq hGcSlice
    have hRepSlice' := hGibbsAC.ae_eq hRepSlice
    exact hGcSlice'.trans hRepSlice'
  have hGradientRateEq : ∀ᵐ t ∂μt,
      (∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε := by
    filter_upwards [hGradientSlices] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hpenaltyRateEq (t : ℝ) :
      (∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε) =
        k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, k * B.indicator (fun y => (w t y) ^ 2) x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ B <;> simp [κ, hx]
      _ = k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) := by
        rw [integral_const_mul, integral_indicator hBmeas]
  have hrateEq :
      (fun t => γ * ε * (∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
        ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε) =ᵐ[μt]
      (fun t => (γ * ε) * (∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε)) := by
    filter_upwards [hGradientRateEq] with t hgrad
    rw [hgrad, hpenaltyRateEq]
  have hgcSqInt : Integrable (fun z => ‖Gc z‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm hGcMem.aestronglyMeasurable).mp hGcMem
  have hg0SqInt : Integrable (fun z => ‖Gz z‖ ^ 2) μT :=
    (memLp_two_iff_integrable_sq_norm hG0mem.aestronglyMeasurable).mp hG0mem
  have hgcRateInt : Integrable
      (fun t => ∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) μt := by
    simpa [μT, μt] using hgcSqInt.integral_prod_left
  have hg0RateInt : Integrable
      (fun t => ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε) μt := by
    simpa [μT, μt, Gz] using hg0SqInt.integral_prod_left
  have hκvol : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκBound
  have hGibbsLe := penaltyKilledEnergy_gibbsLeVolume U ε hε hU.nonneg
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hκvol.mono_measure hGibbsLe
  have hκprod : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) (⊤ : ℝ≥0∞) μT := by
    simpa [μT, μt] using hκgibbs.comp_snd μt
  rcases hstrip.graph with ⟨_, hWmem, _, _⟩
  have hWsqInt : Integrable (fun z => (Function.uncurry w z) ^ 2) μT := hWmem.integrable_sq
  have hWsq : MemLp (fun z => (Function.uncurry w z) ^ 2) (1 : ℝ≥0∞) μT :=
    memLp_one_iff_integrable.mpr hWsqInt
  have hAbsPair : Integrable
      (fun z : ℝ × GKEK.Phase d => κ z.2 * (Function.uncurry w z) ^ 2) μT :=
    MemLp.integrable_mul hκprod hWsq
  have hAbsRateInt : Integrable
      (fun t => ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε) μt := by
    simpa [μT, μt] using hAbsPair.integral_prod_left
  have hTargetPenaltyInt : Integrable
      (fun t => k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε)) μt := by
    have hAE : (fun t => ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε) =ᵐ[μt]
        (fun t => k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε)) :=
      Filter.Eventually.of_forall hpenaltyRateEq
    exact hAbsRateInt.congr hAE
  have hIocIoo : Set.Ioc (0 : ℝ) T =ᵐ[volume] Set.Ioo 0 T :=
    Ioc_ae_eq_Icc.trans Ioo_ae_eq_Icc.symm
  have htimeRate :
      (∫ t in Set.Ioc (0 : ℝ) T,
        γ * ε * (∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
          ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume) =
      (γ * ε) * (∫ t in Set.Icc (0 : ℝ) T,
        ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
        k * (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
    calc
      _ = ∫ t in Set.Ioo 0 T,
          γ * ε * (∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
            ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume :=
        setIntegral_congr_set hIocIoo
      _ = ∫ t in Set.Ioo 0 T,
          (γ * ε) * (∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε) +
            k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
        apply integral_congr_ae
        exact hrateEq
      _ = ∫ t in Set.Icc 0 T,
          (γ * ε) * (∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε) +
            k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) ∂volume := by
        rw [setIntegral_congr_set Ioo_ae_eq_Icc]
      _ = (γ * ε) * (∫ t in Set.Icc 0 T,
            ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
          k * (∫ t in Set.Icc 0 T,
            ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
        calc
          _ = ∫ t in Set.Ioo 0 T,
                (γ * ε) * (∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε) +
                  k * (∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε) ∂volume :=
            setIntegral_congr_set Ioo_ae_eq_Icc.symm
          _ = (γ * ε) * (∫ t in Set.Ioo 0 T,
                ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
              k * (∫ t in Set.Ioo 0 T,
                ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
            rw [integral_add
              (by simpa [μt] using hg0RateInt.const_mul (γ * ε))
              (by simpa [μt] using hTargetPenaltyInt),
              integral_const_mul, integral_const_mul]
          _ = (γ * ε) * (∫ t in Set.Icc 0 T,
                ∫ x, ‖G₀ t x‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
              k * (∫ t in Set.Icc 0 T,
                ∫ x in B, (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume) := by
            simp only [setIntegral_congr_set Ioo_ae_eq_Icc]
  have hinit : ∫ x, (w 0 x) ^ 2 ∂GKEK.gibbs U ε =
      ∫ x, f x ^ 2 ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards [hw.init] with x hx
    rw [hx]
    by_cases hxB : x ∈ Bᶜ <;> simp [f, hxB]
  have hmassId : ∫ x, f x ^ 2 ∂GKEK.gibbs U ε =
      ((GKEK.gibbs U ε) Bᶜ).toReal := by
    calc
      ∫ x, f x ^ 2 ∂GKEK.gibbs U ε =
          ∫ x, (Bᶜ).indicator (fun _ => (1 : ℝ)) x ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [] with x
        by_cases hx : x ∈ Bᶜ <;> simp [f, hx]
      _ = ((GKEK.gibbs U ε) Bᶜ).toReal := by
        change (∫ x, (Bᶜ).indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x
            ∂GKEK.gibbs U ε) = ((GKEK.gibbs U ε) Bᶜ).toReal
        exact integral_indicator_one (μ := GKEK.gibbs U ε) hBmeas.compl
  have hEnergyId := hEnergy 0 T le_rfl hT le_rfl
  have hEnergyId' :
      (1 / 2) * ∫ x, (w T x) ^ 2 ∂GKEK.gibbs U ε +
        ∫ t in Set.Ioc 0 T,
          γ * ε * (∫ x, ‖Gc (t, x)‖ ^ 2 ∂GKEK.gibbs U ε) +
            ∫ x, κ x * (w t x) ^ 2 ∂GKEK.gibbs U ε ∂volume =
      (1 / 2) * ∫ x, (w 0 x) ^ 2 ∂GKEK.gibbs U ε := by
    simpa [g] using hEnergyId
  rw [htimeRate, hinit, hmassId] at hEnergyId'
  refine ⟨?_, ?_⟩
  · intro S hS
    exact hgrad.2.1 S hS
  · linear_combination hEnergyId'

end GKEK.Internal.Assembly

end
