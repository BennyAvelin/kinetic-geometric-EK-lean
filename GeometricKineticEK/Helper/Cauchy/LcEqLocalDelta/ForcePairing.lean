/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.LocalProductBound
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.MomentumLineDerivative

/-!
# Integrability of the localized force pairing
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsLocalDeltaPhasePLineCoord {d : ℕ}
    (i : Fin d) (x : Phase d) (s : ℝ) :
    Phase.mk x.q (x.p + s • EuclideanSpace.single i 1) =
      x + s • Phase.mk 0 (EuclideanSpace.single i 1) := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem lionsLocalDeltaGibbsDensityMomentumContDiff {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (q : Pos d) :
    ContDiff ℝ 1 (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) := by
  have hnorm : ContDiff ℝ 1 (fun p : Pos d => ‖p‖ ^ 2) :=
    contDiff_norm_sq ℝ
  have hham : ContDiff ℝ 1 (fun p : Pos d => U q + ‖p‖ ^ 2 / 2) :=
    contDiff_const.add (hnorm.div_const 2)
  have hρeq : (fun p : Pos d => GKEK.gibbsDensity U ε (Phase.mk q p)) =
      fun p => Real.exp (-(U q + ‖p‖ ^ 2 / 2) / ε) := by
    funext p
    simp [GKEK.gibbsDensity, GKEK.ham, Phase.mk, Phase.q, Phase.p]
  rw [hρeq]
  exact Real.contDiff_exp.comp (hham.neg.div_const ε)

private theorem lionsLocalDeltaForcePairingGradientComponent {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (v : ℝ × Phase d → ℝ) (t : ℝ)
    (hvt : ContDiff ℝ 1 (fun x : Phase d => v (t, x)))
    (x : Phase d) (i : Fin d) :
    GKEK.gradP
        (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
        (t, x) i =
      (χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v (t, x))) *
          GKEK.gradP v (t, x) i +
        (deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun y => χ y.2) (t, x) i -
        (ε⁻¹ * χ x * deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) * x.p i := by
  let e : Pos d := EuclideanSpace.single i 1
  let g : Pos d → ℝ := fun p =>
    χ (Phase.mk x.q p) * deriv β (v (t, Phase.mk x.q p)) *
      GKEK.gibbsDensity U ε (Phase.mk x.q p)
  have hphase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hχp : ContDiff ℝ 1 (fun p : Pos d => χ (Phase.mk x.q p)) :=
    hχ.comp hphase
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hvp : ContDiff ℝ 1 (fun p : Pos d => v (t, Phase.mk x.q p)) :=
    hvt.comp hphase
  have hρp := lionsLocalDeltaGibbsDensityMomentumContDiff U ε x.q
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    exact (hχp.mul (hβ'.comp hvp)).mul hρp
  have hcurve : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
  have hcomp :=
    (hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hlineActual : HasDerivAt (fun s : ℝ => g (x.p + s • e))
      (fderiv ℝ g x.p e) 0 := by
    simpa [Function.comp_def] using hcomp
  have hgrad : GKEK.gradP
      (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
      (t, x) i = fderiv ℝ g x.p e := by
    change (gradient g x.p) i = _
    calc
      (gradient g x.p) i = inner ℝ e (gradient g x.p) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = fderiv ℝ g x.p e := by
        rw [real_inner_comm]
        exact inner_gradient_left
  have hknown := lionsForcePairingMomentumLineDerivative U ε hε χ hχ β hβ
    (fun y : Phase d => v (t, y)) hvt x i
  have hknown' : HasDerivAt (fun s : ℝ => g (x.p + s • e))
      ((χ x * GKEK.gibbsDensity U ε x * deriv (deriv β) (v (t, x))) *
          GKEK.gradP v (t, x) i +
        (deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) *
          GKEK.gradP (fun y => χ y.2) (t, x) i -
        (ε⁻¹ * χ x * deriv β (v (t, x)) * GKEK.gibbsDensity U ε x) * x.p i) 0 := by
    have hlineEq : (fun s : ℝ => g (x.p + s • e)) =
        (fun s : ℝ => χ (x + s • Phase.mk 0 e) *
          deriv β ((fun y : Phase d => v (t, y))
            (x + s • Phase.mk 0 e)) *
          GKEK.gibbsDensity U ε (x + s • Phase.mk 0 e)) := by
      funext s
      change χ (Phase.mk x.q (x.p + s • EuclideanSpace.single i 1)) *
          deriv β (v (t, Phase.mk x.q (x.p + s • EuclideanSpace.single i 1))) *
          GKEK.gibbsDensity U ε (Phase.mk x.q (x.p + s • EuclideanSpace.single i 1)) =
        χ (x + s • Phase.mk 0 (EuclideanSpace.single i 1)) *
          deriv β (v (t, x + s • Phase.mk 0 (EuclideanSpace.single i 1))) *
          GKEK.gibbsDensity U ε (x + s • Phase.mk 0 (EuclideanSpace.single i 1))
      rw [lionsLocalDeltaPhasePLineCoord i x s]
    have hgradV : GKEK.gradP
        (fun z : ℝ × Phase d => (fun y : Phase d => v (t, y)) z.2) (0, x) =
          GKEK.gradP v (t, x) := by
      rfl
    have hgradχ : GKEK.gradP (fun y => χ y.2) (0, x) =
        GKEK.gradP (fun y => χ y.2) (t, x) := by
      rfl
    rw [hgradV, hgradχ] at hknown
    exact hknown.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      simpa [e] using congrFun hlineEq s)
  calc
    _ = fderiv ℝ g x.p e := hgrad
    _ = _ := hlineActual.unique hknown'

private theorem lionsLocalDeltaForcePairingGradientZeroOffSupport {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (χ : Phase d → ℝ) (β : ℝ → ℝ)
    (v : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d)
    (hx : x ∉ tsupport χ) :
    GKEK.gradP
      (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2)
      (t, x) = 0 := by
  let g : Pos d → ℝ := fun p =>
    χ (Phase.mk x.q p) * deriv β (v (t, Phase.mk x.q p)) *
      GKEK.gibbsDensity U ε (Phase.mk x.q p)
  have hxPhase : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hχzero : χ =ᶠ[𝓝 x] (fun _ : Phase d => (0 : ℝ)) := by
    rw [notMem_tsupport_iff_eventuallyEq] at hx
    exact hx
  have hphase : ContDiff ℝ 1 (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ 1 (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hxPhase]
    exact hphase.continuous.continuousAt
  have hχp : (fun p : Pos d => χ (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun _ : Pos d => (0 : ℝ)) := by
    filter_upwards [hmap hχzero] with p hp
    exact hp
  have hgzero : g =ᶠ[𝓝 x.p] (fun _ : Pos d => (0 : ℝ)) := by
    filter_upwards [hχp] with p hp
    simp [g, hp]
  have hfd : fderiv ℝ g x.p = 0 := by
    calc
      fderiv ℝ g x.p = fderiv ℝ (fun _ : Pos d => (0 : ℝ)) x.p := hgzero.fderiv_eq
      _ = 0 := by simp
  change gradient g x.p = 0
  simp [gradient, hfd]

/-- The force error in the localized chain identity is integrable (a step in the proof of the
localized identity for smooth phase slices). -/
theorem lionsLocalDeltaForcePairingIntegrable {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (v : ℝ × Phase d → ℝ)
    (hv : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ContDiff ℝ 1 (fun x => v (t, x)))
    (F : ℝ × Phase d → Pos d)
    (hvmem : MemLp v 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (tsupport χ))))
    (hPmem : MemLp (GKEK.gradP v) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (tsupport χ))))
    (hFmem : MemLp F 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict (tsupport χ)))) :
    Integrable
      (fun z => inner ℝ (F z)
        (GKEK.gradP (fun y => χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2) z))
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μK : Measure (ℝ × Phase d) := μt.prod (volume.restrict K)
  let μFull : Measure (ℝ × Phase d) := μt.prod volume
  let ψ : ℝ × Phase d → ℝ := fun y =>
    χ y.2 * deriv β (v y) * GKEK.gibbsDensity U ε y.2
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) •
        GKEK.gradP v z +
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  let pair : ℝ × Phase d → ℝ := fun z => inner ℝ (F z) (GKEK.gradP ψ z)
  have hK : IsCompact K := by
    simpa [K, tsupport] using hχc.closure
  have hvmem' : MemLp v 2 μK := by simpa [μK, μt, K] using hvmem
  have hPmem' : MemLp (GKEK.gradP v) 2 μK := by
    simpa [μK, μt, K] using hPmem
  have hFmem' : MemLp F 2 μK := by simpa [μK, μt, K] using hFmem
  obtain ⟨_, _, hproduct⟩ :=
    lionsForcePairingLocalProductBound ε hε χ hχ K hK
  have hproductQ := hproduct U hLip hU0 T β hβ hβ'0 hβ'' v
    (GKEK.gradP v) (by simpa [μK, μt, K] using hvmem')
    (by simpa [μK, μt, K] using hPmem')
  have hQmem : MemLp Q 2 μK := by
    simpa [Q, μK, μt, K] using hproductQ.2.1
  have hbadNull : μt {t : ℝ |
      ¬ ContDiff ℝ 1 (fun x : Phase d => v (t, x))} = 0 := by
    exact ae_iff.mp hv
  obtain ⟨N, hbadN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbadNull
  have hNae : ∀ᵐ t ∂μt, t ∉ N := by
    rw [ae_iff]
    simpa using hNzero
  have hNprod : ∀ᵐ z ∂μK, z.1 ∉ N := by
    have hrect : ∀ᵐ z ∂μK, z ∈ Nᶜ ×ˢ (Set.univ : Set (Phase d)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        ((MeasurableSet.compl hNmeas).prod MeasurableSet.univ)]
      filter_upwards [hNae] with t ht
      filter_upwards [] with x
      exact ⟨ht, Set.mem_univ x⟩
    filter_upwards [hrect] with z hz
    exact hz.1
  have hgood : ∀ᵐ z ∂μK, ContDiff ℝ 1 (fun x : Phase d => v (z.1, x)) := by
    filter_upwards [hNprod] with z hz
    by_contra hnot
    exact hz (hbadN hnot)
  have hgradEq : ∀ᵐ z ∂μK, GKEK.gradP ψ z = Q z := by
    filter_upwards [hgood] with z hz
    ext i
    simpa [ψ, Q, smul_eq_mul] using
      lionsLocalDeltaForcePairingGradientComponent U ε hε χ hχ β hβ v z.1 hz z.2 i
  have hgradmem : MemLp (GKEK.gradP ψ) 2 μK :=
    (memLp_congr_ae hgradEq).2 hQmem
  have hmajor : MemLp (fun z => ‖F z‖ * ‖GKEK.gradP ψ z‖) 1 μK :=
    MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hFmem'.norm hgradmem.norm
  have hpairAEM : AEStronglyMeasurable pair μK :=
    hFmem'.aestronglyMeasurable.inner hgradmem.aestronglyMeasurable
  have hpairMem : MemLp pair 1 μK := by
    apply hmajor.of_le hpairAEM
    filter_upwards with z
    change ‖inner ℝ (F z) (GKEK.gradP ψ z)‖ ≤
      ‖‖F z‖ * ‖GKEK.gradP ψ z‖‖
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      (norm_inner_le_norm (𝕜 := ℝ) (F z) (GKEK.gradP ψ z))
  have hpairInt : Integrable pair μK := memLp_one_iff_integrable.mp hpairMem
  have hμK : μK = μFull.restrict (Set.univ ×ˢ K) := by
    dsimp [μK, μFull, μt]
    rw [← Measure.prod_restrict (μ := volume.restrict (Ioo 0 T))
      (ν := volume) Set.univ K, Measure.restrict_univ]
  have hpairOn : IntegrableOn pair (Set.univ ×ˢ K) μFull := by
    change Integrable pair (μFull.restrict (Set.univ ×ˢ K))
    rw [← hμK]
    exact hpairInt
  have hgradZero : ∀ z, z.2 ∉ K → GKEK.gradP ψ z = 0 := by
    intro z hz
    exact lionsLocalDeltaForcePairingGradientZeroOffSupport
      U ε χ β v z.1 z.2 (by simpa [K] using hz)
  have hpairIntFull : Integrable pair μFull := by
    apply hpairOn.integrable_of_forall_notMem_eq_zero
    intro z hz
    have hzK : z.2 ∉ K := by
      intro hxK
      exact hz ⟨Set.mem_univ _, hxK⟩
    simp [pair, hgradZero z hzK]
  simpa [pair, μFull, μt, ψ] using hpairIntFull

end GKEK.Internal.Cauchy

end
