/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.SmoothWeightedIdentity
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryDerivativesCongr
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Local weighted pairing balance
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem localPairing_weightedBalance_continuousBound {d : ℕ}
    {K : Set (Phase d)} (hK : IsCompact K) (f : Phase d → ℝ)
    (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem localPairing_weightedBalance_integrableProductOn {d : ℕ}
    {K : Set (Phase d)} (hK : IsCompact K) (f s : Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict K)) (hs : Continuous s) :
    Integrable (fun x => f x * s x) (volume.restrict K) := by
  set_option linter.style.haveILetI false in
    letI localPairingWeightedBalanceFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
    obtain ⟨C, hC0, hC⟩ := localPairing_weightedBalance_continuousBound hK s hs
    have hsBound : ∀ᵐ x ∂(volume.restrict K), ‖s x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hC x hx
    have hsMem : MemLp s 2 (volume.restrict K) :=
      MemLp.of_bound hs.aestronglyMeasurable C hsBound
    exact hf.integrable_mul hsMem

private theorem localPairing_weightedBalance_gibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) := hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact houter.comp hham

private theorem localPairing_weightedBalance_integrableGibbs {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) (q : Phase d → ℝ)
    (hqK : Integrable q (volume.restrict K)) (hqzero : ∀ x ∉ K, q x = 0) :
    Integrable q (GKEK.gibbs U ε) ∧
      Integrable (fun x => GKEK.gibbsDensity U ε x * q x) volume := by
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρcont : Continuous ρ := localPairing_weightedBalance_gibbsDensityContinuous U ε hLip
  obtain ⟨C, _hC0, hC⟩ := localPairing_weightedBalance_continuousBound hK ρ hρcont
  have hρqK : Integrable (fun x => ρ x * q x) (volume.restrict K) := by
    refine hqK.bdd_mul (c := C) ?_ ?_
    · exact hρcont.measurable.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hC x hx
  have hρq : Integrable (fun x => ρ x * q x) volume := by
    have hInd : Integrable (K.indicator (fun x => ρ x * q x)) volume :=
      (integrable_indicator_iff hK.measurableSet).2 hρqK
    have heq : K.indicator (fun x => ρ x * q x) = fun x => ρ x * q x := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hqzero x hx]
    rw [heq] at hInd
    exact hInd
  have hρmeas : Measurable (fun x : Phase d => ENNReal.ofReal (ρ x)) :=
    hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  have hqG : Integrable q (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    apply (integrable_withDensity_iff hρmeas hρtop).2
    have heq : (fun x : Phase d => q x * (ENNReal.ofReal (ρ x)).toReal) =
        fun x => ρ x * q x := by
      funext x
      have hρnn : 0 ≤ ρ x := Real.exp_nonneg _
      rw [ENNReal.toReal_ofReal hρnn]
      ring
    rw [heq]
    exact hρq
  refine ⟨hqG, ?_⟩
  simpa [ρ] using hρq

private theorem localPairing_weightedBalance_integralGibbs {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (q : Phase d → ℝ) (_hq : Integrable q (GKEK.gibbs U ε)) :
    (∫ x, q x ∂GKEK.gibbs U ε) =
      ∫ x, GKEK.gibbsDensity U ε x * q x ∂volume := by
  rw [GKEK.gibbs, integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards with x
    have hρ : 0 ≤ GKEK.gibbsDensity U ε x := Real.exp_nonneg _
    change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal * q x = _
    rw [ENNReal.toReal_ofReal hρ]
  · exact (localPairing_weightedBalance_gibbsDensityContinuous U ε hLip).measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

private theorem localPairing_weightedBalance_operatorMemLp {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ a b : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    let K := tsupport χ
    MemLp (fun x => -GKEK.generator U γ ε (fun z => a z.2) (0, x)) 2 (volume.restrict K) ∧
      MemLp (fun x => -GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) 2 (volume.restrict K) := by
  classical
  dsimp only
  let K := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  obtain ⟨η, hηsmooth, _hηrange, hηone, hηcompact, _hηsupport⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ K)
  let A : Phase d → ℝ := fun x => η x * a x
  let B : Phase d → ℝ := fun x => η x * b x
  have hA : IsPhaseTest A := ⟨hηsmooth.mul ha, hηcompact.mul_right⟩
  have hB : IsPhaseTest B := ⟨hηsmooth.mul hb, hηcompact.mul_right⟩
  have hgenPair := kineticCauchySmoothLebesguePairing U γ ε hγ hε hLip A A hA hA .forward
  have hadjPair := kineticCauchySmoothLebesguePairing U γ ε hγ hε hLip B B hB hB .adjoint
  have hgenA : MemLp (fun x => GKEK.generator U γ ε (fun z => A z.2) (0, x)) 2 volume := by
    simpa using hgenPair.1
  have hadjB : MemLp (fun x => GKEK.adjOp U γ ε (fun z => B z.2) (0, x)) 2 volume := by
    simpa using hadjPair.1
  have hgenAe : (fun x => -GKEK.generator U γ ε (fun z => a z.2) (0, x)) =ᵐ[
      volume.restrict K] fun x => -GKEK.generator U γ ε (fun z => A z.2) (0, x) := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with x
    intro hxK
    have heq : A =ᶠ[𝓝 x] a := by
      filter_upwards [hηone x hxK] with y hy
      simp [A, hy]
    have hder := lionsStationaryDerivatives_congr A a x
      (hA.1.contDiffAt.of_le (by norm_num)) heq
    have hgen : GKEK.generator U γ ε (fun z => A z.2) (0, x) =
        GKEK.generator U γ ε (fun z => a z.2) (0, x) := by
      simp [GKEK.generator, hder.1, hder.2.1, hder.2.2]
    simp [hgen]
  have hadjAe : (fun x => -GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) =ᵐ[
      volume.restrict K] fun x => -GKEK.adjOp U γ ε (fun z => B z.2) (0, x) := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards with x
    intro hxK
    have heq : B =ᶠ[𝓝 x] b := by
      filter_upwards [hηone x hxK] with y hy
      simp [B, hy]
    have hder := lionsStationaryDerivatives_congr B b x
      (hB.1.contDiffAt.of_le (by norm_num)) heq
    have hadj : GKEK.adjOp U γ ε (fun z => B z.2) (0, x) =
        GKEK.adjOp U γ ε (fun z => b z.2) (0, x) := by
      simp [GKEK.adjOp, hder.1, hder.2.1, hder.2.2]
    simp [hadj]
  constructor
  · exact (memLp_congr_ae hgenAe).2 <| hgenA.neg.mono_measure Measure.restrict_le_self
  · exact (memLp_congr_ae hadjAe).2 <| hadjB.neg.mono_measure Measure.restrict_le_self

/-- A step in the proof of equation (ca:eq:local-pairing): the localized weighted forward-adjoint
identity remains valid after adding the two local divergence corrections. -/
theorem localPairing_weightedBalance {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ a b f g D E : Phase d → ℝ)
    (hχ : IsPhaseTest χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hf : MemLp f 2 (volume.restrict (tsupport χ)))
    (hg : MemLp g 2 (volume.restrict (tsupport χ)))
    (hforward : ∀ᵐ x ∂(volume.restrict (tsupport χ)),
      -GKEK.generator U γ ε (fun z => a z.2) (0, x) = f x + D x)
    (hadjoint : ∀ᵐ x ∂(volume.restrict (tsupport χ)),
      -GKEK.adjOp U γ ε (fun z => b z.2) (0, x) = g x - E x) :
    (∫ x, χ x * (f x * b x - a x * g x) ∂GKEK.gibbs U ε) +
        (∫ x, χ x * b x * D x ∂GKEK.gibbs U ε) +
        (∫ x, χ x * a x * E x ∂GKEK.gibbs U ε) =
      (∫ x, a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x)
        ∂GKEK.gibbs U ε) +
        γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) - a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (Phase d) := volume.restrict K
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hρcont : Continuous ρ := localPairing_weightedBalance_gibbsDensityContinuous U ε hLip
  have hρbound := localPairing_weightedBalance_continuousBound hK ρ hρcont
  have hχzero : ∀ x ∉ K, χ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (by
      intro hxK
      exact hx (by simpa [K] using hxK))
  have hOperators := localPairing_weightedBalance_operatorMemLp U γ ε hγ hε hLip χ a b
    hχ ha hb
  dsimp only at hOperators
  have hDae : D =ᵐ[μK] fun x =>
      -GKEK.generator U γ ε (fun z => a z.2) (0, x) - f x := by
    filter_upwards [hforward] with x hx
    linarith
  have hEae : E =ᵐ[μK] fun x =>
      g x - (-GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) := by
    filter_upwards [hadjoint] with x hx
    linarith
  have hD : MemLp D 2 μK := by
    apply (memLp_congr_ae hDae).2
    exact hOperators.1.sub hf
  have hE : MemLp E 2 μK := by
    apply (memLp_congr_ae hEae).2
    exact hg.sub hOperators.2
  have hχb : Continuous (fun x : Phase d => χ x * b x) := hχ.1.continuous.mul hb.continuous
  have hχa : Continuous (fun x : Phase d => χ x * a x) := hχ.1.continuous.mul ha.continuous
  let qfg : Phase d → ℝ := fun x => χ x * (f x * b x - a x * g x)
  let qD : Phase d → ℝ := fun x => χ x * b x * D x
  let qE : Phase d → ℝ := fun x => χ x * a x * E x
  let qSmooth : Phase d → ℝ := fun x =>
    χ x * ((-GKEK.generator U γ ε (fun z => a z.2) (0, x)) * b x -
      a x * (-GKEK.adjOp U γ ε (fun z => b z.2) (0, x)))
  have hqfbK : Integrable (fun x => f x * (χ x * b x)) μK :=
    localPairing_weightedBalance_integrableProductOn hK f (fun x => χ x * b x) hf hχb
  have haqgK : Integrable (fun x => g x * (χ x * a x)) μK :=
    localPairing_weightedBalance_integrableProductOn hK g (fun x => χ x * a x) hg hχa
  have hqDK : Integrable (fun x => D x * (χ x * b x)) μK :=
    localPairing_weightedBalance_integrableProductOn hK D (fun x => χ x * b x) hD hχb
  have hqEK : Integrable (fun x => E x * (χ x * a x)) μK :=
    localPairing_weightedBalance_integrableProductOn hK E (fun x => χ x * a x) hE hχa
  have hqfgK : Integrable qfg μK := by
    have hEq : qfg = (fun x => f x * (χ x * b x)) - fun x => g x * (χ x * a x) := by
      funext x
      dsimp [qfg]
      ring
    rw [hEq]
    exact hqfbK.sub haqgK
  have hqDK' : Integrable qD μK := by
    apply hqDK.congr
    filter_upwards with x
    dsimp [qD]
    ring
  have hqEK' : Integrable qE μK := by
    apply hqEK.congr
    filter_upwards with x
    dsimp [qE]
    ring
  have hqSmK : Integrable qSmooth μK := by
    have hleft : Integrable (fun x =>
        (-GKEK.generator U γ ε (fun z => a z.2) (0, x)) * (χ x * b x)) μK :=
      localPairing_weightedBalance_integrableProductOn hK
        (fun x => -GKEK.generator U γ ε (fun z => a z.2) (0, x)) (fun x => χ x * b x)
        hOperators.1 hχb
    have hright : Integrable (fun x =>
        (-GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) * (χ x * a x)) μK :=
      localPairing_weightedBalance_integrableProductOn hK
        (fun x => -GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) (fun x => χ x * a x)
        hOperators.2 hχa
    have hEq : qSmooth = (fun x =>
        (-GKEK.generator U γ ε (fun z => a z.2) (0, x)) * (χ x * b x)) -
          fun x => (-GKEK.adjOp U γ ε (fun z => b z.2) (0, x)) * (χ x * a x) := by
      funext x
      dsimp [qSmooth]
      ring
    rw [hEq]
    exact hleft.sub hright
  have hqfgG := localPairing_weightedBalance_integrableGibbs U ε hLip hK qfg hqfgK
    (by intro x hx; simp [qfg, hχzero x hx])
  have hqDG := localPairing_weightedBalance_integrableGibbs U ε hLip hK qD hqDK'
    (by intro x hx; simp [qD, hχzero x hx])
  have hqEG := localPairing_weightedBalance_integrableGibbs U ε hLip hK qE hqEK'
    (by intro x hx; simp [qE, hχzero x hx])
  have hqSmG := localPairing_weightedBalance_integrableGibbs U ε hLip hK qSmooth hqSmK
    (by intro x hx; simp [qSmooth, hχzero x hx])
  have hqfgρ := hqfgG.2
  have hqDρ := hqDG.2
  have hqEρ := hqEG.2
  have hqSmρ := hqSmG.2
  change Integrable (fun x => ρ x * qfg x) volume at hqfgρ
  change Integrable (fun x => ρ x * qD x) volume at hqDρ
  change Integrable (fun x => ρ x * qE x) volume at hqEρ
  change Integrable (fun x => ρ x * qSmooth x) volume at hqSmρ
  have hfwFull : ∀ᵐ x ∂volume, x ∈ K →
      -GKEK.generator U γ ε (fun z => a z.2) (0, x) = f x + D x :=
    (ae_restrict_iff' hKmeas).mp hforward
  have hadFull : ∀ᵐ x ∂volume, x ∈ K →
      -GKEK.adjOp U γ ε (fun z => b z.2) (0, x) = g x - E x :=
    (ae_restrict_iff' hKmeas).mp hadjoint
  have hsumAe : (fun x => ρ x * (qfg x + qD x + qE x)) =ᵐ[volume]
      fun x => ρ x * qSmooth x := by
    filter_upwards [hfwFull, hadFull] with x hfwd hadj
    by_cases hx : x ∈ K
    · have hfwdx := hfwd hx
      have hadjx := hadj hx
      dsimp [qfg, qD, qE, qSmooth]
      rw [hfwdx, hadjx]
      ring
    · simp [qfg, qD, qE, qSmooth, hχzero x hx]
  have hsumρ : Integrable (fun x => ρ x * (qfg x + qD x + qE x)) volume := by
    exact hqfgρ.add (hqDρ.add hqEρ) |>.congr
      (Filter.Eventually.of_forall fun x => by dsimp; ring)
  have hIntDE :
      (∫ x, ρ x * qD x + ρ x * qE x ∂volume) =
        (∫ x, ρ x * qD x ∂volume) + (∫ x, ρ x * qE x ∂volume) :=
    integral_add hqDρ hqEρ
  have hIntFGDE :
      (∫ x, ρ x * qfg x + (ρ x * qD x + ρ x * qE x) ∂volume) =
        (∫ x, ρ x * qfg x ∂volume) +
          (∫ x, ρ x * qD x + ρ x * qE x ∂volume) :=
    integral_add hqfgρ (hqDρ.add hqEρ)
  calc
    (∫ x, qfg x ∂GKEK.gibbs U ε) + (∫ x, qD x ∂GKEK.gibbs U ε) +
        (∫ x, qE x ∂GKEK.gibbs U ε)
        = (∫ x, ρ x * qfg x ∂volume) + (∫ x, ρ x * qD x ∂volume) +
          (∫ x, ρ x * qE x ∂volume) := by
            rw [localPairing_weightedBalance_integralGibbs U ε hLip qfg hqfgG.1,
              localPairing_weightedBalance_integralGibbs U ε hLip qD hqDG.1,
              localPairing_weightedBalance_integralGibbs U ε hLip qE hqEG.1]
    _ = ∫ x, ρ x * (qfg x + qD x + qE x) ∂volume := by
          calc
            _ = (∫ x, ρ x * qfg x ∂volume) +
                ((∫ x, ρ x * qD x ∂volume) + (∫ x, ρ x * qE x ∂volume)) := by ring
            _ = ∫ x, ρ x * qfg x + (ρ x * qD x + ρ x * qE x) ∂volume := by
                  rw [← hIntDE]
                  exact hIntFGDE.symm
            _ = ∫ x, ρ x * (qfg x + qD x + qE x) ∂volume := by
                  apply integral_congr_ae
                  filter_upwards with x
                  ring
    _ = ∫ x, ρ x * qSmooth x ∂volume := integral_congr_ae hsumAe
    _ = ∫ x, qSmooth x ∂GKEK.gibbs U ε := by
          symm
          exact localPairing_weightedBalance_integralGibbs U ε hLip qSmooth hqSmG.1
    _ = (∫ x, a x * b x * hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε) +
        γ * ε * ∫ x, inner ℝ
          (b x • gradP (fun z => a z.2) (0, x) - a x • gradP (fun z => b z.2) (0, x))
          (gradP (fun z => χ z.2) (0, x)) ∂GKEK.gibbs U ε := by
          simpa [qSmooth] using
            (localPairing_smoothWeightedIdentity U γ ε hγ hε hLip χ a b hχ ha hb)

end GKEK.Internal.Cauchy

end
