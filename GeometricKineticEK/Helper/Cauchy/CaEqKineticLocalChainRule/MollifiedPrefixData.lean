/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta
public import GeometricKineticEK.Helper.Cauchy.LcEqLocalDelta.AdjointCutoff
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.PhaseSliceAgreement
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.WeightedStripLocal

/-!
# Prefix identities for the spatially mollified chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem kineticLocalChainRuleFullIntegralEqRestrict
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    (hK : MeasurableSet K) (f : α → ℝ)
    (hzero : ∀ x, x ∉ K → f x = 0) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ.restrict K) := by
  rw [← integral_indicator hK]
  congr 1
  funext x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem kineticLocalChainRuleClosedOpenTimeRestrict {t : ℝ} :
    volume.restrict (Icc 0 t) = volume.restrict (Ioo 0 t) := by
  apply Measure.restrict_congr_set
  have hzero : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
    apply ae_iff.mpr
    simp
  have htop : ∀ᵐ s : ℝ ∂volume, s ≠ t := by
    apply ae_iff.mpr
    simp
  filter_upwards [hzero, htop] with s hs0 hst
  simp only [Set.mem_Icc, Set.mem_Ioo]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨lt_of_le_of_ne hs (Ne.symm hs0), lt_of_le_of_ne ht hst⟩
  · rintro ⟨hs, ht⟩
    exact ⟨hs.le, ht.le⟩

private theorem kineticLocalChainRuleIccIooIntegral {t : ℝ} (g : ℝ → ℝ) :
    ∫ s in Icc 0 t, g s ∂volume = ∫ s in Ioo 0 t, g s ∂volume := by
  rw [kineticLocalChainRuleClosedOpenTimeRestrict]

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule); derived from the localized
mollified identity and the local chain-rule calculation. -/
theorem kineticLocalChainRuleMollifiedPrefixData {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {a : ℝ // 0 < a})
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ a, 0 ≤ deriv (deriv β) a ∧ deriv (deriv β) a ≤ 1)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    let ν := (GKEK.gibbs U ε).restrict (tsupport χ)
    let A := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
    let b := fun n (z : ℝ × Phase d) =>
      spacetimePhaseMollify φ (δ n) r z.1 z.2 -
        commutator (Function.uncurry u) .forward γ φ (δ n) z.1 z.2
    ∃ v : ℕ → ℝ × Phase d → ℝ,
      (∀ n, ∀ᵐ a ∂volume.restrict (Ioo 0 T),
        ∀ x, v n (a, x) = spacetimePhaseMollify φ (δ n)
          (Function.uncurry u) a x) ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (∫ x, χ x * β (phaseMollify φ (δ n) (u t) x)
          ∂GKEK.gibbs U ε) =
          (∫ x, χ x * β (phaseMollify φ (δ n) f x)
            ∂GKEK.gibbs U ε) +
            (((∫ a in Ioo 0 t, ∫ x, β (v n (a, x)) * A x ∂ν ∂volume) +
              (∫ a in Ioo 0 t, ∫ x,
                χ x * deriv β (v n (a, x)) * b n (a, x) ∂ν ∂volume) -
              γ * ε * (∫ a in Ioo 0 t, ∫ x,
                χ x * deriv (deriv β) (v n (a, x)) *
                  ‖GKEK.gradP (v n) (a, x)‖ ^ 2 ∂ν ∂volume)) -
              (∫ a in Ioo 0 t, ∫ x,
                inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) a x)
                  (GKEK.gradP (fun z =>
                    χ z.2 * deriv β (v n z) * GKEK.gibbsDensity U ε z.2)
                    (a, x)) ∂volume ∂volume))) := by
  classical
  have hgraph' := hgraph
  obtain ⟨_, huMem, _, _⟩ := hgraph
  have huLocal : LocallyIntegrableOn (Function.uncurry u)
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (volume.prod volume) :=
    lionsLocallyIntegrableOn_of_gibbsMemLp U ε T hε hLip
      (Function.uncurry u) huMem
  let hex : ∀ n, ∃ w : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        w z = spacetimePhaseMollify φ (δ n)
          (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => w (t, x))) ∧
      (∀ x, w (0, x) = phaseMollify φ (δ n) f x) ∧
      ∀ t ∈ Icc 0 T,
        (∫ x, χ x * β (w (t, x)) ∂GKEK.gibbs U ε) +
            γ * ε * (∫ s in Icc 0 t,
              ∫ x, χ x * deriv (deriv β) (w (s, x)) *
                ‖GKEK.gradP w (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
          (∫ x, χ x * β (phaseMollify φ (δ n) f x) ∂GKEK.gibbs U ε) +
            (∫ s in Icc 0 t,
              ∫ x, β (w (s, x)) *
                GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                  ∂GKEK.gibbs U ε ∂volume) +
            (∫ s in Icc 0 t,
              ∫ x, χ x * deriv β (w (s, x)) *
                (spacetimePhaseMollify φ (δ n) r s x -
                  commutator (Function.uncurry u) .forward γ φ (δ n) s x)
                ∂GKEK.gibbs U ε ∂volume) -
            (∫ s in Icc 0 t,
              ∫ x, inner ℝ
                (forceCommutator U φ (δ n) (Function.uncurry u) s x)
                (GKEK.gradP (fun z => χ z.2 * deriv β (w z) *
                  GKEK.gibbsDensity U ε z.2) (s, x))
                ∂volume ∂volume) := by
    intro n
    exact lionsLocalDelta hd U γ ε T hγ hε hT hLip hU0 hConf u r f hf hr
      hgraph' hweak φ hφ (δ n) β hβ hβ0 hβ'0 hβ'' χ hχ
  let v : ℕ → ℝ × Phase d → ℝ := fun n => Classical.choose (hex n)
  have hvAE (n : ℕ) :
      ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        v n z = spacetimePhaseMollify φ (δ n)
          (Function.uncurry u) z.1 z.2 :=
    (Classical.choose_spec (hex n)).1
  have hvSmooth (n : ℕ) (t : ℝ) :
      ContDiff ℝ ∞ (fun x : Phase d => v n (t, x)) :=
    (Classical.choose_spec (hex n)).2.1 t
  have hvSlices (n : ℕ) :
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
        v n (t, x) = spacetimePhaseMollify φ (δ n)
          (Function.uncurry u) t x := by
    exact lionsAe_eq_phaseMollify_slices (Ioo 0 T) isOpen_Ioo φ hφ (δ n)
      (Function.uncurry u) (v n) huLocal (fun t => (hvSmooth n t).continuous)
      (hvAE n)
  have hK : IsCompact (tsupport χ) := hχ.2.isCompact
  have hKmeas : MeasurableSet (tsupport χ) := hK.measurableSet
  have hχzero (x : Phase d) (hx : x ∉ tsupport χ) : χ x = 0 := by
    by_contra hne
    exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
  let A : Phase d → ℝ := fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hAdjointCutoff := lionsLocalDeltaAdjointCutoff U γ ε hγ hε hLip χ
    ⟨hχ.1.of_le (by norm_num), hχ.2⟩
  have hAsupport : Function.support A ⊆ tsupport χ := by
    simpa only [A] using hAdjointCutoff.2.1
  have hAzero (x : Phase d) (hx : x ∉ tsupport χ) : A x = 0 := by
    by_contra hne
    exact hx (hAsupport (Function.mem_support.mpr hne))
  let ν : Measure (Phase d) := (GKEK.gibbs U ε).restrict (tsupport χ)
  have hEndpoint (n : ℕ) (t : ℝ)
      (ht : ∀ x, v n (t, x) = spacetimePhaseMollify φ (δ n)
        (Function.uncurry u) t x) :
      (∫ x, χ x * β (v n (t, x)) ∂GKEK.gibbs U ε) =
        ∫ x, χ x * β (phaseMollify φ (δ n) (u t) x)
          ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    rw [ht x]
    rfl
  have hAdjointFiber (n : ℕ) (s : ℝ) :
      (∫ x, β (v n (s, x)) * A x ∂GKEK.gibbs U ε) =
        ∫ x, β (v n (s, x)) * A x ∂ν := by
    exact kineticLocalChainRuleFullIntegralEqRestrict hKmeas _
      (fun x hx => by rw [hAzero x hx, mul_zero])
  have hSourceFiber (n : ℕ) (s : ℝ) :
      (∫ x, χ x * deriv β (v n (s, x)) *
          (spacetimePhaseMollify φ (δ n) r s x -
            commutator (Function.uncurry u) .forward γ φ (δ n) s x)
          ∂GKEK.gibbs U ε) =
        ∫ x, χ x * deriv β (v n (s, x)) *
          (spacetimePhaseMollify φ (δ n) r s x -
            commutator (Function.uncurry u) .forward γ φ (δ n) s x) ∂ν := by
    exact kineticLocalChainRuleFullIntegralEqRestrict hKmeas _
      (fun x hx => by rw [hχzero x hx, zero_mul, zero_mul])
  have hDissipationFiber (n : ℕ) (s : ℝ) :
      (∫ x, χ x * deriv (deriv β) (v n (s, x)) *
          ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
          ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂ν := by
    exact kineticLocalChainRuleFullIntegralEqRestrict hKmeas _
      (fun x hx => by rw [hχzero x hx, zero_mul, zero_mul])
  have hAdjointIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, β (v n (s, x)) * A x
        ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, β (v n (s, x)) * A x ∂ν ∂volume := by
    congr 1
    funext s
    exact hAdjointFiber n s
  have hSourceIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, χ x * deriv β (v n (s, x)) *
        (spacetimePhaseMollify φ (δ n) r s x -
          commutator (Function.uncurry u) .forward γ φ (δ n) s x)
        ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, χ x * deriv β (v n (s, x)) *
          (spacetimePhaseMollify φ (δ n) r s x -
            commutator (Function.uncurry u) .forward γ φ (δ n) s x)
          ∂ν ∂volume := by
    congr 1
    funext s
    exact hSourceFiber n s
  have hDissipationIcc (n : ℕ) (t : ℝ) :
      (∫ s in Icc 0 t, ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
        ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) =
        ∫ s in Icc 0 t, ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
          ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂ν ∂volume := by
    congr 1
    funext s
    exact hDissipationFiber n s
  refine ⟨v, ?_, ?_⟩
  · intro n
    exact hvSlices n
  · intro n
    filter_upwards [hvSlices n, ae_restrict_mem measurableSet_Ioo] with t hslice ht
    have hIdentity := (Classical.choose_spec (hex n)).2.2.2 t
      ⟨ht.1.le, ht.2.le⟩
    rw [hEndpoint n t hslice] at hIdentity
    rw [hAdjointIcc n t, hSourceIcc n t, hDissipationIcc n t] at hIdentity
    rw [kineticLocalChainRuleIccIooIntegral (fun s =>
        ∫ x, β (v n (s, x)) * A x ∂ν),
      kineticLocalChainRuleIccIooIntegral (fun s =>
        ∫ x, χ x * deriv β (v n (s, x)) *
          (spacetimePhaseMollify φ (δ n) r s x -
            commutator (Function.uncurry u) .forward γ φ (δ n) s x) ∂ν),
      kineticLocalChainRuleIccIooIntegral (fun s =>
        ∫ x, χ x * deriv (deriv β) (v n (s, x)) *
          ‖GKEK.gradP (v n) (s, x)‖ ^ 2 ∂ν),
      kineticLocalChainRuleIccIooIntegral (fun s =>
        ∫ x, inner ℝ (forceCommutator U φ (δ n) (Function.uncurry u) s x)
          (GKEK.gradP (fun z => χ z.2 * deriv β (v n z) *
            GKEK.gibbsDensity U ε z.2) (s, x)) ∂volume)] at hIdentity
    linear_combination hIdentity

end GKEK.Internal.Cauchy

end
