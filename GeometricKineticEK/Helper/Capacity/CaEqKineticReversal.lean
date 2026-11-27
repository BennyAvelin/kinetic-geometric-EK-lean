/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives

/-!
# Momentum reflection with reflected terminals (kinetic reversal)

Equation (ca:eq:kinetic-reversal). The finite-rate adjoint penalty evolution for the terminals
`A, B` and the forward penalty evolution for the reflected terminals `ℛA, ℛB` agree after composing
with the momentum reflection `ℛ`: by the transfer step in the proof of equation
(ca:eq:kinetic-adjoint) the reflected forward evolution is an adjoint strip solution with the same
data as the original adjoint evolution, the adjoint uniqueness of the adjoint and representatives
step in the proof of Lemma (ca:lem:pde-kinetic-evolution) makes the slices agree Gibbs-almost
everywhere, positive-time continuity upgrades this to every point, and the time and penalty limits
are unique. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Capacity

private theorem reversalReflection_involutive {d : ℕ} (x : GKEK.Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

private def reversalReflectionLinIso (d : ℕ) : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem reversalReflectionLinIso_apply {d : ℕ} (x : GKEK.Phase d) :
    reversalReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold reversalReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem reversalReflection_continuous {d : ℕ} :
    Continuous (GKEK.momentumReflection : GKEK.Phase d → GKEK.Phase d) :=
  (reversalReflectionLinIso d).continuous.congr fun x => reversalReflectionLinIso_apply x

private def reversalReflectionHomeo (d : ℕ) : GKEK.Phase d ≃ₜ GKEK.Phase d where
  toEquiv := Function.Involutive.toPerm GKEK.momentumReflection
    reversalReflection_involutive
  continuous_toFun := reversalReflection_continuous
  continuous_invFun := reversalReflection_continuous

private theorem reversalInterior_preimage {d : ℕ} (S : Set (GKEK.Phase d)) :
    interior (GKEK.momentumReflection ⁻¹' S) =
      GKEK.momentumReflection ⁻¹' interior S :=
  ((reversalReflectionHomeo d).preimage_interior S).symm

private theorem reversalImage_eq_preimage {d : ℕ} (S : Set (GKEK.Phase d)) :
    GKEK.momentumReflection '' S = GKEK.momentumReflection ⁻¹' S :=
  congrFun (Set.image_eq_preimage_of_inverse reversalReflection_involutive
    reversalReflection_involutive) S

private theorem reversalIndicator_preimage {d : ℕ} (S : Set (GKEK.Phase d))
    (x : GKEK.Phase d) :
    (GKEK.momentumReflection ⁻¹' S).indicator (fun _ => (1 : ℝ)) x =
      S.indicator (fun _ => (1 : ℝ)) (GKEK.momentumReflection x) := by
  by_cases hx : GKEK.momentumReflection x ∈ S
  · simp [Set.indicator, hx]
  · simp [Set.indicator, hx]

private theorem reversalVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

/-- A positive-time slice of a function continuous on `Ioi 0 ×ˢ univ` is continuous. -/
private theorem reversalSlice_continuous {d : ℕ} (u : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry u) (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {T : ℝ} (hT : 0 < T) : Continuous (u T) := by
  have hmap : MapsTo (fun y : GKEK.Phase d => (T, y)) (Set.univ : Set (GKEK.Phase d))
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    fun y _ => ⟨hT, Set.mem_univ _⟩
  have h := hcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
  exact continuousOn_univ.mp h

/-- Reflection-transfer plus adjoint uniqueness: the adjoint strip solution for `A, B` and the
reflected forward strip solution for `ℛ⁻¹ A, ℛ⁻¹ B` agree Gibbs-almost everywhere at time `T`. -/
private theorem reversalSlice_ae {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (κ0 : ℝ) (hκ0 : 0 < κ0)
    (A B ARef BRef : Set (GKEK.Phase d))
    (hARef : ARef = GKEK.momentumReflection ⁻¹' A)
    (hBRef : BRef = GKEK.momentumReflection ⁻¹' B)
    (uStar uRef : ℝ → GKEK.Phase d → ℝ) (T : ℝ) (hT : 0 < T)
    (hStar : IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
      (fun z => κ0 * A.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => κ0 * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x) uStar)
    (hRef : IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
      (fun z => κ0 * ARef.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => κ0 * (interior ARef ∪ interior BRef).indicator (fun _ => (1 : ℝ)) x) uRef) :
    uStar T =ᵐ[GKEK.gibbs U ε] fun x => uRef T (GKEK.momentumReflection x) := by
  obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  rcases GKEK.Internal.Cauchy.kineticAdjointTransfer hd U γ ε hγ hε with
    ⟨_basic, _stationary, _parabolic, _gradient, _hSolution, hSpecial⟩
  have hReflected : IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
      (fun z => κ0 * A.indicator (fun _ => (1 : ℝ)) z.2)
      (fun x => κ0 * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x)
      (fun t x => uRef t (GKEK.momentumReflection x)) := by
    refine (hSpecial T hT hUlip hU0 hConf κ0 hκ0 (interior A) (interior B)
      isOpen_interior.measurableSet isOpen_interior.measurableSet (fun _ => 0)
      (fun z => κ0 * A.indicator (fun _ => (1 : ℝ)) z.2)
      (fun t x => uRef t (GKEK.momentumReflection x))).mp ?_
    have hg : (fun z : ℝ × GKEK.Phase d =>
        κ0 * A.indicator (fun _ => (1 : ℝ)) (GKEK.momentumReflection z.2)) =
        fun z => κ0 * ARef.indicator (fun _ => (1 : ℝ)) z.2 := by
      funext z
      rw [hARef, reversalIndicator_preimage]
    have hκ : (fun x : GKEK.Phase d => κ0 * Set.indicator
        (GKEK.momentumReflection '' interior A ∪ GKEK.momentumReflection '' interior B)
        (fun _ => (1 : ℝ)) x) =
        fun x => κ0 * (interior ARef ∪ interior BRef).indicator (fun _ => (1 : ℝ)) x := by
      funext x
      rw [reversalImage_eq_preimage, reversalImage_eq_preimage, hARef, hBRef,
        reversalInterior_preimage, reversalInterior_preimage, ← Set.preimage_union,
        reversalIndicator_preimage]
    have hu : (fun (t : ℝ) (x : GKEK.Phase d) =>
        uRef t (GKEK.momentumReflection (GKEK.momentumReflection x))) = uRef := by
      funext t x
      rw [reversalReflection_involutive]
    simp only [hg, hκ, hu]
    exact hRef
  have hunique := (GKEK.Internal.Cauchy.pdeKineticEvolutionAdjointAndRepresentatives
    hd U γ ε hγ hε hUlip).2.2.2.2.2.2.2.2
  exact hunique T hT hU0 hConf _ _ _ hStar.data.2 uStar _ hStar hReflected T
    ⟨hT.le, le_rfl⟩

set_option linter.unusedVariables false in
/-- Equation (ca:eq:kinetic-reversal): momentum reflection with reflected terminals. The adjoint
finite-rate penalty evolution for `A, B` equals the forward one for `ℛ⁻¹ A, ℛ⁻¹ B` composed with the
momentum reflection at every positive time and point; the time limits (finite-rate potentials) and
the penalty limits (hard potentials) inherit the identity. -/
theorem kineticReversal {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (k : {r : ℝ // 0 < r} → {r : ℝ // 0 < r}) (hkinf :
    Tendsto (fun j => (k j).1) atTop atTop) (A B : {D : Set (GKEK.Phase d) //
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (ARef
    BRef : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hARef : ARef.1 = GKEK.momentumReflection ⁻¹' A.1) (hBRef : BRef.1 = GKEK.momentumReflection
    ⁻¹' B.1) (uStar uRef : {r : ℝ // 0 < r} → ℝ → GKEK.Phase d → ℝ) (hStarRate hRefRate : {r : ℝ
    // 0 < r} → GKEK.Phase d → ℝ) (hStar hRef : GKEK.Phase d → ℝ) (hStarStrip : ∀ j T, 0 < T →
    IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0) (fun z => (k j).1 * A.1.indicator (fun
    _ => (1 : ℝ)) z.2) (fun x => (k j).1 * (interior A.1 ∪ interior B.1).indicator (fun _ =>
    (1 : ℝ)) x) (uStar j)) (hRefStrip : ∀ j T, 0 < T → IsKineticCauchySolution .forward U γ ε T
    (fun _ => 0) (fun z => (k j).1 * ARef.1.indicator (fun _ => (1 : ℝ)) z.2) (fun x => (k j).1 *
    (interior ARef.1 ∪ interior BRef.1).indicator (fun _ => (1 : ℝ)) x) (uRef j)) (hcontStar : ∀
    j, ContinuousOn (Function.uncurry (uStar j)) (Ioi 0 ×ˢ Set.univ)) (hcontRef : ∀ j,
    ContinuousOn (Function.uncurry (uRef j)) (Ioi 0 ×ˢ Set.univ)) (hpointStar : ∀ j x, Tendsto
    (fun T => uStar j T x) atTop (𝓝 (hStarRate j x))) (hpointRef : ∀ j x, Tendsto (fun T => uRef
    j T x) atTop (𝓝 (hRefRate j x))) (hhardStar : ∀ x, Tendsto (fun j : {r : ℝ // 0 < r} =>
    hStarRate j x) atTop (𝓝 (hStar x))) (hhardRef : ∀ x, Tendsto (fun j : {r : ℝ // 0 < r} =>
    hRefRate j x) atTop (𝓝 (hRef x))) : (∀ j T, 0 < T → ∀ x, uStar j T x = uRef j T
    (GKEK.momentumReflection x)) ∧ (∀ j x, hStarRate j x = hRefRate j (GKEK.momentumReflection
    x)) ∧ ∀ x, hStar x = hRef (GKEK.momentumReflection x) := by
  classical
  have hslice : ∀ j T, 0 < T → ∀ x,
      uStar j T x = uRef j T (GKEK.momentumReflection x) := by
    intro j T hT
    have hae := reversalSlice_ae hd U hUlip hU0 hUconf γ ε hγ hε (k j).1 (k j).2 A.1 B.1
      ARef.1 BRef.1 hARef hBRef (uStar j) (uRef j) T hT (hStarStrip j T hT) (hRefStrip j T hT)
    let instReversalGibbsOpenPos : (GKEK.gibbs U ε).IsOpenPosMeasure :=
      (reversalVolumeAbsolutelyContinuousGibbs U ε hUlip).isOpenPosMeasure
    have hc1 : Continuous (uStar j T) := reversalSlice_continuous (uStar j) (hcontStar j) hT
    have hc2 : Continuous (fun x => uRef j T (GKEK.momentumReflection x)) :=
      (reversalSlice_continuous (uRef j) (hcontRef j) hT).comp reversalReflection_continuous
    exact fun x => congrFun ((hc1.ae_eq_iff_eq (GKEK.gibbs U ε) hc2).mp hae) x
  have hrate : ∀ j x, hStarRate j x = hRefRate j (GKEK.momentumReflection x) := by
    intro j x
    have h2 : Tendsto (fun T => uStar j T x) atTop
        (𝓝 (hRefRate j (GKEK.momentumReflection x))) :=
      (hpointRef j (GKEK.momentumReflection x)).congr'
        (eventually_atTop.2 ⟨1, fun T hT => (hslice j T (by linarith) x).symm⟩)
    exact tendsto_nhds_unique (hpointStar j x) h2
  refine ⟨hslice, hrate, fun x => ?_⟩
  have h2 : Tendsto (fun j : {r : ℝ // 0 < r} => hStarRate j x) atTop
      (𝓝 (hRef (GKEK.momentumReflection x))) := by
    simpa only [hrate] using hhardRef (GKEK.momentumReflection x)
  exact tendsto_nhds_unique (hhardStar x) h2

end GKEK.Internal.Capacity

end
