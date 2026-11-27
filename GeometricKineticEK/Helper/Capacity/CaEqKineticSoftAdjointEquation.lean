/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticAdjointTransfer
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionAdjointAndRepresentatives
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftEquation
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeAveragedEnergy
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeLimitPointwise
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTimeMonotonicity
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryHolder
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftStationaryUniqueness

/-! # The stationary adjoint equation for the kinetic soft penalty -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private def kineticSoftAdjointReflectionLinIso (d : ℕ) :
    GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d)) (LinearIsometryEquiv.neg ℝ)

private theorem kineticSoftAdjointReflectionLinIso_apply {d : ℕ}
    (x : GKEK.Phase d) :
    kineticSoftAdjointReflectionLinIso d x = GKEK.momentumReflection x := by
  unfold kineticSoftAdjointReflectionLinIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private def kineticSoftAdjointReflectionHomeomorph (d : ℕ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d :=
  (kineticSoftAdjointReflectionLinIso d).toHomeomorph

private theorem kineticSoftAdjointReflectionHomeomorph_apply {d : ℕ}
    (x : GKEK.Phase d) :
    kineticSoftAdjointReflectionHomeomorph d x = GKEK.momentumReflection x := by
  unfold kineticSoftAdjointReflectionHomeomorph
  exact kineticSoftAdjointReflectionLinIso_apply x

private theorem kineticSoftAdjointReflection_involutive {d : ℕ}
    (x : GKEK.Phase d) :
    GKEK.momentumReflection (GKEK.momentumReflection x) = x := by
  simp only [GKEK.momentumReflection, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, neg_neg]

private theorem kineticSoftAdjointReflectionImagePreimage {d : ℕ}
    (S : Set (GKEK.Phase d)) :
    GKEK.momentumReflection '' (GKEK.momentumReflection ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨GKEK.momentumReflection x, ?_, kineticSoftAdjointReflection_involutive x⟩
    simpa only [Set.mem_preimage, kineticSoftAdjointReflection_involutive] using hx

private theorem kineticSoftAdjointReflectionPreimageInterior {d : ℕ}
    (S : Set (GKEK.Phase d)) :
    interior (GKEK.momentumReflection ⁻¹' S) =
      GKEK.momentumReflection ⁻¹' interior S := by
  have h := (kineticSoftAdjointReflectionHomeomorph d).preimage_interior S
  have hfun : (kineticSoftAdjointReflectionHomeomorph d :
      GKEK.Phase d → GKEK.Phase d) = GKEK.momentumReflection :=
    funext kineticSoftAdjointReflectionHomeomorph_apply
  rw [hfun] at h
  exact h.symm

private theorem kineticSoftAdjointReflectionDomainClosure {d : ℕ}
    (A : Set (GKEK.Phase d)) (hA : IsBoundedLipschitzDomainClosure A) :
    IsBoundedLipschitzDomainClosure (GKEK.momentumReflection ⁻¹' A) := by
  obtain ⟨Ω, hΩ, hAcl⟩ := hA
  let R : GKEK.Phase d ≃ᵃⁱ[ℝ] GKEK.Phase d :=
    (kineticSoftAdjointReflectionLinIso d).toAffineIsometryEquiv
  have hR (x : GKEK.Phase d) : R x = GKEK.momentumReflection x :=
    kineticSoftAdjointReflectionLinIso_apply x
  have hRfun : (R : GKEK.Phase d → GKEK.Phase d) = GKEK.momentumReflection :=
    funext hR
  have hRinvol (x : GKEK.Phase d) : R (R x) = x := by
    rw [hR, hR]
    exact kineticSoftAdjointReflection_involutive x
  have hPre : R ⁻¹' Ω = R '' Ω := by
    ext x
    constructor
    · intro hx
      exact ⟨R x, hx, hRinvol x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [hRinvol y] using hy
  have hReflectDomain : IsBoundedLipschitzDomain (R '' Ω) := by
    refine ⟨?_, hΩ.2.1.image R R.toHomeomorph.continuous.continuousOn,
      hΩ.2.2.image R⟩
    exact R.isometry.lipschitzWith.isBounded_image hΩ.1
  have hClosure : R ⁻¹' closure Ω = closure (R ⁻¹' Ω) := by
    simpa only [AffineIsometryEquiv.coe_toHomeomorph] using
      R.toHomeomorph.preimage_closure Ω
  refine ⟨R '' Ω, hReflectDomain, ?_⟩
  rw [hAcl, ← hRfun, hClosure, hPre]

private theorem kineticSoftAdjoint_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hham : Continuous (fun x : GKEK.Phase d => GKEK.ham U x) := by
    unfold GKEK.ham
    exact (hUlip.continuous.comp hq).add
      ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) volume := by
    have hc : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact (ENNReal.continuous_ofReal.comp hc).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) ≠ 0 := by
    filter_upwards [] with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  simpa [GKEK.gibbs, GKEK.gibbsDensity] using
    MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos

private theorem kineticSoftAdjoint_eqOfGibbsAeContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f =ᵐ[GKEK.gibbs U ε] g) : f = g := by
  have hVolGibbs := kineticSoftAdjoint_volumeAbsolutelyContinuousGibbs U ε hUlip
  have hfgVol : f =ᵐ[volume] g := hfg.filter_mono hVolGibbs.ae_le
  exact Measure.eq_of_ae_eq (μ := volume) hfgVol hf hg

private theorem kineticSoftAdjoint_sliceContinuous {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    {t : ℝ} (ht : 0 < t) : Continuous (v t) := by
  let F : GKEK.Phase d → ℝ × GKEK.Phase d := fun x => (t, x)
  have hF : Continuous F := Continuous.prodMk continuous_const continuous_id
  have hmaps : MapsTo F Set.univ
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x _
    exact ⟨ht, Set.mem_univ _⟩
  have hcomp : ContinuousOn (Function.uncurry v ∘ F) Set.univ :=
    hcont.comp hF.continuousOn hmaps
  have hfun : (Function.uncurry v ∘ F) = fun x => v t x := by
    funext x
    rfl
  have hslice : ContinuousOn (fun x => v t x) Set.univ := by
    rw [← hfun]
    exact hcomp
  exact continuousOn_univ.mp hslice

private theorem kineticSoftAdjoint_weakGradientCongrAe {d : ℕ}
    (f g : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hfg : f =ᵐ[volume] g)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ f G) :
    GKEK.HasWeakMomentumGradientOn Set.univ g G := by
  rcases hG with ⟨hOpen, hStrong, hfLoc, hGLoc, hPair⟩
  refine ⟨hOpen, hStrong, ?_, hGLoc, ?_⟩
  · intro K hK hKsub
    have hfgK : f =ᵐ[volume.restrict K] g :=
      hfg.filter_mono (ae_mono Measure.restrict_le_self)
    exact (memLp_congr_ae hfgK).1 (hfLoc K hK hKsub)
  · intro φ hφ hφD i
    have hfgU : f =ᵐ[volume.restrict Set.univ] g :=
      hfg.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      ∫ x in Set.univ, g x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in Set.univ, f x * GKEK.phaseMomentumPartial φ i x ∂volume := by
            apply integral_congr_ae
            filter_upwards [hfgU] with x hx
            rw [hx]
      _ = -∫ x in Set.univ, G x i * φ x ∂volume := hPair φ hφ hφD i

private theorem kineticSoftAdjoint_equationCongrAe {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (f g r s : GKEK.Phase d → ℝ)
    (hfg : f =ᵐ[volume] g) (hrs : r =ᵐ[volume] s)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε f r) :
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε g s := by
  rcases heq with ⟨hOpen, hfLoc, hrLoc, hPair⟩
  have hfgU : f =ᵐ[volume.restrict Set.univ] g :=
    hfg.filter_mono (ae_mono Measure.restrict_le_self)
  have hrsU : r =ᵐ[volume.restrict Set.univ] s :=
    hrs.filter_mono (ae_mono Measure.restrict_le_self)
  refine ⟨hOpen, hfLoc.congr hfgU, hrLoc.congr hrsU, ?_⟩
  intro φ hφ hφD
  calc
    ∫ x in Set.univ, g x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        ∂volume =
      ∫ x in Set.univ, f x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x)
        ∂volume := by
          apply integral_congr_ae
          filter_upwards [hfgU] with x hx
          rw [hx]
    _ = ∫ x in Set.univ, r x * φ x ∂volume := hPair φ hφ hφD
    _ = ∫ x in Set.univ, s x * φ x ∂volume := by
          apply integral_congr_ae
          filter_upwards [hrsU] with x hx
          rw [hx]

/-- Equation (ca:eq:kinetic-soft-adjoint-equation), proved by reflection and the stationary-limit
argument. -/
theorem kineticSoftAdjointEquation {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB
      ⟨k, hk⟩ u uStar)
    (hcontStar : ContinuousOn (Function.uncurry uStar)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1},
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1
        (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A.1 ∪ interior B.1).indicator
            (fun _ => (1 : ℝ)) x * hStar.1 x) ∧
      (∃ GStar, GKEK.HasWeakMomentumGradientOn Set.univ hStar.1 GStar ∧
        MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧
      (∀ t s, 0 < t → 0 < s → ∀ x,
        0 ≤ uStar t x ∧ uStar t x ≤ uStar (t + s) x ∧ uStar (t + s) x ≤ 1) ∧
      (∀ x, Tendsto (fun t => uStar t x) atTop (𝓝 (hStar.1 x)) ∧
        hStar.1 x = ⨆ t : {t : ℝ // 0 < t}, uStar t.1 x) ∧
      Tendsto (fun t => ∫ x, (uStar t x - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) ∧
      (∀ v, (∃ C : ℝ, ∀ x, |v x| ≤ C) →
        GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε v
          (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
            k * (interior A.1 ∪ interior B.1).indicator
              (fun _ => (1 : ℝ)) x * v x) →
        v =ᵐ[GKEK.gibbs U ε] hStar.1) ∧
      ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
        ∀ x y, x ∈ K → y ∈ K →
          |hStar.1 x - hStar.1 y| ≤ C * dist x y ^ α := by
  classical
  let R : GKEK.Phase d → GKEK.Phase d := GKEK.momentumReflection
  let ARef : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} :=
    ⟨R ⁻¹' A.1, kineticSoftAdjointReflectionDomainClosure A.1 A.2⟩
  let BRef : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D} :=
    ⟨R ⁻¹' B.1, kineticSoftAdjointReflectionDomainClosure B.1 B.2⟩
  have hABRef : Disjoint ARef.1 BRef.1 := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    change R x ∈ A.1 at hxA
    change R x ∈ B.1 at hxB
    exact (Set.disjoint_left.mp hAB) hxA hxB
  have hImageA : R '' ARef.1 = A.1 := by
    simpa [ARef, R] using kineticSoftAdjointReflectionImagePreimage A.1
  have hImageB : R '' BRef.1 = B.1 := by
    simpa [BRef, R] using kineticSoftAdjointReflectionImagePreimage B.1
  have hInteriorImageA : R '' interior ARef.1 = interior A.1 := by
    change R '' interior (R ⁻¹' A.1) = interior A.1
    rw [kineticSoftAdjointReflectionPreimageInterior]
    exact kineticSoftAdjointReflectionImagePreimage (interior A.1)
  have hInteriorImageB : R '' interior BRef.1 = interior B.1 := by
    change R '' interior (R ⁻¹' B.1) = interior B.1
    rw [kineticSoftAdjointReflectionPreimageInterior]
    exact kineticSoftAdjointReflectionImagePreimage (interior B.1)
  let gOriginal : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * A.1.indicator (fun _ => (1 : ℝ)) z.2
  let κOriginal : GKEK.Phase d → ℝ := fun x =>
    k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let gRef : ℝ × GKEK.Phase d → ℝ := fun z =>
    k * ARef.1.indicator (fun _ => (1 : ℝ)) z.2
  let κRef : GKEK.Phase d → ℝ := fun x =>
    k * (interior ARef.1 ∪ interior BRef.1).indicator
      (fun _ => (1 : ℝ)) x
  let uRef : ℝ → GKEK.Phase d → ℝ := fun t x => uStar t (R x)
  let uStarRef : ℝ → GKEK.Phase d → ℝ := fun t x => u t (R x)
  have hSourceReflect :
      (fun z => gOriginal (z.1, R z.2)) = gRef := by
    funext z
    simp [gOriginal, gRef, ARef, R, Set.indicator]
  have hAbsorptionReflect : (fun x => κOriginal (R x)) = κRef := by
    funext x
    simp [κOriginal, κRef, ARef, BRef, R, Set.indicator,
      kineticSoftAdjointReflectionPreimageInterior]
  have hSourceReflectBack :
      (fun z => gRef (z.1, R z.2)) = gOriginal := by
    funext z
    simp [gOriginal, gRef, ARef, R, Set.indicator,
      kineticSoftAdjointReflection_involutive]
  have hAbsorptionReflectBack : (fun x => κRef (R x)) = κOriginal := by
    funext x
    simp [κOriginal, κRef, ARef, BRef, R, Set.indicator,
      kineticSoftAdjointReflectionPreimageInterior,
      kineticSoftAdjointReflection_involutive]
  have hUconfCopy := hUconf
  rcases hUconfCopy with ⟨c, hc, C₀, hC₀, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C₀, hc, hC₀, hconf⟩
  let hTransfer := GKEK.Internal.Cauchy.kineticAdjointTransfer
    hd U γ ε hγ hε
  have hCauchyTransfer := hTransfer.2.2.2.2.1
  have hpenRef : IsKineticParabolicPenalty hd U hUlip hU0 hUconf
      γ ε ARef BRef hABRef ⟨k, hk⟩ uRef uStarRef := by
    refine ⟨hγ, hε, ?_⟩
    intro T hT
    constructor
    · have hAdj := (hpen.2.2 T hT).2
      have hEquiv := hCauchyTransfer T hT hUlip hU0 hConf
        (fun _ => (0 : ℝ)) gOriginal κOriginal uStar
      have hForward := hEquiv.mpr hAdj
      change GKEK.IsKineticCauchySolution .forward U γ ε T
        (fun _ => (0 : ℝ))
        (fun z => gOriginal (z.1, R z.2))
        (fun x => κOriginal (R x)) uRef at hForward
      rw [hSourceReflect, hAbsorptionReflect] at hForward
      exact hForward
    · have hForward := (hpen.2.2 T hT).1
      have hEquiv := hCauchyTransfer T hT hUlip hU0 hConf
        (fun _ => (0 : ℝ)) gRef κRef uStarRef
      have hForwardReflect : GKEK.IsKineticCauchySolution .forward U γ ε T
          (fun _ => (0 : ℝ))
          (fun z => gRef (z.1, R z.2))
          (fun x => κRef (R x))
          (fun t x => uStarRef t (R x)) := by
        change GKEK.IsKineticCauchySolution .forward U γ ε T
          (fun _ => (0 : ℝ)) gOriginal κOriginal u at hForward
        have hTime : (fun t x => uStarRef t (R x)) = u := by
          funext t x
          simp [uStarRef, R, kineticSoftAdjointReflection_involutive]
        rw [← hSourceReflectBack, ← hAbsorptionReflectBack, ← hTime] at hForward
        exact hForward
      exact hEquiv.mp hForwardReflect
  have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
    simpa [GKEK.projQ] using hUlip.locallyLipschitzOn
  have hVolGibbs := kineticSoftAdjoint_volumeAbsolutelyContinuousGibbs U ε hUlip
  obtain ⟨uRep, uStarRep, hLimitForward, hLimitAdjoint, hStrips,
      hRepCont, hStarRepCont, hRepAe, hRepMono, hRepLimits, hRepL2,
      hStarRepL2, hRepMem, hStarRepMem, hRepBounds⟩ :=
    kineticSoftTimeMonotonicity hd U hUlip hU0 hUconf γ ε hγ hε
      A B hAB ⟨k, hk⟩ u uStar hpen
  have hStarRepEq (t : ℝ) (ht : 0 < t) : uStarRep t = uStar t := by
    apply kineticSoftAdjoint_eqOfGibbsAeContinuous U ε hUlip
    · exact kineticSoftAdjoint_sliceContinuous uStarRep hStarRepCont ht
    · exact kineticSoftAdjoint_sliceContinuous uStar hcontStar ht
    · exact (hRepAe t ht).2
  have hOrigPoint (x : GKEK.Phase d) :
      Tendsto (fun t => uStar t x) atTop (𝓝 (hLimitAdjoint x)) := by
    have heq : (fun t => uStarRep t x) =ᶠ[atTop] (fun t => uStar t x) := by
      filter_upwards [eventually_atTop.2 ⟨1, fun t ht =>
        lt_of_lt_of_le zero_lt_one ht⟩] with t ht
      exact congrFun (hStarRepEq t ht) x
    exact Tendsto.congr' heq (hRepLimits x).2
  let dprodR : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z => (z.1, R z.2)
  have hdprodR : Continuous dprodR :=
    Continuous.prodMk continuous_fst
      ((kineticSoftAdjointReflectionLinIso d).continuous.congr
        kineticSoftAdjointReflectionLinIso_apply |>.comp continuous_snd)
  have hmapsR : MapsTo dprodR
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro z hz
    exact ⟨hz.1, Set.mem_univ _⟩
  have hcontRef : ContinuousOn (Function.uncurry uRef)
      (Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    have hcomp := hcontStar.comp hdprodR.continuousOn hmapsR
    have hfun : (Function.uncurry uStar ∘ dprodR) = Function.uncurry uRef := by
      funext z
      rfl
    rw [hfun] at hcomp
    exact hcomp
  obtain ⟨uRefRep, uStarRefRep, hRefLimit, hStarRefLimit, hRefStrips,
      hRefCont, hStarRefCont, hRefAe, hRefMono, hRefLimits, hRefL2,
      hStarRefL2, hRefMem, hStarRefMem, hRefBounds⟩ :=
    kineticSoftTimeMonotonicity hd U hUlip hU0 hUconf γ ε hγ hε
      ARef BRef hABRef ⟨k, hk⟩ uRef uStarRef hpenRef
  have hRefRepEq (t : ℝ) (ht : 0 < t) : uRefRep t = uRef t := by
    apply kineticSoftAdjoint_eqOfGibbsAeContinuous U ε hUlip
    · exact kineticSoftAdjoint_sliceContinuous uRefRep hRefCont ht
    · exact kineticSoftAdjoint_sliceContinuous uRef hcontRef ht
    · exact (hRefAe t ht).1
  have hRefPoint (x : GKEK.Phase d) :
      Tendsto (fun t => uRef t x) atTop (𝓝 (hRefLimit x)) := by
    have heq : (fun t => uRefRep t x) =ᶠ[atTop] (fun t => uRef t x) := by
      filter_upwards [eventually_atTop.2 ⟨1, fun t ht =>
        lt_of_lt_of_le zero_lt_one ht⟩] with t ht
      exact congrFun (hRefRepEq t ht) x
    exact Tendsto.congr' heq (hRefLimits x).1
  have hRefMonoRaw : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ uRef t x ∧ uRef t x ≤ uRef (t + s) x ∧ uRef (t + s) x ≤ 1 := by
    intro t s ht hs x
    rcases hRefMono t s ht hs x with
      ⟨h₀, hinc, h₁, _, _, _⟩
    rw [← congrFun (hRefRepEq t ht) x,
      ← congrFun (hRefRepEq (t + s) (by linarith)) x]
    exact ⟨h₀, hinc, h₁⟩
  have hRefL2Raw :
      Tendsto (fun t => ∫ x, (uRef t x - hRefLimit x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) := by
    have hsame : (fun t => ∫ x, (uRefRep t x - hRefLimit x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
      (fun t => ∫ x, (uRef t x - hRefLimit x) ^ 2
        ∂GKEK.gibbs U ε) := by
      filter_upwards [eventually_atTop.2 ⟨1, fun t ht =>
        lt_of_lt_of_le zero_lt_one ht⟩] with t ht
      apply integral_congr_ae
      exact ae_of_all _ fun x =>
        congrArg (fun y : ℝ => (y - hRefLimit x) ^ 2)
          (congrFun (hRefRepEq t ht) x)
    exact Tendsto.congr' hsame hRefL2
  have hRefLimitMem : MemLp hRefLimit (2 : ℝ≥0∞) (GKEK.gibbs U ε) := hRefMem
  have hRefBoundsRaw : ∀ x, 0 ≤ hRefLimit x ∧ hRefLimit x ≤ 1 := by
    intro x
    exact ⟨(hRefBounds x).1, (hRefBounds x).2.1⟩
  have hEqForward := kineticSoftEquation hd U hUlip hU0 hUconf γ ε k
    hγ hε hk ARef BRef hABRef uRef uStarRef hRefLimit hpenRef hcontRef
    hRefPoint hRefL2Raw
  let rRef : GKEK.Phase d → ℝ := fun x =>
    k * ARef.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior ARef.1 ∪ interior BRef.1).indicator
        (fun _ => (1 : ℝ)) x * hRefLimit x
  obtain ⟨_, _, _, ⟨hRefGradient, hRefGradientProof, hRefGradientMem, _⟩⟩ :=
    kineticSoftTimeAveragedEnergy hd U hUlip hU0 hUconf γ ε hγ hε
      ARef BRef hABRef ⟨k, hk⟩ uRef uStarRef hRefLimit hpenRef hcontRef
      hRefMonoRaw hRefPoint hRefL2Raw hRefLimitMem
  have hrRefBound : ∀ x, |rRef x| ≤ k := by
    intro x
    by_cases hxA : x ∈ ARef.1 <;>
      by_cases hxC : x ∈ interior ARef.1 ∪ interior BRef.1
    · rw [abs_le]
      simp [rRef, hxA, hxC]
      rcases hRefBoundsRaw x with ⟨h₀, h₁⟩
      constructor
      · nlinarith [hk, h₀, h₁]
      · nlinarith [hk, h₀]
    · have hr : rRef x = k := by simp [rRef, hxA, hxC]
      rw [hr]
      simp [abs_of_pos hk]
    · rw [abs_le]
      simp [rRef, hxA, hxC]
      rcases hRefBoundsRaw x with ⟨h₀, h₁⟩
      constructor
      · nlinarith [hk, h₀]
      · nlinarith [hk, h₀, h₁]
    · have hr : rRef x = 0 := by simp [rRef, hxA, hxC]
      rw [hr]
      simpa using hk.le
  obtain ⟨hRefContinuous, hRefContinuousAe, hRefHolder⟩ :=
    kineticSoftStationaryHolder hd U hUlip hU0 hUconf γ ε k hγ hε hk
      hRefLimit rRef hRefGradient hEqForward hRefGradientProof hRefGradientMem
      hRefBoundsRaw hrRefBound
  have hRefAeVol : hRefContinuous.1 =ᵐ[volume] hRefLimit :=
    hRefContinuousAe.filter_mono hVolGibbs.ae_le
  have hRefLimitAeVol : hRefLimit =ᵐ[volume] hRefContinuous.1 :=
    hRefAeVol.symm
  have hGradRefContinuous := kineticSoftAdjoint_weakGradientCongrAe
    hRefLimit hRefContinuous.1 hRefGradient hRefLimitAeVol hRefGradientProof
  have hsrcRefContinuous : rRef =ᵐ[volume]
      (fun x => k * ARef.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior ARef.1 ∪ interior BRef.1).indicator
          (fun _ => (1 : ℝ)) x * hRefContinuous.1 x) := by
    filter_upwards [hRefLimitAeVol] with x hx
    simp [rRef, hx]
  have hEqForwardContinuous := kineticSoftAdjoint_equationCongrAe U γ ε
    hRefLimit hRefContinuous.1 rRef
    (fun x => k * ARef.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior ARef.1 ∪ interior BRef.1).indicator
        (fun _ => (1 : ℝ)) x * hRefContinuous.1 x)
    hRefLimitAeVol hsrcRefContinuous hEqForward
  have hRefContinuousMem : MemLp hRefContinuous.1 (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := (memLp_congr_ae hRefContinuousAe).2 hRefLimitMem
  have hRefContinuousL2 :
      Tendsto (fun t => ∫ x, (uRef t x - hRefContinuous.1 x) ^ 2
        ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    have hsame : (fun t => ∫ x, (uRef t x - hRefContinuous.1 x) ^ 2
        ∂GKEK.gibbs U ε) =
      (fun t => ∫ x, (uRef t x - hRefLimit x) ^ 2 ∂GKEK.gibbs U ε) := by
      funext t
      apply integral_congr_ae
      filter_upwards [hRefContinuousAe] with x hx
      rw [hx]
    rw [hsame]
    exact hRefL2Raw
  obtain ⟨_, hRefSup, hRefPointContinuous, _⟩ :=
    kineticSoftTimeLimitPointwise hd U hUlip hU0 hUconf γ ε k hγ hε hk
      ARef BRef hABRef uRef uStarRef hRefContinuous hRefContinuous.1
      hRefGradient ⟨hGradRefContinuous, hRefGradientMem⟩
      hRefContinuousMem hpenRef hcontRef hRefMonoRaw hEqForwardContinuous
      (by rfl) hRefContinuousL2
  have hRefRangeAt (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) :
      0 ≤ uRef t x ∧ uRef t x ≤ 1 := by
    rcases hRefMonoRaw t 1 ht one_pos x with ⟨h₀, hinc, h₁⟩
    exact ⟨h₀, hinc.trans h₁⟩
  have hRefSupRange (x : GKEK.Phase d) :
      0 ≤ ⨆ t : {t : ℝ // 0 < t}, uRef t.1 x ∧
        (⨆ t : {t : ℝ // 0 < t}, uRef t.1 x) ≤ 1 := by
    have hBdd : BddAbove
        (Set.range fun t : {t : ℝ // 0 < t} => uRef t.1 x) := by
      refine ⟨1, ?_⟩
      rintro y ⟨t, rfl⟩
      exact (hRefRangeAt t.1 t.2 x).2
    constructor
    · calc
        0 ≤ uRef 1 x := (hRefRangeAt 1 one_pos x).1
        _ ≤ ⨆ t : {t : ℝ // 0 < t}, uRef t.1 x :=
          le_ciSup hBdd ⟨1, one_pos⟩
    · exact ciSup_le fun t => (hRefRangeAt t.1 t.2 x).2
  let Rmap : C(GKEK.Phase d, GKEK.Phase d) :=
    ⟨R, (kineticSoftAdjointReflectionLinIso d).continuous.congr
      kineticSoftAdjointReflectionLinIso_apply⟩
  let hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1} :=
    ⟨hRefContinuous.comp Rmap,
      by
        intro x
        change 0 ≤ hRefContinuous.1 (R x) ∧ hRefContinuous.1 (R x) ≤ 1
        rw [hRefSup (R x)]
        exact hRefSupRange (R x)⟩
  have hPointStar (x : GKEK.Phase d) :
      Tendsto (fun t => uStar t x) atTop (𝓝 (hStar.1 x)) := by
    have heq : (fun t => uRef t (R x)) =ᶠ[atTop]
        (fun t => uStar t x) := by
      filter_upwards [] with t
      simp [uRef, R, kineticSoftAdjointReflection_involutive]
    simpa [hStar, Rmap] using Tendsto.congr' heq (hRefPointContinuous (R x))
  have hSupStar (x : GKEK.Phase d) :
      hStar.1 x = ⨆ t : {t : ℝ // 0 < t}, uStar t.1 x := by
    change hRefContinuous.1 (R x) = _
    calc
      hRefContinuous.1 (R x) =
          ⨆ t : {t : ℝ // 0 < t}, uRef t.1 (R x) := hRefSup (R x)
      _ = ⨆ t : {t : ℝ // 0 < t}, uStar t.1 x := by
          apply iSup_congr
          intro t
          simp [uRef, R, kineticSoftAdjointReflection_involutive]
  have hOrigEqStar (x : GKEK.Phase d) : hLimitAdjoint x = hStar.1 x :=
    tendsto_nhds_unique (hOrigPoint x) (hPointStar x)
  have hL2Star : Tendsto
      (fun t => ∫ x, (uStar t x - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    have hsame : (fun t => ∫ x, (uStar t x - hStar.1 x) ^ 2
        ∂GKEK.gibbs U ε) =ᶠ[atTop]
      (fun t => ∫ x, (uStarRep t x - hLimitAdjoint x) ^ 2
        ∂GKEK.gibbs U ε) := by
      filter_upwards
        [(eventually_atTop.2 ⟨1, fun t ht => zero_lt_one.trans_le ht⟩ :
          ∀ᶠ t : ℝ in atTop, 0 < t)] with t ht
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← congrFun (hStarRepEq t ht) x, ← hOrigEqStar x]
    exact Tendsto.congr' hsame.symm hStarRepL2
  have hMonoStar : ∀ t s, 0 < t → 0 < s → ∀ x,
      0 ≤ uStar t x ∧ uStar t x ≤ uStar (t + s) x ∧ uStar (t + s) x ≤ 1 := by
    intro t s ht hs x
    rcases hRepMono t s ht hs x with ⟨_, _, _, h₀, hinc, h₁⟩
    rw [← congrFun (hStarRepEq t ht) x,
      ← congrFun (hStarRepEq (t + s) (by linarith)) x]
    exact ⟨h₀, hinc, h₁⟩
  let rStar : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator
        (fun _ => (1 : ℝ)) x * hStar.1 x
  have hRimageUniv : R '' (Set.univ : Set (GKEK.Phase d)) = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      exact ⟨R x, Set.mem_univ _, kineticSoftAdjointReflection_involutive x⟩
  let rRefContinuous : GKEK.Phase d → ℝ := fun x =>
    k * ARef.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior ARef.1 ∪ interior BRef.1).indicator
        (fun _ => (1 : ℝ)) x * hRefContinuous.1 x
  have hRsource : (fun x => rRefContinuous (R x)) = rStar := by
    funext x
    simp [rRefContinuous, rStar, ARef, BRef, hStar, Rmap, R,
      kineticSoftAdjointReflectionPreimageInterior,
      kineticSoftAdjointReflection_involutive, Set.indicator]
  let σ0 : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)) :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  obtain ⟨σR, _pairing, _signedEq, _ineq, hWeakTransfer⟩ :=
    hTransfer.2.1 Set.univ isOpen_univ hUloc σ0
  have hEqAdjointImage := (hWeakTransfer hRefContinuous.1 rRefContinuous).mp
    hEqForwardContinuous
  rw [hRimageUniv] at hEqAdjointImage
  have hEqAdjoint : GKEK.WeakNegativeGeneratorEquationOn .adjoint
      Set.univ U γ ε hStar.1 rStar := by
    have hRefComp : (fun x => hRefContinuous.1 (R x)) = hStar.1 := by
      funext x
      rfl
    rw [hRefComp, hRsource] at hEqAdjointImage
    exact hEqAdjointImage
  obtain ⟨GStar, hGStarImage, _hGSign, hGStarMemImage, _energy⟩ :=
    hTransfer.2.2.2.1 Set.univ isOpen_univ hUloc hRefContinuous.1
      hRefGradient hGradRefContinuous (by simpa using hRefGradientMem)
  have hRrange : Set.range (GKEK.momentumReflection : GKEK.Phase d → GKEK.Phase d) =
      Set.univ := by
    ext x
    simp only [Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨GKEK.momentumReflection x, kineticSoftAdjointReflection_involutive x⟩
  rw [Set.image_univ, hRrange] at hGStarImage hGStarMemImage
  have hGStar : GKEK.HasWeakMomentumGradientOn Set.univ hStar.1 GStar := by
    change GKEK.HasWeakMomentumGradientOn Set.univ
      (fun x => hRefContinuous.1 (R x)) GStar at hGStarImage
    apply kineticSoftAdjoint_weakGradientCongrAe
      (fun x => hRefContinuous.1 (R x)) hStar.1 GStar ?_ hGStarImage
    filter_upwards [] with x
    rfl
  have hGStarMem : MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    simpa using hGStarMemImage
  have hHolderStar : ∀ K, IsCompact K → ∃ C α : ℝ, 0 < α ∧
      ∀ x y, x ∈ K → y ∈ K →
        |hStar.1 x - hStar.1 y| ≤ C * dist x y ^ α := by
    intro K hK
    let KRef := R '' K
    have hKRef : IsCompact KRef :=
      (kineticSoftAdjointReflectionHomeomorph d).isCompact_image.mpr hK
    rcases hRefHolder KRef hKRef with ⟨C₁, α, hα, hLocal⟩
    refine ⟨C₁, α, hα, ?_⟩
    intro x y hx hy
    have hxRef : R x ∈ KRef := ⟨x, hx, rfl⟩
    have hyRef : R y ∈ KRef := ⟨y, hy, rfl⟩
    have hdist : dist (R x) (R y) = dist x y := by
      change dist (GKEK.momentumReflection x) (GKEK.momentumReflection y) = dist x y
      rw [← kineticSoftAdjointReflectionLinIso_apply x,
        ← kineticSoftAdjointReflectionLinIso_apply y]
      exact (kineticSoftAdjointReflectionLinIso d).isometry.dist_eq x y
    calc
      |hStar.1 x - hStar.1 y| =
          |hRefContinuous.1 (R x) - hRefContinuous.1 (R y)| := rfl
      _ ≤ C₁ * dist (R x) (R y) ^ α := hLocal (R x) (R y) hxRef hyRef
      _ = C₁ * dist x y ^ α := by rw [hdist]
  refine ⟨hStar, hEqAdjoint, ⟨GStar, hGStar, hGStarMem⟩, hMonoStar,
    ?_, hL2Star, ?_, hHolderStar⟩
  · intro x
    exact ⟨hPointStar x, hSupStar x⟩
  · intro v hVbounded hVeq
    let rV : GKEK.Phase d → ℝ := fun x =>
      k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x * v x
    have hDiff : ∀ x, rStar x - rV x =
        -k * (interior (A.1 ∪ B.1)).indicator
          (fun _ => (1 : ℝ)) x * (hStar.1 x - v x) := by
      intro x
      dsimp [rStar, rV]
      have hAclosed : IsClosed A.1 := by
        rcases A.2 with ⟨Ω, _, hAeq⟩
        rw [hAeq]
        exact isClosed_closure
      have hBclosed : IsClosed B.1 := by
        rcases B.2 with ⟨Ω, _, hBeq⟩
        rw [hBeq]
        exact isClosed_closure
      have hinteriorUnion : interior (A.1 ∪ B.1) = interior A.1 ∪ interior B.1 := by
        apply interior_union_of_disjoint_closure
        rw [hAclosed.closure_eq, hBclosed.closure_eq]
        exact hAB
      rw [← hinteriorUnion]
      ring
    rcases hVbounded with ⟨C₁, hVbounded⟩
    have hStarAbs (x : GKEK.Phase d) : |hStar.1 x| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith [(hStar.2 x).1, (hStar.2 x).2]
    have hBounds : ∃ C₂ : ℝ, ∀ x,
        |hStar.1 x| ≤ C₂ ∧ |v x| ≤ C₂ := by
      refine ⟨max 1 C₁, ?_⟩
      intro x
      exact ⟨(hStarAbs x).trans (le_max_left 1 C₁),
        (hVbounded x).trans (le_max_right 1 C₁)⟩
    obtain ⟨_, _, _, _, _, hUnique⟩ :=
      kineticSoftStationaryUniqueness hd U hUlip hU0 hUconf γ ε k
        hγ hε hk A B hAB .adjoint hStar.1 v rStar rV hEqAdjoint hVeq hDiff hBounds
    exact hUnique.symm

end GKEK.Internal.Capacity

end
