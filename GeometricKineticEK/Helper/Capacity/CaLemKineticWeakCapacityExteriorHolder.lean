/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalHolder
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution

/-! # Local Hölder continuity of the equilibrium potentials outside the terminals

The finite-penalty potentials `h_{k,ε}` and `h*_{k,ε}` solve the stationary equation with zero
source outside `A ∪ B`.  The operator substitution turns them into time-independent solutions of a
local kinetic equation, and the local Hölder estimate on a finite cover of a compact set gives a
uniform exponent and constant.  The pointwise limits inherit the same estimate.

The lifting and restriction lemmas of the first section are copies of private lemmas in
`CaLemKineticSoftStationaryHolder` and `CaLemKineticWeakCapacityPointwiseTerminalInteriors`
(same repository, same author).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Capacity

/-! ### Stationary lifts and restriction of the kinetic local equation -/

private theorem exteriorHolder_zeroOffTsupport
    {α β : Type*} [TopologicalSpace α] [T2Space α] [Zero β]
    (f : α → β) (S : Set α) (hSupp : tsupport f ⊆ S) {z : α}
    (hz : z ∉ S) : f z = 0 := by
  have hz' : z ∉ tsupport f := fun h => hz (hSupp h)
  by_contra hne
  exact hz' (subset_tsupport f (by simpa [Function.mem_support] using hne))

private theorem exteriorHolder_partialEqGradP {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial ψ i z = GKEK.gradP ψ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
      inner ℝ (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
        (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = (gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem exteriorHolder_derivativesZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.dT ψ z = 0 ∧ GKEK.gradQ ψ z = 0 ∧ GKEK.gradP ψ z = 0 := by
  have hderiv := GKEK.Internal.Wells.thermal_test_derivatives ψ hψ
  exact ⟨exteriorHolder_zeroOffTsupport (GKEK.dT ψ) (tsupport ψ) hderiv.1.2 hz,
    exteriorHolder_zeroOffTsupport (GKEK.gradQ ψ) (tsupport ψ) hderiv.2.1.2 hz,
    exteriorHolder_zeroOffTsupport (GKEK.gradP ψ) (tsupport ψ) hderiv.2.2.1.2 hz⟩

private theorem exteriorHolder_partialZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) (hz : z ∉ tsupport ψ) :
    GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  rw [exteriorHolder_partialEqGradP]
  exact congrArg (fun v : GKEK.Pos d => v i)
    (exteriorHolder_derivativesZeroOff ψ hψ z hz).2.2

private theorem exteriorHolder_transportZeroOff
    {d : ℕ} (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.kineticTransport ψ z = 0 := by
  rw [GKEK.kineticTransport, (exteriorHolder_derivativesZeroOff ψ hψ z hz).1,
    (exteriorHolder_derivativesZeroOff ψ hψ z hz).2.1]
  simp

private theorem exteriorHolder_integralRestrict
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψE : tsupport ψ ⊆ E)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ∀ z, z ∉ tsupport ψ → f z = 0) :
    ∫ z in D, f z ∂volume = ∫ z in E, f z ∂volume := by
  calc
    ∫ z in D, f z ∂volume = ∫ z, f z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hzE : z ∉ E := fun hz' => hz (hED hz')
      exact hf z (fun hφ => hzE (hψE hφ))
    _ = ∫ z in E, f z ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact hf z (fun hφ => hz (hψE hφ))

private theorem exteriorHolder_weakGradientMono
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (hEopen : IsOpen E) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn D u G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn E u G := by
  rcases hG with ⟨_, hGmeas, huLoc, hGLoc, hweak⟩
  refine ⟨hEopen, hGmeas.mono_measure (Measure.restrict_mono hED le_rfl), ?_, ?_, ?_⟩
  · intro K hK hKE
    exact huLoc K hK (hKE.trans hED)
  · intro K hK hKE
    exact hGLoc K hK (hKE.trans hED)
  · intro ψ hψ hψE i
    have hpartialRestrict := exteriorHolder_integralRestrict
      hED ψ hψE (fun z => u z * GKEK.spacetimeMomentumPartial ψ i z) (by
        intro z hz
        rw [exteriorHolder_partialZeroOff ψ hψ.1 z i hz]
        simp)
    have htestRestrict := exteriorHolder_integralRestrict
      hED ψ hψE (fun z => G z i * ψ z) (by
        intro z hz
        have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [hψzero])
    have hglobal := hweak ψ hψ (hψE.trans hED) i
    calc
      ∫ z in E, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, u z * GKEK.spacetimeMomentumPartial ψ i z ∂volume :=
            hpartialRestrict.symm
      _ = -∫ z in D, G z i * ψ z ∂volume := hglobal
      _ = -∫ z in E, G z i * ψ z ∂volume := by rw [htestRestrict]

private theorem exteriorHolder_localEquationMono
    {d : ℕ} {D E : Set (ℝ × GKEK.Phase d)} (hED : E ⊆ D)
    (hEopen : IsOpen E) (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation D γ ε B s u G) :
    GKEK.KineticLocalWeakEquation E γ ε B s u G := by
  rcases hEq with ⟨hG, hBG, hs, hweak⟩
  refine ⟨exteriorHolder_weakGradientMono hED hEopen u G hG,
    hBG.mono_set hED, hs.mono_set hED, ?_⟩
  intro ψ hψ hψE
  have hTransport := exteriorHolder_integralRestrict hED ψ
    hψE (fun z => u z * GKEK.kineticTransport ψ z) (by
      intro z hz
      rw [exteriorHolder_transportZeroOff ψ hψ.1 z hz]
      simp)
  have hDiffusion := exteriorHolder_integralRestrict hED ψ
    hψE (fun z => inner ℝ (G z) (GKEK.gradP ψ z)) (by
      intro z hz
      rw [(exteriorHolder_derivativesZeroOff ψ hψ.1 z hz).2.2]
      simp)
  have hSource := exteriorHolder_integralRestrict hED ψ
    hψE (fun z => (inner ℝ (B z) (G z) + s z) * ψ z) (by
      intro z hz
      have hψzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hψzero])
  rw [← hTransport, ← hDiffusion, ← hSource]
  exact hweak ψ hψ (hψE.trans hED)

private theorem exteriorHolder_equationSourceCongr
    {d : ℕ} {D : Set (ℝ × GKEK.Phase d)} (hD : IsOpen D)
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (s s' u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : GKEK.KineticLocalWeakEquation D γ ε B s u G)
    (hsame : ∀ z ∈ D, s z = s' z) :
    GKEK.KineticLocalWeakEquation D γ ε B s' u G := by
  rcases hEq with ⟨hG, hBG, hs, hweak⟩
  have hsourceAE : s =ᵐ[volume.restrict D] s' := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    exact hsame z hz
  refine ⟨hG, hBG, hs.congr hsourceAE, ?_⟩
  intro φ hφ hφD
  have hsource :
      ∫ z in D, (inner ℝ (B z) (G z) + s z) * φ z ∂volume =
        ∫ z in D, (inner ℝ (B z) (G z) + s' z) * φ z ∂volume := by
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    simp [hsame z hz]
  rw [← hsource]
  exact hweak φ hφ hφD

private theorem exteriorHolder_reflectInvolutive {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Internal.Cauchy.configurationReflection
      (GKEK.Internal.Cauchy.configurationReflection x) = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext
  · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
  · simp [GKEK.Internal.Cauchy.configurationReflection, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]

private theorem exteriorHolder_locLip {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) :
    LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U :=
  (locallyLipschitzOn_univ.mpr hUlip).mono (by simp [GKEK.projQ])

private theorem exteriorHolder_forwardLift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => -gradient U (-z.2.q) - γ • z.2.p)
      (fun z => r (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => u (GKEK.Internal.Cauchy.configurationReflection z.2))
      (fun z => G (GKEK.Internal.Cauchy.configurationReflection z.2)) := by
  have hsub := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  rcases hsub with ⟨_, _, _, _, _, _, hbundle, _, _, _, _⟩
  have hLip := exteriorHolder_locLip U hUlip
  have hpackage := hbundle Set.univ isOpen_univ hLip u r hEq.2.1 hEq.2.2.1
  rcases hpackage with ⟨_, _, _, _, hforwardLift, _⟩
  have hImageExplicit :
      (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) '' Set.univ = Set.univ := by
    ext x
    refine ⟨fun _ => Set.mem_univ _, fun _ => ⟨GKEK.Phase.mk (-x.q) x.p, Set.mem_univ _, ?_⟩⟩
    simpa [GKEK.Internal.Cauchy.configurationReflection] using exteriorHolder_reflectInvolutive x
  simpa [hImageExplicit, GKEK.Internal.Cauchy.configurationReflection] using
    hforwardLift Set.univ isOpen_univ hLip u r G hG hEq Set.univ isOpen_univ

private theorem exteriorHolder_adjointLift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u r) :
    GKEK.KineticLocalWeakEquation Set.univ γ ε
      (fun z => gradient U z.2.q - γ • z.2.p)
      (fun z => r z.2) (fun z => u z.2) (fun z => G z.2) := by
  have hsub := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution
    U γ ε hγ hε
  rcases hsub with ⟨_, _, _, _, _, _, hbundle, _, _, _, _⟩
  have hLip := exteriorHolder_locLip U hUlip
  have hpackage := hbundle Set.univ isOpen_univ hLip u r hEq.2.1 hEq.2.2.1
  rcases hpackage with ⟨_, _, _, _, _, hadjointLift⟩
  simpa using hadjointLift Set.univ isOpen_univ u r G hG hLip hEq
    Set.univ isOpen_univ

private theorem exteriorHolder_drift {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) :
    (∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => -gradient U (-z.2.q) - γ • z.2.p)) ∧
    (∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K
        (fun z : ℝ × GKEK.Phase d => gradient U z.2.q - γ • z.2.p)) := by
  have hLip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Prod.snd '' (Set.univ : Set (ℝ × GKEK.Phase d)))) U := by
    simpa [GKEK.projQ] using exteriorHolder_locLip (d := d) U hUlip
  have hdrift := GKEK.Internal.Cauchy.kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
    (Set.univ : Set (ℝ × GKEK.Phase d)) isOpen_univ U γ hLip
  refine ⟨fun K hK => hdrift.1 K hK ?_, fun K hK => hdrift.2 K hK (Set.subset_univ K)⟩
  intro z _
  refine ⟨(z.1, GKEK.Phase.mk (-z.2.q) z.2.p), Set.mem_univ _, ?_⟩
  have := exteriorHolder_reflectInvolutive z.2
  simpa [GKEK.Internal.Cauchy.configurationReflection] using
    congrArg (fun x => (z.1, x)) this

/-! ### Cylinder geometry -/

private theorem exteriorHolder_continuous_q {d : ℕ} :
    Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (Prod.fst ∘ WithLp.homeomorphProd (2 : ℝ≥0∞)
    (GKEK.Pos d) (GKEK.Pos d))
  exact continuous_fst.comp
    (WithLp.homeomorphProd (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).continuous

private theorem exteriorHolder_continuous_p {d : ℕ} :
    Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (Prod.snd ∘ WithLp.ofLp)
  exact continuous_snd.comp
    (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))

private theorem exteriorHolder_openCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
    exteriorHolder_continuous_q.comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    exteriorHolder_continuous_p.comp continuous_snd
  have h1 : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have h3 : IsOpen {z : ℝ × GKEK.Phase d |
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp
      ((hq.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const)))
      continuous_const
  have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - z₀.2.p‖ < r} :=
    isOpen_lt (continuous_norm.comp (hp.sub continuous_const)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

private theorem exteriorHolder_phase_norm_sq {d : ℕ} (x : GKEK.Phase d) :
    ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
  simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x

private theorem exteriorHolder_q_norm_le {d : ℕ} (x : GKEK.Phase d) : ‖x.q‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), exteriorHolder_phase_norm_sq]
  nlinarith [sq_nonneg ‖x.p‖]

private theorem exteriorHolder_p_norm_le {d : ℕ} (x : GKEK.Phase d) : ‖x.p‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), exteriorHolder_phase_norm_sq]
  nlinarith [sq_nonneg ‖x.q‖]

private theorem exteriorHolder_norm_le_add {d : ℕ} (x : GKEK.Phase d) :
    ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    exteriorHolder_phase_norm_sq]
  nlinarith [mul_nonneg (norm_nonneg x.q) (norm_nonneg x.p)]

private theorem exteriorHolder_sub_q {d : ℕ} (x y : GKEK.Phase d) :
    (x - y).q = x.q - y.q := by
  simp [GKEK.Phase.q]

private theorem exteriorHolder_sub_p {d : ℕ} (x y : GKEK.Phase d) :
    (x - y).p = x.p - y.p := by
  simp [GKEK.Phase.p]

private theorem exteriorHolder_mk_q {d : ℕ} (a b : GKEK.Pos d) :
    (GKEK.Phase.mk a b).q = a := rfl

private theorem exteriorHolder_mk_p {d : ℕ} (a b : GKEK.Pos d) :
    (GKEK.Phase.mk a b).p = b := rfl

/-- A sheared cylinder centered at time `0`, whose phase slice at time `-c` is centered at `x₀`. -/
private def exteriorHolder_center {d : ℕ} (c : ℝ) (x₀ : GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk (x₀.q + c • x₀.p) x₀.p)

private theorem exteriorHolder_cylinder_mem {d : ℕ} (r c : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ r ^ 2) (x₀ : GKEK.Phase d) (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr (exteriorHolder_center c x₀)) :
    -1 ≤ z.1 ∧ z.1 ≤ 0 ∧ dist z.2 x₀ < r * (3 + 2 * ‖x₀.p‖) := by
  obtain ⟨ht1, ht2, hq, hp⟩ := hz
  simp only [exteriorHolder_center, zero_sub, sub_zero, exteriorHolder_mk_q,
    exteriorHolder_mk_p] at ht1 ht2 hq hp
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
  have ha : 0 ≤ ‖x₀.p‖ := norm_nonneg _
  refine ⟨by nlinarith, ht2, ?_⟩
  have hq' : ‖z.2.q - x₀.q‖ < r ^ 3 + c * ‖x₀.p‖ + r ^ 2 * ‖x₀.p‖ := by
    have e : z.2.q - x₀.q = (z.2.q - (x₀.q + c • x₀.p) - z.1 • x₀.p) +
        c • x₀.p + z.1 • x₀.p := by module
    rw [e]
    calc ‖(z.2.q - (x₀.q + c • x₀.p) - z.1 • x₀.p) + c • x₀.p + z.1 • x₀.p‖
        ≤ ‖z.2.q - (x₀.q + c • x₀.p) - z.1 • x₀.p‖ + ‖c • x₀.p‖ + ‖z.1 • x₀.p‖ :=
          (norm_add₃_le)
      _ < r ^ 3 + c * ‖x₀.p‖ + r ^ 2 * ‖x₀.p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hc0]
          have : |z.1| ≤ r ^ 2 := by rw [abs_le]; constructor <;> nlinarith
          nlinarith [mul_le_mul_of_nonneg_right this ha]
  rw [dist_eq_norm]
  have hsub : ‖(z.2 - x₀)‖ ≤ ‖z.2.q - x₀.q‖ + ‖z.2.p - x₀.p‖ := by
    have := exteriorHolder_norm_le_add (z.2 - x₀)
    rwa [exteriorHolder_sub_q, exteriorHolder_sub_p] at this
  nlinarith [mul_le_mul_of_nonneg_right hc ha, mul_nonneg (sq_nonneg r) ha]

private theorem exteriorHolder_point_mem {d : ℕ} (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (x₀ y : GKEK.Phase d) (hy : dist y x₀ < r ^ 3) :
    (-(r ^ 2 / 2), y) ∈ GKEK.kineticOpenCylinder r hr (exteriorHolder_center (r ^ 2 / 2) x₀) := by
  have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
  have hyn : ‖y - x₀‖ < r ^ 3 := by rwa [← dist_eq_norm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [exteriorHolder_center]; nlinarith [sq_pos_of_pos hr]
  · simp only [exteriorHolder_center]; nlinarith [sq_pos_of_pos hr]
  · simp only [exteriorHolder_center, exteriorHolder_mk_q, exteriorHolder_mk_p]
    have e : y.q - (x₀.q + (r ^ 2 / 2) • x₀.p) - (-(r ^ 2 / 2) - 0) • x₀.p = (y - x₀).q := by
      rw [exteriorHolder_sub_q]; module
    rw [e]
    exact lt_of_le_of_lt (exteriorHolder_q_norm_le _) hyn
  · simp only [exteriorHolder_center, exteriorHolder_mk_p]
    have e : y.p - x₀.p = (y - x₀).p := by rw [exteriorHolder_sub_p]
    rw [e]
    exact lt_of_le_of_lt (exteriorHolder_p_norm_le _) (lt_of_lt_of_le hyn hr3)

/-! ### The local Hölder estimate at a point of the exterior -/

private theorem exteriorHolder_aeBound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (B : α → E) (hB : MemLp B (⊤ : ℝ≥0∞) μ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ z ∂μ, ‖B z‖ ≤ M := by
  refine ⟨(eLpNormEssSup B μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hfin : eLpNormEssSup B μ < ⊤ := by
    rw [← eLpNorm_exponent_top hB.aestronglyMeasurable]
    exact hB.eLpNorm_lt_top
  filter_upwards [eNorm_ae_le_eLpNormEssSup B μ] with z hz
  have hz' := ENNReal.toReal_mono (ne_of_lt hfin) hz
  simpa using hz'

private theorem exteriorHolder_openSubsetCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ :=
  fun _ hz => ⟨hz.1, le_of_lt hz.2.1, hz.2.2⟩

/-- The local Hölder estimate at a point `x₀` of the open set `D'`, with constants independent of
the index `i` of a family of `[0,1]`-valued stationary solutions with zero source on `D'`. -/
private theorem exteriorHolder_local {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hB : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K B)
    {ι : Type*} (u s : ι → GKEK.Phase d → ℝ) (G : ι → GKEK.Phase d → GKEK.Pos d)
    (hu : ∀ i, Continuous (u i)) (hbd : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hEq : ∀ i, GKEK.KineticLocalWeakEquation Set.univ γ ε B (fun z => s i z.2)
      (fun z => u i z.2) (fun z => G i z.2))
    (D' : Set (GKEK.Phase d)) (hD' : IsOpen D') (hs : ∀ i, ∀ x ∈ D', s i x = 0)
    (x₀ : GKEK.Phase d) (hx₀ : x₀ ∈ D') :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ i y y', dist y x₀ < δ → dist y' x₀ < δ →
      |u i y - u i y'| ≤ C * dist y y' ^ α := by
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hD' x₀ hx₀
  obtain ⟨ρ, hρ, hcb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x₀ ρ ⊆ D' :=
    ⟨ρ' / 2, by positivity,
      (Metric.closedBall_subset_ball (by linarith)).trans hball⟩
  have hden : 0 < 3 + 2 * ‖x₀.p‖ := by positivity
  obtain ⟨r₀, hr₀, hr₀1, hr₀ρ⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ r₀ * (3 + 2 * ‖x₀.p‖) ≤ ρ := by
    refine ⟨min 1 (ρ / (3 + 2 * ‖x₀.p‖)), lt_min one_pos (div_pos hρ hden),
      min_le_left _ _, ?_⟩
    calc min 1 (ρ / (3 + 2 * ‖x₀.p‖)) * (3 + 2 * ‖x₀.p‖)
        ≤ ρ / (3 + 2 * ‖x₀.p‖) * (3 + 2 * ‖x₀.p‖) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = ρ := by field_simp
  set r₁ : ℝ := r₀ / 2 with hr₁def
  have hr₁ : 0 < r₁ := by positivity
  have hr₁r₀ : r₁ < r₀ := by linarith
  have hr₁1 : r₁ ≤ 1 := by linarith
  set c : ℝ := r₁ ^ 2 / 2 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hcr₀ : c ≤ r₀ ^ 2 := by nlinarith
  set z₀ : ℝ × GKEK.Phase d := exteriorHolder_center c x₀ with hz₀
  have hz0 : z₀ + ((0 : ℝ), (0 : GKEK.Phase d)) = z₀ := by simp
  set Kc : Set (ℝ × GKEK.Phase d) := Icc (-1) 0 ×ˢ Metric.closedBall x₀ ρ with hKcdef
  have hKc : IsCompact Kc := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcylKc : GKEK.kineticCylinder r₀ hr₀ z₀ ⊆ Kc := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := exteriorHolder_cylinder_mem r₀ c hr₀ hr₀1 hc0 hcr₀ x₀ z hz
    exact ⟨⟨h1, h2⟩, by rw [Metric.mem_closedBall]; exact le_trans h3.le hr₀ρ⟩
  have hD'cyl : ∀ z ∈ GKEK.kineticCylinder r₀ hr₀ z₀, z.2 ∈ D' :=
    fun z hz => hcb (hcylKc hz).2
  obtain ⟨M, hM0, hMKc⟩ := exteriorHolder_aeBound (volume.restrict Kc) B (hB Kc hKc)
  have hMcyl : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r₀ hr₀ (z₀ + ((0 : ℝ), (0 : GKEK.Phase d)))), ‖B z‖ ≤ M := by
    rw [hz0]
    exact ae_restrict_of_ae_restrict_of_subset hcylKc hMKc
  obtain ⟨α, C, hα, hC, hholder⟩ := GKEK.Internal.Cauchy.kineticLocalHolder hd r₁ r₀ γ ε M
    hr₁ hr₀ hr₁r₀ (mul_pos hγ hε) hM0 z₀
  have : IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono hcylKc) hKc.measure_lt_top⟩
  set Λ : ℝ := (eLpNorm (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) 2
    (volume.restrict (GKEK.kineticCylinder r₀ hr₀ z₀))).toReal with hΛ
  have hLpBound : ∀ i, GKEK.Internal.Cauchy.localLpNorm (fun z : ℝ × GKEK.Phase d => u i z.2) 2
      (GKEK.kineticCylinder r₀ hr₀ z₀) ≤ Λ := by
    intro i
    unfold GKEK.Internal.Cauchy.localLpNorm
    refine ENNReal.toReal_mono (memLp_const (1 : ℝ)).eLpNorm_lt_top.ne
      (eLpNorm_mono (((hu i).comp continuous_snd).aestronglyMeasurable) fun z => ?_)
    have h := hbd i z.2
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    simpa using h.2
  have hsol : ∀ i, GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀
      (z₀ + ((0 : ℝ), (0 : GKEK.Phase d))) γ ε B (fun _ => 0) (fun z => u i z.2) := by
    intro i
    rw [hz0]
    have hopen := exteriorHolder_openCylinder r₀ hr₀ z₀
    refine ⟨fun z => G i z.2, ?_, ?_, ?_, ?_, ?_⟩
    · exact exteriorHolder_equationSourceCongr hopen γ ε B _ (fun _ => 0) _ _
        (exteriorHolder_localEquationMono (Set.subset_univ _) hopen γ ε B _ _ _ (hEq i))
        (fun z hz => hs i z.2 (hD'cyl z (exteriorHolder_openSubsetCylinder _ _ _ hz)))
    · refine memLp_top_of_bound (C := 1)
        (((hu i).comp continuous_snd).aestronglyMeasurable) ?_
      refine ae_of_all _ fun z => ?_
      have h := hbd i z.2
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2
    · exact ((hEq i).1.2.2.2.1 Kc hKc (Set.subset_univ _)).mono_measure
        (Measure.restrict_mono_set volume hcylKc)
    · exact (hB Kc hKc).mono_measure (Measure.restrict_mono_set volume hcylKc)
    · exact MemLp.zero'
  refine ⟨r₁ ^ 3, by positivity, C * Λ, α, mul_nonneg hC.le ENNReal.toReal_nonneg, hα, ?_⟩
  intro i y y' hy hy'
  obtain ⟨v, hvcont, hvae, hvholder⟩ := hholder 0 B (fun _ => 0) (fun z => u i z.2) hMcyl
    (by simpa only [hz0] using hsol i)
  simp only [hz0] at hvcont hvae hvholder
  have hopen₁ := exteriorHolder_openCylinder r₁ hr₁ z₀
  have hsub₁ := exteriorHolder_openSubsetCylinder r₁ hr₁ z₀
  have hveq : EqOn v (fun z => u i z.2) (GKEK.kineticOpenCylinder r₁ hr₁ z₀) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hsub₁ hvae) hopen₁
      (hvcont.mono hsub₁) ((hu i).comp continuous_snd).continuousOn
  have hz : (-c, y) ∈ GKEK.kineticOpenCylinder r₁ hr₁ z₀ :=
    exteriorHolder_point_mem r₁ hr₁ hr₁1 x₀ y hy
  have hz' : (-c, y') ∈ GKEK.kineticOpenCylinder r₁ hr₁ z₀ :=
    exteriorHolder_point_mem r₁ hr₁ hr₁1 x₀ y' hy'
  have hH := (hvholder _ (hsub₁ hz)).2 _ _ (hsub₁ hz) (hsub₁ hz')
  have hnorm : ‖((-c, y) : ℝ × GKEK.Phase d) - (-c, y')‖ = dist y y' := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub]
    rw [← dist_eq_norm, max_eq_right dist_nonneg]
  have hS : GKEK.Internal.Cauchy.localLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
      (GKEK.kineticCylinder r₀ hr₀ z₀) = 0 := by
    simp [GKEK.Internal.Cauchy.localLpNorm]
  calc |u i y - u i y'| = |v (-c, y) - v (-c, y')| := by
        rw [hveq hz, hveq hz']
    _ ≤ C * (GKEK.Internal.Cauchy.localLpNorm (fun z : ℝ × GKEK.Phase d => u i z.2) 2
          (GKEK.kineticCylinder r₀ hr₀ z₀) +
        GKEK.Internal.Cauchy.localLpNorm (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
          (GKEK.kineticCylinder r₀ hr₀ z₀)) * ‖((-c, y) : ℝ × GKEK.Phase d) - (-c, y')‖ ^ α := hH
    _ ≤ C * Λ * dist y y' ^ α := by
        rw [hnorm, hS, add_zero]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLpBound i) hC.le)
          (Real.rpow_nonneg dist_nonneg _)

/-! ### From local to uniform Hölder estimates on a compact set -/

private theorem exteriorHolder_weaken {C α α' a d : ℝ} (hα' : 0 < α') (hαα' : α' ≤ α)
    (hC : 0 ≤ C) (ha : a ≤ 1) (hCa : a ≤ C * d ^ α) (hd : 0 ≤ d) :
    a ≤ (C + 1) * d ^ α' := by
  have hdα' : 0 ≤ d ^ α' := Real.rpow_nonneg hd _
  rcases le_or_gt d 1 with h1 | h1
  · have : d ^ α ≤ d ^ α' :=
      Real.rpow_le_rpow_of_exponent_ge' hd h1 hα'.le hαα'
    nlinarith [mul_le_mul_of_nonneg_left this hC]
  · have : 1 ≤ d ^ α' := Real.one_le_rpow h1.le hα'.le
    nlinarith [mul_nonneg hC hdα']

private theorem exteriorHolder_cover {X : Type*} [PseudoMetricSpace X] {ι : Type*}
    (f : ι → X → ℝ) (hf : ∀ i x y, |f i x - f i y| ≤ 1) (K : Set X) (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ δ : ℝ, 0 < δ ∧ ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ i y y', dist y x < δ → dist y' x < δ → |f i y - f i y'| ≤ C * dist y y' ^ α) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ i x y, x ∈ K → y ∈ K → |f i x - f i y| ≤ C * dist x y ^ α := by
  classical
  choose! δ hδ C α hC hα hloc' using hloc
  obtain ⟨t, htK, htcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (δ x))
    (fun x hx => Metric.ball_mem_nhds x (hδ x hx))
  obtain ⟨lam, hlam, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion hK
    (c := (fun x => Metric.ball x (δ x)) '' (t : Set X))
    (by rintro _ ⟨x, _, rfl⟩; exact Metric.isOpen_ball)
    (by rw [sUnion_image]; simpa using htcov)
  obtain ⟨M, hM⟩ := (t.image (fun x => max (C x) (1 / α x))).exists_le
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hCM : ∀ x ∈ t, C x ≤ M' := fun x hx =>
    (le_max_left _ _).trans ((hM _ (Finset.mem_image_of_mem _ hx)).trans (le_max_left _ _))
  have hαM : ∀ x ∈ t, 1 / α x ≤ M' + 1 := fun x hx =>
    ((le_max_right _ _).trans (hM _ (Finset.mem_image_of_mem _ hx))).trans
      ((le_max_left _ _).trans (by linarith))
  set α0 : ℝ := 1 / (M' + 1) with hα0
  have hα0pos : 0 < α0 := by positivity
  have hα0le : ∀ x ∈ t, α0 ≤ α x := fun x hx => by
    have hxα := hα x (htK x hx)
    rw [hα0]
    exact (one_div_le (by positivity) hxα).mpr (hαM x hx)
  refine ⟨(M' + 1) + (lam ^ α0)⁻¹, α0, by positivity, hα0pos, ?_⟩
  intro i x y hx hy
  have hlam0 : 0 < lam ^ α0 := Real.rpow_pos_of_pos hlam _
  rcases lt_or_ge (dist x y) lam with hxy | hxy
  · obtain ⟨_, ⟨j, hj, rfl⟩, hsub⟩ := hleb x hx
    have hxj : dist x j < δ j := hsub (Metric.mem_ball_self hlam)
    have hyj : dist y j < δ j := hsub (by rw [Metric.mem_ball, dist_comm]; exact hxy)
    have hjK := htK j hj
    have h1 := hloc' j hjK i x y hxj hyj
    have h2 := exteriorHolder_weaken hα0pos (hα0le j hj) (hC j hjK) (hf i x y) h1 dist_nonneg
    have h3 : 0 ≤ dist x y ^ α0 := Real.rpow_nonneg dist_nonneg _
    have h4 : C j + 1 ≤ M' + 1 + (lam ^ α0)⁻¹ := by
      have := hCM j hj
      have : 0 ≤ (lam ^ α0)⁻¹ := inv_nonneg.mpr hlam0.le
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h4 h3)
  · have h1 : 1 ≤ (dist x y / lam) ^ α0 :=
      Real.one_le_rpow ((one_le_div hlam).mpr hxy) hα0pos.le
    rw [Real.div_rpow dist_nonneg hlam.le] at h1
    have h2 : 1 ≤ (lam ^ α0)⁻¹ * dist x y ^ α0 := by
      rw [← div_eq_inv_mul]
      exact h1
    have h3 : 0 ≤ dist x y ^ α0 := Real.rpow_nonneg dist_nonneg _
    calc |f i x - f i y| ≤ 1 := hf i x y
      _ ≤ (lam ^ α0)⁻¹ * dist x y ^ α0 := h2
      _ ≤ ((M' + 1) + (lam ^ α0)⁻¹) * dist x y ^ α0 :=
          mul_le_mul_of_nonneg_right (by linarith) h3

private theorem exteriorHolder_uniform {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ) (hγ : 0 < γ)
    (hε : 0 < ε) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hB : ∀ K : Set (ℝ × GKEK.Phase d), IsCompact K →
      GKEK.EssentiallyBoundedVectorOn volume K B)
    {ι : Type*} (u s : ι → GKEK.Phase d → ℝ) (G : ι → GKEK.Phase d → GKEK.Pos d)
    (hu : ∀ i, Continuous (u i)) (hbd : ∀ i x, 0 ≤ u i x ∧ u i x ≤ 1)
    (hEq : ∀ i, GKEK.KineticLocalWeakEquation Set.univ γ ε B (fun z => s i z.2)
      (fun z => u i z.2) (fun z => G i z.2))
    (D' : Set (GKEK.Phase d)) (hD' : IsOpen D') (hs : ∀ i, ∀ x ∈ D', s i x = 0)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) (hKD : K ⊆ D') :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧
      ∀ i x y, x ∈ K → y ∈ K → |u i x - u i y| ≤ C * dist x y ^ α := by
  refine exteriorHolder_cover u (fun i x y => ?_) K hK (fun x hx => ?_)
  · have h1 := hbd i x
    have h2 := hbd i y
    rw [abs_le]
    constructor <;> linarith
  · exact exteriorHolder_local hd γ ε hγ hε B hB u s G hu hbd hEq D' hD' hs x (hKD hx)

/-! ### Configuration reflection -/

private def exteriorHolder_reflectLinIso (d : ℕ) : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem exteriorHolder_reflectLinIso_apply {d : ℕ} (x : GKEK.Phase d) :
    exteriorHolder_reflectLinIso d x = GKEK.Internal.Cauchy.configurationReflection x := by
  unfold exteriorHolder_reflectLinIso GKEK.Internal.Cauchy.configurationReflection
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem exteriorHolder_reflect_dist {d : ℕ} (x y : GKEK.Phase d) :
    dist (GKEK.Internal.Cauchy.configurationReflection x)
        (GKEK.Internal.Cauchy.configurationReflection y) = dist x y := by
  rw [← exteriorHolder_reflectLinIso_apply x, ← exteriorHolder_reflectLinIso_apply y]
  exact (exteriorHolder_reflectLinIso d).isometry.dist_eq x y

private theorem exteriorHolder_reflect_continuous {d : ℕ} :
    Continuous (GKEK.Internal.Cauchy.configurationReflection : GKEK.Phase d → GKEK.Phase d) := by
  have hEq : (exteriorHolder_reflectLinIso d : GKEK.Phase d → GKEK.Phase d) =
      GKEK.Internal.Cauchy.configurationReflection := funext exteriorHolder_reflectLinIso_apply
  rw [← hEq]
  exact (exteriorHolder_reflectLinIso d).continuous

/-- The penalty source vanishes outside `A ∪ B`. -/
private theorem exteriorHolder_source_zero {d : ℕ} (A B : Set (GKEK.Phase d)) (k : ℝ)
    (w : GKEK.Phase d → ℝ) {x : GKEK.Phase d} (hx : x ∈ (A ∪ B)ᶜ) :
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * w x = 0 := by
  have hxA : x ∉ A := fun h => hx (Or.inl h)
  have hxint : x ∉ interior A ∪ interior B := fun h =>
    h.elim (fun h => hxA (interior_subset h)) (fun h => hx (Or.inr (interior_subset h)))
  simp [Set.indicator_of_notMem hxA, Set.indicator_of_notMem hxint]

/-- Weakening a Hölder bound to the pointwise limit of a family. -/
private theorem exteriorHolder_limit {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → ℝ)
    (a b : ℝ) (hfa : Tendsto f l (𝓝 a)) (g : ι → ℝ) (hgb : Tendsto g l (𝓝 b))
    (M : ℝ) (hM : ∀ i, |f i - g i| ≤ M) : |a - b| ≤ M :=
  le_of_tendsto' ((hfa.sub hgb).abs) hM

/-- The exterior Hölder step in the proof of Lemma (ca:lem:kinetic-weak-capacity): on a compact set
`K` outside `A ∪ B` the finite-penalty potentials and their pointwise limits are Hölder continuous
with one exponent and constant independent of the penalty. -/
theorem kineticWeakCapacityExteriorHolder {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (hk hkStar : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d,ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (Gk GStarK : {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d)
    (hgrad : ∀ r, GKEK.HasWeakMomentumGradientOn Set.univ (hk r).1 (Gk r) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ (hkStar r).1 (GStarK r) ∧
      MemLp (Gk r) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      MemLp (GStarK r) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hstationary : ∀ r,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk r).1
        (fun x => r.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk r).1 x) ∧
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar r).1
        (fun x => r.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
          r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hkStar r).1 x))
    (henergy : ∃ Cε, 0 ≤ Cε ∧ ∀ r, GKEK.kineticEnergy U γ ε (Gk r) ≤ Cε ∧
      GKEK.kineticEnergy U γ ε (GStarK r) ≤ Cε)
    (h hStar : GKEK.Phase d → ℝ)
    (hlimit : ∀ x, Tendsto (fun r => (hk r).1 x) atTop (𝓝 (h x)) ∧
      Tendsto (fun r => (hkStar r).1 x) atTop (𝓝 (hStar x))) :
    ∀ K, IsCompact K → K ⊆ (A.1 ∪ B.1)ᶜ → ∃ C0 α : ℝ, 0 < α ∧
      (∀ r x y, x∈K → y∈K → |(hk r).1 x-(hk r).1 y|≤C0*dist x y^α) ∧
      (∀ r x y, x∈K → y∈K → |(hkStar r).1 x-(hkStar r).1 y|≤C0*dist x y^α) ∧
      (∀ x y, x∈K → y∈K → |h x-h y|≤C0*dist x y^α) ∧
      ∀ x y, x∈K → y∈K → |hStar x-hStar y|≤C0*dist x y^α := by
  have _hU0 := hU0
  have _hUconf := hUconf
  have _hAB := hAB
  have _henergy := henergy
  intro K hK hKD
  have : Nonempty {r : ℝ // 0 < r} := ⟨⟨1, one_pos⟩⟩
  have hAclosed : IsClosed A.1 := by
    obtain ⟨Ω, -, hΩ⟩ := A.2
    rw [hΩ]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    obtain ⟨Ω, -, hΩ⟩ := B.2
    rw [hΩ]
    exact isClosed_closure
  have hDopen : IsOpen (A.1 ∪ B.1)ᶜ := (hAclosed.union hBclosed).isOpen_compl
  obtain ⟨hdriftF, hdriftA⟩ := exteriorHolder_drift U hUlip γ
  -- forward family, reflected
  obtain ⟨Cf, αf, hCf, hαf, hforward⟩ := exteriorHolder_uniform hd γ ε hγ hε _ hdriftF
    (fun r x => (hk r).1 (GKEK.Internal.Cauchy.configurationReflection x))
    (fun r x => r.1 * A.1.indicator (fun _ => (1 : ℝ))
        (GKEK.Internal.Cauchy.configurationReflection x) -
      r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ))
        (GKEK.Internal.Cauchy.configurationReflection x) *
        (hk r).1 (GKEK.Internal.Cauchy.configurationReflection x))
    (fun r x => Gk r (GKEK.Internal.Cauchy.configurationReflection x))
    (fun r => (hk r).1.continuous.comp exteriorHolder_reflect_continuous)
    (fun r x => (hk r).2 _)
    (fun r => exteriorHolder_forwardLift U hUlip γ ε hγ hε _ _ _ (hgrad r).1
      (hstationary r).1)
    (GKEK.Internal.Cauchy.configurationReflection ⁻¹' (A.1 ∪ B.1)ᶜ)
    (hDopen.preimage exteriorHolder_reflect_continuous)
    (fun r x hx => exteriorHolder_source_zero A.1 B.1 r.1 _ hx)
    (GKEK.Internal.Cauchy.configurationReflection '' K)
    (hK.image exteriorHolder_reflect_continuous)
    (by
      rintro _ ⟨x, hx, rfl⟩
      change GKEK.Internal.Cauchy.configurationReflection
        (GKEK.Internal.Cauchy.configurationReflection x) ∈ (A.1 ∪ B.1)ᶜ
      rw [exteriorHolder_reflectInvolutive]
      exact hKD hx)
  -- adjoint family
  obtain ⟨Ca, αa, hCa, hαa, hadjoint⟩ := exteriorHolder_uniform hd γ ε hγ hε _ hdriftA
    (fun r x => (hkStar r).1 x)
    (fun r x => r.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
      r.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hkStar r).1 x)
    (fun r x => GStarK r x)
    (fun r => (hkStar r).1.continuous)
    (fun r x => (hkStar r).2 x)
    (fun r => exteriorHolder_adjointLift U hUlip γ ε hγ hε _ _ _ (hgrad r).2.1
      (hstationary r).2)
    (A.1 ∪ B.1)ᶜ hDopen
    (fun r x hx => exteriorHolder_source_zero A.1 B.1 r.1 _ hx)
    K hK hKD
  have hunit : ∀ (f : C(GKEK.Phase d, ℝ)), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ x y,
      |f x - f y| ≤ 1 := by
    intro f hf x y
    have h1 := hf x
    have h2 := hf y
    rw [abs_le]
    constructor <;> linarith
  have hαpos : 0 < min αf αa := lt_min hαf hαa
  have hFwd : ∀ r x y, x ∈ K → y ∈ K →
      |(hk r).1 x - (hk r).1 y| ≤ ((Cf + 1) + (Ca + 1)) * dist x y ^ min αf αa := by
    intro r x y hx hy
    have h1 : |(hk r).1 x - (hk r).1 y| ≤ Cf * dist x y ^ αf := by
      have := hforward r (GKEK.Internal.Cauchy.configurationReflection x)
        (GKEK.Internal.Cauchy.configurationReflection y) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      simpa [exteriorHolder_reflectInvolutive, exteriorHolder_reflect_dist] using this
    have h2 := exteriorHolder_weaken hαpos (min_le_left _ _) hCf (hunit _ (hk r).2 x y) h1
      dist_nonneg
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg dist_nonneg _))
  have hAdj : ∀ r x y, x ∈ K → y ∈ K →
      |(hkStar r).1 x - (hkStar r).1 y| ≤ ((Cf + 1) + (Ca + 1)) * dist x y ^ min αf αa := by
    intro r x y hx hy
    have h2 := exteriorHolder_weaken hαpos (min_le_right _ _) hCa
      (hunit _ (hkStar r).2 x y) (hadjoint r x y hx hy) dist_nonneg
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg dist_nonneg _))
  refine ⟨(Cf + 1) + (Ca + 1), min αf αa, hαpos, hFwd, hAdj, ?_, ?_⟩
  · intro x y hx hy
    exact exteriorHolder_limit (fun r => (hk r).1 x) (h x) (h y) (hlimit x).1
      (fun r => (hk r).1 y) (hlimit y).1 _ (fun r => hFwd r x y hx hy)
  · intro x y hx hy
    exact exteriorHolder_limit (fun r => (hkStar r).1 x) (hStar x) (hStar y) (hlimit x).2
      (fun r => (hkStar r).1 y) (hlimit y).2 _ (fun r => hAdj r x y hx hy)

end GKEK.Internal.Capacity

end
