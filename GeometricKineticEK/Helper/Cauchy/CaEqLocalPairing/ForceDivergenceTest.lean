/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.WeakMomentumOfSmoothSlices

/-!
# Local force-divergence test identity
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem localPairing_locallyMemLp_of_continuous {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Phase d → E) (hf : Continuous f) :
    LocallyMemLpOn volume Set.univ f := by
  intro K hK _
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let μ : Measure (Phase d) := volume.restrict K
  letI instCauchyLocalPairingForceDivergenceFiniteRestrict : IsFiniteMeasure μ :=
    ⟨by simpa [μ] using hK.measure_lt_top⟩
  have htop : MemLp f ⊤ μ := by
    apply memLp_top_of_bound (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      B
    exact ae_restrict_of_forall_mem hK.measurableSet hB
  exact htop.mono_exponent (by norm_num)

private theorem localPairing_gradPExpHamiltonian {d : ℕ}
    (U : Pos d → ℝ) (x : Phase d) :
    GKEK.gradP (fun z : ℝ × Phase d => Real.exp (GKEK.ham U z.2)) (0, x) =
      Real.exp (GKEK.ham U x) • x.p := by
  let E : Pos d → ℝ := fun p => GKEK.ham U (Phase.mk x.q p)
  have hEeq : E = fun p : Pos d => U x.q + (2 : ℝ)⁻¹ • ‖p‖ ^ 2 := by
    funext p
    simp [E, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      div_eq_mul_inv, smul_eq_mul]
    ring
  have hnorm : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) x.p :=
    differentiableAt_id.norm_sq ℝ
  have hEdiff : DifferentiableAt ℝ E x.p := by
    rw [hEeq]
    exact (differentiableAt_const (U x.q)).add
      (hnorm.const_smul ((2 : ℝ)⁻¹))
  have hnormDeriv := fderiv_norm_sq_apply x.p
  have hscaled : fderiv ℝ (fun p : Pos d => (2 : ℝ)⁻¹ • ‖p‖ ^ 2) x.p =
      (2 : ℝ)⁻¹ • fderiv ℝ (fun p : Pos d => ‖p‖ ^ 2) x.p :=
    fderiv_const_smul (f := fun p : Pos d => ‖p‖ ^ 2) (x := x.p)
      hnorm ((2 : ℝ)⁻¹)
  have hEderiv : fderiv ℝ E x.p = InnerProductSpace.toDual ℝ (Pos d) x.p := by
    rw [hEeq, fderiv_const_add, hscaled, hnormDeriv]
    ext v
    simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, real_inner_comm]
    simp [smul_eq_mul]
  have hEval : E x.p = GKEK.ham U x := by
    simp [E, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  change gradient (fun p : Pos d => Real.exp (E p)) x.p =
    Real.exp (GKEK.ham U x) • x.p
  rw [gradient, fderiv_exp hEdiff, hEderiv, hEval]
  simp

private theorem localPairing_expHamiltonianSliceDifferentiable {d : ℕ}
    (U : Pos d → ℝ) (x : Phase d) :
    DifferentiableAt ℝ
      (fun p : Pos d => Real.exp (GKEK.ham U (Phase.mk x.q p))) x.p := by
  let E : Pos d → ℝ := fun p => GKEK.ham U (Phase.mk x.q p)
  have hEeq : E = fun p : Pos d => U x.q + (2 : ℝ)⁻¹ • ‖p‖ ^ 2 := by
    funext p
    simp [E, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      div_eq_mul_inv, smul_eq_mul]
    ring
  have hnorm : DifferentiableAt ℝ (fun p : Pos d => ‖p‖ ^ 2) x.p :=
    differentiableAt_id.norm_sq ℝ
  rw [show (fun p : Pos d => Real.exp (E p)) =
      (fun p => Real.exp (U x.q + (2 : ℝ)⁻¹ • ‖p‖ ^ 2)) from by rw [hEeq]]
  exact ((differentiableAt_const (U x.q)).add
    (hnorm.const_smul ((2 : ℝ)⁻¹))).exp

private theorem localPairing_inverseGibbsWeakGradient {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) :
    let b : Phase d → ℝ := fun x => Real.exp (GKEK.ham U x)
    let G : Phase d → Pos d := fun x => b x • x.p
    HasWeakMomentumGradientOn Set.univ b G := by
  let b : Phase d → ℝ := fun x => Real.exp (GKEK.ham U x)
  let G : Phase d → Pos d := fun x => b x • x.p
  have hUcont : Continuous U := hLip.continuous
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hham : Continuous (GKEK.ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hbcont : Continuous b := by
    exact Real.continuous_exp.comp hham
  have hGcont : Continuous G := by
    change Continuous (fun x : Phase d => b x • x.p)
    exact continuous_smul.comp (hbcont.prodMk hpcont)
  have hbLoc : LocallyMemLpOn volume Set.univ b :=
    localPairing_locallyMemLp_of_continuous b hbcont
  have hGLoc : LocallyMemLpOn volume Set.univ G :=
    localPairing_locallyMemLp_of_continuous G hGcont
  have hBsmooth : ∀ x : Phase d,
      DifferentiableAt ℝ (fun p : Pos d => b (Phase.mk x.q p)) x.p := by
    intro x
    simpa [b, GKEK.ham, GKEK.Phase.mk] using
      localPairing_expHamiltonianSliceDifferentiable U x
  have hGGrad : G = fun x => GKEK.gradP (fun z => b z.2) (0, x) := by
    funext x
    simpa [G, b] using (localPairing_gradPExpHamiltonian U x).symm
  have hgradFormula (x : Phase d) :
      GKEK.gradP (fun z => b z.2) (0, x) = b x • x.p := by
    simpa [b] using localPairing_gradPExpHamiltonian U x
  have hgradLoc : LocallyMemLpOn volume Set.univ
      (fun x => GKEK.gradP (fun z => b z.2) (0, x)) := by
    simpa only [← hGGrad] using hGLoc
  have hgrad := localPairing_weakMomentum_of_smoothSlices b hbLoc hgradLoc hBsmooth
  refine ⟨isOpen_univ,
    hGcont.measurable.aestronglyMeasurable.mono_measure Measure.restrict_le_self,
    hbLoc, hGLoc, ?_⟩
  intro ψ hψ hψsub i
  simpa only [Measure.restrict_univ, b, hgradFormula] using hgrad ψ hψ i

/-- A step in the proof of equation (ca:eq:local-pairing): the force commutator has a locally
square-integrable momentum divergence, and that divergence satisfies its phase-test integration by
parts identity. -/
theorem localPairing_forceDivergence_test {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (u : Phase d → ℝ) (hu : LocallyMemLpOn volume Set.univ u) :
    let F : Phase d → Pos d := fun x =>
      forceCommutator U φ δ (fun z => u z.2) 0 x
    let D : Phase d → ℝ := fun x =>
      momentumDivergence (fun z => F z.2) (0, x)
    LocallyMemLpOn volume Set.univ D ∧
      ∀ a : Phase d → ℝ, IsPhaseTest a →
        (∫ x, a x * D x ∂volume) =
          -(∫ x, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) := by
  classical
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z => u z.2) 0 x
  let D : Phase d → ℝ := fun x => momentumDivergence (fun z => F z.2) (0, x)
  have hUlip : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hDloc : LocallyMemLpOn volume Set.univ D := by
    intro K hK _
    have hzeroWeak : HasWeakMomentumGradientOn Set.univ
        (fun _ : Phase d => (0 : ℝ)) (fun _ => (0 : Pos d)) := by
      refine ⟨isOpen_univ, aestronglyMeasurable_const, ?_, ?_, ?_⟩
      · intro K₀ hK₀ _
        exact MemLp.zero
      · intro K₀ hK₀ _
        exact MemLp.zero
      · intro a ha haU i
        simp
    have hχ : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)) := contDiff_const
    have hχK : tsupport (fun _ : Phase d => (0 : ℝ)) ⊆ K := by simp
    have hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ Set.univ := by
      intro x hx y hy
      trivial
    have hpair := forceEnergyStationaryPairing U 1 (by norm_num) Set.univ isOpen_univ
      hUlip (fun _ : Phase d => (0 : ℝ)) hχ K hK hχK φ hφ δ hguard
      (fun _ : Phase d => (0 : ℝ)) (fun _ => (0 : Pos d)) u hzeroWeak hu
    simpa only [F, D, momentumDivergence] using hpair.2.2.1
  have hρb (x : Phase d) : GKEK.gibbsDensity U 1 x *
      Real.exp (GKEK.ham U x) = 1 := by
    rw [GKEK.gibbsDensity, div_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hgradb (x : Phase d) :
      GKEK.gradP (fun z : ℝ × Phase d => Real.exp (GKEK.ham U z.2)) (0, x) =
        Real.exp (GKEK.ham U x) • x.p :=
    localPairing_gradPExpHamiltonian U x
  have hWeakb : HasWeakMomentumGradientOn Set.univ
      (fun x : Phase d => Real.exp (GKEK.ham U x))
      (fun x => Real.exp (GKEK.ham U x) • x.p) :=
    localPairing_inverseGibbsWeakGradient U hLip
  refine ⟨hDloc, ?_⟩
  intro a ha
  let K : Set (Phase d) := tsupport a
  let b : Phase d → ℝ := fun x => Real.exp (GKEK.ham U x)
  let ρ : Phase d → ℝ := fun x => GKEK.gibbsDensity U 1 x
  let G : Phase d → Pos d := fun x => b x • x.p
  have hK : IsCompact K := by
    exact ha.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hguard : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ Set.univ := by
    intro x hx y hy
    trivial
  have hpair := forceEnergyStationaryPairing U 1 (by norm_num) Set.univ isOpen_univ
    hUlip a ha.1 K hK (by rfl) φ hφ δ hguard b G u hWeakb hu
  rcases hpair with ⟨_, _, _, _, _, _, hpair⟩
  have hleftCoeff (x : Phase d) : a x * b x * ρ x = a x := by
    calc
      a x * b x * ρ x = a x * (ρ x * b x) := by ring
      _ = a x := by rw [hρb x, mul_one]
  have hrightCoeff (x : Phase d) : b x * ρ x = 1 := by
    calc
      b x * ρ x = ρ x * b x := mul_comm _ _
      _ = 1 := hρb x
  have hrightExp (x : Phase d) : Real.exp (GKEK.ham U x) * ρ x = 1 := by
    simpa [b] using hrightCoeff x
  have hQ (x : Phase d) :
      (a x * ρ x) • G x + (b x * ρ x) • gradP (fun z => a z.2) (0, x) -
        (1⁻¹ * a x * b x * ρ x) • x.p = gradP (fun z => a z.2) (0, x) := by
    dsimp [G, b]
    have hfirst : a x * ρ x * Real.exp (GKEK.ham U x) = a x := by
      calc
        a x * ρ x * Real.exp (GKEK.ham U x) =
            a x * (ρ x * Real.exp (GKEK.ham U x)) := by ring
        _ = a x := by rw [hρb x, mul_one]
    have hthird : 1⁻¹ * a x * Real.exp (GKEK.ham U x) * ρ x = a x := by
      calc
        1⁻¹ * a x * Real.exp (GKEK.ham U x) * ρ x =
            a x * (Real.exp (GKEK.ham U x) * ρ x) := by ring
        _ = a x := by rw [hrightCoeff x, mul_one]
    rw [smul_smul, hfirst, hrightExp x, hthird]
    simp only [one_smul]
    abel
  have hpairK :
      (∫ x in K, a x * D x ∂volume) =
        -(∫ x in K, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) := by
    calc
      ∫ x in K, a x * D x ∂volume =
          ∫ x in K, a x * b x * ρ x * D x ∂volume := by
            apply setIntegral_congr_fun hKmeas
            intro x hx
            change a x * D x = a x * b x * ρ x * D x
            calc
              a x * D x = (a x * b x * ρ x) * D x := by rw [hleftCoeff x]
              _ = a x * b x * ρ x * D x := by ring
      _ = -(∫ x in K, inner ℝ (F x)
          ((a x * ρ x) • G x + (b x * ρ x) • gradP (fun z => a z.2) (0, x) -
            (1⁻¹ * a x * b x * ρ x) • x.p) ∂volume) := by
          simpa [F, D, b, ρ, G, Measure.restrict_apply, hKmeas] using hpair
      _ = -(∫ x in K, inner ℝ (F x)
          (gradP (fun z => a z.2) (0, x)) ∂volume) := by
          congr 1
          apply setIntegral_congr_fun hKmeas
          intro x hx
          change inner ℝ (F x)
              ((a x * ρ x) • G x + (b x * ρ x) • gradP (fun z => a z.2) (0, x) -
                (1⁻¹ * a x * b x * ρ x) • x.p) =
            inner ℝ (F x) (gradP (fun z => a z.2) (0, x))
          rw [hQ x]
  have hleftGlobal :
      (∫ x, a x * D x ∂volume) = ∫ x in K, a x * D x ∂volume := by
    symm
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards with x hx
    have hax : a x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact hx
    simp [hax]
  have hPdata := kineticCauchyPhaseDifferentialData a ha
  rcases hPdata with ⟨_, ⟨_, hPsupport⟩, _⟩
  have hrightGlobal :
      (∫ x, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) =
        ∫ x in K, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume := by
    symm
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards with x hx
    have hgradZero : gradP (fun z => a z.2) (0, x) = 0 := by
      by_contra hn
      have hxSupport : x ∈ Function.support
          (fun y : Phase d => gradP (fun z => a z.2) (0, y)) := by
        simpa [Function.mem_support] using hn
      exact hx (hPsupport hxSupport)
    simp [hgradZero]
  calc
    ∫ x, a x * D x ∂volume = ∫ x in K, a x * D x ∂volume := hleftGlobal
    _ = -(∫ x in K, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) := hpairK
    _ = -(∫ x, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) := by
      rw [hrightGlobal]

end GKEK.Internal.Cauchy

end
