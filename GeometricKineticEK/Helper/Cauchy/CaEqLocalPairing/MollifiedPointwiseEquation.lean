/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.ForceDivergenceTest
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.MollifiedSourceTranspose
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseSmoothness
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalPhaseAdjoint
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.CommutatorLocallyMemLp
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pointwise equation for the mollified stationary problem
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localPairing_mollifiedOperator_locallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) :
    LocallyIntegrable (fun x => if direction = .forward then
      -generator U γ ε (fun z => g z.2) (0, x)
      else -adjOp U γ ε (fun z => g z.2) (0, x)) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hUloc : LocallyLipschitzOn (projQ Set.univ) U := by
    simpa [projQ] using hLip.locallyLipschitzOn
  let Kq : Set (Pos d) := Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqcont
  have hUlocOn : LocallyLipschitzOn Set.univ U := hLip.locallyLipschitzOn
  have hForce := forceEnergyGradientOnCompact U Set.univ isOpen_univ
    hUlocOn Kq hKq (by
      intro q hq
      trivial)
  obtain ⟨hGradMeas, MGrad, hMGrad0, hMGrad⟩ := hForce
  obtain ⟨gK, hgK, hgKcompact, _, _, hgNear⟩ :=
    (contDiffOn_univ.mpr hg).exists_contDiff_eventuallyEq_on_isCompact
      hK isOpen_univ (by simp)
  have hData := kineticCauchyPhaseDifferentialData gK ⟨hgK, hgKcompact⟩
  let QK : Phase d → Pos d := fun x => gradQ (fun z => gK z.2) (0, x)
  let PK : Phase d → Pos d := fun x => gradP (fun z => gK z.2) (0, x)
  let LK : Phase d → ℝ := fun x => lapP (fun z => gK z.2) (0, x)
  have hQcont : Continuous QK := by simpa only [QK] using hData.1.1
  have hPcont : Continuous PK := by simpa only [PK] using hData.2.1.1
  have hLcont : Continuous LK := by simpa only [LK] using hData.2.2.1
  obtain ⟨CQ, hCQ⟩ := hK.exists_bound_of_continuousOn hQcont.continuousOn
  obtain ⟨CP, hCP⟩ := hK.exists_bound_of_continuousOn hPcont.continuousOn
  obtain ⟨CL, hCL⟩ := hK.exists_bound_of_continuousOn hLcont.continuousOn
  obtain ⟨CM, hCM⟩ := hK.exists_bound_of_continuousOn hpcont.continuousOn
  let MQ : ℝ := max CQ 0
  let MP : ℝ := max CP 0
  let ML : ℝ := max CL 0
  let MM : ℝ := max CM 0
  have hMQ0 : 0 ≤ MQ := le_max_right _ _
  have hMP0 : 0 ≤ MP := le_max_right _ _
  have hML0 : 0 ≤ ML := le_max_right _ _
  have hMM0 : 0 ≤ MM := le_max_right _ _
  have hQbound (x : Phase d) (hx : x ∈ K) : ‖QK x‖ ≤ MQ :=
    (hCQ x hx).trans (le_max_left CQ 0)
  have hPbound (x : Phase d) (hx : x ∈ K) : ‖PK x‖ ≤ MP :=
    (hCP x hx).trans (le_max_left CP 0)
  have hLbound (x : Phase d) (hx : x ∈ K) : |LK x| ≤ ML := by
    have h := (hCL x hx).trans (le_max_left CL 0)
    simpa only [Real.norm_eq_abs] using h
  have hMbound (x : Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ MM :=
    (hCM x hx).trans (le_max_left CM 0)
  have hGradBound (x : Phase d) (hx : x ∈ K) :
      ‖gradient U x.q‖ ≤ MGrad := hMGrad x.q ⟨x, hx, rfl⟩
  let B : ℝ := MM * MQ + (MGrad + |γ| * MM) * MP + |γ * ε| * ML
  have hB0 : 0 ≤ B := by
    dsimp [B]
    positivity
  let opK : Phase d → ℝ := fun x => if direction = .forward then
    -generator U γ ε (fun z => gK z.2) (0, x)
    else -adjOp U γ ε (fun z => gK z.2) (0, x)
  have hGradCompMeas : Measurable (fun x : Phase d => gradient U x.q) :=
    hGradMeas.comp hqcont.measurable
  have hOpKMeas : Measurable opK := by
    cases direction with
    | forward =>
        change Measurable (fun x => -(inner ℝ x.p (QK x) -
          inner ℝ (gradient U x.q + γ • x.p) (PK x) + γ * ε * LK x))
        fun_prop
    | adjoint =>
        change Measurable (fun x => -(-inner ℝ x.p (QK x) +
          inner ℝ (gradient U x.q - γ • x.p) (PK x) + γ * ε * LK x))
        fun_prop
  have hOpKBound (x : Phase d) (hx : x ∈ K) : |opK x| ≤ B := by
    have hQterm : |inner ℝ x.p (QK x)| ≤ MM * MQ := by
      calc
        |inner ℝ x.p (QK x)| ≤ ‖x.p‖ * ‖QK x‖ := abs_real_inner_le_norm _ _
        _ ≤ MM * MQ := mul_le_mul (hMbound x hx) (hQbound x hx)
          (norm_nonneg _) hMM0
    have hPlusNorm : ‖gradient U x.q + γ • x.p‖ ≤ MGrad + |γ| * MM := by
      calc
        ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
        _ ≤ MGrad + |γ| * MM := by
          have hDrift : ‖γ • x.p‖ ≤ |γ| * MM := by
            calc
              ‖γ • x.p‖ = |γ| * ‖x.p‖ := by simp [norm_smul, Real.norm_eq_abs]
              _ ≤ |γ| * MM := mul_le_mul_of_nonneg_left (hMbound x hx) (abs_nonneg γ)
          exact add_le_add (hGradBound x hx) hDrift
    have hMinusNorm : ‖gradient U x.q - γ • x.p‖ ≤ MGrad + |γ| * MM := by
      calc
        ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
        _ ≤ MGrad + |γ| * MM := by
          have hDrift : ‖γ • x.p‖ ≤ |γ| * MM := by
            calc
              ‖γ • x.p‖ = |γ| * ‖x.p‖ := by simp [norm_smul, Real.norm_eq_abs]
              _ ≤ |γ| * MM := mul_le_mul_of_nonneg_left (hMbound x hx) (abs_nonneg γ)
          exact add_le_add (hGradBound x hx) hDrift
    have hForceTerm : |inner ℝ (gradient U x.q + γ • x.p) (PK x)| ≤
        (MGrad + |γ| * MM) * MP := by
      calc
        |inner ℝ (gradient U x.q + γ • x.p) (PK x)| ≤
            ‖gradient U x.q + γ • x.p‖ * ‖PK x‖ := abs_real_inner_le_norm _ _
        _ ≤ (MGrad + |γ| * MM) * MP :=
          mul_le_mul hPlusNorm (hPbound x hx) (norm_nonneg _) (by positivity)
    have hForceTermAdj : |inner ℝ (gradient U x.q - γ • x.p) (PK x)| ≤
        (MGrad + |γ| * MM) * MP := by
      calc
        |inner ℝ (gradient U x.q - γ • x.p) (PK x)| ≤
            ‖gradient U x.q - γ • x.p‖ * ‖PK x‖ := abs_real_inner_le_norm _ _
        _ ≤ (MGrad + |γ| * MM) * MP :=
          mul_le_mul hMinusNorm (hPbound x hx) (norm_nonneg _) (by positivity)
    have hLapTerm : |γ * ε * LK x| ≤ |γ * ε| * ML := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hLbound x hx) (abs_nonneg (γ * ε))
    have hGenerator :
        |generator U γ ε (fun z => gK z.2) (0, x)| ≤ B := by
      unfold generator
      calc
        |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) -
            inner ℝ (gradient U x.q + γ • x.p) (gradP (fun z => gK z.2) (0, x)) +
              γ * ε * lapP (fun z => gK z.2) (0, x)| ≤
            |inner ℝ x.p (QK x)| +
              |inner ℝ (gradient U x.q + γ • x.p) (PK x)| +
              |γ * ε * LK x| := by
          calc
            _ ≤ |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) -
                inner ℝ (gradient U x.q + γ • x.p) (gradP (fun z => gK z.2) (0, x))| +
                |γ * ε * lapP (fun z => gK z.2) (0, x)| := abs_add_le _ _
            _ ≤ (|inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))| +
                |inner ℝ (gradient U x.q + γ • x.p) (gradP (fun z => gK z.2) (0, x))|) +
                |γ * ε * lapP (fun z => gK z.2) (0, x)| := by
              have hab := abs_add_le
                (inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)))
                (-(inner ℝ (gradient U x.q + γ • x.p)
                  (gradP (fun z => gK z.2) (0, x))))
              have hab' :
                  |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) -
                    inner ℝ (gradient U x.q + γ • x.p)
                      (gradP (fun z => gK z.2) (0, x))| ≤
                  |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))| +
                    |inner ℝ (gradient U x.q + γ • x.p)
                      (gradP (fun z => gK z.2) (0, x))| := by
                simpa only [sub_eq_add_neg, abs_neg] using hab
              exact add_le_add hab' le_rfl
            _ = _ := by simp [QK, PK, LK]
        _ ≤ MM * MQ + (MGrad + |γ| * MM) * MP + |γ * ε| * ML := by
          simpa [QK, PK, LK] using
            add_le_add (add_le_add hQterm hForceTerm) hLapTerm
    have hAdjoint :
        |adjOp U γ ε (fun z => gK z.2) (0, x)| ≤ B := by
      unfold adjOp
      calc
        |-inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) +
            inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => gK z.2) (0, x)) +
              γ * ε * lapP (fun z => gK z.2) (0, x)| ≤
            |inner ℝ x.p (QK x)| +
              |inner ℝ (gradient U x.q - γ • x.p) (PK x)| +
              |γ * ε * LK x| := by
          calc
            _ ≤ |-inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) +
                inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => gK z.2) (0, x))| +
                |γ * ε * lapP (fun z => gK z.2) (0, x)| := abs_add_le _ _
            _ ≤ (|inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))| +
                |inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => gK z.2) (0, x))|) +
                |γ * ε * lapP (fun z => gK z.2) (0, x)| := by
              have hab := abs_add_le
                (-(inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))))
                (inner ℝ (gradient U x.q - γ • x.p)
                  (gradP (fun z => gK z.2) (0, x)))
              have hab' :
                  |-inner ℝ x.p (gradQ (fun z => gK z.2) (0, x)) +
                    inner ℝ (gradient U x.q - γ • x.p)
                      (gradP (fun z => gK z.2) (0, x))| ≤
                  |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))| +
                    |inner ℝ (gradient U x.q - γ • x.p)
                      (gradP (fun z => gK z.2) (0, x))| := by
                simpa only [abs_neg] using hab
              nlinarith [hab', abs_nonneg (γ * ε * lapP (fun z => gK z.2) (0, x))]
            _ = _ := by simp [QK, PK, LK]
        _ ≤ MM * MQ + (MGrad + |γ| * MM) * MP + |γ * ε| * ML := by
          have hQterm' : |inner ℝ x.p (gradQ (fun z => gK z.2) (0, x))| ≤ MM * MQ := by
            simpa only [QK] using hQterm
          have hForceTerm' :
              |inner ℝ (gradient U x.q - γ • x.p) (gradP (fun z => gK z.2) (0, x))| ≤
                (MGrad + |γ| * MM) * MP := by
            simpa only [PK] using hForceTermAdj
          have hLapTerm' : |γ * ε * lapP (fun z => gK z.2) (0, x)| ≤
              |γ * ε| * ML := by
            simpa only [LK] using hLapTerm
          nlinarith [hQterm', hForceTerm', hLapTerm']
    cases direction <;> simp [opK, hGenerator, hAdjoint]
  let op : Phase d → ℝ := fun x => if direction = .forward then
    -generator U γ ε (fun z => g z.2) (0, x)
    else -adjOp U γ ε (fun z => g z.2) (0, x)
  have hOpEq (x : Phase d) (hx : x ∈ K) : op x = opK x := by
    have hDeriv := lionsStationaryDerivatives_congr gK g x
      (hgK.contDiffAt.of_le (by norm_num)) (hgNear x hx)
    cases direction <;> simp [op, opK, generator, adjOp, hDeriv]
  have hOpKAEM : AEStronglyMeasurable opK (volume.restrict K) :=
    hOpKMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hOpKBoundAEM : ∀ᵐ x ∂(volume.restrict K), ‖opK x‖ ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hOpKBound x hx
  have hOpKIntegrable : Integrable opK (volume.restrict K) :=
    IntegrableOn.of_bound hK.measure_lt_top hOpKAEM B hOpKBoundAEM
  have hOpEqAE : opK =ᵐ[volume.restrict K] op := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hOpEq x hx).symm
  exact hOpKIntegrable.congr hOpEqAE


private theorem localPairing_integral_mul_sub_add {d : ℕ} (a f g h : Phase d → ℝ)
    (hf : Integrable (fun x => a x * f x) volume)
    (hg : Integrable (fun x => a x * g x) volume)
    (hh : Integrable (fun x => a x * h x) volume) :
    ∫ x, a x * (f x - g x + h x) ∂volume =
      (∫ x, a x * f x ∂volume) - (∫ x, a x * g x ∂volume) +
        ∫ x, a x * h x ∂volume := by
  calc
    ∫ x, a x * (f x - g x + h x) ∂volume =
        ∫ x, (a x * f x - a x * g x) + a x * h x ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          ring
    _ = (∫ x, a x * f x - a x * g x ∂volume) +
        ∫ x, a x * h x ∂volume := integral_add (hf.sub hg) hh
    _ = (∫ x, a x * f x ∂volume) - (∫ x, a x * g x ∂volume) +
        ∫ x, a x * h x ∂volume := by rw [integral_sub hf hg]

private theorem localPairing_mollifiedPointwise_testIntegral {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (u r : Phase d → ℝ) (hu : LocallyMemLpOn volume Set.univ u)
    (hEq : WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r)
    (a : Phase d → ℝ) (ha : IsPhaseTest a) :
    ∫ x, a x * (if direction = .forward then
        -generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
      else -adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume =
      ∫ x, a x * (phaseMollify φ δ r x -
        commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x +
        (if direction = .forward then
          momentumDivergence (fun z => forceCommutator U φ δ
            (fun y => u y.2) 0 z.2) (0, x)
        else -momentumDivergence (fun z => forceCommutator U φ δ
            (fun y => u y.2) 0 z.2) (0, x))) ∂volume := by
  let hUloc : LocallyLipschitzOn (projQ Set.univ) U := by
    simpa [projQ] using hLip.locallyLipschitzOn
  have huLoc : LocallyIntegrableOn u Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ u hu
  have hrLoc : LocallyIntegrableOn r Set.univ volume := hEq.2.2.1
  have hr : LocallyIntegrable r volume := locallyIntegrableOn_univ.mp hrLoc
  have hInterior : phaseδInterior (Set.univ : Set (Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  have hMollified := kineticMollifiedEquation U γ ε hγ hε direction φ hφ δ
  have hMollifiedPairing := hMollified.2.2.2.1 Set.univ isOpen_univ hUloc
    u r hu hrLoc hEq δ a ha (by simp [hInterior])
  have hMollifiedPairing' :
      OrdinaryPhaseTestPairing direction Set.univ U γ ε (phaseMollify φ δ u) a =
        (∫ y in Set.univ, r y *
          (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
          (∫ x, a x * commutator (fun z : ℝ × Phase d => u z.2)
            direction γ φ δ 0 x ∂volume) -
          (if direction = .forward then 1 else -1) *
            ∫ x, inner ℝ (forceCommutator U φ δ
              (fun z : ℝ × Phase d => u z.2) 0 x)
              (gradP (fun z => a z.2) (0, x)) ∂volume := by
    simpa only [hInterior] using hMollifiedPairing
  have hOperator := phaseLebesgueAdjoint_pairing_of_contDiffOn U γ ε hγ hε
    direction Set.univ isOpen_univ hUloc (phaseMollify φ δ u) (by
      simpa only [hInterior] using
        (phaseMollify_contDiffOn_phaseδInterior Set.univ isOpen_univ φ hφ δ u huLoc))
    a ha (by simp)
  have hOperatorPairing :
      OrdinaryPhaseTestPairing direction Set.univ U γ ε (phaseMollify φ δ u) a =
        ∫ x, a x * (if direction = .forward then
          -generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
        else -adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume := by
    calc
      _ = -(∫ x, a x * (if direction = .forward then
          generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
        else adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)) ∂volume) := hOperator
      _ = ∫ x, -(a x * (if direction = .forward then
          generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
        else adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x))) ∂volume := by
          exact (integral_neg
            (fun x => a x * (if direction = KineticOperatorDirection.forward then
              generator U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)
            else adjOp U γ ε (fun z => phaseMollify φ δ u z.2) (0, x)))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with x
        cases direction <;> simp
  let C : Phase d → ℝ := fun x =>
    commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun z : ℝ × Phase d => u z.2) 0 x
  let D : Phase d → ℝ := fun x => momentumDivergence (fun z => F z.2) (0, x)
  have hSource := localPairing_mollifiedSource_transpose φ hφ δ r hr a ha
  have hD := localPairing_forceDivergence_test U hLip φ hφ δ u hu
  have hDpair := hD.2 a ha
  have hCmem : LocallyMemLpOn volume Set.univ C := by
    simpa only [C] using localPairing_commutatorLocallyMemLp direction γ φ hφ δ u hu
  have hDmem : LocallyMemLpOn volume Set.univ D := by
    simpa only [D, F] using hD.1
  have hCLoc : LocallyIntegrable C volume :=
    locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ C hCmem)
  have hDLoc : LocallyIntegrable D volume :=
    locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ D hDmem)
  have hCint : Integrable (fun x => a x * C x) volume := by
    simpa only [smul_eq_mul] using
      hCLoc.integrable_smul_left_of_hasCompactSupport ha.1.continuous ha.2
  have hDint : Integrable (fun x => a x * D x) volume := by
    simpa only [smul_eq_mul] using
      hDLoc.integrable_smul_left_of_hasCompactSupport ha.1.continuous ha.2
  have hDnegInt : Integrable (fun x => a x * (-D x)) volume := by
    simpa only [smul_eq_mul, Pi.neg_apply] using
      hDLoc.neg.integrable_smul_left_of_hasCompactSupport ha.1.continuous ha.2
  have hDnegIntegral :
      (∫ x, a x * (-D x) ∂volume) = -(∫ x, a x * D x ∂volume) := by
    calc
      ∫ x, a x * (-D x) ∂volume = ∫ x, -(a x * D x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = -(∫ x, a x * D x ∂volume) := integral_neg (fun x => a x * D x)
  have hrMoll : LocallyIntegrableOn r Set.univ volume := hrLoc
  have hRcontOn := phaseMollify_contDiffOn_phaseδInterior
    Set.univ isOpen_univ φ hφ δ r hrMoll
  have hRcont : Continuous (phaseMollify φ δ r) := by
    apply continuousOn_univ.mp
    simpa only [hInterior] using hRcontOn.continuousOn
  have hRint : Integrable (fun x => a x * phaseMollify φ δ r x) volume := by
    apply (ha.1.continuous.mul hRcont).integrable_of_hasCompactSupport
    exact ha.2.mul_right
  have hSource' :
      (∫ y in Set.univ, r y *
        (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) =
        ∫ x, a x * phaseMollify φ δ r x ∂volume := by
    simpa only [Measure.restrict_univ] using hSource
  have hDpair' : (∫ x, a x * D x ∂volume) =
      -(∫ x, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) := by
    simpa only [D, F] using hDpair
  have hDpairAdjoint :
      (∫ x, inner ℝ (F x) (gradP (fun z => a z.2) (0, x)) ∂volume) =
        -(∫ x, a x * D x ∂volume) := by
    linarith
  have hIntegral := localPairing_integral_mul_sub_add a
    (phaseMollify φ δ r) C D hRint hCint hDint
  rw [← hOperatorPairing, hMollifiedPairing']
  cases direction with
  | forward =>
      have hpair :
          ((∫ y in Set.univ, r y *
            (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
            (∫ x, a x * C x ∂volume)) -
            (1 : ℝ) * ∫ x, inner ℝ (F x)
              (gradP (fun z => a z.2) (0, x)) ∂volume =
          (∫ x, a x * phaseMollify φ δ r x ∂volume) -
            (∫ x, a x * C x ∂volume) + (∫ x, a x * D x ∂volume) := by
        rw [hSource', hDpair']
        ring
      calc
        _ = (∫ x, a x * phaseMollify φ δ r x ∂volume) -
            (∫ x, a x * C x ∂volume) + (∫ x, a x * D x ∂volume) := hpair
        _ = ∫ x, a x * (phaseMollify φ δ r x - C x + D x) ∂volume := hIntegral.symm
  | adjoint =>
      have hpair :
          ((∫ y in Set.univ, r y *
            (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume) -
            (∫ x, a x * C x ∂volume)) -
            (-1 : ℝ) * ∫ x, inner ℝ (F x)
              (gradP (fun z => a z.2) (0, x)) ∂volume =
          (∫ x, a x * phaseMollify φ δ r x ∂volume) -
            (∫ x, a x * C x ∂volume) - (∫ x, a x * D x ∂volume) := by
        rw [hSource', hDpairAdjoint]
        ring
      calc
        _ = (∫ x, a x * phaseMollify φ δ r x ∂volume) -
            (∫ x, a x * C x ∂volume) - (∫ x, a x * D x ∂volume) := hpair
        _ = (∫ x, a x * phaseMollify φ δ r x ∂volume) -
            (∫ x, a x * C x ∂volume) + (∫ x, a x * (-D x) ∂volume) := by
          rw [hDnegIntegral]
          ring
        _ = ∫ x, a x * (phaseMollify φ δ r x - C x - D x) ∂volume := by
          have hIntegralNeg := localPairing_integral_mul_sub_add a
            (phaseMollify φ δ r) C (fun x => -D x) hRint hCint hDnegInt
          calc
            _ = ∫ x, a x * (phaseMollify φ δ r x - C x + (-D x)) ∂volume :=
              hIntegralNeg.symm
            _ = _ := by
              apply integral_congr_ae
              filter_upwards with x
              ring

/-- A step in the proof of equation (ca:eq:local-pairing): the mollified weak equation holds
pointwise almost everywhere, with the force-divergence commutator taking the forward sign and the
opposite sign for the adjoint equation. -/
theorem localPairing_mollifiedPointwiseEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {s : ℝ // 0 < s})
    (u r : Phase d → ℝ) (hu : LocallyMemLpOn volume Set.univ u)
    (hEq : WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r) :
    let a : Phase d → ℝ := phaseMollify φ δ u
    let C : Phase d → ℝ := fun x =>
      commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x
    let D : Phase d → ℝ := fun x => momentumDivergence
      (fun z => forceCommutator U φ δ (fun y => u y.2) 0 z.2) (0, x)
    ∀ᵐ x ∂volume,
      (if direction = .forward then
        -generator U γ ε (fun z => a z.2) (0, x)
      else -adjOp U γ ε (fun z => a z.2) (0, x)) =
        (phaseMollify φ δ r x - C x) +
          (if direction = .forward then D x else -D x) := by
  let a : Phase d → ℝ := phaseMollify φ δ u
  let C : Phase d → ℝ := fun x =>
    commutator (fun z : ℝ × Phase d => u z.2) direction γ φ δ 0 x
  let F : Phase d → Pos d := fun x =>
    forceCommutator U φ δ (fun y => u y.2) 0 x
  let D : Phase d → ℝ := fun x => momentumDivergence (fun z => F z.2) (0, x)
  have huLoc : LocallyIntegrableOn u Set.univ volume :=
    locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ u hu
  have hInterior : phaseδInterior (Set.univ : Set (Phase d)) δ.1 = Set.univ := by
    ext x
    simp [phaseδInterior]
  have haSmoothOn := phaseMollify_contDiffOn_phaseδInterior
    Set.univ isOpen_univ φ hφ δ u huLoc
  have haSmooth : ContDiff ℝ ∞ a := by
    apply contDiffOn_univ.mp
    simpa only [a, hInterior] using haSmoothOn
  let f : Phase d → ℝ := fun x => if direction = .forward then
    -generator U γ ε (fun z => a z.2) (0, x)
    else -adjOp U γ ε (fun z => a z.2) (0, x)
  let h : Phase d → ℝ := fun x => phaseMollify φ δ r x - C x +
    (if direction = .forward then D x else -D x)
  have hfLoc : LocallyIntegrable f volume := by
    simpa only [f] using
      localPairing_mollifiedOperator_locallyIntegrable U γ ε hγ hε hLip direction a haSmooth
  have hrLoc : LocallyIntegrableOn r Set.univ volume := hEq.2.2.1
  have hRcontOn := phaseMollify_contDiffOn_phaseδInterior
    Set.univ isOpen_univ φ hφ δ r hrLoc
  have hRcont : Continuous (phaseMollify φ δ r) := by
    apply continuousOn_univ.mp
    simpa only [hInterior] using hRcontOn.continuousOn
  have hRLoc : LocallyIntegrable (phaseMollify φ δ r) volume :=
    hRcont.locallyIntegrable
  have hCmem : LocallyMemLpOn volume Set.univ C := by
    simpa only [C] using localPairing_commutatorLocallyMemLp direction γ φ hφ δ u hu
  have hDmem : LocallyMemLpOn volume Set.univ D := by
    simpa only [D, F] using
      (localPairing_forceDivergence_test U hLip φ hφ δ u hu).1
  have hCLoc : LocallyIntegrable C volume :=
    locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ C hCmem)
  have hDLoc : LocallyIntegrable D volume :=
    locallyIntegrableOn_univ.mp
      (locallyIntegrableOn_of_locallyMemLpOn volume Set.univ isOpen_univ D hDmem)
  have hDSelectedLoc : LocallyIntegrable
      (fun x => if direction = .forward then D x else -D x) volume := by
    cases direction with
    | forward => simpa using hDLoc
    | adjoint => exact hDLoc.neg
  have hhLoc : LocallyIntegrable h volume := by
    exact hRLoc.sub hCLoc |>.add hDSelectedLoc
  change f =ᵐ[volume] h
  apply ae_eq_of_integral_contDiff_smul_eq hfLoc hhLoc
  intro ψ hψ hψcompact
  exact localPairing_mollifiedPointwise_testIntegral U γ ε hγ hε hLip direction
    φ hφ δ u r hu hEq ψ ⟨hψ, hψcompact⟩

end GKEK.Internal.Cauchy

end
