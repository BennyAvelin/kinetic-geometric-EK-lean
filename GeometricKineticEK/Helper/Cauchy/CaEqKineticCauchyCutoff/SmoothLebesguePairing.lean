/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.PhaseDifferentialData
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.TransportPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.FrictionPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.DiffusionPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact

/-!
# Lebesgue pairing for smooth kinetic tests
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem cauchySmoothCompactNormBound {α E : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup E] {K : Set α} (hK : IsCompact K)
    (f : α → E) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖f x‖ ∈ (fun x => ‖f x‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem cauchySmoothMemLpOnCompact {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} (f : α → E) (K : Set α) (hK : IsCompact K)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : MemLp f p μ := by
  have htsupp : tsupport f ⊆ K := by
    change closure (Function.support f) ⊆ K
    exact closure_minimal hsupp hK.isClosed
  have hcompact : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) htsupp
  have hbound' : ∀ x, ‖f x‖ ≤ max C 0 := by
    intro x
    by_cases hx : x ∈ K
    · exact (hC x hx).trans (le_max_left _ _)
    · have hfx : f x = 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (htsupp h))).self_of_nhds
      simp [hfx]
  exact hcompact.memLp_of_bound hf (max C 0) (Filter.Eventually.of_forall hbound')

private theorem cauchySmoothIntegrableOnCompact {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasureOnCompacts μ]
    (f : α → E) (K : Set α) (hK : IsCompact K)
    (hsupp : Function.support f ⊆ K) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ x ∈ K, ‖f x‖ ≤ C) : Integrable f μ :=
  memLp_one_iff_integrable.mp
    (cauchySmoothMemLpOnCompact f K hK hsupp hf C hC : MemLp f 1 μ)

private theorem cauchySmoothSupportMulRight {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (x : α) (hx : x ∈ Function.support (fun x => f x * g x)) : x ∈ tsupport g := by
  by_contra h
  have hg : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
  exact (Function.mem_support.mp hx) (by simp [hg])

private theorem cauchySmoothSupportMulLeft {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (x : α) (hx : x ∈ Function.support (fun x => f x * g x)) : x ∈ tsupport f := by
  by_contra h
  have hf : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp h).self_of_nhds
  exact (Function.mem_support.mp hx) (by simp [hf])

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); the stationary kinetic operators
act by Lebesgue adjoints on compact smooth phase tests. -/
theorem kineticCauchySmoothLebesguePairing {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (g ψ : Phase d → ℝ) (hg : IsPhaseTest g) (hψ : IsPhaseTest ψ)
    (direction : KineticOperatorDirection) :
    let A : Phase d → ℝ := fun x =>
      if direction = .forward then GKEK.generator U γ ε (fun z => g z.2) (0, x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
    let B : Phase d → ℝ := phaseLebesgueAdjointFor direction U γ ε ψ
    MemLp A 2 volume ∧ Integrable B volume ∧ Function.support B ⊆ tsupport ψ ∧
      (∫ x, A x * ψ x ∂volume) = ∫ x, g x * B x ∂volume := by
  classical
  dsimp only
  let A : Phase d → ℝ := fun x =>
    if direction = .forward then GKEK.generator U γ ε (fun z => g z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => g z.2) (0, x)
  let B : Phase d → ℝ := phaseLebesgueAdjointFor direction U γ ε ψ
  change MemLp A 2 volume ∧ Integrable B volume ∧ Function.support B ⊆ tsupport ψ ∧
    (∫ x, A x * ψ x ∂volume) = ∫ x, g x * B x ∂volume
  let K : Set (Phase d) := tsupport g ∪ tsupport ψ
  have hK : IsCompact K := hg.2.isCompact.union hψ.2.isCompact
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hqK : IsCompact (Phase.q '' K) := hK.image hq
  have hUloc : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hLip.locallyLipschitzOn (s := Set.univ)
  have hUdata := forceEnergyGradientOnCompact U Set.univ isOpen_univ hUloc
    (Phase.q '' K) hqK (Set.subset_univ _)
  obtain ⟨MU, hMU0, hMU⟩ := hUdata.2
  have hgradU : Measurable (fun x : Phase d => gradient U x.q) :=
    hUdata.1.comp hq.measurable
  obtain ⟨⟨hQgCont, hQgSupport⟩, ⟨hPgCont, hPgSupport⟩,
    ⟨hDgCont, hDgSupport⟩⟩ := kineticCauchyPhaseDifferentialData g hg
  obtain ⟨⟨hQψCont, hQψSupport⟩, ⟨hPψCont, hPψSupport⟩,
    ⟨hDψCont, hDψSupport⟩⟩ := kineticCauchyPhaseDifferentialData ψ hψ
  let Qg : Phase d → Pos d := fun x => GKEK.gradQ (fun z => g z.2) (0, x)
  let Pg : Phase d → Pos d := fun x => GKEK.gradP (fun z => g z.2) (0, x)
  let Dg : Phase d → ℝ := fun x => GKEK.lapP (fun z => g z.2) (0, x)
  let Qψ : Phase d → Pos d := fun x => GKEK.gradQ (fun z => ψ z.2) (0, x)
  let Pψ : Phase d → Pos d := fun x => GKEK.gradP (fun z => ψ z.2) (0, x)
  let Dψ : Phase d → ℝ := fun x => GKEK.lapP (fun z => ψ z.2) (0, x)
  have hQg : Continuous Qg := by simpa [Qg] using hQgCont
  have hPg : Continuous Pg := by simpa [Pg] using hPgCont
  have hDg : Continuous Dg := by simpa [Dg] using hDgCont
  have hQψ : Continuous Qψ := by simpa [Qψ] using hQψCont
  have hPψ : Continuous Pψ := by simpa [Pψ] using hPψCont
  have hDψ : Continuous Dψ := by simpa [Dψ] using hDψCont
  obtain ⟨Mp, hMp0, hMp⟩ := cauchySmoothCompactNormBound hK Phase.p hp.continuousOn
  obtain ⟨CQg, hCQg0, hCQg⟩ := cauchySmoothCompactNormBound hK Qg hQg.continuousOn
  obtain ⟨CPg, hCPg0, hCPg⟩ := cauchySmoothCompactNormBound hK Pg hPg.continuousOn
  obtain ⟨CDg, hCDg0, hCDg⟩ := cauchySmoothCompactNormBound hK Dg hDg.continuousOn
  obtain ⟨CQψ, hCQψ0, hCQψ⟩ := cauchySmoothCompactNormBound hK Qψ hQψ.continuousOn
  obtain ⟨CPψ, hCPψ0, hCPψ⟩ := cauchySmoothCompactNormBound hK Pψ hPψ.continuousOn
  obtain ⟨CDψ, hCDψ0, hCDψ⟩ := cauchySmoothCompactNormBound hK Dψ hDψ.continuousOn
  obtain ⟨Cg, hCg0, hCg⟩ := cauchySmoothCompactNormBound hK g hg.1.continuous.continuousOn
  obtain ⟨Cψ, hCψ0, hCψ⟩ := cauchySmoothCompactNormBound hK ψ hψ.1.continuous.continuousOn
  have hQgz (x : Phase d) (hx : x ∉ tsupport g) : Qg x = 0 := by
    by_contra hne
    exact hx (hQgSupport (Function.mem_support.mpr hne))
  have hPgz (x : Phase d) (hx : x ∉ tsupport g) : Pg x = 0 := by
    by_contra hne
    exact hx (hPgSupport (Function.mem_support.mpr hne))
  have hDgz (x : Phase d) (hx : x ∉ tsupport g) : Dg x = 0 := by
    by_contra hne
    exact hx (hDgSupport (Function.mem_support.mpr hne))
  have hQψz (x : Phase d) (hx : x ∉ tsupport ψ) : Qψ x = 0 := by
    by_contra hne
    exact hx (hQψSupport (Function.mem_support.mpr hne))
  have hPψz (x : Phase d) (hx : x ∉ tsupport ψ) : Pψ x = 0 := by
    by_contra hne
    exact hx (hPψSupport (Function.mem_support.mpr hne))
  have hDψz (x : Phase d) (hx : x ∉ tsupport ψ) : Dψ x = 0 := by
    by_contra hne
    exact hx (hDψSupport (Function.mem_support.mpr hne))
  have hg0 (x : Phase d) (hx : x ∉ tsupport g) : g x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
  have hψ0 (x : Phase d) (hx : x ∉ tsupport ψ) : ψ x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
  have hAsupport : Function.support A ⊆ K := by
    intro x hx
    by_contra hxK
    have hxg : x ∉ tsupport g := by
      intro hxg
      exact hxK (Or.inl hxg)
    have hA0 : A x = 0 := by
      simp [A, GKEK.generator, GKEK.adjOp, Qg, Pg, Dg,
        hQgz x hxg, hPgz x hxg, hDgz x hxg]
    exact (Function.mem_support.mp hx) hA0
  have hBsupport : Function.support B ⊆ tsupport ψ := by
    intro x hx
    by_contra hxψ
    have hB0 : B x = 0 := by
      cases direction with
      | forward =>
          simp [B, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
            GKEK.spatialLebesgueAdjoint, Qψ, Pψ, Dψ,
            hQψz x hxψ, hPψz x hxψ, hDψz x hxψ, hψ0 x hxψ]
      | adjoint =>
          simp [B, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
            GKEK.spatialLebesgueAdjointOfAdjOp, Qψ, Pψ, Dψ,
            hQψz x hxψ, hPψz x hxψ, hDψz x hxψ, hψ0 x hxψ]
    exact (Function.mem_support.mp hx) hB0
  let Cforce : ℝ := MU + |γ| * Mp
  let CtransG : ℝ := Mp * CQg
  let Ctransψ : ℝ := Mp * CQψ
  let CforceG : ℝ := MU * CPg
  let Cforceψ : ℝ := MU * CPψ
  let ClapG : ℝ := |γ * ε| * CDg
  let Clapψ : ℝ := |γ * ε| * CDψ
  let CA : ℝ := CtransG + Cforce * CPg + ClapG
  let CB : ℝ := Ctransψ + Cforce * CPψ + |γ * (d : ℝ)| * Cψ + Clapψ
  have hCforce0 : 0 ≤ Cforce := add_nonneg hMU0 (mul_nonneg (abs_nonneg _) hMp0)
  have hCtransG0 : 0 ≤ CtransG := mul_nonneg hMp0 hCQg0
  have hCtransψ0 : 0 ≤ Ctransψ := mul_nonneg hMp0 hCQψ0
  have hCforceG0 : 0 ≤ CforceG := mul_nonneg hMU0 hCPg0
  have hCforceψ0 : 0 ≤ Cforceψ := mul_nonneg hMU0 hCPψ0
  have hClapG0 : 0 ≤ ClapG := mul_nonneg (abs_nonneg _) hCDg0
  have hClapψ0 : 0 ≤ Clapψ := mul_nonneg (abs_nonneg _) hCDψ0
  have hCA0 : 0 ≤ CA := by dsimp [CA]; positivity
  have hCB0 : 0 ≤ CB := by dsimp [CB]; positivity
  have hforcePlus (x : Phase d) (hx : x ∈ K) :
      ‖gradient U x.q + γ • x.p‖ ≤ Cforce := by
    have hxq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
    calc
      _ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ MU + |γ| * Mp := add_le_add (hMU x.q hxq)
          (mul_le_mul_of_nonneg_left (hMp x hx) (abs_nonneg γ))
      _ = Cforce := rfl
  have hforceMinus (x : Phase d) (hx : x ∈ K) :
      ‖gradient U x.q - γ • x.p‖ ≤ Cforce := by
    have hxq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
    calc
      _ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ MU + |γ| * Mp := add_le_add (hMU x.q hxq)
          (mul_le_mul_of_nonneg_left (hMp x hx) (abs_nonneg γ))
      _ = Cforce := rfl
  have hA_bound : ∀ x ∈ K, ‖A x‖ ≤ CA := by
    intro x hx
    have hqg : ‖inner ℝ x.p (Qg x)‖ ≤ CtransG := by
      calc
        _ ≤ ‖x.p‖ * ‖Qg x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CQg := mul_le_mul (hMp x hx) (hCQg x hx)
          (norm_nonneg _) hMp0
        _ = CtransG := rfl
    have hqψ' : ‖inner ℝ x.p (Qψ x)‖ ≤ Ctransψ := by
      calc
        _ ≤ ‖x.p‖ * ‖Qψ x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CQψ := mul_le_mul (hMp x hx) (hCQψ x hx)
          (norm_nonneg _) hMp0
        _ = Ctransψ := rfl
    have hpg : ‖inner ℝ (gradient U x.q + γ • x.p) (Pg x)‖ ≤ Cforce * CPg := by
      calc
        _ ≤ ‖gradient U x.q + γ • x.p‖ * ‖Pg x‖ := norm_inner_le_norm _ _
        _ ≤ Cforce * CPg := mul_le_mul (hforcePlus x hx) (hCPg x hx)
          (norm_nonneg _) hCforce0
    have hpg' : ‖inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ ≤ Cforce * CPg := by
      calc
        _ ≤ ‖gradient U x.q - γ • x.p‖ * ‖Pg x‖ := norm_inner_le_norm _ _
        _ ≤ Cforce * CPg := mul_le_mul (hforceMinus x hx) (hCPg x hx)
          (norm_nonneg _) hCforce0
    have hlapg : ‖γ * ε * Dg x‖ ≤ ClapG := by
      calc
        _ = |γ * ε| * ‖Dg x‖ := by simp [Real.norm_eq_abs]
        _ ≤ |γ * ε| * CDg := mul_le_mul_of_nonneg_left (hCDg x hx) (abs_nonneg _)
        _ = ClapG := rfl
    have hlapψ' : ‖γ * ε * Dψ x‖ ≤ Clapψ := by
      calc
        _ = |γ * ε| * ‖Dψ x‖ := by simp [Real.norm_eq_abs]
        _ ≤ |γ * ε| * CDψ := mul_le_mul_of_nonneg_left (hCDψ x hx) (abs_nonneg _)
        _ = Clapψ := rfl
    cases direction with
    | forward =>
        change ‖inner ℝ x.p (Qg x) -
          inner ℝ (gradient U x.q + γ • x.p) (Pg x) + γ * ε * Dg x‖ ≤ CA
        calc
          _ ≤ ‖inner ℝ x.p (Qg x)‖ +
              ‖inner ℝ (gradient U x.q + γ • x.p) (Pg x)‖ + ‖γ * ε * Dg x‖ := by
                calc
                  _ ≤ ‖inner ℝ x.p (Qg x) -
                      inner ℝ (gradient U x.q + γ • x.p) (Pg x)‖ +
                      ‖γ * ε * Dg x‖ := norm_add_le _ _
                  _ ≤ (‖inner ℝ x.p (Qg x)‖ +
                      ‖inner ℝ (gradient U x.q + γ • x.p) (Pg x)‖) +
                      ‖γ * ε * Dg x‖ := add_le_add_left (norm_sub_le _ _) _
          _ ≤ CA := by
            simpa [CA, CtransG, ClapG] using add_le_add (add_le_add hqg hpg) hlapg
    | adjoint =>
        change ‖-inner ℝ x.p (Qg x) +
          inner ℝ (gradient U x.q - γ • x.p) (Pg x) + γ * ε * Dg x‖ ≤ CA
        calc
          _ ≤ ‖inner ℝ x.p (Qg x)‖ +
              ‖inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ + ‖γ * ε * Dg x‖ := by
                calc
                  _ ≤ ‖-inner ℝ x.p (Qg x) +
                      inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ +
                      ‖γ * ε * Dg x‖ := norm_add_le _ _
                  _ ≤ (‖inner ℝ x.p (Qg x)‖ +
                      ‖inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖) +
                      ‖γ * ε * Dg x‖ := by
                        have hcore : ‖-inner ℝ x.p (Qg x) +
                            inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ ≤
                            ‖inner ℝ x.p (Qg x)‖ +
                              ‖inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ := by
                          calc
                            _ ≤ ‖-inner ℝ x.p (Qg x)‖ +
                                ‖inner ℝ (gradient U x.q - γ • x.p) (Pg x)‖ := norm_add_le _ _
                            _ = _ := by rw [norm_neg]
                        exact add_le_add_left hcore _
          _ ≤ CA := by
            simpa [CA, CtransG, ClapG] using add_le_add (add_le_add hqg hpg') hlapg
  have hB_bound : ∀ x ∈ K, ‖B x‖ ≤ CB := by
    intro x hx
    have hψb : ‖ψ x‖ ≤ Cψ := hCψ x hx
    have hqψ' : ‖inner ℝ x.p (Qψ x)‖ ≤ Ctransψ := by
      calc
        _ ≤ ‖x.p‖ * ‖Qψ x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CQψ := mul_le_mul (hMp x hx) (hCQψ x hx)
          (norm_nonneg _) hMp0
        _ = Ctransψ := rfl
    have hpψ : ‖inner ℝ x.p (Pψ x)‖ ≤ Mp * CPψ := by
      calc
        _ ≤ ‖x.p‖ * ‖Pψ x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CPψ := mul_le_mul (hMp x hx) (hCPψ x hx)
          (norm_nonneg _) hMp0
    have hforceψPlus :
        ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ ≤ Cforce * CPψ := by
      calc
        _ ≤ ‖gradient U x.q + γ • x.p‖ * ‖Pψ x‖ := norm_inner_le_norm _ _
        _ ≤ Cforce * CPψ := mul_le_mul (hforcePlus x hx) (hCPψ x hx)
          (norm_nonneg _) hCforce0
    have hforceψMinus :
        ‖inner ℝ (gradient U x.q - γ • x.p) (Pψ x)‖ ≤ Cforce * CPψ := by
      calc
        _ ≤ ‖gradient U x.q - γ • x.p‖ * ‖Pψ x‖ := norm_inner_le_norm _ _
        _ ≤ Cforce * CPψ := mul_le_mul (hforceMinus x hx) (hCPψ x hx)
          (norm_nonneg _) hCforce0
    have hmass : ‖γ * (d : ℝ) * ψ x‖ ≤ |γ * (d : ℝ)| * Cψ := by
      calc
        _ = |γ * (d : ℝ)| * ‖ψ x‖ := by simp [Real.norm_eq_abs]
        _ ≤ |γ * (d : ℝ)| * Cψ := mul_le_mul_of_nonneg_left hψb (abs_nonneg _)
    have hdiff : ‖γ * ε * Dψ x‖ ≤ Clapψ := by
      calc
        _ = |γ * ε| * ‖Dψ x‖ := by simp [Real.norm_eq_abs]
        _ ≤ |γ * ε| * CDψ := mul_le_mul_of_nonneg_left (hCDψ x hx) (abs_nonneg _)
        _ = Clapψ := rfl
    cases direction with
    | forward =>
        change ‖-inner ℝ x.p (Qψ x) +
          inner ℝ (gradient U x.q + γ • x.p) (Pψ x) +
          γ * (d : ℝ) * ψ x + γ * ε * Dψ x‖ ≤ CB
        calc
          _ ≤ ‖inner ℝ x.p (Qψ x)‖ +
              ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ +
              ‖γ * (d : ℝ) * ψ x‖ + ‖γ * ε * Dψ x‖ := by
                have h := norm_add_le
                  (-inner ℝ x.p (Qψ x) + inner ℝ (gradient U x.q + γ • x.p) (Pψ x) +
                    γ * (d : ℝ) * ψ x) (γ * ε * Dψ x)
                calc
                  _ ≤ ‖-inner ℝ x.p (Qψ x) +
                      inner ℝ (gradient U x.q + γ • x.p) (Pψ x) +
                      γ * (d : ℝ) * ψ x‖ + ‖γ * ε * Dψ x‖ := h
                  _ ≤ _ := by
                    have hcore : ‖-inner ℝ x.p (Qψ x) +
                        inner ℝ (gradient U x.q + γ • x.p) (Pψ x) +
                        γ * (d : ℝ) * ψ x‖ ≤
                        ‖inner ℝ x.p (Qψ x)‖ +
                          ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ +
                          ‖γ * (d : ℝ) * ψ x‖ := by
                      calc
                        _ ≤ ‖-inner ℝ x.p (Qψ x) +
                            inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ +
                            ‖γ * (d : ℝ) * ψ x‖ := norm_add_le _ _
                        _ ≤ (‖inner ℝ x.p (Qψ x)‖ +
                            ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖) +
                            ‖γ * (d : ℝ) * ψ x‖ := by
                          have hfirst : ‖-inner ℝ x.p (Qψ x) +
                              inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ ≤
                              ‖inner ℝ x.p (Qψ x)‖ +
                                ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ := by
                            calc
                              _ ≤ ‖-inner ℝ x.p (Qψ x)‖ +
                                  ‖inner ℝ (gradient U x.q + γ • x.p) (Pψ x)‖ := norm_add_le _ _
                              _ = _ := by rw [norm_neg]
                          exact add_le_add_left hfirst _
                    exact add_le_add_left hcore _
          _ ≤ CB := by
            simpa [CB, Ctransψ, Clapψ] using
              add_le_add (add_le_add (add_le_add hqψ' hforceψPlus) hmass) hdiff
    | adjoint =>
        change ‖inner ℝ x.p (Qψ x) -
          inner ℝ (gradient U x.q - γ • x.p) (Pψ x) +
          γ * (d : ℝ) * ψ x + γ * ε * Dψ x‖ ≤ CB
        calc
          _ ≤ ‖inner ℝ x.p (Qψ x)‖ +
              ‖inner ℝ (gradient U x.q - γ • x.p) (Pψ x)‖ +
              ‖γ * (d : ℝ) * ψ x‖ + ‖γ * ε * Dψ x‖ := by
                have h := norm_add_le
                  (inner ℝ x.p (Qψ x) -
                    inner ℝ (gradient U x.q - γ • x.p) (Pψ x) +
                    γ * (d : ℝ) * ψ x) (γ * ε * Dψ x)
                calc
                  _ ≤ ‖inner ℝ x.p (Qψ x) -
                      inner ℝ (gradient U x.q - γ • x.p) (Pψ x) +
                      γ * (d : ℝ) * ψ x‖ + ‖γ * ε * Dψ x‖ := h
                  _ ≤ _ := by
                    have hcore : ‖inner ℝ x.p (Qψ x) -
                        inner ℝ (gradient U x.q - γ • x.p) (Pψ x) +
                        γ * (d : ℝ) * ψ x‖ ≤
                        ‖inner ℝ x.p (Qψ x)‖ +
                          ‖inner ℝ (gradient U x.q - γ • x.p) (Pψ x)‖ +
                          ‖γ * (d : ℝ) * ψ x‖ := by
                      calc
                        _ ≤ ‖inner ℝ x.p (Qψ x) -
                            inner ℝ (gradient U x.q - γ • x.p) (Pψ x)‖ +
                            ‖γ * (d : ℝ) * ψ x‖ := norm_add_le _ _
                        _ ≤ (‖inner ℝ x.p (Qψ x)‖ +
                            ‖inner ℝ (gradient U x.q - γ • x.p) (Pψ x)‖) +
                            ‖γ * (d : ℝ) * ψ x‖ :=
                          add_le_add_left (norm_sub_le _ _) _
                    exact add_le_add_left hcore _
          _ ≤ CB := by
            simpa [CB, Ctransψ, Clapψ] using
              add_le_add (add_le_add (add_le_add hqψ' hforceψMinus) hmass) hdiff
  -- The component pairings below are all genuine integrals: the only nonsmooth factors are
  -- measurable, bounded gradients of U on the compact q-projection of K.
  let Tgψ : Phase d → ℝ := fun x => hamiltonianTransport U (fun z => g z.2) (0, x) * ψ x
  let Fgψ : Phase d → ℝ := fun x => (-inner ℝ x.p (Pg x)) * ψ x
  let Dgψ : Phase d → ℝ := fun x => Dg x * ψ x
  let gTψ : Phase d → ℝ := fun x => g x * hamiltonianTransport U (fun z => ψ z.2) (0, x)
  let gFψ : Phase d → ℝ := fun x =>
    g x * (inner ℝ x.p (Pψ x) + (d : ℝ) * ψ x)
  let gDψ : Phase d → ℝ := fun x => g x * Dψ x
  have hQgMeas : Measurable Qg := hQg.measurable
  have hPgMeas : Measurable Pg := hPg.measurable
  have hQψMeas : Measurable Qψ := hQψ.measurable
  have hPψMeas : Measurable Pψ := hPψ.measurable
  have hDgMeas : Measurable Dg := hDg.measurable
  have hDψMeas : Measurable Dψ := hDψ.measurable
  have hpMeas : Measurable (Phase.p : Phase d → Pos d) := hp.measurable
  have hQtermG : Measurable (fun x => inner ℝ x.p (Qg x)) := hpMeas.inner hQgMeas
  have hQtermψ : Measurable (fun x => inner ℝ x.p (Qψ x)) := hpMeas.inner hQψMeas
  have hForceTermG : Measurable (fun x => inner ℝ (gradient U x.q) (Pg x)) :=
    hgradU.inner hPgMeas
  have hForceTermψ : Measurable (fun x => inner ℝ (gradient U x.q) (Pψ x)) :=
    hgradU.inner hPψMeas
  have hTransportG : Measurable (fun x => hamiltonianTransport U (fun z => g z.2) (0, x)) := by
    change Measurable ((fun x => inner ℝ x.p (Qg x)) -
      (fun x => inner ℝ (gradient U x.q) (Pg x)))
    exact hQtermG.sub hForceTermG
  have hTransportψ : Measurable (fun x => hamiltonianTransport U (fun z => ψ z.2) (0, x)) := by
    change Measurable ((fun x => inner ℝ x.p (Qψ x)) -
      (fun x => inner ℝ (gradient U x.q) (Pψ x)))
    exact hQtermψ.sub hForceTermψ
  have hDriftPlus : Measurable (fun x : Phase d => gradient U x.q + γ • x.p) := by
    have hγp : Measurable (γ • Phase.p) := hp.measurable.const_smul γ
    exact hgradU.add hγp
  have hDriftMinus : Measurable (fun x : Phase d => gradient U x.q - γ • x.p) := by
    have hγp : Measurable (γ • Phase.p) := hp.measurable.const_smul γ
    exact hgradU.sub hγp
  have hLapG : Measurable (fun x : Phase d => γ * ε * Dg x) :=
    hDgMeas.const_mul (γ * ε)
  have hLapψ : Measurable (fun x : Phase d => γ * ε * Dψ x) :=
    hDψMeas.const_mul (γ * ε)
  have hMassψ : Measurable (fun x : Phase d => γ * (d : ℝ) * ψ x) :=
    hψ.1.continuous.measurable.const_mul (γ * (d : ℝ))
  have hAmeas : Measurable A := by
    cases direction with
    | forward =>
        change Measurable (fun x => inner ℝ x.p (Qg x) -
          inner ℝ (gradient U x.q + γ • x.p) (Pg x) + γ * ε * Dg x)
        exact (hQtermG.sub (hDriftPlus.inner hPgMeas)).add hLapG
    | adjoint =>
        change Measurable (fun x => -inner ℝ x.p (Qg x) +
          inner ℝ (gradient U x.q - γ • x.p) (Pg x) + γ * ε * Dg x)
        exact (hQtermG.neg.add (hDriftMinus.inner hPgMeas)).add hLapG
  have hBmeas : Measurable B := by
    cases direction with
    | forward =>
        change Measurable (fun x => -inner ℝ x.p (Qψ x) +
          inner ℝ (gradient U x.q + γ • x.p) (Pψ x) +
          γ * (d : ℝ) * ψ x + γ * ε * Dψ x)
        exact ((hQtermψ.neg.add (hDriftPlus.inner hPψMeas)).add hMassψ).add hLapψ
    | adjoint =>
        change Measurable (fun x => inner ℝ x.p (Qψ x) -
          inner ℝ (gradient U x.q - γ • x.p) (Pψ x) +
          γ * (d : ℝ) * ψ x + γ * ε * Dψ x)
        exact ((hQtermψ.sub (hDriftMinus.inner hPψMeas)).add hMassψ).add hLapψ
  have hBsupportK : Function.support B ⊆ K := by
    intro x hx
    exact Or.inr (hBsupport hx)
  have hA_mem : MemLp A 2 volume :=
    cauchySmoothMemLpOnCompact (μ := volume) A K hK hAsupport
      hAmeas.aestronglyMeasurable CA hA_bound
  have hB_mem : MemLp B 1 volume :=
    cauchySmoothMemLpOnCompact (μ := volume) B K hK hBsupportK
      hBmeas.aestronglyMeasurable CB hB_bound
  have hB_integrable : Integrable B volume := memLp_one_iff_integrable.mp hB_mem
  have hTgψ_meas : Measurable Tgψ := by
    dsimp [Tgψ]
    exact hTransportG.mul hψ.1.continuous.measurable
  have hgTψ_meas : Measurable gTψ := by
    dsimp [gTψ]
    exact hg.1.continuous.measurable.mul hTransportψ
  have hTgψ_support : Function.support Tgψ ⊆ K := by
    intro x hx
    have hψx : ψ x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [Tgψ, hz]
    exact Or.inr (subset_tsupport ψ (Function.mem_support.mpr hψx))
  have hFgψ_support : Function.support Fgψ ⊆ K := by
    intro x hx
    have hψx : ψ x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [Fgψ, hz]
    exact Or.inr (subset_tsupport ψ (Function.mem_support.mpr hψx))
  have hDgψ_support : Function.support Dgψ ⊆ K := by
    intro x hx
    have hψx : ψ x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [Dgψ, hz]
    exact Or.inr (subset_tsupport ψ (Function.mem_support.mpr hψx))
  have hgTψ_support : Function.support gTψ ⊆ K := by
    intro x hx
    have hgx : g x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [gTψ, hz]
    exact Or.inl (subset_tsupport g (Function.mem_support.mpr hgx))
  have hgFψ_support : Function.support gFψ ⊆ K := by
    intro x hx
    have hgx : g x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [gFψ, hz]
    exact Or.inl (subset_tsupport g (Function.mem_support.mpr hgx))
  have hgDψ_support : Function.support gDψ ⊆ K := by
    intro x hx
    have hgx : g x ≠ 0 := by
      intro hz
      apply (Function.mem_support.mp hx)
      simp [gDψ, hz]
    exact Or.inl (subset_tsupport g (Function.mem_support.mpr hgx))
  have hTgψ_bound : ∀ x ∈ K, ‖Tgψ x‖ ≤ (CtransG + CforceG) * Cψ := by
    intro x hx
    have hq' : ‖inner ℝ x.p (Qg x)‖ ≤ CtransG := by
      calc
        _ ≤ ‖x.p‖ * ‖Qg x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CQg := mul_le_mul (hMp x hx) (hCQg x hx) (norm_nonneg _) hMp0
        _ = CtransG := rfl
    have hf' : ‖inner ℝ (gradient U x.q) (Pg x)‖ ≤ CforceG := by
      have hxq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
      calc
        _ ≤ ‖gradient U x.q‖ * ‖Pg x‖ := norm_inner_le_norm _ _
        _ ≤ MU * CPg := mul_le_mul (hMU x.q hxq) (hCPg x hx)
          (norm_nonneg _) hMU0
        _ = CforceG := rfl
    calc
      _ = ‖hamiltonianTransport U (fun z => g z.2) (0, x)‖ * ‖ψ x‖ := norm_mul _ _
      _ ≤ (CtransG + CforceG) * Cψ := by
        have hT : ‖hamiltonianTransport U (fun z => g z.2) (0, x)‖ ≤
            CtransG + CforceG := by
          dsimp [hamiltonianTransport]
          calc
            _ ≤ ‖inner ℝ x.p (Qg x)‖ +
                ‖inner ℝ (gradient U x.q) (Pg x)‖ := norm_sub_le _ _
            _ ≤ CtransG + CforceG := add_le_add hq' hf'
        exact mul_le_mul hT (hCψ x hx) (norm_nonneg _) (by positivity)
  have hFleftCont : Continuous Fgψ := by
    dsimp [Fgψ]
    exact (continuous_neg.comp (continuous_inner.comp (hp.prodMk hPg))).mul
      hψ.1.continuous
  have hDleftCont : Continuous Dgψ := by
    dsimp [Dgψ]
    exact hDg.mul hψ.1.continuous
  have hFrightCont : Continuous gFψ := by
    dsimp [gFψ]
    exact hg.1.continuous.mul
      ((continuous_inner.comp (hp.prodMk hPψ)).add
        (continuous_const.mul hψ.1.continuous))
  have hDrightCont : Continuous gDψ := by
    dsimp [gDψ]
    exact hg.1.continuous.mul hDψ
  have hFleft_bound : ∀ x ∈ K, ‖Fgψ x‖ ≤ (Mp * CPg) * Cψ := by
    intro x hx
    calc
      _ = ‖inner ℝ x.p (Pg x)‖ * ‖ψ x‖ := by simp [Fgψ, norm_mul]
      _ ≤ (Mp * CPg) * Cψ := by
        have h₁ : ‖inner ℝ x.p (Pg x)‖ ≤ Mp * CPg := by
          calc
            _ ≤ ‖x.p‖ * ‖Pg x‖ := norm_inner_le_norm _ _
            _ ≤ Mp * CPg := mul_le_mul (hMp x hx) (hCPg x hx) (norm_nonneg _) hMp0
        exact mul_le_mul h₁ (hCψ x hx) (norm_nonneg _) (by positivity)
  have hDleft_bound : ∀ x ∈ K, ‖Dgψ x‖ ≤ CDg * Cψ := by
    intro x hx
    calc
      _ = ‖Dg x‖ * ‖ψ x‖ := by simp [Dgψ, norm_mul]
      _ ≤ CDg * Cψ := mul_le_mul (hCDg x hx) (hCψ x hx) (norm_nonneg _) hCDg0
  have hFright_bound : ∀ x ∈ K,
      ‖gFψ x‖ ≤ Cg * (Mp * CPψ + |(d : ℝ)| * Cψ) := by
    intro x hx
    have hinner : ‖inner ℝ x.p (Pψ x)‖ ≤ Mp * CPψ := by
      calc
        _ ≤ ‖x.p‖ * ‖Pψ x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CPψ := mul_le_mul (hMp x hx) (hCPψ x hx) (norm_nonneg _) hMp0
    calc
      _ = ‖g x‖ * ‖inner ℝ x.p (Pψ x) + (d : ℝ) * ψ x‖ := by
        simp [gFψ, norm_mul]
      _ ≤ Cg * (Mp * CPψ + |(d : ℝ)| * Cψ) := by
        have hsum : ‖inner ℝ x.p (Pψ x) + (d : ℝ) * ψ x‖ ≤
            Mp * CPψ + |(d : ℝ)| * Cψ := by
          calc
            _ ≤ ‖inner ℝ x.p (Pψ x)‖ + ‖(d : ℝ) * ψ x‖ := norm_add_le _ _
            _ ≤ Mp * CPψ + |(d : ℝ)| * Cψ := by
              have hmass : ‖(d : ℝ) * ψ x‖ ≤ |(d : ℝ)| * Cψ := by
                calc
                  _ = |(d : ℝ)| * ‖ψ x‖ := by simp [Real.norm_eq_abs]
                  _ ≤ |(d : ℝ)| * Cψ := mul_le_mul_of_nonneg_left (hCψ x hx) (abs_nonneg _)
              exact add_le_add hinner hmass
        exact mul_le_mul (hCg x hx) hsum (norm_nonneg _) (by positivity)
  have hDright_bound : ∀ x ∈ K, ‖gDψ x‖ ≤ Cg * CDψ := by
    intro x hx
    calc
      _ = ‖g x‖ * ‖Dψ x‖ := by simp [gDψ, norm_mul]
      _ ≤ Cg * CDψ := mul_le_mul (hCg x hx) (hCDψ x hx) (norm_nonneg _) hCg0
  have hTgψ_int : Integrable Tgψ volume :=
    cauchySmoothIntegrableOnCompact Tgψ K hK hTgψ_support hTgψ_meas.aestronglyMeasurable
      ((CtransG + CforceG) * Cψ) hTgψ_bound
  have hFgψ_int : Integrable Fgψ volume :=
    cauchySmoothIntegrableOnCompact Fgψ K hK hFgψ_support hFleftCont.aestronglyMeasurable
      ((Mp * CPg) * Cψ) hFleft_bound
  have hDgψ_int : Integrable Dgψ volume :=
    cauchySmoothIntegrableOnCompact Dgψ K hK hDgψ_support hDleftCont.aestronglyMeasurable
      (CDg * Cψ) hDleft_bound
  -- Bounds for the three adjoint-side integrands.
  have hgTψ_bound : ∀ x ∈ K, ‖gTψ x‖ ≤ Cg * (Ctransψ + Cforceψ) := by
    intro x hx
    have hq' : ‖inner ℝ x.p (Qψ x)‖ ≤ Ctransψ := by
      calc
        _ ≤ ‖x.p‖ * ‖Qψ x‖ := norm_inner_le_norm _ _
        _ ≤ Mp * CQψ := mul_le_mul (hMp x hx) (hCQψ x hx) (norm_nonneg _) hMp0
        _ = Ctransψ := rfl
    have hf' : ‖inner ℝ (gradient U x.q) (Pψ x)‖ ≤ Cforceψ := by
      have hxq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
      calc
        _ ≤ ‖gradient U x.q‖ * ‖Pψ x‖ := norm_inner_le_norm _ _
        _ ≤ MU * CPψ := mul_le_mul (hMU x.q hxq) (hCPψ x hx)
          (norm_nonneg _) hMU0
        _ = Cforceψ := rfl
    calc
      _ = ‖g x‖ * ‖hamiltonianTransport U (fun z => ψ z.2) (0, x)‖ := norm_mul _ _
      _ ≤ Cg * (Ctransψ + Cforceψ) := by
        have hT : ‖hamiltonianTransport U (fun z => ψ z.2) (0, x)‖ ≤
            Ctransψ + Cforceψ := by
          dsimp [hamiltonianTransport]
          calc
            _ ≤ ‖inner ℝ x.p (Qψ x)‖ +
                ‖inner ℝ (gradient U x.q) (Pψ x)‖ := norm_sub_le _ _
            _ ≤ Ctransψ + Cforceψ := add_le_add hq' hf'
        exact mul_le_mul (hCg x hx) hT (norm_nonneg _) (by positivity)
  have hFgψ_bound : ∀ x ∈ K,
      ‖gFψ x‖ ≤ Cg * (Mp * CPψ + |(d : ℝ)| * Cψ) := hFright_bound
  have hgDψ_bound : ∀ x ∈ K, ‖gDψ x‖ ≤ Cg * CDψ := hDright_bound
  have hgTψ_int : Integrable gTψ volume :=
    cauchySmoothIntegrableOnCompact gTψ K hK hgTψ_support hgTψ_meas.aestronglyMeasurable
      (Cg * (Ctransψ + Cforceψ)) hgTψ_bound
  have hgFψ_int : Integrable gFψ volume :=
    cauchySmoothIntegrableOnCompact gFψ K hK hgFψ_support hFrightCont.aestronglyMeasurable
      (Cg * (Mp * CPψ + |(d : ℝ)| * Cψ)) hFgψ_bound
  have hgDψ_int : Integrable gDψ volume :=
    cauchySmoothIntegrableOnCompact gDψ K hK hgDψ_support hDrightCont.aestronglyMeasurable
      (Cg * CDψ) hgDψ_bound
  have hTransportPair := kineticCauchyLebesgueTransportPairing U hLip g ψ hg hψ
  have hFrictionPair := kineticCauchyLebesgueFrictionPairing g ψ hg hψ
  have hDiffusionPair := kineticCauchyLebesgueDiffusionPairing g ψ hg hψ
  dsimp only [Tgψ, gTψ, Fgψ, gFψ, Dgψ] at hTransportPair hFrictionPair hDiffusionPair
  have hFrictionPair' :
      (∫ x, -(inner ℝ x.p (Pg x) * ψ x) ∂volume) =
        ∫ x, g x * (inner ℝ x.p (Pψ x) + (d : ℝ) * ψ x) ∂volume := by
    simpa only [Pg, Pψ, neg_mul] using hFrictionPair
  have hDiffusionPair' :
      (∫ x, Dg x * ψ x ∂volume) = ∫ x, g x * Dψ x ∂volume := by
    simpa only [Dg, Dψ] using hDiffusionPair
  have hleftDecomp :
      (∫ x, A x * ψ x ∂volume) =
        (if direction = .forward then (∫ x, Tgψ x ∂volume)
          else -(∫ x, Tgψ x ∂volume)) + γ * (∫ x, Fgψ x ∂volume) +
          (γ * ε) * (∫ x, Dgψ x ∂volume) := by
    have hpoint (x : Phase d) : A x * ψ x =
        (if direction = .forward then Tgψ x else -Tgψ x) +
          γ * Fgψ x + (γ * ε) * Dgψ x := by
      cases direction with
      | forward =>
          change (inner ℝ x.p (Qg x) -
            inner ℝ (gradient U x.q + γ • x.p) (Pg x) + γ * ε * Dg x) * ψ x = _
          simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
          dsimp [Tgψ, Fgψ, Dgψ, hamiltonianTransport]
          ring
      | adjoint =>
          change (-inner ℝ x.p (Qg x) +
            inner ℝ (gradient U x.q - γ • x.p) (Pg x) + γ * ε * Dg x) * ψ x = _
          simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
          dsimp [Tgψ, Fgψ, Dgψ, hamiltonianTransport]
          ring
    calc
      _ = ∫ x, (if direction = .forward then Tgψ x else -Tgψ x) +
          γ * Fgψ x + (γ * ε) * Dgψ x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        cases direction with
        | forward => simpa using hpoint x
        | adjoint => simpa using hpoint x
      _ = _ := by
        cases direction with
        | forward =>
            change (∫ x, Tgψ x + γ * Fgψ x + (γ * ε) * Dgψ x ∂volume) = _
            calc
              _ = (∫ x, Tgψ x + γ * Fgψ x ∂volume) +
                  (∫ x, (γ * ε) * Dgψ x ∂volume) :=
                integral_add (hTgψ_int.add (hFgψ_int.const_mul γ))
                  (hDgψ_int.const_mul (γ * ε))
              _ = (∫ x, Tgψ x ∂volume) + γ * (∫ x, Fgψ x ∂volume) +
                  (γ * ε) * (∫ x, Dgψ x ∂volume) := by
                have hsum := integral_add hTgψ_int (hFgψ_int.const_mul γ)
                calc
                  _ = ((∫ x, Tgψ x ∂volume) + (∫ x, γ * Fgψ x ∂volume)) +
                      (∫ x, (γ * ε) * Dgψ x ∂volume) :=
                    congrArg (fun z : ℝ => z + ∫ x, (γ * ε) * Dgψ x ∂volume) hsum
                  _ = _ := by simp [integral_const_mul]
        | adjoint =>
            change (∫ x, -Tgψ x + γ * Fgψ x + (γ * ε) * Dgψ x ∂volume) = _
            calc
              _ = (∫ x, -Tgψ x + γ * Fgψ x ∂volume) +
                  (∫ x, (γ * ε) * Dgψ x ∂volume) :=
                integral_add (hTgψ_int.neg.add (hFgψ_int.const_mul γ))
                  (hDgψ_int.const_mul (γ * ε))
              _ = -(∫ x, Tgψ x ∂volume) + γ * (∫ x, Fgψ x ∂volume) +
                  (γ * ε) * (∫ x, Dgψ x ∂volume) := by
                have hsum := integral_add hTgψ_int.neg (hFgψ_int.const_mul γ)
                calc
                  _ = ((∫ x, -Tgψ x ∂volume) + (∫ x, γ * Fgψ x ∂volume)) +
                      (∫ x, (γ * ε) * Dgψ x ∂volume) :=
                    congrArg (fun z : ℝ => z + ∫ x, (γ * ε) * Dgψ x ∂volume) hsum
                  _ = _ := by simp [integral_neg, integral_const_mul]
  have hrightDecomp :
      (∫ x, g x * B x ∂volume) =
        (if direction = .forward then -(∫ x, gTψ x ∂volume)
          else ∫ x, gTψ x ∂volume) +
        γ * (∫ x, gFψ x ∂volume) + (γ * ε) * (∫ x, gDψ x ∂volume) := by
    have hpoint (x : Phase d) :
        g x * B x =
          (if direction = .forward then -gTψ x else gTψ x) +
            γ * gFψ x + (γ * ε) * gDψ x := by
      cases direction with
      | forward =>
          simp [B, gTψ, gFψ, gDψ, GKEK.phaseLebesgueAdjointFor,
            GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint,
            hamiltonianTransport, Pψ, Dψ]
          simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
          simp only [inner_gradient_left]
          ring
      | adjoint =>
          simp [B, gTψ, gFψ, gDψ, GKEK.phaseLebesgueAdjointFor,
            GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjointOfAdjOp,
            hamiltonianTransport, Pψ, Dψ]
          simp only [inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
          simp only [inner_gradient_left]
          ring
    calc
      _ = ∫ x, (if direction = .forward then -gTψ x else gTψ x) +
          γ * gFψ x + (γ * ε) * gDψ x ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        exact hpoint x
      _ = _ := by
        cases direction with
        | forward =>
            change (∫ x, -gTψ x + γ * gFψ x + (γ * ε) * gDψ x ∂volume) = _
            calc
              _ = (∫ x, -gTψ x + γ * gFψ x ∂volume) +
                  (∫ x, (γ * ε) * gDψ x ∂volume) :=
                integral_add (hgTψ_int.neg.add (hgFψ_int.const_mul γ))
                  (hgDψ_int.const_mul (γ * ε))
              _ = -(∫ x, gTψ x ∂volume) + γ * (∫ x, gFψ x ∂volume) +
                  (γ * ε) * (∫ x, gDψ x ∂volume) := by
                have hsum := integral_add hgTψ_int.neg (hgFψ_int.const_mul γ)
                calc
                  _ = ((∫ x, -gTψ x ∂volume) + (∫ x, γ * gFψ x ∂volume)) +
                      (∫ x, (γ * ε) * gDψ x ∂volume) :=
                    congrArg (fun z : ℝ => z + ∫ x, (γ * ε) * gDψ x ∂volume) hsum
                  _ = _ := by simp [integral_neg, integral_const_mul]
        | adjoint =>
            change (∫ x, gTψ x + γ * gFψ x + (γ * ε) * gDψ x ∂volume) = _
            calc
              _ = (∫ x, gTψ x + γ * gFψ x ∂volume) +
                  (∫ x, (γ * ε) * gDψ x ∂volume) :=
                integral_add (hgTψ_int.add (hgFψ_int.const_mul γ))
                  (hgDψ_int.const_mul (γ * ε))
              _ = (∫ x, gTψ x ∂volume) + γ * (∫ x, gFψ x ∂volume) +
                  (γ * ε) * (∫ x, gDψ x ∂volume) := by
                have hsum := integral_add hgTψ_int (hgFψ_int.const_mul γ)
                calc
                  _ = ((∫ x, gTψ x ∂volume) + (∫ x, γ * gFψ x ∂volume)) +
                      (∫ x, (γ * ε) * gDψ x ∂volume) :=
                    congrArg (fun z : ℝ => z + ∫ x, (γ * ε) * gDψ x ∂volume) hsum
                  _ = _ := by simp [integral_const_mul]
  refine ⟨hA_mem, hB_integrable, hBsupport, ?_⟩
  rw [hleftDecomp, hrightDecomp]
  simp only [Tgψ, Fgψ, Dgψ, gTψ, gFψ, gDψ]
  cases direction with
  | forward =>
      simp only [ite_true]
      rw [hTransportPair, hFrictionPair, hDiffusionPair]
  | adjoint =>
      have hdir : ¬ (KineticOperatorDirection.adjoint = KineticOperatorDirection.forward) := by
        decide
      simp only [ite_eq_right hdir, neg_mul]
      rw [hTransportPair, hFrictionPair', hDiffusionPair']; ring
end GKEK.Internal.Cauchy

end
