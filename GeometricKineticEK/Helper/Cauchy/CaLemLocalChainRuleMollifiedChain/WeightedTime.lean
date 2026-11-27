/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
public import GeometricKineticEK.Helper.Std.StdSobolevIntervalChainRule

/-!
# Time integration by parts for the mollified local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem localChainMollifiedWeightedTime_dT_continuous {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (GKEK.dT ψ) := by
  have hdir : Continuous (fun z : ℝ × Phase d =>
      (fderiv ℝ ψ z) (1, (0 : Phase d))) := by
    exact (hψ.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have heq (z : ℝ × Phase d) :
      GKEK.dT ψ z = (fderiv ℝ ψ z) (1, (0 : Phase d)) := by
    let f : ℝ → ℝ × Phase d := fun t => (t, z.2)
    let A : ℝ →L[ℝ] ℝ × Phase d :=
      (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Phase d)
    have hf : HasFDerivAt f A z.1 := by
      dsimp [f, A]
      exact HasFDerivAt.prodMk (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt
        (hasFDerivAt_const z.2 z.1)
    have hψz : HasFDerivAt ψ (fderiv ℝ ψ z) z :=
      (hψ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hcomp := hψz.comp z.1 hf
    have hderiv := hcomp.hasDerivAt
    have hvalue : ((fderiv ℝ ψ z).comp A) 1 =
        (fderiv ℝ ψ z) (1, (0 : Phase d)) := by
      simp [A, ContinuousLinearMap.comp_apply]
    rw [GKEK.dT]
    change deriv (fun t : ℝ => ψ (t, z.2)) z.1 = _
    have hfun : (fun t : ℝ => ψ (t, z.2)) = ψ ∘ f := by
      funext t
      rfl
    rw [hfun, hderiv.deriv, hvalue]
  exact hdir.congr fun z => (heq z).symm

private theorem localChainMollifiedWeightedTime_dT_zero_off_tsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.dT ψ z = 0 := by
  have hOpen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have htime : {t : ℝ | (t, z.2) ∈ (tsupport ψ)ᶜ} ∈ 𝓝 z.1 :=
    (hOpen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hz
  have hzero : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 := by
    filter_upwards [htime] with t ht
    have hψzero : ψ (t, z.2) = 0 := by
      by_contra hne
      exact ht (subset_tsupport ψ (Function.mem_support.mpr hne))
    exact hψzero
  have hderiv : HasDerivAt (fun t : ℝ => ψ (t, z.2)) 0 z.1 :=
    (hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq hzero
  change deriv (fun t : ℝ => ψ (t, z.2)) z.1 = 0
  exact hderiv.deriv

private theorem localChainMollifiedWeightedTime_integral_eq_setIntegral
    {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (f : α → E) (hfs : Function.support f ⊆ K) :
    (∫ x in K, f x ∂μ) = ∫ x, f x ∂μ := by
  calc
    (∫ x in K, f x ∂μ) = ∫ x, K.indicator f x ∂μ :=
      (MeasureTheory.integral_indicator hK).symm
    _ = ∫ x, f x ∂μ := integral_congr_ae <| Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ K
      · simp [hx]
      · have hfx : f x = 0 := by
          by_contra hne
          exact hx (hfs (Function.mem_support.mpr hne))
        simp [hx, hfx]

private theorem localChainMollifiedWeightedTime_integral_eq_restrict
    {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ ν : Measure α) (K : Set α) (hK : MeasurableSet K)
    (hν : ν = μ.restrict K) (f : α → E) (hfs : Function.support f ⊆ K) :
    (∫ x, f x ∂μ) = ∫ x, f x ∂ν := by
  calc
    (∫ x, f x ∂μ) = ∫ x in K, f x ∂μ :=
      (localChainMollifiedWeightedTime_integral_eq_setIntegral μ K hK f hfs).symm
    _ = ∫ x, f x ∂ν := by rw [hν]

set_option linter.style.haveILetI false in
private theorem localChainMollifiedWeightedTime_slice {d : ℕ} {a b : ℝ}
    (hab : a ≤ b) (v B : ℝ × Phase d → ℝ) (x : Phase d)
    (hFTC : ∀ (x : Phase d) (a b : ℝ), a ≤ b →
      ContinuousOn (fun t => v (t, x)) (Icc a b) ∧
      IntervalIntegrable (fun t => B (t, x)) volume a b ∧
      v (b, x) = v (a, x) + ∫ t in Icc a b, B (t, x) ∂volume)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψa : ψ a = 0) (hψb : ψ b = 0) :
    (∫ t in a..b, β (v (t, x)) * (-deriv ψ t) ∂volume) =
      ∫ t in a..b, ψ t * deriv β (v (t, x)) * B (t, x) ∂volume := by
  classical
  let V : ℝ → ℝ := fun t => v (a, x) + ∫ s in a..t, B (s, x) ∂volume
  have haU : a ∈ uIcc a b := by
    rw [uIcc_of_le hab]
    exact left_mem_Icc.mpr hab
  have hB : IntervalIntegrable (fun t => B (t, x)) volume a b :=
    (hFTC x a b hab).2.1
  have hVac : AbsolutelyContinuousOnInterval V a b := by
    have hP := hB.absolutelyContinuousOnInterval_intervalIntegral haU
    have hconstL : LipschitzOnWith 0 (fun _ : ℝ => v (a, x)) (uIcc a b) := by
      intro s hs t ht
      simp
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => v (a, x)) a b :=
      hconstL.absolutelyContinuousOnInterval
    have hsum := hconst.add hP
    simpa only [V, AbsolutelyContinuousOnInterval, dist_eq_norm, Pi.add_apply] using hsum
  have hVeq : EqOn V (fun t => v (t, x)) (uIcc a b) := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    have hat : a ≤ t := ht'.1
    have hpoint := (hFTC x a t hat).2.2
    have hint : (∫ s in a..t, B (s, x) ∂volume) =
        ∫ s in Icc a t, B (s, x) ∂volume := by
      rw [intervalIntegral.integral_of_le hat]
      exact (integral_Icc_eq_integral_Ioc).symm
    change v (a, x) + (∫ s in a..t, B (s, x) ∂volume) = v (t, x)
    rw [hint]
    exact hpoint.symm
  have hVcont : ContinuousOn V (Icc a b) := by
    simpa [uIcc_of_le hab] using hVac.continuousOn
  have hVrange : IsCompact (V '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn hVcont
  obtain ⟨R, hR⟩ := hVrange.isBounded.exists_norm_le
  have hRnonneg : 0 ≤ R := by
    have hRa : ‖V a‖ ≤ R := hR (V a) ⟨a, left_mem_Icc.mpr hab, rfl⟩
    exact (norm_nonneg _).trans hRa
  let S : Set ℝ := Icc (-R) R
  have hVmaps : MapsTo V (uIcc a b) S := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa [uIcc_of_le hab] using ht
    have hbound : ‖V t‖ ≤ R := hR (V t) ⟨t, ht', rfl⟩
    rw [Real.norm_eq_abs] at hbound
    exact (abs_le.mp hbound)
  have hScompact : IsCompact S := isCompact_Icc
  have hβderivCont : ContinuousOn (deriv β) S :=
    (hβ.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨C, hC⟩ := hScompact.exists_bound_of_continuousOn hβderivCont
  have hCnonneg : 0 ≤ C := by
    have hC0 := hC (-R) (left_mem_Icc.mpr (neg_le_self hRnonneg))
    exact (norm_nonneg _).trans hC0
  let c : ℝ≥0 := ⟨C, hCnonneg⟩
  have hβdiff : ∀ y ∈ S, DifferentiableAt ℝ β y := fun y _ =>
    (hβ.differentiable (by norm_num)).differentiableAt
  have hβbound : ∀ y ∈ S, ‖deriv β y‖₊ ≤ c := by
    intro y hy
    exact_mod_cast hC y hy
  have hβlip : LipschitzOnWith c β S :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le hβdiff hβbound
      (convex_Icc (-R) R)
  have hβVac : AbsolutelyContinuousOnInterval (fun t => β (V t)) a b := by
    exact hβlip.comp_absolutelyContinuousOnInterval hVmaps hVac
  have hψderivCont : ContinuousOn (deriv ψ) (Icc a b) :=
    (hψ.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨Cψ, hCψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψderivCont
  have hCψnonneg : 0 ≤ Cψ := by
    have hC0 := hCψ a (left_mem_Icc.mpr hab)
    exact (norm_nonneg _).trans hC0
  let cψ : ℝ≥0 := ⟨Cψ, hCψnonneg⟩
  have hψdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ ψ t := fun t _ =>
    (hψ.differentiable (by norm_num)).differentiableAt
  have hψbound : ∀ t ∈ Icc a b, ‖deriv ψ t‖₊ ≤ cψ := by
    intro t ht
    exact_mod_cast hCψ t ht
  have hψlipIcc : LipschitzOnWith cψ ψ (Icc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le hψdiff hψbound
      (convex_Icc a b)
  have hψlip : LipschitzOnWith cψ ψ (uIcc a b) := by
    convert hψlipIcc using 1
    exact uIcc_of_le hab
  have hψac : AbsolutelyContinuousOnInterval ψ a b :=
    hψlip.absolutelyContinuousOnInterval
  have hIBP := hβVac.integral_mul_deriv_eq_deriv_mul hψac
  have hVendpoint : V a = v (a, x) := by simp [V]
  have hVb : V b = v (b, x) := by
    apply hVeq
    rw [uIcc_of_le hab]
    exact right_mem_Icc.mpr hab
  have hVeqIcc : ∀ t ∈ uIcc a b, V t = v (t, x) := hVeq
  have hVbβ : β (V b) * ψ b = 0 := by rw [hVb, hψb, mul_zero]
  have hVaβ : β (V a) * ψ a = 0 := by rw [hVendpoint, hψa, mul_zero]
  have hderivComp : ∀ᵐ t ∂volume,
      t ∈ uIoc a b → deriv (fun s => β (V s)) t = deriv β (v (t, x)) * B (t, x) := by
    have haePrim := hB.ae_hasDerivAt_integral
    filter_upwards [haePrim] with t hprim
    intro ht
    have htcc : t ∈ uIcc a b := uIoc_subset_uIcc ht
    have hp := hprim htcc a haU
    have hVderiv : HasDerivAt V (B (t, x)) t := by
      have h := hp.const_add (v (a, x))
      simpa [V, add_comm] using h
    have hβt : HasDerivAt β (deriv β (V t)) (V t) :=
      (hβdiff (V t) (hVmaps htcc)).hasDerivAt
    have hchain := hβt.comp t hVderiv
    have hcompval := hchain.deriv
    rw [hVeqIcc t htcc] at hcompval
    exact hcompval
  have hreplace :
      (∫ t in a..b, deriv (fun s => β (V s)) t * ψ t ∂volume) =
      ∫ t in a..b, deriv β (v (t, x)) * B (t, x) * ψ t ∂volume := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hderivComp] with t ht
    intro htI
    rw [ht htI]
  rw [hVbβ, hVaβ, sub_zero, hreplace] at hIBP
  have hleft := hIBP
  have hsign :
      (∫ t in a..b, β (V t) * (-deriv ψ t) ∂volume) =
        ∫ t in a..b, deriv β (v (t, x)) * B (t, x) * ψ t ∂volume := by
    calc
      (∫ t in a..b, β (V t) * (-deriv ψ t) ∂volume) =
          -∫ t in a..b, β (V t) * deriv ψ t ∂volume := by
            rw [show (fun t : ℝ => β (V t) * (-deriv ψ t)) =
              (fun t => -(β (V t) * deriv ψ t)) by
                funext t
                ring,
              intervalIntegral.integral_neg]
      _ = ∫ t in a..b, deriv β (v (t, x)) * B (t, x) * ψ t ∂volume := by
        rw [hIBP]
        ring
  have hVintegrand :
      (∫ t in a..b, β (V t) * (-deriv ψ t) ∂volume) =
        ∫ t in a..b, β (v (t, x)) * (-deriv ψ t) ∂volume := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [hVeqIcc t (uIoc_subset_uIcc ht)]
  rw [← hVintegrand, hsign]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with t ht
  ring

set_option linter.style.haveILetI false in
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): time integration by
parts for the mollified chain rule on a compact set with the Gibbs weight. -/
theorem localChainMollifiedWeightedTimeIBP {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (Phase d))
    (hUc : ContinuousOn U (projQ D)) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hKD : Prod.snd '' K ⊆ D)
    (v B : ℝ × Phase d → ℝ) (hv : Continuous v)
    (hB : MemLp B 2 (volume.restrict K))
    (hFTC : ∀ (x : Phase d) (a b : ℝ), a ≤ b →
      ContinuousOn (fun t => v (t, x)) (Icc a b) ∧
      IntervalIntegrable (fun t => B (t, x)) volume a b ∧
      v (b, x) = v (a, x) + ∫ t in Icc a b, B (t, x) ∂volume)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    IntegrableOn (fun z => β (v z) * (-dT ψ z)) K (volume.prod (gibbs U ε)) ∧
      (∫ z in K, (fun z => β (v z) * (-dT ψ z)) z
        ∂(volume.prod (gibbs U ε))) =
      ∫ z in K, (fun z => ψ z * deriv β (v z)) z * B z
        ∂(volume.prod (gibbs U ε)) := by
  classical
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μL : Measure (ℝ × Phase d) := volume.prod volume
  let P : Set (Phase d) := Prod.snd '' K
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ P
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  let F : ℝ × Phase d → ℝ := fun z => β (v z) * (-dT ψ z)
  let G : ℝ × Phase d → ℝ := fun z => (ψ z * deriv β (v z)) * B z
  have hPcompact : IsCompact P := by
    exact hK.image continuous_snd
  have hPD : P ⊆ D := hKD
  have hUonP : ContinuousOn U (projQ P) := by
    apply hUc.mono
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    exact ⟨x, hPD hx, rfl⟩
  have hProduct := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε P hUonP P hPcompact subset_rfl volume
  have hSmeas : MeasurableSet S := by
    exact MeasurableSet.univ.prod hPcompact.measurableSet
  have hKS : K ⊆ S := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  have hUphase : ContinuousOn (fun x : Phase d => U x.q) P := by
    apply hUonP.comp (WithLp.continuous_fst 2 (Pos d) (Pos d)).continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hnormp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) P :=
    ((hnormp.pow 2).div_const 2).continuousOn
  have hham : ContinuousOn (fun x : Phase d => ham U x) P := by
    convert hUphase.add hkinetic using 1
    ext x
    rfl
  have hρreal : ContinuousOn (fun x : Phase d => gibbsDensity U ε x) P := by
    change ContinuousOn (fun x : Phase d => Real.exp (-ham U x / ε)) P
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  obtain ⟨Mρ, hMρ⟩ := hPcompact.exists_bound_of_continuousOn hρreal
  let Cρ : ℝ := |Mρ| + 1
  have hCρpos : 0 < Cρ := by positivity
  have hρbound (x : Phase d) (hx : x ∈ P) : gibbsDensity U ε x ≤ Cρ := by
    have hnorm := hMρ x hx
    rw [Real.norm_eq_abs] at hnorm
    calc
      gibbsDensity U ε x ≤ |gibbsDensity U ε x| := le_abs_self _
      _ ≤ |Mρ| := hnorm.trans (le_abs_self _)
      _ ≤ Cρ := le_add_of_nonneg_right (by norm_num [Cρ])
  let cρ : ℝ≥0∞ := ENNReal.ofReal Cρ
  have hcρtop : cρ ≠ ⊤ := by
    simp [cρ]
  have hρboundS : ∀ z ∈ S, ρ z ≤ cρ := by
    intro z hz
    have hzP : z.2 ∈ P := hz.2
    exact ENNReal.ofReal_le_ofReal (hρbound z.2 hzP) |>.trans_eq (by rfl)
  have hρboundS_ae : ρ ≤ᵐ[μL.restrict S] fun _ => cρ := by
    filter_upwards [ae_restrict_mem hSmeas] with z hz
    exact hρboundS z hz
  have hρboundK_ae : ρ ≤ᵐ[μL.restrict K] fun _ => cρ := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hρboundS z (hKS hz)
  have hProductMeasure : μG.restrict S = (μL.restrict S).withDensity ρ := by
    simpa [μG, μL, ρ, S] using hProduct.2
  have hdom : μG.restrict K ≤ cρ • (volume.restrict K) := by
    calc
      μG.restrict K = (μG.restrict S).restrict K := by
        symm
        exact Measure.restrict_restrict_of_subset hKS
      _ = ((μL.restrict S).withDensity ρ).restrict K := by rw [hProductMeasure]
      _ = ((μL.restrict S).restrict K).withDensity ρ :=
        MeasureTheory.restrict_withDensity' K ρ
      _ = (μL.restrict K).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hKS]
      _ ≤ (μL.restrict K).withDensity (fun _ => cρ) :=
        MeasureTheory.withDensity_mono hρboundK_ae
      _ = cρ • μL.restrict K := MeasureTheory.withDensity_const cρ
      _ = cρ • volume.restrict K := by
        congr 1
  have hFcont : Continuous F := by
    dsimp [F]
    exact hβ.continuous.comp hv |>.mul
      (localChainMollifiedWeightedTime_dT_continuous ψ hψ.1).neg
  have hGcoeffCont : Continuous (fun z : ℝ × Phase d => ψ z * deriv β (v z)) := by
    exact hψ.1.continuous.mul
      ((hβ.continuous_deriv (by norm_num)).comp hv)
  letI localChainMollifiedWeightedTimeLebesgueFinite :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  obtain ⟨MF, hMF⟩ := hK.exists_bound_of_continuousOn hFcont.continuousOn
  let CF : ℝ := |MF| + 1
  have hFbase : MemLp F (⊤ : ℝ≥0∞) (volume.restrict K) := by
    apply MemLp.of_bound hFcont.aestronglyMeasurable.restrict CF
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    calc
      ‖F z‖ ≤ MF := hMF z hz
      _ ≤ CF := by dsimp [CF]; linarith [le_abs_self MF]
  obtain ⟨MG, hMG⟩ := hK.exists_bound_of_continuousOn hGcoeffCont.continuousOn
  let CG : ℝ := |MG| + 1
  have hGcoeff : MemLp (fun z : ℝ × Phase d => ψ z * deriv β (v z))
      (⊤ : ℝ≥0∞) (volume.restrict K) := by
    apply MemLp.of_bound hGcoeffCont.aestronglyMeasurable.restrict CG
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    calc
      ‖ψ z * deriv β (v z)‖ ≤ MG := hMG z hz
      _ ≤ CG := by dsimp [CG]; linarith [le_abs_self MG]
  have hGbase : MemLp G 2 (volume.restrict K) := by
    dsimp [G]
    exact hGcoeff.mul hB
  have hFweighted : MemLp F (⊤ : ℝ≥0∞) (μG.restrict K) :=
    MemLp.of_measure_le_smul hcρtop hdom hFbase
  have hGweighted : MemLp G 2 (μG.restrict K) :=
    MemLp.of_measure_le_smul hcρtop hdom hGbase
  have hμKtop : (μG.restrict K) Set.univ < ⊤ := by
    calc
      (μG.restrict K) Set.univ ≤ (cρ • volume.restrict K) Set.univ :=
        (Measure.le_iff.mp hdom) Set.univ MeasurableSet.univ
      _ = cρ * volume K := by simp [smul_apply]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hK.measure_lt_top
  letI localChainMollifiedWeightedTimeFinite : IsFiniteMeasure (μG.restrict K) :=
    ⟨hμKtop⟩
  have hFweightedOn : IntegrableOn F K μG := by
    change Integrable F (μG.restrict K)
    exact hFweighted.integrable (by norm_num)
  have hGweightedOn : IntegrableOn G K μG := by
    change Integrable G (μG.restrict K)
    exact hGweighted.integrable (by norm_num)
  have hFsupport : Function.support F ⊆ K := by
    intro z hz
    by_contra hnotK
    have hznotψ : z ∉ tsupport ψ := fun hzψ => hnotK (hψK hzψ)
    have hzero := localChainMollifiedWeightedTime_dT_zero_off_tsupport ψ z hznotψ
    have hψzero : ψ z = 0 := by
      by_contra hne
      exact hznotψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    apply hz
    simp [F, hzero]
  have hGsupport : Function.support G ⊆ K := by
    intro z hz
    by_contra hnotK
    have hznotψ : z ∉ tsupport ψ := fun hzψ => hnotK (hψK hzψ)
    have hψzero : ψ z = 0 := by
      by_contra hne
      exact hznotψ (subset_tsupport ψ (Function.mem_support.mpr hne))
    apply hz
    simp [G, hψzero]
  have hFglobal : Integrable F μG :=
    (integrableOn_iff_integrable_of_support_subset hFsupport).mp hFweightedOn
  have hGglobal : Integrable G μG :=
    (integrableOn_iff_integrable_of_support_subset hGsupport).mp hGweightedOn
  letI localChainMollifiedWeightedTimeSigmaFiniteGibbs : SigmaFinite (gibbs U ε) := by
    rw [gibbs]
    infer_instance
  have htimeBound : ∃ T : ℝ, ∀ z ∈ K, ‖z.1‖ ≤ T := by
    obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
    exact ⟨T, hT⟩
  obtain ⟨T, hT⟩ := htimeBound
  let R : ℝ := |T| + 1
  let a : ℝ := -R
  let b : ℝ := R
  have hRpos : 0 < R := by positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hψa (x : Phase d) : ψ (a, x) = 0 := by
    by_contra hne
    have hzK : (a, x) ∈ K := hψK (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hbound := hT (a, x) hzK
    have hRle : R ≤ T := by
      calc
        R = |R| := (abs_of_pos hRpos).symm
        _ ≤ T := by simpa [a, Real.norm_eq_abs] using hbound
    dsimp [R] at hRle
    linarith [le_abs_self T]
  have hψb (x : Phase d) : ψ (b, x) = 0 := by
    by_contra hne
    have hzK : (b, x) ∈ K := hψK (subset_tsupport ψ (Function.mem_support.mpr hne))
    have hbound := hT (b, x) hzK
    have hRle : R ≤ T := by
      calc
        R = |R| := (abs_of_pos hRpos).symm
        _ ≤ T := by simpa [b, Real.norm_eq_abs] using hbound
    dsimp [R] at hRle
    linarith [le_abs_self T]
  have hslice (x : Phase d) :
      (∫ t, F (t, x) ∂volume) = ∫ t, G (t, x) ∂volume := by
    have hψslice : ContDiff ℝ ∞ (fun t : ℝ => ψ (t, x)) := by
      exact hψ.1.comp (contDiff_id.prodMk contDiff_const)
    have hsliceIBP := localChainMollifiedWeightedTime_slice hab v B x hFTC β hβ
      (fun t => ψ (t, x)) hψslice (hψa x) (hψb x)
    have hRgtT : T < R := by dsimp [R]; linarith [le_abs_self T]
    have hFsliceSupport : Function.support (fun t => F (t, x)) ⊆ Ioc a b := by
      intro t ht
      have hFne : F (t, x) ≠ 0 := Function.mem_support.mp ht
      have hdt : dT ψ (t, x) ≠ 0 := by
        intro hzero
        apply hFne
        simp [F, hzero]
      have hts : (t, x) ∈ tsupport ψ := by
        by_contra hnot
        exact hdt (localChainMollifiedWeightedTime_dT_zero_off_tsupport ψ (t, x) hnot)
      have hzK := hψK hts
      have htbound := hT (t, x) hzK
      have htabs : |t| ≤ T := by simpa [Real.norm_eq_abs] using htbound
      constructor
      · have hlow : -|t| ≤ t := neg_abs_le t
        dsimp [a, R]
        linarith [htabs, le_abs_self T]
      · have hupp : t ≤ |t| := le_abs_self t
        dsimp [b, R]
        linarith [htabs, hRgtT]
    have hGsliceSupport : Function.support (fun t => G (t, x)) ⊆ Ioc a b := by
      intro t ht
      have hGne : G (t, x) ≠ 0 := Function.mem_support.mp ht
      have hψne : ψ (t, x) ≠ 0 := by
        intro hzero
        apply hGne
        simp [G, hzero]
      have hts := subset_tsupport ψ (Function.mem_support.mpr hψne)
      have hzK := hψK hts
      have htbound := hT (t, x) hzK
      have htabs : |t| ≤ T := by simpa [Real.norm_eq_abs] using htbound
      constructor
      · have hlow : -|t| ≤ t := neg_abs_le t
        dsimp [a, R]
        linarith [htabs, le_abs_self T]
      · have hupp : t ≤ |t| := le_abs_self t
        dsimp [b, R]
        linarith [htabs, hRgtT]
    calc
      (∫ t, F (t, x) ∂volume) = ∫ t in a..b,
          β (v (t, x)) * (-deriv (fun s => ψ (s, x)) t) ∂volume := by
            change (∫ t, F (t, x) ∂volume) =
              ∫ t in a..b, F (t, x) ∂volume
            exact (intervalIntegral.integral_eq_integral_of_support_subset
              hFsliceSupport).symm
      _ = ∫ t in a..b,
          ψ (t, x) * deriv β (v (t, x)) * B (t, x) ∂volume := hsliceIBP
      _ = ∫ t, G (t, x) ∂volume := by
            change (∫ t in a..b, G (t, x) ∂volume) =
              ∫ t, G (t, x) ∂volume
            exact intervalIntegral.integral_eq_integral_of_support_subset hGsliceSupport
  have hFset : (∫ z in K, F z ∂μG) = ∫ z, F z ∂μG :=
    localChainMollifiedWeightedTime_integral_eq_setIntegral μG K hK.measurableSet F hFsupport
  have hGset : (∫ z in K, G z ∂μG) = ∫ z, G z ∂μG :=
    localChainMollifiedWeightedTime_integral_eq_setIntegral μG K hK.measurableSet G hGsupport
  refine ⟨hFweightedOn, ?_⟩
  change (∫ z in K, F z ∂μG) = ∫ z in K, G z ∂μG
  rw [hFset, hGset]
  calc
    (∫ z, F z ∂μG) = ∫ x, ∫ t, F (t, x) ∂volume ∂(gibbs U ε) := by
      simpa [μG] using (integral_prod_symm F hFglobal)
    _ = ∫ x, ∫ t, G (t, x) ∂volume ∂(gibbs U ε) := by
      apply MeasureTheory.integral_congr_ae
      exact ae_of_all _ hslice
    _ = ∫ z, G z ∂μG := by
      symm
      simpa [μG] using (integral_prod_symm G hGglobal)

end GKEK.Internal.Cauchy

end
