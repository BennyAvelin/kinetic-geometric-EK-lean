/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticTestDerivativeSupports
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Kinetic transport integration by parts on open sets -/

@[expose] public section

open MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Regularity

private noncomputable def renormTransportConfigurationDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)

private noncomputable def renormTransportTimeDirection {d : ℕ} :
    ℝ × GKEK.Phase d :=
  (1, 0)

private theorem renormTransportInnerCoordinateExpansion {d : ℕ}
    (v w : GKEK.Pos d) : inner ℝ v w = ∑ i : Fin d, v i * w i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]

private theorem renormTransportGradQComponentEqConfigurationPartial {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ φ z i =
      fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q (EuclideanSpace.single i 1) := by
  unfold GKEK.gradQ
  change (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i = _
  calc
    (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q) i =
        inner ℝ (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
          z.2.q (EuclideanSpace.single i 1) := inner_gradient_left

private theorem renormTransportConfigurationPartialEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (renormTransportConfigurationDirection i) =
      fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q (EuclideanSpace.single i 1) := by
  let ψ : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hPhase : ContDiff ℝ 1
      (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun q : GKEK.Pos d => (q, z.2.p))
    exact e.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have hmap : ContDiff ℝ 1
      (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.q :=
    (ContDiffAt.comp z.2.q hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • renormTransportConfigurationDirection i) =
      (fun t => (z.1, GKEK.Phase.mk
        (z.2.q + t • EuclideanSpace.single i 1) z.2.p)) := by
    funext t
    apply Prod.ext
    · simp [renormTransportConfigurationDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [renormTransportConfigurationDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk (EuclideanSpace.single i 1) 0).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • renormTransportConfigurationDirection i)) =
      (fun t => ψ (z.2.q + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • renormTransportConfigurationDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.q (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private theorem renormTransportDTEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = lineDeriv ℝ φ z (renormTransportTimeDirection (d := d)) := by
  let ψ : ℝ → ℝ := fun t => φ (t, z.2)
  have hpath : (fun t : ℝ => z + t • renormTransportTimeDirection (d := d)) =
      (fun t => (z.1 + t, z.2)) := by
    funext t
    apply Prod.ext <;> simp [renormTransportTimeDirection]
  have hline : (fun t : ℝ => φ (z + t • renormTransportTimeDirection (d := d))) =
      (fun t => ψ (z.1 + t)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  rw [GKEK.dT]
  change deriv ψ z.1 = deriv (fun t : ℝ => φ
    (z + t • renormTransportTimeDirection (d := d))) 0
  rw [hline]
  symm
  simpa using (deriv_comp_const_add ψ z.1 0)

private theorem renormTransportLineDerivContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f V)
    (v : ℝ × GKEK.Phase d) : ContinuousOn (fun z => lineDeriv ℝ f z v) V := by
  have hfd : ContinuousOn (fderiv ℝ f) V :=
    hf.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hev : ContinuousOn (fun z => fderiv ℝ f z v) V :=
    hfd.clm_apply continuousOn_const
  apply hev.congr
  intro z hz
  have hdiff : DifferentiableAt ℝ f z :=
    ((hf z hz).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (hV.mem_nhds hz)
  exact hdiff.lineDeriv_eq_fderiv

private theorem renormTransportGradQComponentContinuousOn {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    (a : ℝ × GKEK.Phase d → ℝ) (ha : ContDiffOn ℝ 1 a V) (i : Fin d) :
    ContinuousOn (fun z => GKEK.gradQ a z i) V := by
  have hline := renormTransportLineDerivContinuousOn hV a ha
    (renormTransportConfigurationDirection i)
  apply hline.congr
  intro z hz
  have haz : ContDiffAt ℝ 1 a z := ha.contDiffAt (hV.mem_nhds hz)
  change GKEK.gradQ a z i = lineDeriv ℝ a z (renormTransportConfigurationDirection i)
  rw [renormTransportGradQComponentEqConfigurationPartial a z i]
  rw [← renormTransportConfigurationPartialEqLineDeriv a z haz i]

private theorem renormTransportMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
  let proj : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hp : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ 1
      (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp z.2).2)
    exact (WithLp.contDiff_ofLp.snd.comp (by fun_prop)).comp (by fun_prop)
  change ContDiff ℝ 1 (proj ∘ fun z : ℝ × GKEK.Phase d => z.2.p)
  exact proj.contDiff.comp hp

private theorem renormTransportDirectionalTest {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (v : ℝ × GKEK.Phase d) :
    Continuous (fun z => lineDeriv ℝ φ z v) ∧
      HasCompactSupport (fun z => lineDeriv ℝ φ z v) ∧
      tsupport (fun z => lineDeriv ℝ φ z v) ⊆ tsupport φ := by
  have heval : ContDiff ℝ ∞
      (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
        fderiv ℝ φ x.1 x.2) := hφ.contDiff_fderiv_apply (by simp)
  have hmap : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => (z, v)) := contDiff_id.prodMk contDiff_const
  have hfderiv : ContDiff ℝ ∞ (fun z => fderiv ℝ φ z v) := heval.comp hmap
  have hEq : (fun z => lineDeriv ℝ φ z v) = fun z => fderiv ℝ φ z v := by
    funext z
    exact (hφ.contDiffAt.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have htsupp : tsupport (fun z => fderiv ℝ φ z v) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ v
  refine ⟨?_, ?_, ?_⟩
  · simpa only [hEq] using hfderiv.continuous
  · apply hφc.of_isClosed_subset (isClosed_tsupport _)
    simpa only [hEq] using htsupp
  · simpa only [hEq] using htsupp

private theorem renormTransportContinuousOnFinsetSum {ι : Type*}
    {X : Type*} [TopologicalSpace X] {s : Set X} (t : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i, i ∈ t → ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : X => (0 : ℝ)) s)
  | @insert a t ha ih =>
      have hsum := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have heq : (fun x => ∑ i ∈ insert a t, f i x) =
          fun x => f a x + ∑ i ∈ t, f i x := by
        funext x
        rw [Finset.sum_insert ha]
      rw [heq]
      exact (hf a (Finset.mem_insert_self ..)).add hsum

private theorem renormTransportIntegrableCompactProduct {d : ℕ}
    {K V : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) (hKV : K ⊆ V)
    {f g : ℝ × GKEK.Phase d → ℝ} (hf : Continuous f)
    (hfs : tsupport f ⊆ K) (hg : ContinuousOn g V) :
    Integrable (fun z => f z * g z) volume := by
  have hsupp : Function.support (fun z => f z * g z) ⊆ K :=
    (Function.support_mul_subset_left f g).trans (subset_closure.trans hfs)
  have hcont : ContinuousOn (fun z => f z * g z) K :=
    hf.continuousOn.mul (hg.mono hKV)
  apply (integrableOn_iff_integrable_of_support_subset hsupp).mp
  exact hcont.integrableOn_compact hK

set_option linter.style.haveILetI false in
private theorem renormTransportTimeIntegrationByParts {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {a φ : ℝ × GKEK.Phase d → ℝ}
    (ha : ContDiffOn ℝ 1 a V) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∫ z, a z * GKEK.dT φ z ∂volume =
      -∫ z, φ z * GKEK.dT a z ∂volume := by
  letI instRenormTransportVolumeHaar :
      (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨L, hφLip⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by norm_num)
  have hip := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn
    (μ := volume) hV ha hφLip hφc hφV (renormTransportTimeDirection (d := d))
  calc
    ∫ z, a z * GKEK.dT φ z ∂volume =
        ∫ z, lineDeriv ℝ φ z (renormTransportTimeDirection (d := d)) * a z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          rw [renormTransportDTEqLineDeriv]
          ring
    _ = -∫ z, φ z * fderiv ℝ a z
          (renormTransportTimeDirection (d := d)) ∂volume := hip
    _ = -∫ z, φ z * GKEK.dT a z ∂volume := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          by_cases hz : z ∈ tsupport φ
          · have hzV : z ∈ V := hφV hz
            have hadiff : DifferentiableAt ℝ a z :=
              (ha.differentiableOn (by norm_num) z hzV).differentiableAt (hV.mem_nhds hzV)
            rw [← hadiff.lineDeriv_eq_fderiv, renormTransportDTEqLineDeriv]
          · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
            simp [hφz]

set_option linter.style.haveILetI false in
private theorem renormTransportConfigurationIntegrationByParts {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {a φ : ℝ × GKEK.Phase d → ℝ}
    (ha : ContDiffOn ℝ 1 a V) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) (i : Fin d) :
    ∫ z, (z.2.p i * a z) * lineDeriv ℝ φ z
        (renormTransportConfigurationDirection i) ∂volume =
      -∫ z, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
  letI instRenormTransportVolumeHaar :
      (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  let pc : ℝ × GKEK.Phase d → ℝ := fun z => z.2.p i
  let b : ℝ × GKEK.Phase d → ℝ := fun z => pc z * a z
  have hpc : ContDiff ℝ 1 pc := by
    dsimp [pc]
    exact renormTransportMomentumCoordinateContDiff i
  have hb : ContDiffOn ℝ 1 b V := by
    dsimp [b]
    exact hpc.contDiffOn.mul ha
  obtain ⟨L, hφLip⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by norm_num)
  have hip := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn
    (μ := volume) hV hb hφLip hφc hφV (renormTransportConfigurationDirection i)
  have hpcDir (z : ℝ × GKEK.Phase d) :
      fderiv ℝ pc z (renormTransportConfigurationDirection i) = 0 := by
    have hpcDiff : DifferentiableAt ℝ pc z := hpc.differentiable (by norm_num) z
    rw [← hpcDiff.lineDeriv_eq_fderiv]
    have hpart := renormTransportConfigurationPartialEqLineDeriv pc z hpc.contDiffAt i
    have hconst :
        (fun q : GKEK.Pos d => pc (z.1, GKEK.Phase.mk q z.2.p)) =
          fun _ => z.2.p i := by
      funext q
      change (WithLp.ofLp (WithLp.toLp 2 (q, z.2.p))).2 i = z.2.p i
      simp
    rw [hconst] at hpart
    rw [fderiv_const_apply] at hpart
    exact hpart
  have hderiv (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      fderiv ℝ b z (renormTransportConfigurationDirection i) =
        z.2.p i * GKEK.gradQ a z i := by
    have hpcDiff : DifferentiableAt ℝ pc z := hpc.differentiable (by norm_num) z
    have haDiff : DifferentiableAt ℝ a z :=
      (ha.differentiableOn (by norm_num) z hz).differentiableAt (hV.mem_nhds hz)
    have haDir : fderiv ℝ a z (renormTransportConfigurationDirection i) =
        GKEK.gradQ a z i := by
      calc
        fderiv ℝ a z (renormTransportConfigurationDirection i) =
            lineDeriv ℝ a z (renormTransportConfigurationDirection i) :=
              haDiff.lineDeriv_eq_fderiv.symm
        _ = fderiv ℝ (fun q : GKEK.Pos d => a (z.1, GKEK.Phase.mk q z.2.p))
              z.2.q (EuclideanSpace.single i 1) :=
                renormTransportConfigurationPartialEqLineDeriv a z
                  (ha.contDiffAt (hV.mem_nhds hz)) i
        _ = GKEK.gradQ a z i :=
              (renormTransportGradQComponentEqConfigurationPartial a z i).symm
    rw [show b = fun w => pc w * a w by rfl, fderiv_fun_mul hpcDiff haDiff]
    simp only [add_apply, smul_apply]
    rw [hpcDir z, haDir]
    change pc z * GKEK.gradQ a z i + a z * 0 = z.2.p i * GKEK.gradQ a z i
    rw [show pc z = z.2.p i by rfl]
    ring
  calc
    ∫ z, (z.2.p i * a z) * lineDeriv ℝ φ z
        (renormTransportConfigurationDirection i) ∂volume =
        ∫ z, lineDeriv ℝ φ z (renormTransportConfigurationDirection i) * b z ∂volume := by
          apply integral_congr_ae
          filter_upwards with z
          change (z.2.p i * a z) * lineDeriv ℝ φ z
            (renormTransportConfigurationDirection i) =
            lineDeriv ℝ φ z (renormTransportConfigurationDirection i) *
              (z.2.p i * a z)
          ring
    _ = -∫ z, φ z * fderiv ℝ b z
          (renormTransportConfigurationDirection i) ∂volume := hip
    _ = -∫ z, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
          congr 1
          apply integral_congr_ae
          filter_upwards with z
          by_cases hz : z ∈ tsupport φ
          · exact congrArg (fun x => φ z * x) (hderiv z (hφV hz))
          · simp [image_eq_zero_of_notMem_tsupport hz]

private theorem renormTransportDerivativeFormula {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) :
    GKEK.kineticTransport f z = GKEK.dT f z +
      ∑ i : Fin d, z.2.p i * GKEK.gradQ f z i := by
  unfold GKEK.kineticTransport
  rw [renormTransportInnerCoordinateExpansion]

private theorem renormTransportIntegralByPartsWhole {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {a φ : ℝ × GKEK.Phase d → ℝ}
    (ha : ContDiffOn ℝ 1 a V) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    (∫ z in V, φ z * GKEK.kineticTransport a z ∂volume) =
      -(∫ z in V, a z * GKEK.kineticTransport φ z ∂volume) := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := by
    change IsCompact (tsupport φ)
    exact hφc.isCompact
  have hTK : tsupport (GKEK.kineticTransport φ) ⊆ K := by
    exact (GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ).1.2
  have hTφc : Continuous (GKEK.kineticTransport φ) :=
    (GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ).1.1
  have haCont : ContinuousOn a V :=
    (ha.of_le (by norm_num : (0 : ℕ∞ω) ≤ 1)).continuousOn
  have hlineA (v : ℝ × GKEK.Phase d) :
      ContinuousOn (fun z => lineDeriv ℝ a z v) V :=
    renormTransportLineDerivContinuousOn hV a ha v
  have hdTa : ContinuousOn (GKEK.dT a) V := by
    apply (hlineA (renormTransportTimeDirection (d := d))).congr
    intro z hz
    exact renormTransportDTEqLineDeriv a z
  have hgradQ (i : Fin d) :
      ContinuousOn (fun z => GKEK.gradQ a z i) V :=
    renormTransportGradQComponentContinuousOn hV a ha i
  have hpc (i : Fin d) :
      ContinuousOn (fun z => z.2.p i) V :=
    (renormTransportMomentumCoordinateContDiff i).continuous.continuousOn
  have hterm (i : Fin d) :
      ContinuousOn (fun z => z.2.p i * GKEK.gradQ a z i) V :=
    (hpc i).mul (hgradQ i)
  have hsum : ContinuousOn
      (fun z => ∑ i : Fin d, z.2.p i * GKEK.gradQ a z i) V := by
    exact renormTransportContinuousOnFinsetSum Finset.univ
      (fun i z => z.2.p i * GKEK.gradQ a z i) (by
        intro i hi
        exact hterm i)
  have hTa : ContinuousOn (GKEK.kineticTransport a) V := by
    apply (hdTa.add hsum).congr
    intro z hz
    exact renormTransportDerivativeFormula a z
  have hφInt : Integrable (fun z => φ z * GKEK.dT a z) volume :=
    renormTransportIntegrableCompactProduct hK hφV hφ.continuous
      (by rfl) hdTa
  have hφTermInt (i : Fin d) :
      Integrable (fun z => φ z * (z.2.p i * GKEK.gradQ a z i)) volume :=
    renormTransportIntegrableCompactProduct hK hφV hφ.continuous
      (by rfl) ((hpc i).mul (hgradQ i))
  have hφTermSumInt : Integrable
      (fun z => ∑ i : Fin d, φ z * (z.2.p i * GKEK.gradQ a z i)) volume :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hφTermInt i)
  have hleftDecomp :
      ∫ z, φ z * GKEK.kineticTransport a z ∂volume =
        (∫ z, φ z * GKEK.dT a z ∂volume) +
          ∑ i : Fin d, ∫ z, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
    calc
      _ = ∫ z, φ z * GKEK.dT a z +
          ∑ i : Fin d, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            rw [renormTransportDerivativeFormula]
            simp only [mul_add, Finset.mul_sum]
      _ = (∫ z, φ z * GKEK.dT a z ∂volume) +
          ∫ z, ∑ i : Fin d, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume :=
            integral_add hφInt hφTermSumInt
      _ = (∫ z, φ z * GKEK.dT a z ∂volume) +
          ∑ i : Fin d, ∫ z, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
            congr 1
            simpa using (integral_finsetSum (μ := volume) Finset.univ
              (fun i hi => hφTermInt i))
  have htimeTest := renormTransportDirectionalTest φ hφ hφc
    (renormTransportTimeDirection (d := d))
  have htimeDeriv :
      (fun z => GKEK.dT φ z) =
        fun z => lineDeriv ℝ φ z (renormTransportTimeDirection (d := d)) := by
    funext z
    exact renormTransportDTEqLineDeriv φ z
  have htimeInt : Integrable (fun z => a z * GKEK.dT φ z) volume := by
    apply (renormTransportIntegrableCompactProduct hK hφV htimeTest.1
      (by
        intro z hz
        exact (htimeTest.2.2 hz)) haCont).congr
    filter_upwards with z
    rw [renormTransportDTEqLineDeriv]
    ring
  have hdirectionalTest (i : Fin d) :=
    renormTransportDirectionalTest φ hφ hφc
      (renormTransportConfigurationDirection i)
  have hconfigInt (i : Fin d) :
      Integrable (fun z => (z.2.p i * a z) *
        lineDeriv ℝ φ z (renormTransportConfigurationDirection i)) volume := by
    apply (renormTransportIntegrableCompactProduct hK hφV
      (hdirectionalTest i).1 ((hdirectionalTest i).2.2) ((hpc i).mul haCont)).congr
    filter_upwards with z
    change lineDeriv ℝ φ z (renormTransportConfigurationDirection i) *
      (z.2.p i * a z) =
      (z.2.p i * a z) * lineDeriv ℝ φ z
        (renormTransportConfigurationDirection i)
    ring
  have hconfigTermSumInt : Integrable
      (fun z => ∑ i : Fin d, (z.2.p i * a z) *
        lineDeriv ℝ φ z (renormTransportConfigurationDirection i)) volume :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hconfigInt i)
  have hrightDecomp :
      ∫ z, a z * GKEK.kineticTransport φ z ∂volume =
        (∫ z, a z * GKEK.dT φ z ∂volume) +
          ∑ i : Fin d, ∫ z, (z.2.p i * a z) *
            lineDeriv ℝ φ z (renormTransportConfigurationDirection i) ∂volume := by
    calc
      _ = ∫ z, a z * GKEK.dT φ z +
          ∑ i : Fin d, (z.2.p i * a z) *
            lineDeriv ℝ φ z (renormTransportConfigurationDirection i) ∂volume := by
            apply integral_congr_ae
            filter_upwards with z
            rw [renormTransportDerivativeFormula]
            have hgrad (i : Fin d) :
                GKEK.gradQ φ z i =
                  lineDeriv ℝ φ z (renormTransportConfigurationDirection i) := by
              rw [renormTransportGradQComponentEqConfigurationPartial,
                renormTransportConfigurationPartialEqLineDeriv φ z
                  (hφ.contDiffAt.of_le (by norm_num)) i]
            simp only [mul_add, Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            rw [hgrad i]
            ring
      _ = (∫ z, a z * GKEK.dT φ z ∂volume) +
          ∫ z, ∑ i : Fin d, (z.2.p i * a z) *
            lineDeriv ℝ φ z (renormTransportConfigurationDirection i) ∂volume :=
              integral_add htimeInt hconfigTermSumInt
      _ = (∫ z, a z * GKEK.dT φ z ∂volume) +
          ∑ i : Fin d, ∫ z, (z.2.p i * a z) *
            lineDeriv ℝ φ z (renormTransportConfigurationDirection i) ∂volume := by
              congr 1
              simpa using (integral_finsetSum (μ := volume) Finset.univ
                (fun i hi => hconfigInt i))
  have htimeIBP := renormTransportTimeIntegrationByParts hV ha hφ hφc hφV
  have hconfigIBP (i : Fin d) :=
    renormTransportConfigurationIntegrationByParts hV ha hφ hφc hφV i
  have hconfigSum :
      (∑ i : Fin d, ∫ z, (z.2.p i * a z) *
        lineDeriv ℝ φ z (renormTransportConfigurationDirection i) ∂volume) =
      -∑ i : Fin d, ∫ z, φ z * (z.2.p i * GKEK.gradQ a z i) ∂volume := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    exact hconfigIBP i
  have hwhole :
      ∫ z, φ z * GKEK.kineticTransport a z ∂volume =
        -∫ z, a z * GKEK.kineticTransport φ z ∂volume := by
    rw [hleftDecomp, hrightDecomp]
    rw [htimeIBP, hconfigSum]
    ring
  have hleftSet :
      (∫ z in V, φ z * GKEK.kineticTransport a z ∂volume) =
        ∫ z, φ z * GKEK.kineticTransport a z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    intro z hz
    have hφz : φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzφ
      exact hz (hφV hzφ)
    simp [hφz]
  have hrightSet :
      (∫ z in V, a z * GKEK.kineticTransport φ z ∂volume) =
        ∫ z, a z * GKEK.kineticTransport φ z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero (s := V)
    intro z hz
    have hTz : GKEK.kineticTransport φ z = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hzT
      exact hz (hφV (hTK hzT))
    simp [hTz]
  calc
    (∫ z in V, φ z * GKEK.kineticTransport a z ∂volume) =
        ∫ z, φ z * GKEK.kineticTransport a z ∂volume := hleftSet
    _ = -∫ z, a z * GKEK.kineticTransport φ z ∂volume := hwhole
    _ = -(∫ z in V, a z * GKEK.kineticTransport φ z ∂volume) := by
          rw [hrightSet]

/-- **The smooth convex limit step in the proof of the renormalization lemma**. The kinetic
transport operator `∂ₜ + p·∇q` is divergence free, so its compactly supported test pairing moves to
the test with a minus sign. -/
theorem kinetic_transport_integral_by_parts_on {d : ℕ}
    {V : Set (ℝ × GKEK.Phase d)} (hV : IsOpen V)
    {a φ : ℝ × GKEK.Phase d → ℝ}
    (ha : ContDiffOn ℝ 1 a V)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφV : tsupport φ ⊆ V) :
    (∫ z in V, φ z * GKEK.kineticTransport a z ∂volume) =
      -(∫ z in V, a z * GKEK.kineticTransport φ z ∂volume) := by
  rcases hφ with ⟨hφ, hφc⟩
  exact renormTransportIntegralByPartsWhole hV ha hφ hφc hφV

end GKEK.Internal.Regularity

end
