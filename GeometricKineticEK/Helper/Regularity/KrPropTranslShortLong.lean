/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemKernel
public import GeometricKineticEK.Helper.Regularity.KrEqK1

/-! # Short and long time estimates for the translation kernels -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace GKEK.Internal.Regularity

private theorem phaseQContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
  change ContDiff ℝ ∞ (Prod.fst ∘
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))
  exact contDiff_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff

private theorem phasePContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
  change ContDiff ℝ ∞ (Prod.snd ∘
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))
  exact contDiff_snd.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff

private theorem phaseMkContDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change ContDiff ℝ ∞ ((WithLp.prodContinuousLinearEquiv 2 ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm ∘ id)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ
    (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff.comp contDiff_id

private theorem retardedKernelContDiffOnPos {d : ℕ} :
    ContDiffOn ℝ ∞ (fun z : ℝ × GKEK.Phase d => retardedKernel z.1 z.2)
      {z | 0 < z.1} := by
  intro z hz
  change 0 < z.1 at hz
  have hz' : z ∈ (Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Ioi (0 : ℝ) := by
    change 0 < z.1
    exact hz
  have hpos : (Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Ioi (0 : ℝ) ∈ 𝓝 z :=
    (isOpen_Ioi.preimage continuous_fst).mem_nhds hz'
  have hlocal : (fun w : ℝ × GKEK.Phase d => retardedKernel w.1 w.2) =ᶠ[𝓝 z]
      fun w => Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖w.2.q - (w.1 / 2) • w.2.p‖ ^ 2 / w.1 ^ 3 +
          ‖w.2.p‖ ^ 2 / (4 * w.1)) ) := by
    filter_upwards [hpos] with w hw
    change 0 < w.1 at hw
    simp [retardedKernel, hw]
  have htime : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.1) z := contDiffAt_fst
  have hq : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.2.q) z :=
    phaseQContDiff.contDiffAt.comp z contDiffAt_snd
  have hp : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.2.p) z :=
    phasePContDiff.contDiffAt.comp z contDiffAt_snd
  let a : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun w => w.2.q - (w.1 / 2) • w.2.p
  have ha : ContDiffAt ℝ ∞ a z := by
    exact hq.sub ((htime.div_const 2).smul hp)
  have hna : ContDiffAt ℝ ∞ (fun w => ‖a w‖ ^ (2 : ℕ)) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z ha
  have hnp : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => ‖w.2.p‖ ^ (2 : ℕ)) z :=
    (contDiff_norm_sq ℝ).contDiffAt.comp z hp
  have hd1 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => w.1 ^ 3) z := by fun_prop
  have hd2 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d => 4 * w.1) z := by fun_prop
  have hterm1 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3) z := by
    have hneq : z.1 ^ 3 ≠ 0 := by positivity
    exact (contDiffAt_const.mul hna).div hd1 hneq
  have hterm2 : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1)) z := by
    have hneq : 4 * z.1 ≠ 0 := by positivity
    exact hnp.div hd2 hneq
  have he : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      -(3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3 + ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1))) z :=
    (hterm1.add hterm2).neg
  have hbase : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) z := by fun_prop (disch := positivity)
  have hcoef : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2)) z := by
    have hneq : 3 / (4 * Real.pi ^ 2 * z.1 ^ 4) ≠ 0 := by positivity
    exact hbase.rpow contDiffAt_const hneq
  have hformula : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
      Real.rpow (3 / (4 * Real.pi ^ 2 * w.1 ^ 4)) ((d : ℝ) / 2) *
        Real.exp (-(3 * ‖w.2.q - (w.1 / 2) • w.2.p‖ ^ 2 / w.1 ^ 3 +
          ‖w.2.p‖ ^ 2 / (4 * w.1)))) z := by
    have he' : ContDiffAt ℝ ∞ (fun w : ℝ × GKEK.Phase d =>
        -(3 * ‖a w‖ ^ (2 : ℕ) / w.1 ^ 3 + ‖w.2.p‖ ^ (2 : ℕ) / (4 * w.1))) z := he
    simpa only [a, pow_two] using hcoef.mul he'.exp
  exact (hformula.congr_of_eventuallyEq hlocal).contDiffWithinAt

private theorem qSliceFDerivContDiffOn {n : ℕ} {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × GKEK.Phase d → F)
    (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f {z | 0 < z.1}) :
    ContDiffOn ℝ (n : ℕ∞ω)
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk x z.2.p)) z.2.q)
      {z | 0 < z.1} := by
  let qFamily : (ℝ × GKEK.Pos d) → GKEK.Pos d → F :=
    fun u q => f (u.1, GKEK.Phase.mk q u.2)
  let paramSet : Set (ℝ × GKEK.Pos d) := {u | 0 < u.1}
  let phaseSet : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  let derivSet : Set ((ℝ × GKEK.Pos d) × GKEK.Pos d) := paramSet ×ˢ univ
  let paramMap : ((ℝ × GKEK.Pos d) × GKEK.Pos d) → ℝ × GKEK.Phase d :=
    fun x => (x.1.1, GKEK.Phase.mk x.2 x.1.2)
  have hparamMap : ContDiff ℝ ∞ paramMap := by
    have hqp : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => (x.2, x.1.2)) := by fun_prop
    have hphase : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => GKEK.Phase.mk x.2 x.1.2) :=
      phaseMkContDiff.comp hqp
    have htime : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => x.1.1) := by fun_prop
    exact htime.prodMk hphase
  have hmap : MapsTo paramMap derivSet phaseSet := by
    intro x hx
    simp only [derivSet, paramSet, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hx
    change 0 < (paramMap x).1
    exact hx
  have hparamMap' : ContDiff ℝ ((n : ℕ∞ω) + 1) paramMap := hparamMap.of_le (by simp)
  have hfamily : ContDiffOn ℝ ((n : ℕ∞ω) + 1) qFamily.uncurry derivSet := by
    have hcomp := hf.comp hparamMap'.contDiffOn hmap
    exact hcomp
  have hpartial := ContDiffOn.fderiv_right (s := paramSet) (u := univ)
    isOpen_univ (n := (n : ℕ∞ω)) hfamily
  let reparam : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Pos d) × GKEK.Pos d :=
    fun z => ((z.1, z.2.p), z.2.q)
  have hreparam : ContDiff ℝ ∞ reparam := by
    have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := contDiff_fst
    have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
      phasePContDiff.comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
      phaseQContDiff.comp contDiff_snd
    exact (ht.prodMk hp).prodMk hq
  have hReparam : MapsTo reparam phaseSet derivSet := by
    intro z hz
    simp only [derivSet, paramSet, reparam, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_univ, and_true]
    exact hz
  have hreparam' : ContDiff ℝ (n : ℕ∞ω) reparam := hreparam.of_le (by simp)
  have hresult := hpartial.comp hreparam'.contDiffOn hReparam
  change ContDiffOn ℝ (n : ℕ∞ω)
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk x z.2.p)) z.2.q)
      {z | 0 < z.1} at hresult
  exact hresult

private theorem pSliceFDerivContDiffOn {n : ℕ} {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × GKEK.Phase d → F)
    (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f {z | 0 < z.1}) :
    ContDiffOn ℝ (n : ℕ∞ω)
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q x)) z.2.p)
      {z | 0 < z.1} := by
  let pFamily : (ℝ × GKEK.Pos d) → GKEK.Pos d → F :=
    fun u p => f (u.1, GKEK.Phase.mk u.2 p)
  let paramSet : Set (ℝ × GKEK.Pos d) := {u | 0 < u.1}
  let phaseSet : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  let derivSet : Set ((ℝ × GKEK.Pos d) × GKEK.Pos d) := paramSet ×ˢ univ
  let paramMap : ((ℝ × GKEK.Pos d) × GKEK.Pos d) → ℝ × GKEK.Phase d :=
    fun x => (x.1.1, GKEK.Phase.mk x.1.2 x.2)
  have hparamMap : ContDiff ℝ ∞ paramMap := by
    have hqp : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => (x.1.2, x.2)) := by fun_prop
    have hphase : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => GKEK.Phase.mk x.1.2 x.2) :=
      phaseMkContDiff.comp hqp
    have htime : ContDiff ℝ ∞
        (fun x : (ℝ × GKEK.Pos d) × GKEK.Pos d => x.1.1) := by fun_prop
    exact htime.prodMk hphase
  have hmap : MapsTo paramMap derivSet phaseSet := by
    intro x hx
    simp only [derivSet, paramSet, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hx
    change 0 < (paramMap x).1
    exact hx
  have hparamMap' : ContDiff ℝ ((n : ℕ∞ω) + 1) paramMap := hparamMap.of_le (by simp)
  have hfamily : ContDiffOn ℝ ((n : ℕ∞ω) + 1) pFamily.uncurry derivSet := by
    exact hf.comp hparamMap'.contDiffOn hmap
  have hpartial := ContDiffOn.fderiv_right (s := paramSet) (u := univ)
    isOpen_univ (n := (n : ℕ∞ω)) hfamily
  let reparam : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Pos d) × GKEK.Pos d :=
    fun z => ((z.1, z.2.q), z.2.p)
  have hreparam : ContDiff ℝ ∞ reparam := by
    have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := contDiff_fst
    have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
      phasePContDiff.comp contDiff_snd
    have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) :=
      phaseQContDiff.comp contDiff_snd
    exact (ht.prodMk hq).prodMk hp
  have hReparam : MapsTo reparam phaseSet derivSet := by
    intro z hz
    simp only [derivSet, paramSet, reparam, Set.mem_prod, Set.mem_ofPred_eq,
      Set.mem_univ, and_true]
    exact hz
  have hreparam' : ContDiff ℝ (n : ℕ∞ω) reparam := hreparam.of_le (by simp)
  have hresult := hpartial.comp hreparam'.contDiffOn hReparam
  change ContDiffOn ℝ (n : ℕ∞ω)
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q x)) z.2.p)
      {z | 0 < z.1} at hresult
  exact hresult

private theorem gradQContDiffOnPos {n : ℕ} {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f {z | 0 < z.1}) :
    ContDiffOn ℝ (n : ℕ∞ω) (fun z => GKEK.gradQ f z) {z | 0 < z.1} := by
  have hderiv := qSliceFDerivContDiffOn (n := n) f hf
  have hRiesz : ContDiff ℝ n
      (fun L : GKEK.Pos d →L[ℝ] ℝ =>
        (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm L) :=
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.contDiff.of_le le_top
  have hmap : MapsTo
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk x z.2.p)) z.2.q)
      {z | 0 < z.1} univ := by
    intro z hz
    exact Set.mem_univ _
  change ContDiffOn ℝ (n : ℕ∞ω)
    (fun z : ℝ × GKEK.Phase d => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk x z.2.p)) z.2.q))
    {z | 0 < z.1}
  exact hRiesz.contDiffOn.comp hderiv hmap

private theorem gradPContDiffOnPos {n : ℕ} {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiffOn ℝ ((n : ℕ∞ω) + 1) f {z | 0 < z.1}) :
    ContDiffOn ℝ (n : ℕ∞ω) (fun z => GKEK.gradP f z) {z | 0 < z.1} := by
  have hderiv := pSliceFDerivContDiffOn (n := n) f hf
  have hRiesz : ContDiff ℝ n
      (fun L : GKEK.Pos d →L[ℝ] ℝ =>
        (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm L) :=
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.contDiff.of_le le_top
  have hmap : MapsTo
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q x)) z.2.p)
      {z | 0 < z.1} univ := by
    intro z hz
    exact Set.mem_univ _
  change ContDiffOn ℝ (n : ℕ∞ω)
    (fun z : ℝ × GKEK.Phase d => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ (fun x : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q x)) z.2.p))
    {z | 0 < z.1}
  exact hRiesz.contDiffOn.comp hderiv hmap

private theorem kernelK1ContDiffOnPos {d : ℕ} :
    ContDiffOn ℝ 1
      (fun z : ℝ × GKEK.Phase d =>
        z.1 • GKEK.gradQ (fun w => retardedKernel w.1 w.2) z +
          GKEK.gradP (fun w => retardedKernel w.1 w.2) z)
      {z | 0 < z.1} := by
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  have hG : ContDiffOn ℝ ∞ G {z | 0 < z.1} := retardedKernelContDiffOnPos
  have hG2 : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) G {z | 0 < z.1} :=
    hG.of_le (by simp)
  have hq := gradQContDiffOnPos (n := 1) G hG2
  have hp := gradPContDiffOnPos (n := 1) G hG2
  have ht : ContDiffOn ℝ 1 (fun z : ℝ × GKEK.Phase d => z.1) {z | 0 < z.1} :=
    contDiff_fst.contDiffOn.of_le le_top
  have h := (ht.smul hq).add hp
  change ContDiffOn ℝ 1
    (fun z => z.1 • GKEK.gradQ (fun w => retardedKernel w.1 w.2) z +
      GKEK.gradP (fun w => retardedKernel w.1 w.2) z) {z | 0 < z.1} at h
  exact h

private theorem aestronglyMeasurablePositiveBand {d : ℕ}
    (T : Set ℝ) (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContinuousOn f {z | 0 < z.1})
    (hT : ∀ t ∈ T, 0 < t) :
    AEStronglyMeasurable f ((volume.restrict T).prod volume) := by
  let phasePos : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hmeas : MeasurableSet phasePos := by measurability
  have hcont : AEStronglyMeasurable f
      ((volume : Measure (ℝ × GKEK.Phase d)).restrict phasePos) :=
    hf.aestronglyMeasurable (μ := volume) hmeas
  have hsubset : T ×ˢ univ ⊆ phasePos := by
    intro z hz
    rcases mem_prod.mp hz with ⟨ht, _⟩
    exact hT z.1 ht
  have h := hcont.mono_set hsubset
  rw [Measure.volume_eq_prod] at h
  rw [← Measure.restrict_prod_eq_prod_univ T] at h
  exact h

private theorem integral_product_band_bound {d : ℕ}
    (T : Set ℝ) (f : ℝ × GKEK.Phase d → ℝ) (g : ℝ → ℝ)
    (hf : AEStronglyMeasurable f ((volume.restrict T).prod volume))
    (hsec : ∀ᵐ t ∂volume.restrict T, Integrable (fun x : GKEK.Phase d => f (t, x)) volume)
    (hbound : ∀ᵐ t ∂volume.restrict T,
      (∫ x : GKEK.Phase d, ‖f (t, x)‖ ∂volume) ≤ g t)
    (hg : Integrable g (volume.restrict T)) (hpos : ∀ z, 0 ≤ f z) :
    IntegrableOn f (T ×ˢ univ) (volume.prod volume) ∧
      (∫ z in T ×ˢ univ, f z ∂(volume.prod volume)) ≤ ∫ t in T, g t ∂volume := by
  let u : ℝ → ℝ := fun t => ∫ x : GKEK.Phase d, ‖f (t, x)‖ ∂volume
  have hu_nonneg (t : ℝ) : 0 ≤ u t := integral_nonneg (fun _ => norm_nonneg _)
  have hu_meas : AEStronglyMeasurable u (volume.restrict T) := by
    exact hf.norm.integral_prod_right'
  have hu_int : Integrable u (volume.restrict T) := by
    apply hg.mono' hu_meas
    filter_upwards [hbound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg t)]
    exact ht
  have hint : Integrable f ((volume.restrict T).prod volume) :=
    (integrable_prod_iff hf).2 ⟨hsec, by simpa [u] using hu_int⟩
  have hset : IntegrableOn f (T ×ˢ univ) (volume.prod volume) := by
    change Integrable f ((volume.prod volume).restrict (T ×ˢ univ))
    rw [← Measure.restrict_prod_eq_prod_univ T]
    exact hint
  refine ⟨hset, ?_⟩
  rw [← Measure.restrict_prod_eq_prod_univ T, integral_prod f hint]
  apply integral_mono_ae hint.integral_prod_left hg
  filter_upwards [hbound] with t ht
  have heq : (fun x : GKEK.Phase d => f (t, x)) =ᵐ[volume]
      fun x => ‖f (t, x)‖ := by
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos (t, x))]
  calc
    (∫ x : GKEK.Phase d, f (t, x) ∂volume) =
        ∫ x : GKEK.Phase d, ‖f (t, x)‖ ∂volume := integral_congr_ae heq
    _ ≤ g t := ht

private theorem rpow_neg_half_integrableOn_Ioc (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioc 0 b) volume := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)

private theorem integral_rpow_neg_half_Ioc (b : ℝ) (hb : 0 < b) :
    (∫ t in Ioc 0 b, t ^ (-(1 / 2 : ℝ))) = 2 * Real.sqrt b := by
  rw [← intervalIntegral.integral_of_le hb.le]
  rw [integral_rpow (a := 0) (b := b) (r := -(1 / 2 : ℝ)) (Or.inl (by norm_num))]
  rw [show -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by ring]
  simp [Real.sqrt_eq_rpow]
  ring

private theorem rpow_neg_three_half_integrableOn_Icc (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Icc a b) volume := by
  apply (continuousOn_id.rpow_const ?_).integrableOn_Icc
  intro t ht
  exact Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1))

private theorem rpow_neg_two_integrableOn_Icc (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Icc a b) volume := by
  apply (continuousOn_id.rpow_const ?_).integrableOn_Icc
  intro t ht
  exact Or.inl (ne_of_gt (lt_of_lt_of_le ha ht.1))

private theorem eLpNorm_one_toReal_eq_integral_norm {α F : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → F) (hf : MemLp f 1 μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, ‖f x‖ ∂μ := by
  have h := MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm
    (p := (1 : ENNReal)) (f := f) (μ := μ)
    (by norm_num) (by norm_num) hf
  have h' : eLpNorm f 1 μ = ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) := by
    simpa using h
  rw [h', ENNReal.toReal_ofReal]
  exact integral_nonneg (fun _ => norm_nonneg _)

/-- Short and long kernel bounds (the short long step in the proof of the whole-space translation
estimate). -/
theorem translationKernelShortLong {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (τ₀ ε : ℝ) (_hτ₀ : 1 ≤ τ₀) (_hε : 0 < ε)
        (_hε1 : ε ≤ 1),
      let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
      let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
        z.1 • GKEK.gradQ G z + GKEK.gradP G z
      let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
        fderiv ℝ (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
      let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
        fderiv ℝ (fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
      let Ishort : Set (ℝ × GKEK.Phase d) :=
        {z | 0 < z.1 ∧ z.1 ≤ min (2 * ε) τ₀}
      let Ilong : Set (ℝ × GKEK.Phase d) := {z | ε ≤ z.1 ∧ z.1 ≤ τ₀}
      IntegrableOn |G| Ishort volume ∧
      IntegrableOn (fun z => ‖k₁ z‖) Ishort volume ∧
      IntegrableOn (fun z => ‖dXG z‖) Ilong volume ∧
      IntegrableOn (fun z => ‖dXk₁ z‖) Ilong volume ∧
      (∫ z in Ishort, |G z| ∂volume ≤ 2 * ε) ∧
      (∫ z in Ishort, ‖k₁ z‖ ∂volume ≤ C * Real.sqrt ε) ∧
      (∫ z in Ilong, ‖dXG z‖ ∂volume ≤ C * Real.rpow ε (-(1 / 2 : ℝ))) ∧
      (∫ z in Ilong, ‖dXk₁ z‖ ∂volume ≤ C * ε⁻¹) := by
  obtain ⟨Cx, hCx, hkernel⟩ := derivativeKernelBounds (d := d)
  obtain ⟨Cq, hCqpos, hkernelq⟩ := hkernel 1 (by norm_num)
  let C : ℝ := 4 * Cq + 2 * Cx + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro τ₀ ε _hτ₀ _hε _hε1
  let hτ₀ := _hτ₀
  let hε := _hε
  let hε1 := _hε1
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => G (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => k₁ (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let b : ℝ := min (2 * ε) τ₀
  let Tshort : Set ℝ := Ioc 0 b
  let Tlong : Set ℝ := Icc ε τ₀
  let Ishort : Set (ℝ × GKEK.Phase d) :=
    {z | 0 < z.1 ∧ z.1 ≤ min (2 * ε) τ₀}
  let Ilong : Set (ℝ × GKEK.Phase d) := {z | ε ≤ z.1 ∧ z.1 ≤ τ₀}
  have hb : 0 < b := by
    dsimp [b]
    exact lt_min (mul_pos (by norm_num) hε) (lt_of_lt_of_le zero_lt_one hτ₀)
  have hετ : ε ≤ τ₀ := le_trans hε1 hτ₀
  have hIshort : Ishort = Tshort ×ˢ univ := by
    ext z
    simp [Ishort, Tshort, b, Set.mem_prod, Set.mem_Ioc]
  have hIlong : Ilong = Tlong ×ˢ univ := by
    ext z
    simp [Ilong, Tlong, Set.mem_prod, Set.mem_Icc]
  have hGsmooth : ContDiffOn ℝ ∞ G {z | 0 < z.1} := by
    simpa [G] using retardedKernelContDiffOnPos (d := d)
  have hGone : ContDiffOn ℝ 1 G {z | 0 < z.1} := hGsmooth.of_le (by norm_num)
  have hkone : ContDiffOn ℝ 1 k₁ {z | 0 < z.1} := by
    simpa [G, k₁] using kernelK1ContDiffOnPos (d := d)
  have hdGcont : ContinuousOn (fun z => dXG z) {z | 0 < z.1} := by
    have h := (qSliceFDerivContDiffOn (n := 0) G hGone).continuousOn
    simpa [dXG] using h
  have hdkcont : ContinuousOn (fun z => dXk₁ z) {z | 0 < z.1} := by
    have h := (qSliceFDerivContDiffOn (n := 0) k₁ hkone).continuousOn
    simpa [dXk₁] using h
  have hGabsmeas : AEStronglyMeasurable (fun z => |G z|)
      ((volume.restrict Tshort).prod volume) :=
    aestronglyMeasurablePositiveBand Tshort (fun z => |G z|)
      hGsmooth.continuousOn.abs (by intro t ht; exact ht.1)
  have hkmeas : AEStronglyMeasurable (fun z => ‖k₁ z‖)
      ((volume.restrict Tshort).prod volume) :=
    aestronglyMeasurablePositiveBand Tshort (fun z => ‖k₁ z‖)
      hkone.continuousOn.norm (by intro t ht; exact ht.1)
  have hdGmeas : AEStronglyMeasurable (fun z => ‖dXG z‖)
      ((volume.restrict Tlong).prod volume) :=
    aestronglyMeasurablePositiveBand Tlong (fun z => ‖dXG z‖)
      hdGcont.norm (by intro t ht; exact lt_of_lt_of_le hε ht.1)
  have hdkmeas : AEStronglyMeasurable (fun z => ‖dXk₁ z‖)
      ((volume.restrict Tlong).prod volume) :=
    aestronglyMeasurablePositiveBand Tlong (fun z => ‖dXk₁ z‖)
      hdkcont.norm (by intro t ht; exact lt_of_lt_of_le hε ht.1)
  have hGslice (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : GKEK.Phase d => |G (t, x)|) volume ∧
        ∫ x : GKEK.Phase d, |G (t, x)| ∂volume = 1 := by
    have hmass : ∫ x : GKEK.Phase d, G (t, x) ∂volume = 1 := by
      simpa [G] using kernelMassOne (d := d) (t := t) ht
    have hpositive : ∀ x : GKEK.Phase d, 0 < G (t, x) := by
      simpa [G] using (kernelPos (d := d) (t := t) ht).1
    have hInt : Integrable (fun x : GKEK.Phase d => G (t, x)) volume := by
      apply Integrable.of_integral_ne_zero
      rw [hmass]
      norm_num
    refine ⟨?_, ?_⟩
    · simpa [Real.norm_eq_abs] using hInt.norm
    · calc
        (∫ x : GKEK.Phase d, |G (t, x)| ∂volume) =
            ∫ x : GKEK.Phase d, G (t, x) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          rw [abs_of_pos (hpositive x)]
        _ = 1 := hmass
  have hkslice (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : GKEK.Phase d => ‖k₁ (t, x)‖) volume ∧
        (∫ x : GKEK.Phase d, ‖k₁ (t, x)‖ ∂volume) ≤
          Cq * Real.rpow t (-(1 / 2 : ℝ)) := by
    rcases hkernelq t ht with
      ⟨hfinite, hbound, _, _, _, _, _⟩
    let f : GKEK.Phase d → GKEK.Pos d := fun x => k₁ (t, x)
    have hf : MemLp f 1 volume := by
      apply memLp_iff.mpr
      simpa [f] using hfinite
    have hInt : Integrable f volume := memLp_one_iff_integrable.mp hf
    refine ⟨?_, ?_⟩
    · simpa [f, Real.norm_eq_abs] using hInt.norm
    · calc
        (∫ x : GKEK.Phase d, ‖k₁ (t, x)‖ ∂volume) =
            (eLpNorm f 1 volume).toReal := by
          symm
          exact eLpNorm_one_toReal_eq_integral_norm f hf
        _ ≤ Cq * Real.rpow t (-(1 / 2 : ℝ)) := by
          simpa [f, G, k₁, div_one, mul_zero, add_zero] using hbound
  have hdGslice (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : GKEK.Phase d => ‖dXG (t, x)‖) volume ∧
        (∫ x : GKEK.Phase d, ‖dXG (t, x)‖ ∂volume) ≤
          Cx * Real.rpow t (-(3 / 2 : ℝ)) := by
    rcases hkernelq t ht with
      ⟨_, _, _, _, hfinite, hbound, _⟩
    let f : GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun x => dXG (t, x)
    have hf : MemLp f 1 volume := by
      apply memLp_iff.mpr
      simpa [f, dXG, G] using hfinite
    have hInt : Integrable f volume := memLp_one_iff_integrable.mp hf
    refine ⟨?_, ?_⟩
    · simpa [f, Real.norm_eq_abs] using hInt.norm
    · calc
        (∫ x : GKEK.Phase d, ‖dXG (t, x)‖ ∂volume) =
            (eLpNorm f 1 volume).toReal := by
          symm
          exact eLpNorm_one_toReal_eq_integral_norm f hf
        _ ≤ Cx * Real.rpow t (-(3 / 2 : ℝ)) := by
          simpa [f, dXG, G] using hbound
  have hdkSlice (t : ℝ) (ht : 0 < t) :
      Integrable (fun x : GKEK.Phase d => ‖dXk₁ (t, x)‖) volume ∧
        (∫ x : GKEK.Phase d, ‖dXk₁ (t, x)‖ ∂volume) ≤
          Cx * Real.rpow t (-2 : ℝ) := by
    rcases hkernelq t ht with
      ⟨_, _, hfinite, hbound, _, _, _⟩
    let f : GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun x => dXk₁ (t, x)
    have hf : MemLp f 1 volume := by
      apply memLp_iff.mpr
      simpa [f, dXk₁, k₁, G] using hfinite
    have hInt : Integrable f volume := memLp_one_iff_integrable.mp hf
    refine ⟨?_, ?_⟩
    · simpa [f, Real.norm_eq_abs] using hInt.norm
    · calc
        (∫ x : GKEK.Phase d, ‖dXk₁ (t, x)‖ ∂volume) =
            (eLpNorm f 1 volume).toReal := by
          symm
          exact eLpNorm_one_toReal_eq_integral_norm f hf
        _ ≤ Cx * Real.rpow t (-2 : ℝ) := by
          simpa [f, dXk₁, k₁, G] using hbound
  let gG : ℝ → ℝ := fun _ => 1
  let gk : ℝ → ℝ := fun t => Cq * t ^ (-(1 / 2 : ℝ))
  let gdG : ℝ → ℝ := fun t => Cx * t ^ (-(3 / 2 : ℝ))
  let gdk : ℝ → ℝ := fun t => Cx * t ^ (-2 : ℝ)
  have hgG : Integrable gG (volume.restrict Tshort) := by
    change IntegrableOn gG Tshort volume
    have hIcc : IntegrableOn gG (Icc 0 b) volume := by
      exact (continuousOn_const :
        ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 b)).integrableOn_Icc
    apply hIcc.mono_set
    intro t ht
    exact ⟨le_of_lt ht.1, ht.2⟩
  have hgk : Integrable gk (volume.restrict Tshort) := by
    simpa [gk, Tshort] using
      (rpow_neg_half_integrableOn_Ioc b hb).const_mul Cq
  have hgdG : Integrable gdG (volume.restrict Tlong) := by
    simpa [gdG, Tlong] using
      (rpow_neg_three_half_integrableOn_Icc ε τ₀ hε).const_mul Cx
  have hgdk : Integrable gdk (volume.restrict Tlong) := by
    simpa [gdk, Tlong] using
      (rpow_neg_two_integrableOn_Icc ε τ₀ hε).const_mul Cx
  have hGprod := integral_product_band_bound Tshort (fun z => |G z|) gG hGabsmeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hGslice t ht.1).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa [gG, Real.norm_eq_abs] using (hGslice t ht.1).2.le)
    hgG (by intro z; exact abs_nonneg _)
  have hkprod := integral_product_band_bound Tshort (fun z => ‖k₁ z‖) gk hkmeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (hkslice t ht.1).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simpa [gk, Real.rpow_eq_pow, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using (hkslice t ht.1).2)
    hgk (by intro z; exact norm_nonneg _)
  have hdGprod := integral_product_band_bound Tlong (fun z => ‖dXG z‖) gdG hdGmeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hdGslice t (lt_of_lt_of_le hε ht.1)).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [gdG, Real.rpow_eq_pow, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using
        (hdGslice t (lt_of_lt_of_le hε ht.1)).2)
    hgdG (by intro z; exact norm_nonneg _)
  have hdkprod := integral_product_band_bound Tlong (fun z => ‖dXk₁ z‖) gdk hdkmeas
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hdkSlice t (lt_of_lt_of_le hε ht.1)).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa [gdk, Real.rpow_eq_pow, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] using
        (hdkSlice t (lt_of_lt_of_le hε ht.1)).2)
    hgdk (by intro z; exact norm_nonneg _)
  have hGintegrable : IntegrableOn |G| Ishort volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIshort]
    exact hGprod.1
  have hkintegrable : IntegrableOn (fun z => ‖k₁ z‖) Ishort volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIshort]
    exact hkprod.1
  have hdGintegrable : IntegrableOn (fun z => ‖dXG z‖) Ilong volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIlong]
    exact hdGprod.1
  have hdkIntegrable : IntegrableOn (fun z => ‖dXk₁ z‖) Ilong volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIlong]
    exact hdkprod.1
  have hGmass : (∫ z in Ishort, |G z| ∂volume) ≤ 2 * ε := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIshort]
    calc
      (∫ z in Tshort ×ˢ univ, |G z| ∂(volume.prod volume)) ≤
          ∫ t in Tshort, gG t ∂volume := hGprod.2
      _ = b := by simp [gG, Tshort, hb.le]
      _ ≤ 2 * ε := by dsimp [b]; exact min_le_left _ _
  have hkmass : (∫ z in Ishort, ‖k₁ z‖ ∂volume) ≤ C * Real.sqrt ε := by
    have htime : (∫ t in Tshort, gk t ∂volume) = Cq * (2 * Real.sqrt b) := by
      simp only [gk, Tshort]
      rw [integral_const_mul, integral_rpow_neg_half_Ioc b hb]
    have hsqrtb : Real.sqrt b ≤ 2 * Real.sqrt ε := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · calc
          b ≤ 2 * ε := by dsimp [b]; exact min_le_left _ _
          _ ≤ 4 * ε := by nlinarith [hε.le]
          _ = (2 * Real.sqrt ε) ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]; ring
    have hCqBound : 4 * Cq ≤ C := by dsimp [C]; nlinarith [hCqpos.le]
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIshort]
    calc
      (∫ z in Tshort ×ˢ univ, ‖k₁ z‖ ∂(volume.prod volume)) ≤
          ∫ t in Tshort, gk t ∂volume := hkprod.2
      _ = Cq * (2 * Real.sqrt b) := htime
      _ ≤ 4 * Cq * Real.sqrt ε := by
        have hs : 2 * Real.sqrt b ≤ 4 * Real.sqrt ε := by nlinarith [hsqrtb]
        calc
          Cq * (2 * Real.sqrt b) ≤ Cq * (4 * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left hs hCqpos.le
          _ = 4 * Cq * Real.sqrt ε := by ring
      _ ≤ C * Real.sqrt ε := mul_le_mul_of_nonneg_right hCqBound (Real.sqrt_nonneg ε)
  have htailG : IntegrableOn gdG (Ioi ε) volume := by
    change Integrable gdG (volume.restrict (Ioi ε))
    have hpow := integrableOn_Ioi_rpow_of_lt
      (a := (-(3 / 2 : ℝ))) (by norm_num) hε
    simpa [gdG] using hpow.const_mul Cx
  have htailk : IntegrableOn gdk (Ioi ε) volume := by
    change Integrable gdk (volume.restrict (Ioi ε))
    have hpow := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hε
    simpa [gdk] using hpow.const_mul Cx
  have htimeG : (∫ t in Tlong, gdG t ∂volume) ≤
      2 * Cx * Real.rpow ε (-(1 / 2 : ℝ)) := by
    calc
      (∫ t in Tlong, gdG t ∂volume) ≤ ∫ t in Ioi ε, gdG t ∂volume := by
        rw [integral_Icc_eq_integral_Ioc]
        apply setIntegral_mono_set htailG
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg hCx.le (Real.rpow_nonneg (le_of_lt (lt_trans hε ht)) _))
          (Filter.Eventually.of_forall (fun t => fun ht : t ∈ Ioc ε τ₀ => ht.1))
      _ = 2 * Cx * Real.rpow ε (-(1 / 2 : ℝ)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt
          (a := (-(3 / 2 : ℝ))) (by norm_num) hε]
        rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by ring]
        rw [← Real.rpow_eq_pow ε (-(1 / 2 : ℝ))]
        ring
  have htimek : (∫ t in Tlong, gdk t ∂volume) ≤ Cx * ε⁻¹ := by
    calc
      (∫ t in Tlong, gdk t ∂volume) ≤ ∫ t in Ioi ε, gdk t ∂volume := by
        rw [integral_Icc_eq_integral_Ioc]
        apply setIntegral_mono_set htailk
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact mul_nonneg hCx.le (Real.rpow_nonneg (le_of_lt (lt_trans hε ht)) _))
          (Filter.Eventually.of_forall (fun t => fun ht : t ∈ Ioc ε τ₀ => ht.1))
      _ = Cx * ε⁻¹ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hε]
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg hε.le 1]
        simp
  have hdGmass : (∫ z in Ilong, ‖dXG z‖ ∂volume) ≤
      C * Real.rpow ε (-(1 / 2 : ℝ)) := by
    have hC : 2 * Cx ≤ C := by dsimp [C]; nlinarith [hCqpos.le]
    have hpowpos : 0 < Real.rpow ε (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hε _
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIlong]
    calc
      (∫ z in Tlong ×ˢ univ, ‖dXG z‖ ∂(volume.prod volume)) ≤
          ∫ t in Tlong, gdG t ∂volume := hdGprod.2
      _ ≤ 2 * Cx * Real.rpow ε (-(1 / 2 : ℝ)) := htimeG
      _ ≤ C * Real.rpow ε (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hC hpowpos.le
  have hdkmass : (∫ z in Ilong, ‖dXk₁ z‖ ∂volume) ≤ C * ε⁻¹ := by
    have hC : Cx ≤ C := by dsimp [C]; nlinarith [hCqpos.le]
    have hεinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d), hIlong]
    calc
      (∫ z in Tlong ×ˢ univ, ‖dXk₁ z‖ ∂(volume.prod volume)) ≤
          ∫ t in Tlong, gdk t ∂volume := hdkprod.2
      _ ≤ Cx * ε⁻¹ := htimek
      _ ≤ C * ε⁻¹ := mul_le_mul_of_nonneg_right hC hεinv
  dsimp only [G, k₁, dXG, dXk₁, Ishort, Ilong]
  exact ⟨hGintegrable, hkintegrable, hdGintegrable, hdkIntegrable,
    hGmass, hkmass, hdGmass, hdkmass⟩

end GKEK.Internal.Regularity

end
