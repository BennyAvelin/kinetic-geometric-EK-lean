/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.SpatialMultiplier
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.WeakDivergence

/-!
# Affine momentum drift in the thermal weak equation
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

set_option linter.style.haveILetI false

private theorem thermalAffineDrift_inner_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α}
    {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r] (f g : α → E)
    (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => inner ℝ (f x) (g x)) r μ := by
  have hnorm : MemLp (fun x => ‖f x‖ * ‖g x‖) r μ := hf.norm.mul hg.norm
  apply hnorm.of_le (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  filter_upwards with x
  simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    using abs_real_inner_le_norm (f x) (g x)

private theorem thermalAffineDrift_integrableOn_of_memLp_on_support
    {d : ℕ} (O K : Set (ℝ × GKEK.Phase d)) (_hK : IsCompact K)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : MemLp f 1 (volume.restrict K))
    (hsupport : Function.support f ⊆ K) : IntegrableOn f O volume := by
  have hKint : Integrable f (volume.restrict K) := memLp_one_iff_integrable.mp hf
  have hglobal : Integrable f volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hKint
  exact hglobal.integrableOn

private theorem thermalAffineDrift_momentumField {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    let F : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • z.2.p
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport φ := by
  classical
  let F : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • z.2.p
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp contDiff_snd
  have hFsmooth : ContDiff ℝ ∞ F := by
    exact hφ.1.smul hp
  have hFsupport : Function.support F ⊆ tsupport φ := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [F, hzero]
  have hFcompact : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact hφ.2.isCompact hFsupport
  have hFtsupport : tsupport F ⊆ tsupport φ :=
    closure_minimal hFsupport (isClosed_tsupport (f := φ))
  exact ⟨hFsmooth, hFcompact, hFtsupport⟩

private theorem thermalAffineDrift_partial_momentumField {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial (fun y => (φ y • y.2.p) i) i z =
      GKEK.gradP φ z i * z.2.p i + φ z := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let e : GKEK.Pos d → ℝ := fun p => p i
  have hslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hp
  have hf : DifferentiableAt ℝ f z.2.p :=
    (hφ.comp hslice).differentiable (by norm_num) z.2.p
  have he : DifferentiableAt ℝ e z.2.p := by fun_prop
  have hgrad : fderiv ℝ f z.2.p (EuclideanSpace.single i 1) = GKEK.gradP φ z i := by
    calc
      fderiv ℝ f z.2.p (EuclideanSpace.single i 1) =
          inner ℝ (gradient f z.2.p) (EuclideanSpace.single i 1) :=
        (inner_gradient_left (f := f) (x := z.2.p)
          (y := EuclideanSpace.single i (1 : ℝ))).symm
      _ = gradient f z.2.p i := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = GKEK.gradP φ z i := rfl
  have hcoord : fderiv ℝ e z.2.p (EuclideanSpace.single i 1) = 1 := by
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hde : fderiv ℝ e z.2.p = L := by
      have heq : e = L := by
        funext p
        simp [e, L, EuclideanSpace.proj, PiLp.proj_apply]
      rw [heq, L.hasFDerivAt.fderiv]
    rw [hde]
    simp [L, EuclideanSpace.proj, PiLp.proj_apply]
  have hprod := fderiv_mul hf he
  rw [GKEK.spacetimeMomentumPartial]
  change (fderiv ℝ (f * e) z.2.p)
    (EuclideanSpace.single i 1) = _
  rw [hprod]
  simp only [add_apply, smul_apply, hcoord, hgrad]
  simp only [f, e]
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext <;>
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
        WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
  rw [hphase]
  ring_nf

private theorem thermalAffineDrift_divergence_formula {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    (∑ i : Fin d, GKEK.spacetimeMomentumPartial
      (fun y => (φ y • y.2.p) i) i z) =
      inner ℝ z.2.p (GKEK.gradP φ z) + (d : ℝ) * φ z := by
  calc
    _ = ∑ i : Fin d, (GKEK.gradP φ z i * z.2.p i + φ z) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact thermalAffineDrift_partial_momentumField φ hφ z i
    _ = inner ℝ z.2.p (GKEK.gradP φ z) + (d : ℝ) * φ z := by
      simp [Finset.sum_add_distrib, PiLp.inner_apply, mul_comm]

private theorem thermalAffineDrift_integrability {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (a : ℝ × GKEK.Pos d → GKEK.Pos d) (ha : Measurable a)
    (ha_bound : GKEK.LocallyEssentiallyBoundedOn volume O
      (fun z => ‖a (z.1, z.2.q)‖))
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφO : tsupport φ ⊆ O) :
    IntegrableOn (fun z => u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z)) O volume ∧
    IntegrableOn (fun z => u z *
      (inner ℝ z.2.p (GKEK.gradP φ z) + (d : ℝ) * φ z)) O volume ∧
    IntegrableOn (fun z => inner ℝ (a (z.1, z.2.q)) (G z) * φ z) O volume ∧
    IntegrableOn (fun z => inner ℝ z.2.p (G z) * φ z) O volume := by
  classical
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let μK : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  let F : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • z.2.p
  let C : ℝ × GKEK.Phase d → ℝ := fun z =>
    inner ℝ z.2.p (GKEK.gradP φ z) + (d : ℝ) * φ z
  have hKcompact : IsCompact K := hφ.2.isCompact
  have hKO : K ⊆ O := hφO
  have huK : MemLp u 2 μK := hweak.2.2.1 K hKcompact hKO
  have hGK : MemLp G 2 μK := hweak.2.2.2.1 K hKcompact hKO
  letI instThermalAffineDriftFiniteSupport : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hKcompact.measure_lt_top
  have hphiGlobal : MemLp φ ∞ volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2
  have hphiK : MemLp φ ∞ μK := hphiGlobal.restrict K
  rcases thermal_test_derivatives φ hφ.1 with ⟨_, _, hgrad, _⟩
  have hgradCompact : HasCompactSupport (GKEK.gradP φ) :=
    HasCompactSupport.of_support_subset_isCompact hKcompact
      ((subset_tsupport _).trans hgrad.2)
  have hgradGlobal : MemLp (GKEK.gradP φ) ∞ volume :=
    hgrad.1.continuous.memLp_of_hasCompactSupport hgradCompact
  have hgradK : MemLp (GKEK.gradP φ) ∞ μK := hgradGlobal.restrict K
  have hqContinuous : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
    fun_prop
  have hbaseMeas : Measurable (fun z : ℝ × GKEK.Phase d => (z.1, z.2.q)) :=
    (continuous_fst.prodMk (hqContinuous.comp continuous_snd)).measurable
  have haMeas : Measurable (fun z : ℝ × GKEK.Phase d => a (z.1, z.2.q)) :=
    ha.comp hbaseMeas
  have haBoundK : MemLp (fun z => ‖a (z.1, z.2.q)‖) ∞ μK :=
    ha_bound K hKcompact hKO
  have haK : MemLp (fun z => a (z.1, z.2.q)) ∞ μK := by
    apply haBoundK.of_le haMeas.aestronglyMeasurable
    filter_upwards with z
    simp
  have hcoeffA : MemLp
      (fun z => inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z)) ∞ μK :=
    thermalAffineDrift_inner_memLp _ _ haK hgradK
  have hleftAK2 : MemLp
      (fun z => u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z)) 2 μK :=
    huK.mul hcoeffA
  have hleftAK1 : MemLp
      (fun z => u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z)) 1 μK :=
    hleftAK2.mono_exponent (by norm_num)
  have hphiZero : ∀ z, z ∉ K → φ z = 0 := by
    intro z hz
    by_contra hne
    exact hz (subset_tsupport φ (Function.mem_support.mpr hne))
  have hgradZero : ∀ z, z ∉ K → GKEK.gradP φ z = 0 := by
    intro z hz
    by_contra hne
    exact hz (hgrad.2 (subset_tsupport _ (Function.mem_support.mpr hne)))
  have hleftASupport : Function.support
      (fun z => u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z)) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    simp [hgradZero z hz]
  have hleftA := thermalAffineDrift_integrableOn_of_memLp_on_support
    O K hKcompact _ hleftAK1 hleftASupport
  have hFdata := thermalAffineDrift_momentumField φ hφ
  have hFsmooth : ContDiff ℝ ∞ F := by simpa [F] using hFdata.1
  have hFcompact : HasCompactSupport F := by simpa [F] using hFdata.2.1
  have hFglobal : MemLp F ∞ volume := hFsmooth.continuous.memLp_of_hasCompactSupport hFcompact
  have hFK : MemLp F ∞ μK := hFglobal.restrict K
  have hrightAK2 : MemLp (fun z => inner ℝ (G z) (φ z • a (z.1, z.2.q))) 2 μK := by
    have hweightedA : MemLp
        (fun z => φ z • a (z.1, z.2.q)) ∞ μK := MemLp.smul hphiK haK
    exact thermalAffineDrift_inner_memLp _ _ hGK hweightedA
  have hrightAK2' : MemLp
      (fun z => inner ℝ (a (z.1, z.2.q)) (G z) * φ z) 2 μK := by
    refine hrightAK2.ae_eq ?_
    filter_upwards with z
    simp [real_inner_comm, real_inner_smul_right, mul_comm]
  have hrightAK1 : MemLp
      (fun z => inner ℝ (a (z.1, z.2.q)) (G z) * φ z) 1 μK :=
    hrightAK2'.mono_exponent (by norm_num)
  have hrightASupport : Function.support
      (fun z => inner ℝ (a (z.1, z.2.q)) (G z) * φ z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    simp [hphiZero z hz]
  have hrightA := thermalAffineDrift_integrableOn_of_memLp_on_support
    O K hKcompact _ hrightAK1 hrightASupport
  have hpContinuous : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    fun_prop
  have hCcontinuous : Continuous C := by
    dsimp [C]
    exact (hpContinuous.inner hgrad.1.continuous).add
      (continuous_const.mul hφ.1.continuous)
  have hCsupport : Function.support C ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    simp [C, hphiZero z hz, hgradZero z hz]
  have hCcompact : HasCompactSupport C :=
    HasCompactSupport.of_support_subset_isCompact hKcompact hCsupport
  have hCglobal : MemLp C ∞ volume := hCcontinuous.memLp_of_hasCompactSupport hCcompact
  have hCK : MemLp C ∞ μK := hCglobal.restrict K
  have hleftCK2 : MemLp (fun z => u z * C z) 2 μK := huK.mul hCK
  have hleftCK1 : MemLp (fun z => u z * C z) 1 μK :=
    hleftCK2.mono_exponent (by norm_num)
  have hleftCSupport : Function.support (fun z => u z * C z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    have hCzero : C z = 0 := by
      by_contra hC
      exact hz (hCsupport (Function.mem_support.mpr hC))
    simp [hCzero]
  have hleftC := thermalAffineDrift_integrableOn_of_memLp_on_support
    O K hKcompact _ hleftCK1 hleftCSupport
  have hrightPK2 : MemLp (fun z => inner ℝ (G z) (F z)) 2 μK :=
    thermalAffineDrift_inner_memLp _ _ hGK hFK
  have hrightPK2' : MemLp (fun z => inner ℝ z.2.p (G z) * φ z) 2 μK := by
    refine hrightPK2.ae_eq ?_
    filter_upwards with z
    simp [F, real_inner_comm, real_inner_smul_right, mul_comm]
  have hrightPK1 : MemLp (fun z => inner ℝ z.2.p (G z) * φ z) 1 μK :=
    hrightPK2'.mono_exponent (by norm_num)
  have hrightPSupport : Function.support
      (fun z => inner ℝ z.2.p (G z) * φ z) ⊆ K := by
    apply Function.support_subset_iff'.mpr
    intro z hz
    simp [hphiZero z hz]
  have hrightP := thermalAffineDrift_integrableOn_of_memLp_on_support
    O K hKcompact _ hrightPK1 hrightPSupport
  exact ⟨hleftA, hleftC, hrightA, hrightP⟩

/-- The affine momentum drift contributes its constant divergence term in the weak momentum
identity, a step in the proof of equation (eq:thermal-rescaled). -/
theorem thermal_weak_momentum_affine_drift {d : ℕ}
    (O : Set (ℝ × GKEK.Phase d)) (u : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn O u G)
    (a : ℝ × GKEK.Pos d → GKEK.Pos d) (ha : Measurable a)
    (ha_bound : GKEK.LocallyEssentiallyBoundedOn volume O
      (fun z => ‖a (z.1, z.2.q)‖))
    (κ : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (hφO : tsupport φ ⊆ O) :
    let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
      fun z => a (z.1, z.2.q) - κ • z.2.p
    (∫ z in O, u z * (inner ℝ (B z) (GKEK.gradP φ z) -
      κ * (d : ℝ) * φ z) ∂volume) =
      -(∫ z in O, inner ℝ (B z) (G z) * φ z ∂volume) := by
  classical
  let B : ℝ × GKEK.Phase d → GKEK.Pos d :=
    fun z => a (z.1, z.2.q) - κ • z.2.p
  let C : ℝ × GKEK.Phase d → ℝ := fun z =>
    inner ℝ z.2.p (GKEK.gradP φ z) + (d : ℝ) * φ z
  rcases thermalAffineDrift_integrability O u G hweak a ha ha_bound φ hφ hφO with
    ⟨hleftA, hleftC, hrightA, hrightP⟩
  have hspatial := thermal_weak_momentum_spatial_multiplier
    O u G hweak a ha ha_bound φ hφ hφO
  have hFdata := thermalAffineDrift_momentumField φ hφ
  let F : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => φ z • z.2.p
  have hdiv := thermal_weak_momentum_divergence O u G hweak F
    (by simpa [F] using hFdata.1) (by simpa [F] using hFdata.2.1)
    (by simpa [F] using hFdata.2.2.trans hφO)
  have hdivPointwise (z : ℝ × GKEK.Phase d) :
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => F y i) i z) = C z := by
    simpa [F, C] using thermalAffineDrift_divergence_formula φ hφ.1 z
  have hdivC :
      (∫ z in O, u z * C z ∂volume) =
        -(∫ z in O, inner ℝ z.2.p (G z) * φ z ∂volume) := by
    calc
      (∫ z in O, u z * C z ∂volume) =
          ∫ z in O, u z *
            (∑ i : Fin d, GKEK.spacetimeMomentumPartial
              (fun y => F y i) i z) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hdivPointwise]
      _ = -(∫ z in O, inner ℝ (G z) (F z) ∂volume) := hdiv
      _ = -(∫ z in O, inner ℝ z.2.p (G z) * φ z ∂volume) := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        simp [F, real_inner_comm, real_inner_smul_right, mul_comm]
  have hleftPointwise (z : ℝ × GKEK.Phase d) :
      u z * (inner ℝ (B z) (GKEK.gradP φ z) -
        κ * (d : ℝ) * φ z) =
      u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) - κ * (u z * C z) := by
    simp [B, C, inner_sub_left, inner_smul_left]
    ring
  have hleftIntegral :
      (∫ z in O, u z * (inner ℝ (B z) (GKEK.gradP φ z) -
        κ * (d : ℝ) * φ z) ∂volume) =
      (∫ z in O, u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) -
        κ * (∫ z in O, u z * C z ∂volume) := by
    calc
      _ = ∫ z in O,
          (u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) - κ * (u z * C z))
          ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        exact hleftPointwise z
      _ = (∫ z in O,
          u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) -
          ∫ z in O, κ * (u z * C z) ∂volume :=
        integral_sub hleftA (hleftC.const_mul κ)
      _ = _ := by rw [integral_const_mul]
  have hrightPointwise (z : ℝ × GKEK.Phase d) :
      inner ℝ (B z) (G z) * φ z =
        inner ℝ (a (z.1, z.2.q)) (G z) * φ z -
          κ * (inner ℝ z.2.p (G z) * φ z) := by
    simp [B, inner_sub_left, inner_smul_left]
    ring
  have hrightIntegral :
      (∫ z in O, inner ℝ (B z) (G z) * φ z ∂volume) =
        (∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) -
          κ * (∫ z in O, inner ℝ z.2.p (G z) * φ z ∂volume) := by
    calc
      _ = ∫ z in O,
          (inner ℝ (a (z.1, z.2.q)) (G z) * φ z -
            κ * (inner ℝ z.2.p (G z) * φ z)) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        exact hrightPointwise z
      _ = (∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) -
          ∫ z in O, κ * (inner ℝ z.2.p (G z) * φ z) ∂volume :=
        integral_sub hrightA (hrightP.const_mul κ)
      _ = _ := by rw [integral_const_mul]
  have hcancelArith (x y : ℝ) : -x - κ * -y = -x + κ * y := by ring
  have hfinalArith (x y : ℝ) : -x + κ * y = -(x - κ * y) := by ring
  calc
    _ = (∫ z in O, u z * inner ℝ (a (z.1, z.2.q)) (GKEK.gradP φ z) ∂volume) -
          κ * (∫ z in O, u z * C z ∂volume) := hleftIntegral
    _ = -(∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume) +
          κ * (∫ z in O, inner ℝ z.2.p (G z) * φ z ∂volume) := by
      rw [hspatial, hdivC]
      exact hcancelArith _ _
    _ = -(∫ z in O, inner ℝ (B z) (G z) * φ z ∂volume) := by
      rw [hrightIntegral]
      exact hfinalArith
        (∫ z in O, inner ℝ (a (z.1, z.2.q)) (G z) * φ z ∂volume)
        (∫ z in O, inner ℝ z.2.p (G z) * φ z ∂volume)

end GKEK.Internal.Wells

end
