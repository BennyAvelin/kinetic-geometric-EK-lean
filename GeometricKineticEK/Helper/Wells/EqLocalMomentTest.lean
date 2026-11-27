/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Local moment test bump moments

The fixed momentum bump in equation (eq:local-moment-test) has zero mass and unit first moment. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Wells

private theorem compactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using
      (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem isFiniteMeasure_restrict_positionCube {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) :
    IsFiniteMeasure
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono ?_) (compactPositionCubeClosure c r).measure_lt_top
  exact subset_closure

private theorem isOpen_positionCube {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsOpen {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} := by
  classical
  rw [show {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} =
      ⋂ i : Fin d, (fun q : GKEK.Pos d => q i) ⁻¹' Set.Ioo (c i - r) (c i + r) by
    ext q
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · intro h i
      have hi := abs_lt.mp (h i)
      constructor <;> linarith
    · intro h i
      have hi := h i
      have : -r < q i - c i ∧ q i - c i < r := by constructor <;> linarith
      exact abs_lt.mpr this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)

private theorem integral_eq_integral_of_tsupport_subset {E : Type*}
    [MeasurableSpace E] [TopologicalSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {f : E → ℝ} {μ : Measure E}
    (hs : MeasurableSet s) (hfi : Integrable f μ) (hfs : tsupport f ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  have hzero : ∫ x in sᶜ, f x ∂μ = 0 := by
    rw [← integral_indicator hs.compl]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ sᶜ
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (hfs (subset_closure hne))
      simp [hx, hfx]
    · simp [hx]
  calc
    ∫ x in s, f x ∂μ = (∫ x in s, f x ∂μ) + 0 := by simp
    _ = ∫ x, f x ∂μ := by rw [← hzero]; exact integral_add_compl hs hfi

private theorem phaseProductCube_measurePreserving {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) :
    MeasurePreserving (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y =>
    GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' phaseProductCube x₀ r_q r_p = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, phaseProductCube, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by
    simp only [Qq]
    measurability
  have hQp : MeasurableSet Qp := by
    simp only [Qp]
    measurability
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet (phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) := by
    exact Measure.prod_restrict Qq Qp
  simpa only [hpre, ← hprod] using hrestrict

private theorem weakMomentumTensorTest {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (χ η : GKEK.Pos d → ℝ) (hχ_smooth : ContDiff ℝ ∞ χ)
    (hχ_compact : HasCompactSupport χ)
    (hχ_support : tsupport χ ⊆
      {q : GKEK.Pos d | ∀ k : Fin d, |q k - x₀.q k| < r_q})
    (hη_smooth : ContDiff ℝ ∞ η) (hη_compact : HasCompactSupport η)
    (hη_support : tsupport η ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d) :
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      -∫ x in phaseProductCube x₀ r_q r_p,
        G x i * χ x.q * η x.p ∂volume := by
  classical
  let ψ : GKEK.Phase d → ℝ := fun x => χ x.q * η x.p
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have hq_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
      change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hp_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hχq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => χ x.q) := by
      change ContDiff ℝ ∞ (χ ∘ fun x : GKEK.Phase d => x.q)
      exact hχ_smooth.comp hq_smooth
    have hηp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => η x.p) := by
      change ContDiff ℝ ∞ (η ∘ fun x : GKEK.Phase d => x.p)
      exact hη_smooth.comp hp_smooth
    exact hχq.mul hηp
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hK : IsCompact (ePhase ⁻¹' (tsupport χ ×ˢ tsupport η)) := by
    apply ePhase.isCompact_preimage.mpr
    exact hχ_compact.prod hη_compact
  have hψ_support : tsupport ψ ⊆ ePhase ⁻¹' (tsupport χ ×ˢ tsupport η) := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    change ψ x ≠ 0 at hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η
    constructor
    · apply subset_closure
      change χ x.q ≠ 0
      intro hxχ
      apply hx
      simp [ψ, hxχ]
    · apply subset_closure
      change η x.p ≠ 0
      intro hxη
      apply hx
      simp [ψ, hxη]
  have hψ_compact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    exact hK.of_isClosed_subset (isClosed_tsupport _) hψ_support
  have hψ_cube : tsupport ψ ⊆ phaseProductCube x₀ r_q r_p := by
    intro x hx
    have hx' := hψ_support hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η at hx'
    apply (mem_phaseProductCube x₀ x r_q r_p).2
    constructor
    · intro k
      exact hχ_support (show x.q ∈ tsupport χ from hx'.1) k
    · intro k
      exact hη_support (show x.p ∈ tsupport η from hx'.2) k
  have hpartial : ∀ x : GKEK.Phase d,
      GKEK.phaseMomentumPartial ψ i x =
        χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) := by
    intro x
    have hηdiff : DifferentiableAt ℝ η x.p := hη_smooth.differentiable (by simp) x.p
    change fderiv ℝ (fun p : GKEK.Pos d => χ x.q * η p) x.p
        (EuclideanSpace.single i 1) = _
    rw [fderiv_const_mul hηdiff (χ x.q)]
    simp
  have hDmeas : MeasurableSet (phaseProductCube x₀ r_q r_p) :=
    hweak.1.measurableSet
  rcases hweak with ⟨_, _, _, _, hIBP⟩
  have hIBP' := hIBP ψ ⟨hψ_smooth, hψ_compact⟩ hψ_cube i
  calc
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      ∫ x in phaseProductCube x₀ r_q r_p, u x * GKEK.phaseMomentumPartial ψ i x ∂volume := by
        apply setIntegral_congr_ae
        · exact hDmeas
        ·
          filter_upwards with x
          intro hx
          rw [hpartial]
          ring_nf
    _ = -∫ x in phaseProductCube x₀ r_q r_p, G x i * ψ x ∂volume := hIBP'
    _ = -∫ x in phaseProductCube x₀ r_q r_p,
        G x i * χ x.q * η x.p ∂volume := by
        congr 1
        apply setIntegral_congr_ae
        · exact hDmeas
        ·
          filter_upwards with x
          intro hx
          simp [ψ]
          ring_nf

-- The finite-measure instances have explicit names. Lean's
-- `haveI` style linter suggests replacing them by non-instance hypotheses, which cannot be used
-- to elaborate the product-integrability APIs below.
set_option linter.style.haveILetI false in
private theorem weakMomentumSlice_ae {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hGmem : MemLp G (2 : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (η : GKEK.Pos d → ℝ) (hη_smooth : ContDiff ℝ ∞ η)
    (hη_compact : HasCompactSupport η)
    (hη_support : tsupport η ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d) :
    let Qq : Set (GKEK.Pos d) :=
      {q | ∀ k : Fin d, |q k - x₀.q k| < r_q}
    let Qp : Set (GKEK.Pos d) :=
      {p | ∀ k : Fin d, |p k - x₀.p k| < r_p}
    ∀ᵐ q ∂volume, q ∈ Qq →
      (∫ p in Qp, u (GKEK.Phase.mk q p) *
        fderiv ℝ η p (EuclideanSpace.single i 1) ∂volume) =
      -∫ p in Qp, G (GKEK.Phase.mk q p) i * η p ∂volume := by
  classical
  dsimp
  let Qq : Set (GKEK.Pos d) := {q | ∀ k : Fin d, |q k - x₀.q k| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ k : Fin d, |p k - x₀.p k| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  haveI localQqFiniteMeasure : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localQpFiniteMeasure : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  haveI localQqQpProductFiniteMeasure : IsFiniteMeasure μprod := by
    dsimp [μprod]
    infer_instance
  have hQq_open : IsOpen Qq := by
    exact isOpen_positionCube x₀.q r_q
  have hQq_meas : MeasurableSet Qq := hQq_open.measurableSet
  have hQp_meas : MeasurableSet Qp := isOpen_positionCube x₀.p r_p |>.measurableSet
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, μprod, Qq, Qp] using
      phaseProductCube_measurePreserving x₀ r_q r_p
  have huProd : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2))
      (2 : ℝ≥0∞) μprod := hu.comp_measurePreserving hMP
  have hGProd : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
      (2 : ℝ≥0∞) μprod := hGmem.comp_measurePreserving hMP
  have hη_cont : Continuous η := hη_smooth.continuous
  have hηi_smooth : ContDiff ℝ ∞
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) := by
    exact (contDiff_infty_iff_fderiv.mp hη_smooth).2.clm_apply contDiff_const
  have hηi_cont : Continuous
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) :=
    hηi_smooth.continuous
  have hηi_support : tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ η p (EuclideanSpace.single i 1)) ⊆ Qp := by
    exact (tsupport_fderiv_apply_subset ℝ _).trans hη_support
  have hηi_compact : HasCompactSupport
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) := by
    change IsCompact (tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ η p (EuclideanSpace.single i 1)))
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset (isClosed_tsupport _)
    exact hηi_support.trans (by
      simpa [Qp] using (subset_closure : Qp ⊆ closure Qp))
  have hη_memLp_top : MemLp η (⊤ : ℝ≥0∞) μp :=
    hη_cont.memLp_of_hasCompactSupport hη_compact
  have hηi_memLp_top : MemLp
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1))
      (⊤ : ℝ≥0∞) μp := hηi_cont.memLp_of_hasCompactSupport hηi_compact
  have hη_snd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => η y.2)
      (⊤ : ℝ≥0∞) μprod := hη_memLp_top.comp_snd μq
  have hηi_snd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      fderiv ℝ η y.2 (EuclideanSpace.single i 1)) (⊤ : ℝ≥0∞) μprod :=
    hηi_memLp_top.comp_snd μq
  have huηi : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      (2 : ℝ≥0∞) μprod := by
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2)) *
          (fun y => fderiv ℝ η y.2 (EuclideanSpace.single i 1)))
        (2 : ℝ≥0∞) μprod := huProd.mul hηi_snd
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2)) *
        (fun y => fderiv ℝ η y.2 (EuclideanSpace.single i 1)) =
        (fun y => u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1)) := by
      funext y
      rfl
    rw [heq] at hmul
    exact hmul
  have hGη : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2) i * η y.2) (2 : ℝ≥0∞) μprod := by
    have hGi_aesm : AEStronglyMeasurable
        (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) μprod := by
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
        |>.comp_aestronglyMeasurable hGProd.aestronglyMeasurable
    have hGi : MemLp
        (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i)
        (2 : ℝ≥0∞) μprod := by
      apply hGProd.norm.of_le_mul (c := 1) hGi_aesm
      filter_upwards with y
      simpa using PiLp.norm_apply_le (G (GKEK.Phase.mk y.1 y.2)) i
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) *
          (fun y => η y.2))
        (2 : ℝ≥0∞) μprod := hGi.mul hη_snd
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) *
        (fun y => η y.2) =
        (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2) := by
      funext y
      rfl
    rw [heq] at hmul
    exact hmul
  have huηi_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      μprod := huηi.integrable (by norm_num)
  have hGη_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        G (GKEK.Phase.mk y.1 y.2) i * η y.2) μprod := hGη.integrable (by norm_num)
  let A : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) *
      fderiv ℝ η p (EuclideanSpace.single i 1) ∂volume
  let B : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, G (GKEK.Phase.mk q p) i * η p ∂volume
  have hA_int : Integrable A μq := by
    simpa [A, Qp, μp, μq, μprod] using huηi_int.integral_prod_left
  have hB_int : Integrable B μq := by
    simpa [B, Qp, μp, μq, μprod] using hGη_int.integral_prod_left
  have hA_on : IntegrableOn A Qq volume := hA_int
  have hB_on : IntegrableOn B Qq volume := hB_int
  have hA_loc : LocallyIntegrableOn A Qq volume := hA_on.locallyIntegrableOn
  have hB_loc : LocallyIntegrableOn B Qq volume := hB_on.locallyIntegrableOn
  have hAB_loc : LocallyIntegrableOn (fun q => A q + B q) Qq volume := hA_loc.add hB_loc
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hME : MeasurableEmbedding
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) := by
    change MeasurableEmbedding (fun y => ePhase.symm y)
    exact ePhase.symm.measurableEmbedding
  have hDist : ∀ χ : GKEK.Pos d → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Qq → ∫ q, χ q * (A q + B q) ∂volume = 0 := by
    intro χ hχ_smooth hχ_compact hχ_support
    have hχ_cont : Continuous χ := hχ_smooth.continuous
    have hχ_top : MemLp χ (⊤ : ℝ≥0∞) μq := hχ_cont.memLp_of_hasCompactSupport hχ_compact
    have hχ_fst : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => χ y.1)
        (⊤ : ℝ≥0∞) μprod := hχ_top.comp_fst μp
    have huχ_memLp : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1)) (2 : ℝ≥0∞) μprod := by
      have hmul : MemLp
          ((fun y : GKEK.Pos d × GKEK.Pos d => χ y.1) *
            (fun y => u (GKEK.Phase.mk y.1 y.2) *
              fderiv ℝ η y.2 (EuclideanSpace.single i 1)))
          (2 : ℝ≥0∞) μprod := hχ_fst.mul huηi
      have heq : (fun y : GKEK.Pos d × GKEK.Pos d => χ y.1) *
          (fun y => u (GKEK.Phase.mk y.1 y.2) *
            fderiv ℝ η y.2 (EuclideanSpace.single i 1)) =
          (fun y => χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
            fderiv ℝ η y.2 (EuclideanSpace.single i 1)) := by
        funext y
        simp only [Pi.mul_apply]
        ring_nf
      rw [heq] at hmul
      exact hmul
    have hGχ_memLp : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) (2 : ℝ≥0∞) μprod := by
      have hmul : MemLp
          ((fun y : GKEK.Pos d × GKEK.Pos d => χ y.1) *
            (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2))
          (2 : ℝ≥0∞) μprod := hχ_fst.mul hGη
      have heq : (fun y : GKEK.Pos d × GKEK.Pos d => χ y.1) *
          (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2) =
          (fun y => χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) := by
        funext y
        simp only [Pi.mul_apply]
        ring_nf
      rw [heq] at hmul
      exact hmul
    have huχ_int : Integrable (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1)) μprod :=
      huχ_memLp.integrable (by norm_num)
    have hGχ_int : Integrable (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) μprod :=
      hGχ_memLp.integrable (by norm_num)
    have hFubiniU := integral_prod
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1)) huχ_int
    have hFubiniG := integral_prod
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) hGχ_int
    have hTransU := hMP.integral_comp hME
      (fun x : GKEK.Phase d => u x * χ x.q *
        fderiv ℝ η x.p (EuclideanSpace.single i 1))
    have hTransG := hMP.integral_comp hME
      (fun x : GKEK.Phase d => G x i * χ x.q * η x.p)
    have hTensor := weakMomentumTensorTest x₀ r_q r_p u G hweak χ η
      hχ_smooth hχ_compact hχ_support hη_smooth hη_compact hη_support i
    have hTransU' :
        ∫ y : GKEK.Pos d × GKEK.Pos d,
          χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
            fderiv ℝ η y.2 (EuclideanSpace.single i 1) ∂μprod =
        ∫ x in phaseProductCube x₀ r_q r_p,
          u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume := by
      calc
        _ = ∫ y : GKEK.Pos d × GKEK.Pos d,
            u (GKEK.Phase.mk y.1 y.2) * χ (GKEK.Phase.mk y.1 y.2).q *
              fderiv ℝ η (GKEK.Phase.mk y.1 y.2).p (EuclideanSpace.single i 1) ∂μprod := by
                apply integral_congr_ae
                filter_upwards with y
                change χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
                  fderiv ℝ η y.2 (EuclideanSpace.single i 1) =
                  u (GKEK.Phase.mk y.1 y.2) * χ y.1 *
                    fderiv ℝ η y.2 (EuclideanSpace.single i 1)
                ring_nf
        _ = ∫ x in phaseProductCube x₀ r_q r_p,
            u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume := hTransU
    have hTransG' :
        ∫ y : GKEK.Pos d × GKEK.Pos d,
          χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 ∂μprod =
        ∫ x in phaseProductCube x₀ r_q r_p, G x i * χ x.q * η x.p ∂volume := by
      calc
        _ = ∫ y : GKEK.Pos d × GKEK.Pos d,
            G (GKEK.Phase.mk y.1 y.2) i * χ (GKEK.Phase.mk y.1 y.2).q *
              η (GKEK.Phase.mk y.1 y.2).p ∂μprod := by
                apply integral_congr_ae
                filter_upwards with y
                change χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 =
                  G (GKEK.Phase.mk y.1 y.2) i * χ y.1 * η y.2
                ring_nf
        _ = ∫ x in phaseProductCube x₀ r_q r_p,
            G x i * χ x.q * η x.p ∂volume := hTransG
    have hDistQ : ∫ q, χ q * A q ∂μq = -∫ q, χ q * B q ∂μq := by
      calc
        ∫ q, χ q * A q ∂μq =
            ∫ y : GKEK.Pos d × GKEK.Pos d,
              χ y.1 * u (GKEK.Phase.mk y.1 y.2) *
                fderiv ℝ η y.2 (EuclideanSpace.single i 1) ∂μprod := by
                  rw [hFubiniU]
                  congr 1
                  funext q
                  simp [A, Qp, μp, integral_const_mul, mul_assoc]
        _ = ∫ x in phaseProductCube x₀ r_q r_p,
            u x * χ x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume := hTransU'
        _ = -∫ x in phaseProductCube x₀ r_q r_p,
            G x i * χ x.q * η x.p ∂volume := hTensor
        _ = -∫ y : GKEK.Pos d × GKEK.Pos d,
            χ y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 ∂μprod := by
              rw [← hTransG']
        _ = -∫ q, χ q * B q ∂μq := by
              congr 1
              rw [hFubiniG]
              congr 1
              funext q
              simp [B, Qp, μp, integral_const_mul, mul_assoc]
    have hA_one : MemLp A (1 : ℝ≥0∞) μq := memLp_one_iff_integrable.mpr hA_int
    have hB_one : MemLp B (1 : ℝ≥0∞) μq := memLp_one_iff_integrable.mpr hB_int
    have hχA_int : Integrable (fun q => χ q * A q) μq :=
      memLp_one_iff_integrable.mp (by
        have hmul : MemLp (χ * A) (1 : ℝ≥0∞) μq := hχ_top.mul hA_one
        have heq : χ * A = (fun q => χ q * A q) := by
          funext q
          rfl
        rw [heq] at hmul
        exact hmul)
    have hχB_int : Integrable (fun q => χ q * B q) μq :=
      memLp_one_iff_integrable.mp (by
        have hmul : MemLp (χ * B) (1 : ℝ≥0∞) μq := hχ_top.mul hB_one
        have heq : χ * B = (fun q => χ q * B q) := by
          funext q
          rfl
        rw [heq] at hmul
        exact hmul)
    have hχA_support : Function.support (fun q => χ q * A q) ⊆ Qq := by
      intro q hq
      have hχq : χ q ≠ 0 := by
        intro hzero
        apply hq
        simp [hzero]
      exact hχ_support (subset_closure hχq)
    have hχB_support : Function.support (fun q => χ q * B q) ⊆ Qq := by
      intro q hq
      have hχq : χ q ≠ 0 := by
        intro hzero
        apply hq
        simp [hzero]
      exact hχ_support (subset_closure hχq)
    have hχA_on : IntegrableOn (fun q => χ q * A q) Qq volume := hχA_int
    have hχB_on : IntegrableOn (fun q => χ q * B q) Qq volume := hχB_int
    have hχA_whole : Integrable (fun q => χ q * A q) volume :=
      (integrableOn_iff_integrable_of_support_subset hχA_support).mp hχA_on
    have hχB_whole : Integrable (fun q => χ q * B q) volume :=
      (integrableOn_iff_integrable_of_support_subset hχB_support).mp hχB_on
    have hχAB_support : Function.support (fun q => χ q * (A q + B q)) ⊆ Qq := by
      intro q hq
      have hχq : χ q ≠ 0 := by
        intro hzero
        apply hq
        simp [hzero]
      exact hχ_support (subset_closure hχq)
    have hχAB_whole : Integrable (fun q => χ q * (A q + B q)) volume := by
      have hOn : IntegrableOn (fun q => χ q * (A q + B q)) Qq volume := by
        have hAdd : Integrable (fun q => χ q * A q + χ q * B q) μq :=
          hχA_int.add hχB_int
        have hEq : (fun q => χ q * (A q + B q)) =
            (fun q => χ q * A q + χ q * B q) := by
          funext q
          ring_nf
        rw [hEq]
        exact hAdd
      exact (integrableOn_iff_integrable_of_support_subset hχAB_support).mp hOn
    have hχAB_restrict :
        ∫ q in Qq, χ q * (A q + B q) ∂volume = ∫ q, χ q * (A q + B q) ∂volume := by
      apply integral_eq_integral_of_tsupport_subset hQq_meas hχAB_whole
      exact tsupport_mul_subset_left.trans hχ_support
    calc
      ∫ q, χ q * (A q + B q) ∂volume =
          ∫ q in Qq, χ q * (A q + B q) ∂volume := hχAB_restrict.symm
      _ = ∫ q, χ q * A q ∂μq + ∫ q, χ q * B q ∂μq := by
          rw [← integral_add hχA_int hχB_int]
          simp [μq, mul_add]
      _ = 0 := by rw [hDistQ]; simp
  have hAe := hQq_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero hAB_loc hDist
  filter_upwards [hAe] with q hq
  intro hqQ
  have hqAe : A q + B q = 0 := hq hqQ
  change A q = -B q
  linarith

set_option linter.style.haveILetI false in
private theorem weakMomentumTensorTest_memLpCoeff {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hGmem : MemLp G (2 : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hweak : GKEK.HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (η : GKEK.Pos d → ℝ) (hη_smooth : ContDiff ℝ ∞ η)
    (hη_compact : HasCompactSupport η)
    (hη_support : tsupport η ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - x₀.p k| < r_p}) (i : Fin d)
    (k : GKEK.Pos d → ℝ)
    (hk : MemLp k (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ a : Fin d, |q a - x₀.q a| < r_q})) :
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * k x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      -∫ x in phaseProductCube x₀ r_q r_p, G x i * k x.q * η x.p ∂volume := by
  classical
  let Qq : Set (GKEK.Pos d) := {q | ∀ a : Fin d, |q a - x₀.q a| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ a : Fin d, |p a - x₀.p a| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  haveI localQqFiniteMeasure : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localQpFiniteMeasure : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  haveI localQqQpProductFiniteMeasure : IsFiniteMeasure μprod := by
    dsimp [μprod]
    infer_instance
  have hQq_meas : MeasurableSet Qq := (isOpen_positionCube x₀.q r_q).measurableSet
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, μprod, Qq, Qp] using phaseProductCube_measurePreserving x₀ r_q r_p
  have hηi_smooth : ContDiff ℝ ∞
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) := by
    exact (contDiff_infty_iff_fderiv.mp hη_smooth).2.clm_apply contDiff_const
  have hηi_cont : Continuous
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) := hηi_smooth.continuous
  have hηi_support : tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ η p (EuclideanSpace.single i 1)) ⊆ Qp :=
    (tsupport_fderiv_apply_subset ℝ _).trans hη_support
  have hηi_compact : HasCompactSupport
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) := by
    change IsCompact (tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ η p (EuclideanSpace.single i 1)))
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset (isClosed_tsupport _)
    exact hηi_support.trans (by simpa [Qp] using (subset_closure : Qp ⊆ closure Qp))
  have hηi_top : MemLp
      (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1))
      (⊤ : ℝ≥0∞) μp := hηi_cont.memLp_of_hasCompactSupport hηi_compact
  have huProd : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2))
      (2 : ℝ≥0∞) μprod := hu.comp_measurePreserving hMP
  have hGProd : MemLp
      (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2))
      (2 : ℝ≥0∞) μprod := hGmem.comp_measurePreserving hMP
  have hηi_snd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      fderiv ℝ η y.2 (EuclideanSpace.single i 1)) (⊤ : ℝ≥0∞) μprod :=
    hηi_top.comp_snd μq
  have hUiProd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      (2 : ℝ≥0∞) μprod := by
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2)) *
          (fun y => fderiv ℝ η y.2 (EuclideanSpace.single i 1)))
        (2 : ℝ≥0∞) μprod := huProd.mul hηi_snd
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => u (GKEK.Phase.mk y.1 y.2)) *
        (fun y => fderiv ℝ η y.2 (EuclideanSpace.single i 1)) =
        (fun y => u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1)) := by
      funext y
      rfl
    rw [heq] at hmul
    exact hmul
  have hGi_ae : AEStronglyMeasurable
      (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) μprod := by
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
      |>.comp_aestronglyMeasurable hGProd.aestronglyMeasurable
  have hGi : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2) i) (2 : ℝ≥0∞) μprod := by
    apply hGProd.norm.of_le_mul (c := 1) hGi_ae
    filter_upwards with y
    simpa using PiLp.norm_apply_le (G (GKEK.Phase.mk y.1 y.2)) i
  have hη_top : MemLp η (⊤ : ℝ≥0∞) μp :=
    hη_smooth.continuous.memLp_of_hasCompactSupport hη_compact
  have hη_snd : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => η y.2)
      (⊤ : ℝ≥0∞) μprod := hη_top.comp_snd μq
  have hGiη : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      G (GKEK.Phase.mk y.1 y.2) i * η y.2) (2 : ℝ≥0∞) μprod := by
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) *
          (fun y => η y.2)) (2 : ℝ≥0∞) μprod := hGi.mul hη_snd
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => G (GKEK.Phase.mk y.1 y.2) i) *
        (fun y => η y.2) = (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2) := by
      funext y
      rfl
    rw [heq] at hmul
    exact hmul
  have hk_fst : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => k y.1)
      (⊤ : ℝ≥0∞) μprod := hk.comp_fst μp
  have hku : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      k y.1 * u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      (2 : ℝ≥0∞) μprod := by
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => k y.1) *
          (fun y => u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1)))
        (2 : ℝ≥0∞) μprod := hk_fst.mul hUiProd
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => k y.1) *
        (fun y => u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1)) =
        (fun y => k y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1)) := by
      funext y
      simp only [Pi.mul_apply]
      ring_nf
    rw [heq] at hmul
    exact hmul
  have hkG : MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) (2 : ℝ≥0∞) μprod := by
    have hmul : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => k y.1) *
          (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2))
        (2 : ℝ≥0∞) μprod := hk_fst.mul hGiη
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => k y.1) *
        (fun y => G (GKEK.Phase.mk y.1 y.2) i * η y.2) =
        (fun y => k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) := by
      funext y
      simp only [Pi.mul_apply]
      ring_nf
    rw [heq] at hmul
    exact hmul
  have hku_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        k y.1 * u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      μprod := hku.integrable (by norm_num)
  have hUi_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1))
      μprod := hUiProd.integrable (by norm_num)
  have hGiη_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        G (GKEK.Phase.mk y.1 y.2) i * η y.2)
      μprod := hGiη.integrable (by norm_num)
  have hkG_int : Integrable
      (fun y : GKEK.Pos d × GKEK.Pos d =>
        k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2)
      μprod := hkG.integrable (by norm_num)
  let A : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, u (GKEK.Phase.mk q p) * fderiv ℝ η p (EuclideanSpace.single i 1) ∂volume
  let B : GKEK.Pos d → ℝ := fun q =>
    ∫ p in Qp, G (GKEK.Phase.mk q p) i * η p ∂volume
  have hA_int : Integrable A μq := by
    simpa [A, Qp, μp, μq, μprod] using hUi_int.integral_prod_left
  have hB_int : Integrable B μq := by
    simpa [B, Qp, μp, μq, μprod] using hGiη_int.integral_prod_left
  have hA_one : MemLp A (1 : ℝ≥0∞) μq := memLp_one_iff_integrable.mpr hA_int
  have hB_one : MemLp B (1 : ℝ≥0∞) μq := memLp_one_iff_integrable.mpr hB_int
  have hkA_int : Integrable (fun q => k q * A q) μq :=
    memLp_one_iff_integrable.mp (by
      have hmul : MemLp (k * A) (1 : ℝ≥0∞) μq := hk.mul hA_one
      have heq : k * A = (fun q => k q * A q) := by funext q; rfl
      rw [heq] at hmul
      exact hmul)
  have hkB_int : Integrable (fun q => k q * B q) μq :=
    memLp_one_iff_integrable.mp (by
      have hmul : MemLp (k * B) (1 : ℝ≥0∞) μq := hk.mul hB_one
      have heq : k * B = (fun q => k q * B q) := by funext q; rfl
      rw [heq] at hmul
      exact hmul)
  have hSlice := weakMomentumSlice_ae x₀ r_q r_p u G hu hGmem hweak η
    hη_smooth hη_compact hη_support i
  have hSliceμ : ∀ᵐ q ∂μq, A q + B q = 0 := by
    rw [ae_restrict_iff' hQq_meas]
    filter_upwards [hSlice] with q hq
    intro hqQ
    have hq' := hq hqQ
    dsimp [A, B] at hq' ⊢
    linarith
  have hZero : ∫ q, k q * (A q + B q) ∂μq = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hSliceμ] with q hq
    simp [hq]
  have hME : MeasurableEmbedding
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) := by
    let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
    change MeasurableEmbedding (fun y => ePhase.symm y)
    exact ePhase.symm.measurableEmbedding
  have hTransU := hMP.integral_comp hME
    (fun x : GKEK.Phase d => u x * k x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1))
  have hTransG := hMP.integral_comp hME
    (fun x : GKEK.Phase d => G x i * k x.q * η x.p)
  have hFubiniU := integral_prod
    (fun y : GKEK.Pos d × GKEK.Pos d =>
      k y.1 * u (GKEK.Phase.mk y.1 y.2) * fderiv ℝ η y.2 (EuclideanSpace.single i 1)) hku_int
  have hFubiniG := integral_prod
    (fun y : GKEK.Pos d × GKEK.Pos d =>
      k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2) hkG_int
  have hA_prod : ∫ q, k q * A q ∂μq =
      ∫ y : GKEK.Pos d × GKEK.Pos d,
        k y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1) ∂μprod := by
    rw [hFubiniU]
    congr 1
    funext q
    simp [A, Qp, μp, integral_const_mul, mul_assoc]
  have hB_prod : ∫ q, k q * B q ∂μq =
      ∫ y : GKEK.Pos d × GKEK.Pos d,
        k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 ∂μprod := by
    rw [hFubiniG]
    congr 1
    funext q
    simp [B, Qp, μp, integral_const_mul, mul_assoc]
  have hTransU' :
      ∫ y : GKEK.Pos d × GKEK.Pos d,
        k y.1 * u (GKEK.Phase.mk y.1 y.2) *
          fderiv ℝ η y.2 (EuclideanSpace.single i 1) ∂μprod =
      ∫ x in phaseProductCube x₀ r_q r_p,
        u x * k x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume := by
    calc
      _ = ∫ y : GKEK.Pos d × GKEK.Pos d,
          u (GKEK.Phase.mk y.1 y.2) * k (GKEK.Phase.mk y.1 y.2).q *
            fderiv ℝ η (GKEK.Phase.mk y.1 y.2).p (EuclideanSpace.single i 1) ∂μprod := by
              apply integral_congr_ae
              filter_upwards with y
              change k y.1 * u (GKEK.Phase.mk y.1 y.2) *
                fderiv ℝ η y.2 (EuclideanSpace.single i 1) =
                u (GKEK.Phase.mk y.1 y.2) * k y.1 *
                  fderiv ℝ η y.2 (EuclideanSpace.single i 1)
              ring_nf
      _ = ∫ x in phaseProductCube x₀ r_q r_p,
          u x * k x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume := hTransU
  have hTransG' :
      ∫ y : GKEK.Pos d × GKEK.Pos d,
        k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 ∂μprod =
      ∫ x in phaseProductCube x₀ r_q r_p, G x i * k x.q * η x.p ∂volume := by
    calc
      _ = ∫ y : GKEK.Pos d × GKEK.Pos d,
          G (GKEK.Phase.mk y.1 y.2) i * k (GKEK.Phase.mk y.1 y.2).q *
            η (GKEK.Phase.mk y.1 y.2).p ∂μprod := by
              apply integral_congr_ae
              filter_upwards with y
              change k y.1 * G (GKEK.Phase.mk y.1 y.2) i * η y.2 =
                G (GKEK.Phase.mk y.1 y.2) i * k y.1 * η y.2
              ring_nf
      _ = ∫ x in phaseProductCube x₀ r_q r_p, G x i * k x.q * η x.p ∂volume := hTransG
  calc
    ∫ x in phaseProductCube x₀ r_q r_p,
        u x * k x.q * fderiv ℝ η x.p (EuclideanSpace.single i 1) ∂volume =
      ∫ q, k q * A q ∂μq := by rw [hA_prod, hTransU']
    _ = -∫ q, k q * B q ∂μq := by
      have heq : (fun q => k q * (A q + B q)) =
          (fun q => k q * A q + k q * B q) := by funext q; ring_nf
      have hsum : ∫ q, k q * A q ∂μq + ∫ q, k q * B q ∂μq = 0 := by
        rw [← integral_add hkA_int hkB_int, ← heq]
        exact hZero
      linarith
    _ = -∫ x in phaseProductCube x₀ r_q r_p,
        G x i * k x.q * η x.p ∂volume := by rw [hB_prod, hTransG']

private theorem phaseTestProductAdjoint {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (φ η : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) (x : GKEK.Phase d) :
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y : GKEK.Phase d => φ y.q * η y.p) x =
      η x.p * inner ℝ x.p (gradient φ x.q) -
        φ x.q * inner ℝ (gradient U x.q + γ • x.p) (gradient η x.p) -
        γ * (d : ℝ) * φ x.q * η x.p -
        γ * ε * φ x.q * Laplacian.laplacian η x.p := by
  have hq : inner ℝ x.p
      (GKEK.gradQ (fun z : ℝ × GKEK.Phase d => φ z.2.q * η z.2.p) (0, x)) =
      η x.p * inner ℝ x.p (gradient φ x.q) := by
    rw [GKEK.gradQ]
    change inner ℝ x.p (gradient (fun q : GKEK.Pos d => φ q * η x.p) x.q) = _
    have hφdiff : DifferentiableAt ℝ φ x.q := hφ.differentiable (by simp) x.q
    have hfun : (fun q : GKEK.Pos d => φ q * η x.p) =
        (fun q => η x.p * φ q) := by
      funext q
      ring_nf
    have hmap : fderiv ℝ (fun q : GKEK.Pos d => φ q * η x.p) x.q =
        η x.p • fderiv ℝ φ x.q := by
      rw [hfun]
      exact fderiv_const_mul hφdiff (η x.p)
    have hderiv : fderiv ℝ (fun q : GKEK.Pos d => φ q * η x.p) x.q x.p =
        η x.p * fderiv ℝ φ x.q x.p := by
      rw [hmap]
      simp [smul_eq_mul]
    simp [inner_gradient_right, hderiv]
  have hp : inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2.q * η z.2.p) (0, x)) =
      φ x.q * inner ℝ (gradient U x.q + γ • x.p) (gradient η x.p) := by
    rw [GKEK.gradP]
    change inner ℝ (gradient U x.q + γ • x.p)
      (gradient (fun p : GKEK.Pos d => φ x.q * η p) x.p) = _
    have hηdiff : DifferentiableAt ℝ η x.p := hη.differentiable (by simp) x.p
    have hmap : fderiv ℝ (fun p : GKEK.Pos d => φ x.q * η p) x.p =
        φ x.q • fderiv ℝ η x.p := fderiv_const_mul hηdiff (φ x.q)
    have hderiv : fderiv ℝ (fun p : GKEK.Pos d => φ x.q * η p) x.p
        (gradient U x.q + γ • x.p) =
        φ x.q * fderiv ℝ η x.p (gradient U x.q + γ • x.p) := by
      rw [hmap]
      simp [smul_eq_mul]
    simp [inner_gradient_right, hderiv]
  have hlap : GKEK.lapP
      (fun z : ℝ × GKEK.Phase d => φ z.2.q * η z.2.p) (0, x) =
      φ x.q * Laplacian.laplacian η x.p := by
    rw [GKEK.lapP]
    change Laplacian.laplacian (φ x.q • η) x.p = _
    have hη2 : ContDiffAt ℝ 2 η x.p := hη.contDiffAt.of_le (by norm_num)
    exact InnerProductSpace.laplacian_smul (φ x.q) hη2
  simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint]
  rw [hq, hp, hlap]
  ring_nf

private theorem partial_eq_gradient_coord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem laplacian_eq_sum_coordinate_second {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f) (x : GKEK.Pos d) :
    Laplacian.laplacian f x = ∑ i : Fin d,
      fderiv ℝ (fun y : GKEK.Pos d =>
        fderiv ℝ f y (EuclideanSpace.single i 1)) x
          (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x
  have hconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d =>
      EuclideanSpace.single i (1 : ℝ)) x := differentiableAt_const _
  rw [fderiv_clm_apply hfd hconst]
  simp

private theorem coordinate_mul_partial {d : ℕ} (f : GKEK.Pos d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ (fun p : GKEK.Pos d => p i * f p) x
      (EuclideanSpace.single i 1) = f x + x i * fderiv ℝ f x
        (EuclideanSpace.single i 1) := by
  have hcoord : fderiv ℝ (fun p : GKEK.Pos d => p i) x
      (EuclideanSpace.single i (1 : ℝ)) = 1 := by
    change fderiv ℝ (fun p : PiLp 2 (fun _ : Fin d => ℝ) => p.ofLp i) x
      (EuclideanSpace.single i (1 : ℝ)) = 1
    rw [(PiLp.hasFDerivAt_apply (p := 2) x i).fderiv]
    simp [PiLp.proj_apply]
  have hcoord_diff : DifferentiableAt ℝ (fun p : GKEK.Pos d => p i) x := by
    fun_prop
  have hfdiff : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  rw [fderiv_fun_mul hcoord_diff hfdiff]
  simp only [add_apply, smul_apply, smul_eq_mul, hcoord]
  ring_nf

private theorem coordinate_mul_gradient_coord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : GKEK.Pos d) (i : Fin d) :
    gradient (fun p : GKEK.Pos d => p i * f p) x i =
      f x + x i * gradient f x i := by
  calc
    gradient (fun p : GKEK.Pos d => p i * f p) x i =
        fderiv ℝ (fun p : GKEK.Pos d => p i * f p) x
          (EuclideanSpace.single i 1) :=
      (partial_eq_gradient_coord (fun p : GKEK.Pos d => p i * f p) x i).symm
    _ = f x + x i * fderiv ℝ f x (EuclideanSpace.single i 1) :=
      coordinate_mul_partial f hf x i
    _ = f x + x i * gradient f x i := by rw [partial_eq_gradient_coord]

private theorem inner_pos_eq_sum {d : ℕ} (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem phaseTestProductAdjoint_sum {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (φ η : GKEK.Pos d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hη : ContDiff ℝ ∞ η) (x : GKEK.Phase d) :
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y : GKEK.Phase d => φ y.q * η y.p) x =
      (∑ i : Fin d, fderiv ℝ φ x.q (EuclideanSpace.single i 1) *
        (x.p i * η x.p)) -
      (∑ i : Fin d, (φ x.q * gradient U x.q i) *
        fderiv ℝ η x.p (EuclideanSpace.single i 1)) -
      γ * (∑ i : Fin d, φ x.q * fderiv ℝ
        (fun p : GKEK.Pos d => p i * η p) x.p (EuclideanSpace.single i 1)) -
      (γ * ε) * (∑ i : Fin d, φ x.q * fderiv ℝ
        (fun p : GKEK.Pos d => fderiv ℝ η p (EuclideanSpace.single i 1)) x.p
          (EuclideanSpace.single i 1)) := by
  rw [phaseTestProductAdjoint U γ ε φ η hφ hη x]
  rw [inner_pos_eq_sum, inner_pos_eq_sum,
    laplacian_eq_sum_coordinate_second η hη x.p]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [partial_eq_gradient_coord]
  simp_rw [Finset.mul_sum]
  simp_rw [coordinate_mul_gradient_coord η hη x.p]
  have hT : (∑ i : Fin d, η x.p * (x.p i * gradient φ x.q i)) =
      ∑ i : Fin d, η x.p * gradient φ x.q i * x.p i := by
    apply Finset.sum_congr rfl
    intro i hi
    ring_nf
  have hcard : (∑ i : Fin d, η x.p * φ x.q * γ) =
      γ * (d : ℝ) * φ x.q * η x.p := by
    simp [Finset.sum_const, Fintype.card_fin]
    ring_nf
  rw [hT]
  simp_rw [add_mul, mul_add]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  rw [← hcard]
  ring_nf

private theorem positionCubePartialFacts {d : ℕ} (c : GKEK.Pos d) (r : ℝ)
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - c i| < r}) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      fderiv ℝ f p (EuclideanSpace.single i 1)) ∧
      HasCompactSupport (fun p : GKEK.Pos d =>
        fderiv ℝ f p (EuclideanSpace.single i 1)) ∧
      tsupport (fun p : GKEK.Pos d =>
        fderiv ℝ f p (EuclideanSpace.single i 1)) ⊆
          {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} := by
  have hfi_smooth : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
      fderiv ℝ f p (EuclideanSpace.single i 1)) := by
    exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have hfi_support : tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ f p (EuclideanSpace.single i 1)) ⊆
        {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} :=
    (tsupport_fderiv_apply_subset ℝ _).trans hfs
  have hfi_compact : HasCompactSupport (fun p : GKEK.Pos d =>
      fderiv ℝ f p (EuclideanSpace.single i 1)) := by
    change IsCompact (tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ f p (EuclideanSpace.single i 1)))
    apply (compactPositionCubeClosure c r).of_isClosed_subset (isClosed_tsupport _)
    exact hfi_support.trans (by
      simpa using (subset_closure :
        {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} ⊆
          closure {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r}))
  exact ⟨hfi_smooth, hfi_compact, hfi_support⟩

private theorem positionCubeCoordinateMulFacts {d : ℕ} (c : GKEK.Pos d) (r : ℝ)
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - c i| < r}) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i * f p) ∧
      HasCompactSupport (fun p : GKEK.Pos d => p i * f p) ∧
      tsupport (fun p : GKEK.Pos d => p i * f p) ⊆
        {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} := by
  have hmul_smooth : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i * f p) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i)).mul hf
  have hmul_support : tsupport (fun p : GKEK.Pos d => p i * f p) ⊆
      {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} :=
    tsupport_mul_subset_right.trans hfs
  have hmul_compact : HasCompactSupport (fun p : GKEK.Pos d => p i * f p) := by
    change IsCompact (tsupport (fun p : GKEK.Pos d => p i * f p))
    apply (compactPositionCubeClosure c r).of_isClosed_subset (isClosed_tsupport _)
    exact hmul_support.trans (by
      simpa using (subset_closure :
        {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r} ⊆
          closure {p : GKEK.Pos d | ∀ k : Fin d, |p k - c k| < r}))
  exact ⟨hmul_smooth, hmul_compact, hmul_support⟩

private theorem phaseProductTestFacts {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (χ η : GKEK.Pos d → ℝ)
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_compact : HasCompactSupport χ)
    (hχ_support : tsupport χ ⊆
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q})
    (hη_smooth : ContDiff ℝ ∞ η) (hη_compact : HasCompactSupport η)
    (hη_support : tsupport η ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}) :
    GKEK.IsPhaseTest (fun x : GKEK.Phase d => χ x.q * η x.p) ∧
      tsupport (fun x : GKEK.Phase d => χ x.q * η x.p) ⊆
        phaseProductCube x₀ r_q r_p := by
  classical
  let ψ : GKEK.Phase d → ℝ := fun x => χ x.q * η x.p
  have hψ_smooth : ContDiff ℝ ∞ ψ := by
    have hq_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
      change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hp_smooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hχq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => χ x.q) := by
      change ContDiff ℝ ∞ (χ ∘ fun x : GKEK.Phase d => x.q)
      exact hχ_smooth.comp hq_smooth
    have hηp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => η x.p) := by
      change ContDiff ℝ ∞ (η ∘ fun x : GKEK.Phase d => x.p)
      exact hη_smooth.comp hp_smooth
    exact hχq.mul hηp
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hK : IsCompact (ePhase ⁻¹' (tsupport χ ×ˢ tsupport η)) := by
    apply ePhase.isCompact_preimage.mpr
    exact hχ_compact.prod hη_compact
  have hψ_support : tsupport ψ ⊆ ePhase ⁻¹' (tsupport χ ×ˢ tsupport η) := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    change ψ x ≠ 0 at hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η
    constructor
    · apply subset_closure
      change χ x.q ≠ 0
      intro hxχ
      apply hx
      simp [ψ, hxχ]
    · apply subset_closure
      change η x.p ≠ 0
      intro hxη
      apply hx
      simp [ψ, hxη]
  have hψ_compact : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    exact hK.of_isClosed_subset (isClosed_tsupport _) hψ_support
  have hψ_cube : tsupport ψ ⊆ phaseProductCube x₀ r_q r_p := by
    intro x hx
    have hx' := hψ_support hx
    change (x.q, x.p) ∈ tsupport χ ×ˢ tsupport η at hx'
    apply (mem_phaseProductCube x₀ x r_q r_p).2
    constructor
    · intro i
      exact hχ_support (show x.q ∈ tsupport χ from hx'.1) i
    · intro i
      exact hη_support (show x.p ∈ tsupport η from hx'.2) i
  exact ⟨⟨hψ_smooth, hψ_compact⟩, hψ_cube⟩

private theorem isFiniteMeasure_restrict_phaseProductCube {d : ℕ}
    (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    IsFiniteMeasure (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) :=
    {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) :=
    {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
    WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
  let K : Set (GKEK.Phase d) := ePhase ⁻¹' (closure Qq ×ˢ closure Qp)
  have hK : IsCompact K := by
    apply ePhase.isCompact_preimage.mpr
    exact (compactPositionCubeClosure x₀.q r_q).prod
      (compactPositionCubeClosure x₀.p r_p)
  have hD : phaseProductCube x₀ r_q r_p ⊆ K := by
    intro x hx
    change (x.q, x.p) ∈ closure Qq ×ˢ closure Qp
    rcases (mem_phaseProductCube x₀ x r_q r_p).mp hx with ⟨hq, hp⟩
    exact ⟨subset_closure hq, subset_closure hp⟩
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact lt_of_le_of_lt (measure_mono hD) hK.measure_lt_top

set_option linter.style.haveILetI false in
private theorem memLp_phaseProductCube_mul_top {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (f : GKEK.Pos d → ℝ) (g : GKEK.Pos d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) :
    MemLp (fun x : GKEK.Phase d => f x.q * g x.p) (⊤ : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  classical
  let Qq : Set (GKEK.Pos d) :=
    {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) :=
    {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  haveI localQqFiniteMeasure : IsFiniteMeasure μq := by
    dsimp [μq, Qq]
    exact isFiniteMeasure_restrict_positionCube x₀.q r_q
  haveI localQpFiniteMeasure : IsFiniteMeasure μp := by
    dsimp [μp, Qp]
    exact isFiniteMeasure_restrict_positionCube x₀.p r_p
  haveI localQqQpProductFiniteMeasure : IsFiniteMeasure μprod := by
    dsimp [μprod]
    infer_instance
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) μprod
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    simpa [μq, μp, μprod, Qq, Qp] using
      phaseProductCube_measurePreserving x₀ r_q r_p
  have hχ : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y.1)
      (⊤ : ℝ≥0∞) μprod := by
    exact hf.comp_fst μp
  have hη : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => g y.2)
      (⊤ : ℝ≥0∞) μprod := by
    exact hg.comp_snd μq
  have hmul : MemLp (fun y : GKEK.Pos d × GKEK.Pos d => f y.1 * g y.2)
      (⊤ : ℝ≥0∞) μprod := by
    have hm : MemLp
        ((fun y : GKEK.Pos d × GKEK.Pos d => f y.1) *
          (fun y : GKEK.Pos d × GKEK.Pos d => g y.2))
        (⊤ : ℝ≥0∞) μprod := hχ.mul hη (r := (⊤ : ℝ≥0∞))
    have heq : (fun y : GKEK.Pos d × GKEK.Pos d => f y.1) *
        (fun y : GKEK.Pos d × GKEK.Pos d => g y.2) =
        (fun y => f y.1 * g y.2) := by
      funext y
      rfl
    rw [heq] at hm
    exact hm
  have hME : MeasurableEmbedding
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2) := by
    let ePhase : GKEK.Phase d ≃ₜ (GKEK.Pos d × GKEK.Pos d) :=
      WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)
    change MeasurableEmbedding (fun y => ePhase.symm y)
    exact ePhase.symm.measurableEmbedding
  have hmul' : MemLp
      (fun x : GKEK.Phase d => f x.q * g x.p) (⊤ : ℝ≥0∞)
      (Measure.map (fun y : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk y.1 y.2) μprod) := by
    apply (hME.memLp_map_measure_iff (g := fun x : GKEK.Phase d => f x.q * g x.p)
      (p := (⊤ : ℝ≥0∞))).2
    simpa [Function.comp_def, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hmul
  rw [hMP.map_eq] at hmul'
  exact hmul'

set_option linter.style.haveILetI false in
private theorem integrable_phase_u_mul_factors {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (u : GKEK.Phase d → ℝ)
    (hu : MemLp u (2 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (f g : GKEK.Pos d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) :
    Integrable (fun x : GKEK.Phase d => u x * f x.q * g x.p)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  haveI localPhaseCubeFiniteMeasure : IsFiniteMeasure
      (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
    isFiniteMeasure_restrict_phaseProductCube x₀ r_q r_p
  have hfg := memLp_phaseProductCube_mul_top x₀ r_q r_p f g hf hg
  have hmul : MemLp (u * (fun x : GKEK.Phase d => f x.q * g x.p))
      (2 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
    hu.mul hfg (r := (2 : ℝ≥0∞))
  have heq : u * (fun x : GKEK.Phase d => f x.q * g x.p) =
      (fun x => u x * f x.q * g x.p) := by
    funext x
    simp only [Pi.mul_apply]
    ring_nf
  rw [heq] at hmul
  exact hmul.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem integrable_phase_Gcoord_mul_factors {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : MemLp G (2 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (f g : GKEK.Pos d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
    (i : Fin d) :
    Integrable (fun x : GKEK.Phase d => G x i * f x.q * g x.p)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  haveI localPhaseCubeFiniteMeasure : IsFiniteMeasure
      (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
    isFiniteMeasure_restrict_phaseProductCube x₀ r_q r_p
  have hfactors := memLp_phaseProductCube_mul_top x₀ r_q r_p f g hf hg
  have hGi_ae : AEStronglyMeasurable (fun x : GKEK.Phase d => G x i)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
      |>.comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hGi : MemLp (fun x : GKEK.Phase d => G x i) (2 : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
    apply hG.norm.of_le_mul (c := 1) hGi_ae
    filter_upwards with x
    simpa using PiLp.norm_apply_le (G x) i
  have hmul : MemLp ((fun x : GKEK.Phase d => G x i) *
      (fun x : GKEK.Phase d => f x.q * g x.p)) (2 : ℝ≥0∞)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
    hGi.mul hfactors (r := (2 : ℝ≥0∞))
  have heq : (fun x : GKEK.Phase d => G x i) *
      (fun x : GKEK.Phase d => f x.q * g x.p) =
      (fun x => G x i * f x.q * g x.p) := by
    funext x
    simp only [Pi.mul_apply]
    ring_nf
  rw [heq] at hmul
  exact hmul.integrable (by norm_num)

private theorem integrable_phase_r_mul_factors {d : ℕ} (x₀ : GKEK.Phase d)
    (r_q r_p : ℝ) (r : GKEK.Phase d → ℝ)
    (hr : MemLp r (1 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (f g : GKEK.Pos d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞)
      (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}))
    (hg : MemLp g (⊤ : ℝ≥0∞)
      (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) :
    Integrable (fun x : GKEK.Phase d => r x * f x.q * g x.p)
      (volume.restrict (phaseProductCube x₀ r_q r_p)) := by
  have hfg := memLp_phaseProductCube_mul_top x₀ r_q r_p f g hf hg
  have hmul : MemLp (r * (fun x : GKEK.Phase d => f x.q * g x.p))
      (1 : ℝ≥0∞) (volume.restrict (phaseProductCube x₀ r_q r_p)) :=
    hr.mul hfg (r := (1 : ℝ≥0∞))
  have heq : r * (fun x : GKEK.Phase d => f x.q * g x.p) =
      (fun x => r x * f x.q * g x.p) := by
    funext x
    simp only [Pi.mul_apply]
    ring_nf
  rw [heq] at hmul
  exact memLp_one_iff_integrable.mp hmul

/-- The bump has zero mass and the prescribed first moments after differentiating it. This is the
moment portion of equation (eq:local-moment-test). -/
theorem local_moment_test_bump_moments {d : ℕ} (p₀ : GKEK.Pos d) (r_p : ℝ)
    (ζ : GKEK.Pos d → ℝ) (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_support : tsupport ζ ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - p₀ i| < r_p})
    (hζ_unit : ∫ p, ζ p ∂volume = 1) (j : Fin d) :
    let Qp : Set (GKEK.Pos d) :=
      {p | ∀ i : Fin d, |p i - p₀ i| < r_p}
    let ζj : GKEK.Pos d → ℝ := fun p => -fderiv ℝ ζ p (EuclideanSpace.single j 1)
    (∫ p in Qp, ζj p ∂volume = 0) ∧
      (∀ i : Fin d, ∫ p in Qp, p i * ζj p ∂volume = if i = j then 1 else 0) := by
  classical
  dsimp
  set Qp : Set (GKEK.Pos d) :=
    {p | ∀ i : Fin d, |p i - p₀ i| < r_p}
  set ζj : GKEK.Pos d → ℝ := fun p => -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  have hQp_meas : MeasurableSet Qp := by
    dsimp [Qp]
    measurability
  have hζ_support_compact : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ)
    apply (compactPositionCubeClosure p₀ r_p).of_isClosed_subset
      (isClosed_tsupport _)
    simpa [Qp] using hζ_support.trans subset_closure
  have hζj_support : tsupport ζj ⊆ tsupport ζ := by
    simpa [ζj] using
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ)))
  have hζj_smooth : ContDiff ℝ ∞ ζj := by
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) :=
      (contDiff_infty_iff_fderiv.mp hζ_smooth).2
    have happly : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) :=
      hfd.clm_apply contDiff_const
    simpa [ζj] using happly.neg
  have hζj_support_compact : HasCompactSupport ζj := by
    change IsCompact (tsupport ζj)
    apply (compactPositionCubeClosure p₀ r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact hζj_support.trans (hζ_support.trans (by
      simpa [Qp] using (subset_closure : Qp ⊆ closure Qp)))
  have hζ_cont : Continuous ζ := hζ_smooth.continuous
  have hζj_cont : Continuous ζj := hζj_smooth.continuous
  have hζ_int : Integrable ζ volume := hζ_cont.integrable_of_hasCompactSupport hζ_support_compact
  have hζj_int : Integrable ζj volume :=
    hζj_cont.integrable_of_hasCompactSupport hζj_support_compact
  have hζderiv_cont : Continuous
      (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) := by
    exact (hζ_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hζderiv_support :
      tsupport (fun p : GKEK.Pos d =>
        fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) ⊆ Qp := by
    exact (tsupport_fderiv_apply_subset ℝ _).trans hζ_support
  have hζderiv_compact : HasCompactSupport
      (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) := by
    change IsCompact (tsupport (fun p : GKEK.Pos d =>
      fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))))
    apply (compactPositionCubeClosure p₀ r_p).of_isClosed_subset
      (isClosed_tsupport _)
    exact hζderiv_support.trans (by
      simpa [Qp] using (subset_closure : Qp ⊆ closure Qp))
  have hζderiv_int : Integrable
      (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) volume :=
    hζderiv_cont.integrable_of_hasCompactSupport hζderiv_compact
  have hζj_restrict : ∫ p in Qp, ζj p ∂volume = ∫ p, ζj p ∂volume := by
    apply integral_eq_integral_of_tsupport_subset hQp_meas hζj_int
    exact hζj_support.trans hζ_support
  have hζj_full : ∫ p, ζj p ∂volume = 0 := by
    have hparts :
        ∫ p : GKEK.Pos d, (1 : ℝ) *
            fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ)) ∂volume =
        -∫ p : GKEK.Pos d,
            fderiv ℝ (fun _ : GKEK.Pos d => (1 : ℝ)) p
              (EuclideanSpace.single j (1 : ℝ)) * ζ p ∂volume := by
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      · simp
      · simpa using hζderiv_int
      · simpa using hζ_int
      · intro p hp
        fun_prop
      · intro p hp
        rcases (contDiff_infty_iff_fderiv.mp hζ_smooth).1 p with ⟨f', hf'⟩
        exact hf'.differentiableAt
    have hD0 : ∫ p, fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ)) ∂volume = 0 := by
      simpa using hparts
    calc
      ∫ p, ζj p ∂volume =
          -(∫ p, fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ)) ∂volume) := by
            simp [ζj, integral_neg]
      _ = 0 := by rw [hD0]; simp
  have hmoment0 : ∫ p in Qp, ζj p ∂volume = 0 := by
    rw [hζj_restrict, hζj_full]
  refine ⟨hmoment0, ?_⟩
  · intro i
    have hpζ_cont : Continuous (fun p : GKEK.Pos d => p i * ζj p) := by
      fun_prop
    have hpζ_compact : HasCompactSupport (fun p : GKEK.Pos d => p i * ζj p) :=
      hζj_support_compact.mul_left
    have hpζ_int : Integrable (fun p : GKEK.Pos d => p i * ζj p) volume :=
      hpζ_cont.integrable_of_hasCompactSupport hpζ_compact
    have hpζplain_cont : Continuous (fun p : GKEK.Pos d => p i * ζ p) := by
      fun_prop
    have hpζplain_compact : HasCompactSupport (fun p : GKEK.Pos d => p i * ζ p) :=
      hζ_support_compact.mul_left
    have hpζplain_int : Integrable (fun p : GKEK.Pos d => p i * ζ p) volume :=
      hpζplain_cont.integrable_of_hasCompactSupport hpζplain_compact
    have hpDζ_cont : Continuous (fun p : GKEK.Pos d =>
        p i * fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) := by
      fun_prop
    have hpDζ_compact : HasCompactSupport (fun p : GKEK.Pos d =>
        p i * fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) :=
      hζderiv_compact.mul_left
    have hpDζ_int : Integrable (fun p : GKEK.Pos d =>
        p i * fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ))) volume :=
      hpDζ_cont.integrable_of_hasCompactSupport hpDζ_compact
    have hcoord_int : Integrable (fun p : GKEK.Pos d =>
        fderiv ℝ (fun p : GKEK.Pos d => p i) p (EuclideanSpace.single j (1 : ℝ)) * ζ p)
        volume := by
      have hc : HasCompactSupport (fun p : GKEK.Pos d =>
          fderiv ℝ (fun p : GKEK.Pos d => p i) p (EuclideanSpace.single j (1 : ℝ)) * ζ p) :=
        hζ_support_compact.mul_left
      have hcont : Continuous (fun p : GKEK.Pos d =>
          fderiv ℝ (fun p : GKEK.Pos d => p i) p (EuclideanSpace.single j (1 : ℝ)) * ζ p) := by
        fun_prop
      exact hcont.integrable_of_hasCompactSupport hc
    have hcoord_smooth : ContDiff ℝ ∞ (fun p : GKEK.Pos d => p i) := by
      fun_prop
    have hparts :
        ∫ p : GKEK.Pos d, p i * fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ)) ∂volume =
        -∫ p : GKEK.Pos d,
          fderiv ℝ (fun p : GKEK.Pos d => p i) p (EuclideanSpace.single j (1 : ℝ)) * ζ p
            ∂volume := by
      apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (f := fun p : GKEK.Pos d => p i) (g := ζ)
        (v := EuclideanSpace.single j (1 : ℝ)) hcoord_int hpDζ_int hpζplain_int
      · intro p hp
        rcases (hcoord_smooth.differentiable (by simp) p) with ⟨f', hf'⟩
        exact hf'.differentiableAt
      · intro p hp
        rcases (contDiff_infty_iff_fderiv.mp hζ_smooth).1 p with ⟨f', hf'⟩
        exact hf'.differentiableAt
    have hfull : ∫ p, p i * ζj p ∂volume = if i = j then 1 else 0 := by
      have hcoord : ∀ p : GKEK.Pos d,
          fderiv ℝ (fun p : GKEK.Pos d => p i) p (EuclideanSpace.single j (1 : ℝ)) =
            if i = j then 1 else 0 := by
        intro p
        change fderiv ℝ (fun p : PiLp 2 (fun _ : Fin d => ℝ) => p.ofLp i) p
            (EuclideanSpace.single j (1 : ℝ)) = _
        rw [(PiLp.hasFDerivAt_apply (p := 2) p i).fderiv]
        simp [PiLp.proj_apply, PiLp.single_apply]
      calc
        ∫ p, p i * ζj p ∂volume =
            -(∫ p, p i * fderiv ℝ ζ p (EuclideanSpace.single j (1 : ℝ)) ∂volume) := by
              simp [ζj, integral_neg]
        _ = ∫ p, fderiv ℝ (fun p : GKEK.Pos d => p i) p
              (EuclideanSpace.single j (1 : ℝ)) * ζ p ∂volume := by rw [hparts]; ring_nf
        _ = if i = j then 1 else 0 := by
          by_cases hij : i = j
          · subst i
            simp [hcoord, hζ_unit]
          · simp [hcoord, hij]
    have hprod_support : tsupport (fun p : GKEK.Pos d => p i * ζj p) ⊆ Qp := by
      exact tsupport_mul_subset_right.trans (hζj_support.trans hζ_support)
    rw [integral_eq_integral_of_tsupport_subset hQp_meas hpζ_int hprod_support, hfull]

set_option linter.unusedVariables false in
/-- Testing the forward equation against the differentiated momentum bump gives its first local
moment identity (equation (eq:local-moment-test)). -/
theorem local_moment_test {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hε_le : ε ≤ 1) (x₀ : GKEK.Phase d) (r_q r_p : ℝ)
    (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hUgrad : GKEK.EssentiallyBoundedVectorOn volume
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q} (gradient U))
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : MemLp u 2 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (hG : MemLp G 2 (volume.restrict (phaseProductCube x₀ r_q r_p)) ∧
      HasWeakMomentumGradientOn (phaseProductCube x₀ r_q r_p) u G)
    (r : GKEK.Phase d → ℝ)
    (hr : MemLp r 1 (volume.restrict (phaseProductCube x₀ r_q r_p)))
    (heq : WeakNegativeGeneratorEquationOn .forward
      (phaseProductCube x₀ r_q r_p) U γ ε u r)
    (ζ : GKEK.Pos d → ℝ) (hζ_smooth : ContDiff ℝ ∞ ζ)
    (hζ_support : tsupport ζ ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})
    (hζ_unit : ∫ p, ζ p ∂volume = 1) (j : Fin d)
    (φ : GKEK.Pos d → ℝ) (hφ_smooth : ContDiff ℝ ∞ φ)
    (hφ_support : tsupport φ ⊆
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}) :
    let Qq : Set (GKEK.Pos d) :=
      {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
    let Qp : Set (GKEK.Pos d) :=
      {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
    let ζj : GKEK.Pos d → ℝ := fun p =>
      -fderiv ℝ ζ p (EuclideanSpace.single j 1)
    (∫ p in Qp, ζj p ∂volume = 0) ∧
      (∀ i : Fin d, ∫ p in Qp, p i * ζj p ∂volume = if i = j then 1 else 0) ∧
      -∫ x in phaseProductCube x₀ r_q r_p,
          u x * ζj x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        ∫ x in phaseProductCube x₀ r_q r_p,
          φ x.q * inner ℝ
            (ζj x.p • (gradient U x.q + γ • x.p) +
              (γ * ε) • gradient ζj x.p) (G x) ∂volume -
          ∫ x in phaseProductCube x₀ r_q r_p,
            r x * φ x.q * ζj x.p ∂volume := by
  classical
  dsimp
  let Qq : Set (GKEK.Pos d) :=
    {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) :=
    {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let D : Set (GKEK.Phase d) := phaseProductCube x₀ r_q r_p
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μD : Measure (GKEK.Phase d) := volume.restrict D
  let η : GKEK.Pos d → ℝ := fun p =>
    -fderiv ℝ ζ p (EuclideanSpace.single j 1)
  let ηi : Fin d → GKEK.Pos d → ℝ := fun i p =>
    fderiv ℝ η p (EuclideanSpace.single i 1)
  let ηii : Fin d → GKEK.Pos d → ℝ := fun i p =>
    fderiv ℝ (ηi i) p (EuclideanSpace.single i 1)
  let θ : Fin d → GKEK.Pos d → ℝ := fun i p => p i * η p
  let θi : Fin d → GKEK.Pos d → ℝ := fun i p =>
    fderiv ℝ (θ i) p (EuclideanSpace.single i 1)
  let φi : Fin d → GKEK.Pos d → ℝ := fun i q =>
    fderiv ℝ φ q (EuclideanSpace.single i 1)
  let T : Fin d → GKEK.Phase d → ℝ := fun i x =>
    u x * φi i x.q * θ i x.p
  let A : Fin d → GKEK.Phase d → ℝ := fun i x =>
    u x * (φ x.q * gradient U x.q i) * ηi i x.p
  let B : Fin d → GKEK.Phase d → ℝ := fun i x =>
    γ * (u x * φ x.q * θi i x.p)
  let C : Fin d → GKEK.Phase d → ℝ := fun i x =>
    (γ * ε) * (u x * φ x.q * ηii i x.p)
  let GU : Fin d → GKEK.Phase d → ℝ := fun i x =>
    G x i * (φ x.q * gradient U x.q i) * η x.p
  let GP : Fin d → GKEK.Phase d → ℝ := fun i x =>
    γ * (G x i * φ x.q * θ i x.p)
  let GD : Fin d → GKEK.Phase d → ℝ := fun i x =>
    (γ * ε) * (G x i * φ x.q * ηi i x.p)
  let Rtest : GKEK.Phase d → ℝ := fun x => r x * φ x.q * η x.p
  have hMoments := local_moment_test_bump_moments x₀.p r_p ζ hζ_smooth
    (by simpa [Qp] using hζ_support) hζ_unit j
  have hη_smooth : ContDiff ℝ ∞ η := by
    dsimp [η]
    have hfd : ContDiff ℝ ∞ (fderiv ℝ ζ) :=
      (contDiff_infty_iff_fderiv.mp hζ_smooth).2
    have happly : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => fderiv ℝ ζ p (EuclideanSpace.single j 1)) :=
      hfd.clm_apply contDiff_const
    exact happly.neg
  have hη_support : tsupport η ⊆ Qp := by
    simpa [η, Qp] using
      (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))).trans hζ_support
  have hη_compact : HasCompactSupport η := by
    change IsCompact (tsupport η)
    apply (compactPositionCubeClosure x₀.p r_p).of_isClosed_subset (isClosed_tsupport _)
    exact hη_support.trans (by simpa [Qp] using (subset_closure : Qp ⊆ closure Qp))
  have hφ_compact : HasCompactSupport φ := by
    change IsCompact (tsupport φ)
    apply (compactPositionCubeClosure x₀.q r_q).of_isClosed_subset (isClosed_tsupport _)
    exact hφ_support.trans (by simpa [Qq] using (subset_closure : Qq ⊆ closure Qq))
  have hφiFacts (i : Fin d) :=
    positionCubePartialFacts x₀.q r_q φ hφ_smooth (by simpa [Qq] using hφ_support) i
  have hηiFacts (i : Fin d) :=
    positionCubePartialFacts x₀.p r_p η hη_smooth (by simpa [Qp] using hη_support) i
  have hηiiFacts (i : Fin d) :=
    positionCubePartialFacts x₀.p r_p (ηi i) (hηiFacts i).1 (hηiFacts i).2.2 i
  have hθFacts (i : Fin d) :=
    positionCubeCoordinateMulFacts x₀.p r_p η hη_smooth
      (by simpa [Qp] using hη_support) i
  have hθiFacts (i : Fin d) :=
    positionCubePartialFacts x₀.p r_p (θ i) (hθFacts i).1 (hθFacts i).2.2 i
  have hφ_top : MemLp φ (⊤ : ℝ≥0∞) μq := by
    have hcont := hφ_smooth.continuous
    simpa [μq, Qq] using hcont.memLp_of_hasCompactSupport hφ_compact
  have hφi_top (i : Fin d) : MemLp (φi i) (⊤ : ℝ≥0∞) μq := by
    simpa [φi, μq, Qq] using
      (hφiFacts i).1.continuous.memLp_of_hasCompactSupport (hφiFacts i).2.1
  have hη_top : MemLp η (⊤ : ℝ≥0∞) μp := by
    simpa [μp, Qp] using hη_smooth.continuous.memLp_of_hasCompactSupport hη_compact
  have hηi_top (i : Fin d) : MemLp (ηi i) (⊤ : ℝ≥0∞) μp := by
    simpa [ηi, μp, Qp] using
      (hηiFacts i).1.continuous.memLp_of_hasCompactSupport (hηiFacts i).2.1
  have hηii_top (i : Fin d) : MemLp (ηii i) (⊤ : ℝ≥0∞) μp := by
    simpa [ηii, ηi, μp, Qp] using
      (hηiiFacts i).1.continuous.memLp_of_hasCompactSupport (hηiiFacts i).2.1
  have hθ_top (i : Fin d) : MemLp (θ i) (⊤ : ℝ≥0∞) μp := by
    simpa [θ, μp, Qp] using
      (hθFacts i).1.continuous.memLp_of_hasCompactSupport (hθFacts i).2.1
  have hθi_top (i : Fin d) : MemLp (θi i) (⊤ : ℝ≥0∞) μp := by
    simpa [θi, θ, μp, Qp] using
      (hθiFacts i).1.continuous.memLp_of_hasCompactSupport (hθiFacts i).2.1
  have hgradU_mem : MemLp (gradient U) (⊤ : ℝ≥0∞) μq := by
    simpa [μq, Qq, GKEK.EssentiallyBoundedVectorOn] using hUgrad
  have hgradUi_top (i : Fin d) : MemLp (fun q : GKEK.Pos d => gradient U q i)
      (⊤ : ℝ≥0∞) μq := by
    have hUi_ae : AEStronglyMeasurable
        (fun q : GKEK.Pos d => gradient U q i) μq := by
      exact (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin d => ℝ) i).continuous
        |>.comp_aestronglyMeasurable hgradU_mem.aestronglyMeasurable
    apply hgradU_mem.norm.of_le_mul (c := 1) hUi_ae
    filter_upwards with q
    simpa using PiLp.norm_apply_le (gradient U q) i
  have hki_top (i : Fin d) : MemLp
      (fun q : GKEK.Pos d => φ q * gradient U q i) (⊤ : ℝ≥0∞) μq := by
    have hm := hφ_top.mul (hgradUi_top i) (r := (⊤ : ℝ≥0∞))
    have heq : φ * (fun q : GKEK.Pos d => gradient U q i) =
        (fun q => φ q * gradient U q i) := by
      funext q
      rfl
    rw [heq] at hm
    exact hm
  have hψFacts := phaseProductTestFacts x₀ r_q r_p φ η hφ_smooth hφ_compact
    (by simpa [Qq] using hφ_support) hη_smooth hη_compact
    (by simpa [Qp] using hη_support)
  rcases hG with ⟨hGmem, hweak⟩
  have hweakU (i : Fin d) :
      ∫ x in D, u x * (φ x.q * gradient U x.q i) * ηi i x.p ∂volume =
        -∫ x in D, G x i * (φ x.q * gradient U x.q i) * η x.p ∂volume := by
    simpa [ηi, D, mul_assoc] using
      weakMomentumTensorTest_memLpCoeff x₀ r_q r_p u G hu hGmem hweak η
        hη_smooth hη_compact (by simpa [Qp] using hη_support) i
        (fun q => φ q * gradient U q i) (by simpa [Qq, μq] using hki_top i)
  have hweakB0 (i : Fin d) :
      ∫ x in D, u x * φ x.q * θi i x.p ∂volume =
        -∫ x in D, G x i * φ x.q * θ i x.p ∂volume := by
    simpa [θi, θ, D, mul_assoc] using
      weakMomentumTensorTest_memLpCoeff x₀ r_q r_p u G hu hGmem hweak (θ i)
        (hθFacts i).1 (hθFacts i).2.1 (hθFacts i).2.2 i φ
        (by simpa [Qq, μq] using hφ_top)
  have hweakC0 (i : Fin d) :
      ∫ x in D, u x * φ x.q * ηii i x.p ∂volume =
        -∫ x in D, G x i * φ x.q * ηi i x.p ∂volume := by
    simpa [ηii, ηi, D, mul_assoc] using
      weakMomentumTensorTest_memLpCoeff x₀ r_q r_p u G hu hGmem hweak (ηi i)
        (hηiFacts i).1 (hηiFacts i).2.1 (hηiFacts i).2.2 i φ
        (by simpa [Qq, μq] using hφ_top)
  have hT_int (i : Fin d) : Integrable (T i) μD := by
    have hi := integrable_phase_u_mul_factors x₀ r_q r_p u hu
      (φi i) (fun p => p i * η p) (by simpa [φi, μq, Qq] using hφi_top i)
      (by simpa [θ, μp, Qp] using hθ_top i)
    simpa [T, φi, θ, mul_assoc] using hi
  have hA_int (i : Fin d) : Integrable (A i) μD := by
    have hi := integrable_phase_u_mul_factors x₀ r_q r_p u hu
      (fun q => φ q * gradient U q i) (ηi i)
      (by simpa [μq, Qq] using hki_top i) (by simpa [ηi, μp, Qp] using hηi_top i)
    simpa [A, ηi, mul_assoc, μD, D] using hi
  have hB_int (i : Fin d) : Integrable (B i) μD := by
    have hi := integrable_phase_u_mul_factors x₀ r_q r_p u hu
      φ (θi i) (by simpa [μq, Qq] using hφ_top)
      (by simpa [θi, μp, Qp] using hθi_top i)
    simpa [B, θi, mul_assoc, μD, D, integral_const_mul] using hi.const_mul γ
  have hC_int (i : Fin d) : Integrable (C i) μD := by
    have hi := integrable_phase_u_mul_factors x₀ r_q r_p u hu
      φ (ηii i) (by simpa [μq, Qq] using hφ_top)
      (by simpa [ηii, μp, Qp] using hηii_top i)
    simpa [C, ηii, mul_assoc, μD, D] using hi.const_mul (γ * ε)
  have hGU_int (i : Fin d) : Integrable (GU i) μD := by
    exact integrable_phase_Gcoord_mul_factors x₀ r_q r_p G hGmem
      (fun q => φ q * gradient U q i) η (hki_top i) hη_top i
  have hGP_int (i : Fin d) : Integrable (GP i) μD := by
    have hi := integrable_phase_Gcoord_mul_factors x₀ r_q r_p G hGmem φ (θ i)
      hφ_top (hθ_top i) i
    simpa [GP, θ, mul_assoc] using hi.const_mul γ
  have hGD_int (i : Fin d) : Integrable (GD i) μD := by
    have hi := integrable_phase_Gcoord_mul_factors x₀ r_q r_p G hGmem φ (ηi i)
      hφ_top (hηi_top i) i
    simpa [GD, ηi, mul_assoc] using hi.const_mul (γ * ε)
  have hR_int : Integrable Rtest μD := by
    exact integrable_phase_r_mul_factors x₀ r_q r_p r hr φ η hφ_top hη_top
  have hweakA (i : Fin d) :
      ∫ x, A i x ∂μD = -∫ x, GU i x ∂μD := by
    simpa [A, GU, μD, D, ηi, mul_assoc] using hweakU i
  have hweakB (i : Fin d) :
      ∫ x, B i x ∂μD = -∫ x, GP i x ∂μD := by
    calc
      ∫ x, B i x ∂μD = γ * ∫ x in D, u x * φ x.q * θi i x.p ∂volume := by
        simp [B, μD, D, integral_const_mul]
      _ = -(γ * ∫ x in D, G x i * φ x.q * θ i x.p ∂volume) := by
        rw [hweakB0 i]
        ring_nf
      _ = -∫ x, GP i x ∂μD := by
        simp [GP, μD, D, integral_const_mul]
  have hweakC (i : Fin d) :
      ∫ x, C i x ∂μD = -∫ x, GD i x ∂μD := by
    calc
      ∫ x, C i x ∂μD = (γ * ε) * ∫ x in D, u x * φ x.q * ηii i x.p ∂volume := by
        simp [C, μD, D, integral_const_mul, mul_assoc]
      _ = -((γ * ε) * ∫ x in D, G x i * φ x.q * ηi i x.p ∂volume) := by
        rw [hweakC0 i]
        ring_nf
      _ = -∫ x, GD i x ∂μD := by
        simp [GD, μD, D, integral_const_mul, mul_assoc]
  have hTsum_int : Integrable (fun x => ∑ i : Fin d, T i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hT_int i)
  have hAsum_int : Integrable (fun x => ∑ i : Fin d, A i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hA_int i)
  have hBsum_int : Integrable (fun x => ∑ i : Fin d, B i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hB_int i)
  have hCsum_int : Integrable (fun x => ∑ i : Fin d, C i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hC_int i)
  have hGUsum_int : Integrable (fun x => ∑ i : Fin d, GU i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hGU_int i)
  have hGPsum_int : Integrable (fun x => ∑ i : Fin d, GP i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hGP_int i)
  have hGDsum_int : Integrable (fun x => ∑ i : Fin d, GD i x) μD :=
    integrable_finsetSum Finset.univ (by
      intro i hi
      exact hGD_int i)
  have hTsum_integral :
      ∫ x, (∑ i : Fin d, T i x) ∂μD = ∑ i : Fin d, ∫ x, T i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hT_int i))
  have hAsum_integral :
      ∫ x, (∑ i : Fin d, A i x) ∂μD = ∑ i : Fin d, ∫ x, A i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hA_int i))
  have hBsum_integral :
      ∫ x, (∑ i : Fin d, B i x) ∂μD = ∑ i : Fin d, ∫ x, B i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hB_int i))
  have hCsum_integral :
      ∫ x, (∑ i : Fin d, C i x) ∂μD = ∑ i : Fin d, ∫ x, C i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hC_int i))
  have hGU_integral :
      ∫ x, (∑ i : Fin d, GU i x) ∂μD = ∑ i : Fin d, ∫ x, GU i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hGU_int i))
  have hGP_integral :
      ∫ x, (∑ i : Fin d, GP i x) ∂μD = ∑ i : Fin d, ∫ x, GP i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hGP_int i))
  have hGD_integral :
      ∫ x, (∑ i : Fin d, GD i x) ∂μD = ∑ i : Fin d, ∫ x, GD i x ∂μD := by
    simpa using (integral_finsetSum (μ := μD) Finset.univ
      (fun i hi => hGD_int i))
  have hEqTest := heq.2.2.2 (fun x : GKEK.Phase d => φ x.q * η x.p)
    hψFacts.1 hψFacts.2
  have hEqTest' :
      ∫ x, u x * (-phaseLebesgueAdjointFor .forward U γ ε
        (fun y : GKEK.Phase d => φ y.q * η y.p) x) ∂μD =
        ∫ x, Rtest x ∂μD := by
    change (∫ x in D, u x * (-phaseLebesgueAdjointFor .forward U γ ε
        (fun y : GKEK.Phase d => φ y.q * η y.p) x) ∂volume) =
      ∫ x in D, Rtest x ∂volume
    calc
      _ = ∫ x in D, u x * (-phaseLebesgueAdjointFor .forward U γ ε
          (fun y : GKEK.Phase d => φ y.q * η y.p) x) ∂volume := rfl
      _ = ∫ x in D, r x * (φ x.q * η x.p) ∂volume := hEqTest
      _ = ∫ x in D, Rtest x ∂volume := by
        apply setIntegral_congr_ae
        · exact heq.1.measurableSet
        · filter_upwards with x
          intro hx
          simp [Rtest]
          ring_nf
  have hGeneratorPoint (x : GKEK.Phase d) :
      u x * (-phaseLebesgueAdjointFor .forward U γ ε
        (fun y : GKEK.Phase d => φ y.q * η y.p) x) =
        (∑ i : Fin d, T i x) - (∑ i : Fin d, A i x) -
          (∑ i : Fin d, B i x) - (∑ i : Fin d, C i x) := by
    rw [phaseTestProductAdjoint_sum U γ ε φ η hφ_smooth hη_smooth x]
    simp [T, A, B, C, θ, θi, ηi, ηii, φi, Finset.mul_sum,
      mul_assoc, mul_left_comm, mul_sub]
  have hGeneratorInt :
      ∫ x, (∑ i : Fin d, T i x) - (∑ i : Fin d, A i x) -
        (∑ i : Fin d, B i x) - (∑ i : Fin d, C i x) ∂μD =
        ∫ x, Rtest x ∂μD := by
    calc
      _ = ∫ x, u x * (-phaseLebesgueAdjointFor .forward U γ ε
          (fun y : GKEK.Phase d => φ y.q * η y.p) x) ∂μD := by
            apply integral_congr_ae
            filter_upwards with x
            exact (hGeneratorPoint x).symm
      _ = ∫ x, Rtest x ∂μD := hEqTest'
  have hSumA : (∑ i : Fin d, ∫ x, A i x ∂μD) =
      -(∑ i : Fin d, ∫ x, GU i x ∂μD) := by
    calc
      _ = ∑ i : Fin d, (-(∫ x, GU i x ∂μD)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hweakA i
      _ = _ := by simp
  have hSumB : (∑ i : Fin d, ∫ x, B i x ∂μD) =
      -(∑ i : Fin d, ∫ x, GP i x ∂μD) := by
    calc
      _ = ∑ i : Fin d, (-(∫ x, GP i x ∂μD)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hweakB i
      _ = _ := by simp
  have hSumC : (∑ i : Fin d, ∫ x, C i x ∂μD) =
      -(∑ i : Fin d, ∫ x, GD i x ∂μD) := by
    calc
      _ = ∑ i : Fin d, (-(∫ x, GD i x ∂μD)) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hweakC i
      _ = _ := by simp
  have hGeneratorInt' :
      (∑ i : Fin d, ∫ x, T i x ∂μD) -
        (∑ i : Fin d, ∫ x, A i x ∂μD) -
        (∑ i : Fin d, ∫ x, B i x ∂μD) -
        (∑ i : Fin d, ∫ x, C i x ∂μD) = ∫ x, Rtest x ∂μD := by
    have hSplitA :
        ∫ x, (∑ i : Fin d, T i x) - (∑ i : Fin d, A i x) ∂μD =
          (∫ x, ∑ i : Fin d, T i x ∂μD) - (∫ x, ∑ i : Fin d, A i x ∂μD) :=
      integral_sub hTsum_int hAsum_int
    have hSplitB :
        ∫ x, ((∑ i : Fin d, T i x) - (∑ i : Fin d, A i x)) -
          (∑ i : Fin d, B i x) ∂μD =
          (∫ x, (∑ i : Fin d, T i x) - (∑ i : Fin d, A i x) ∂μD) -
            (∫ x, ∑ i : Fin d, B i x ∂μD) :=
      integral_sub (hTsum_int.sub hAsum_int) hBsum_int
    have hSplitC :
        ∫ x, (((∑ i : Fin d, T i x) - (∑ i : Fin d, A i x)) -
          (∑ i : Fin d, B i x)) - (∑ i : Fin d, C i x) ∂μD =
          (∫ x, ((∑ i : Fin d, T i x) - (∑ i : Fin d, A i x)) -
            (∑ i : Fin d, B i x) ∂μD) - (∫ x, ∑ i : Fin d, C i x ∂μD) :=
      integral_sub ((hTsum_int.sub hAsum_int).sub hBsum_int) hCsum_int
    calc
      _ = (((∫ x, ∑ i : Fin d, T i x ∂μD) -
          (∫ x, ∑ i : Fin d, A i x ∂μD)) -
          (∫ x, ∑ i : Fin d, B i x ∂μD)) -
          (∫ x, ∑ i : Fin d, C i x ∂μD) := by
            rw [hTsum_integral, hAsum_integral, hBsum_integral, hCsum_integral]
      _ = ∫ x, (((∑ i : Fin d, T i x) - (∑ i : Fin d, A i x)) -
          (∑ i : Fin d, B i x)) - (∑ i : Fin d, C i x) ∂μD := by
            rw [← hSplitA, ← hSplitB, ← hSplitC]
      _ = ∫ x, Rtest x ∂μD := hGeneratorInt
  have hTargetPoint (x : GKEK.Phase d) :
      φ x.q * inner ℝ
          (η x.p • (gradient U x.q + γ • x.p) +
            (γ * ε) • gradient η x.p) (G x) =
        ((∑ i : Fin d, GU i x) + (∑ i : Fin d, GP i x)) +
          (∑ i : Fin d, GD i x) := by
    rw [inner_pos_eq_sum]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [GU, GP, GD, ηi, θ]
    rw [← partial_eq_gradient_coord η x.p i]
    ring_nf
  have hTargetIntegral :
      ∫ x in D, φ x.q * inner ℝ
          (η x.p • (gradient U x.q + γ • x.p) +
            (γ * ε) • gradient η x.p) (G x) ∂volume =
        (∑ i : Fin d, ∫ x, GU i x ∂μD) +
          (∑ i : Fin d, ∫ x, GP i x ∂μD) +
          (∑ i : Fin d, ∫ x, GD i x ∂μD) := by
    calc
      _ = ∫ x, ((∑ i : Fin d, GU i x) + (∑ i : Fin d, GP i x)) +
          (∑ i : Fin d, GD i x) ∂μD := by
            apply integral_congr_ae
            filter_upwards with x
            exact hTargetPoint x
      _ = _ := by
        calc
          _ = (∫ x, (∑ i : Fin d, GU i x) + (∑ i : Fin d, GP i x) ∂μD) +
              (∫ x, ∑ i : Fin d, GD i x ∂μD) :=
                integral_add (hGUsum_int.add hGPsum_int) hGDsum_int
          _ = _ := by
            rw [integral_add hGUsum_int hGPsum_int,
              hGU_integral, hGP_integral, hGD_integral]
  have hTransportPoint (x : GKEK.Phase d) :
      u x * η x.p * inner ℝ x.p (gradient φ x.q) =
        ∑ i : Fin d, T i x := by
    rw [inner_pos_eq_sum]
    simp_rw [← partial_eq_gradient_coord φ x.q]
    simp [T, φi, θ, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  have hTransportIntegral :
      -∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        -(∑ i : Fin d, ∫ x, T i x ∂μD) := by
    rw [show (∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume) =
      ∫ x, (∑ i : Fin d, T i x) ∂μD by
        apply integral_congr_ae
        filter_upwards with x
        exact hTransportPoint x]
    rw [hTsum_integral]
  have hFinal :
      -(∑ i : Fin d, ∫ x, T i x ∂μD) =
        (∑ i : Fin d, ∫ x, GU i x ∂μD) +
          (∑ i : Fin d, ∫ x, GP i x ∂μD) +
          (∑ i : Fin d, ∫ x, GD i x ∂μD) - ∫ x, Rtest x ∂μD := by
    rw [hSumA, hSumB, hSumC] at hGeneratorInt'
    linarith
  refine ⟨hMoments.1, hMoments.2, ?_⟩
  calc
    -∫ x in D, u x * η x.p * inner ℝ x.p (gradient φ x.q) ∂volume =
        -(∑ i : Fin d, ∫ x, T i x ∂μD) := hTransportIntegral
    _ = (∑ i : Fin d, ∫ x, GU i x ∂μD) +
          (∑ i : Fin d, ∫ x, GP i x ∂μD) +
          (∑ i : Fin d, ∫ x, GD i x ∂μD) - ∫ x, Rtest x ∂μD := hFinal
    _ = (∫ x in D, φ x.q * inner ℝ
          (η x.p • (gradient U x.q + γ • x.p) +
            (γ * ε) • gradient η x.p) (G x) ∂volume) -
        ∫ x in D, r x * φ x.q * η x.p ∂volume := by
          rw [← hTargetIntegral]

end GKEK.Internal.Wells

end
