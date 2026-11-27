/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import GeometricKineticEK.Helper.Regularity.KrThmAMoser
public import GeometricKineticEK.Helper.Regularity.KrThmASmallExponents

/-! # The local upper bound for kinetic subsolutions -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private def localUpperBoundTranslate {d : ℕ} (z₀ : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => GKEK.kolmogorovMul z₀ z

private theorem localUpperBoundInvMulLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
      (GKEK.kolmogorovMul z₀ z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply WithLp.ofLp_injective 2
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd,
      neg_add_cancel_left, smul_neg]
    apply Prod.ext
    · change -WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 +
        (WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2) +
        -((z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem localUpperBoundMulInvLeft {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) z) = z := by
  ext
  · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
  · apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
      GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p, WithLp.ofLp_snd, smul_neg,
      add_neg_cancel_left, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
      Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply]
    apply Prod.ext
    · change (WithLp.fst z₀.2 +
          (-WithLp.fst z₀.2 + z₀.1 • WithLp.snd z₀.2 + WithLp.fst z.2 +
            -(z.1 • WithLp.snd z₀.2)) +
          (-z₀.1 + z.1) • WithLp.snd z₀.2) = WithLp.fst z.2
      module
    · rfl

private theorem localUpperBoundTranslateInjective {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) :
    Function.Injective (localUpperBoundTranslate z₀) := by
  intro x y hxy
  have h := congrArg (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)) hxy
  simpa [localUpperBoundTranslate, localUpperBoundInvMulLeft] using h

private theorem localUpperBoundTranslateImage {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ =
      localUpperBoundTranslate z₀ ''
        GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) := by
  have htranslate0 : GKEK.kolmogorovLeftTranslate
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
        (id : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
    funext z
    change GKEK.kolmogorovMul (0, (0 : GKEK.Phase d)) z = z
    apply Prod.ext
    · simp [GKEK.kolmogorovMul]
    · change GKEK.Phase.mk (0 + z.2.q + z.1 • (0 : GKEK.Pos d))
        (0 + z.2.p) = z.2
      simp only [smul_zero, add_zero, zero_add]
      change WithLp.toLp 2 (WithLp.fst z.2, WithLp.snd z.2) = z.2
      exact WithLp.toLp_ofLp 2 z.2
  have hzero : GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0) = GKEK.kineticDilation r hr ''
        (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
    have hbase := (GKEK.Internal.Regularity.cylinders (d := d) r hr
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0)).2.2.1
    rw [htranslate0] at hbase
    simpa using hbase
  have hcenter := (GKEK.Internal.Regularity.cylinders (d := d) r hr z₀).2.2.1
  rw [← hzero] at hcenter
  change GKEK.kineticCylinder r hr z₀ =
    GKEK.kolmogorovLeftTranslate z₀ ''
      GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) at hcenter
  have htrans : localUpperBoundTranslate z₀ = GKEK.kolmogorovLeftTranslate z₀ := by
    rfl
  rw [htrans]
  exact hcenter

private theorem localUpperBoundTranslateZero {d : ℕ} :
    localUpperBoundTranslate (d := d)
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
        (id : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
  funext z
  change GKEK.kolmogorovMul (0, (0 : GKEK.Phase d)) z = z
  apply Prod.ext
  · simp [GKEK.kolmogorovMul]
  · change GKEK.Phase.mk
      (0 + z.2.q + z.1 • (0 : GKEK.Pos d)) (0 + z.2.p) = z.2
    simp only [smul_zero, add_zero, zero_add]
    change WithLp.toLp 2 (WithLp.fst z.2, WithLp.snd z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2

private theorem localUpperBoundDilationOne {d : ℕ} (z : ℝ × GKEK.Phase d) :
    GKEK.kineticDilation (d := d) 1 (by norm_num) z = z := by
  change (1 ^ 2 * z.1, GKEK.Phase.mk (1 ^ 3 • z.2.q) (1 • z.2.p)) = z
  apply Prod.ext
  · norm_num
  · simp only [one_pow, one_smul]
    change WithLp.toLp 2 (WithLp.fst z.2, WithLp.snd z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2

private theorem localUpperBoundTranslatePreimage {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    localUpperBoundTranslate z₀ ⁻¹' GKEK.kineticCylinder r hr z₀ =
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0) := by
  let Q₁ := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have htranslate0 : GKEK.kolmogorovLeftTranslate
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
        (id : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) := by
    change localUpperBoundTranslate (d := d)
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) = _
    exact localUpperBoundTranslateZero
  have hzero : GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0) = GKEK.kineticDilation r hr '' Q₁ := by
    have hbase := (GKEK.Internal.Regularity.cylinders (d := d) r hr
      (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0)).2.2.1
    rw [htranslate0] at hbase
    simpa [Q₁] using hbase
  have himage := localUpperBoundTranslateImage r hr z₀
  rw [himage]
  exact Set.preimage_image_eq _ (localUpperBoundTranslateInjective z₀)

private theorem localUpperBoundTranslateInvPreimage {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    localUpperBoundTranslate (GKEK.kolmogorovInv z₀) ⁻¹'
        GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) =
      GKEK.kineticCylinder r hr z₀ := by
  let Φ := localUpperBoundTranslate z₀
  let Ψ := localUpperBoundTranslate (GKEK.kolmogorovInv z₀)
  have himage := localUpperBoundTranslateImage r hr z₀
  ext y
  constructor
  · intro hy
    rw [himage]
    refine ⟨Ψ y, hy, ?_⟩
    change GKEK.kolmogorovMul z₀
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀) y) = y
    exact localUpperBoundMulInvLeft z₀ y
  · intro hy
    rw [himage] at hy
    rcases hy with ⟨x, hx, hxy⟩
    have hinv : Ψ y = x := by
      calc
        Ψ y = Ψ (Φ x) := congrArg Ψ hxy.symm
        _ = x := by
          change GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
            (GKEK.kolmogorovMul z₀ x) = x
          exact localUpperBoundInvMulLeft z₀ x
    change Ψ y ∈ GKEK.kineticCylinder (d := d) r hr
      (0, GKEK.Phase.mk 0 0)
    rw [hinv]
    exact hx

private theorem localUpperBoundOpenTranslatePreimage {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    localUpperBoundTranslate z₀ ⁻¹' GKEK.kineticOpenCylinder r hr z₀ =
      GKEK.kineticOpenCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0) := by
  ext z
  change GKEK.kolmogorovMul z₀ z ∈ GKEK.kineticOpenCylinder r hr z₀ ↔
    z ∈ GKEK.kineticOpenCylinder r hr (0, GKEK.Phase.mk 0 0)
  have hmul := (GKEK.Internal.Regularity.groupLaw z₀ z).1
  rw [hmul]
  simp only [GKEK.kineticOpenCylinder, GKEK.Phase.q, WithLp.ofLp_fst,
    GKEK.Phase.p, WithLp.ofLp_snd, GKEK.Phase.mk,
    WithLp.toLp_fst, WithLp.toLp_snd,
    Set.mem_ofPred_eq, zero_sub, sub_zero, smul_zero] at ⊢
  constructor <;> intro hz
  · rcases hz with ⟨hlo, hhi, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hqeq : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - (z₀.1 + z.1 - z₀.1) • WithLp.snd z₀.2 =
          WithLp.fst z.2 := by module
      rw [hqeq] at hq
      simpa using hq
    · have hpeq : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hpeq] at hp
      simpa using hp
  · rcases hz with ⟨hlo, hhi, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · have hqeq : WithLp.fst z₀.2 + WithLp.fst z.2 + z.1 • WithLp.snd z₀.2 -
          WithLp.fst z₀.2 - (z₀.1 + z.1 - z₀.1) • WithLp.snd z₀.2 =
          WithLp.fst z.2 := by module
      rw [hqeq]
      simpa using hq
    · have hpeq : WithLp.snd z₀.2 + WithLp.snd z.2 - WithLp.snd z₀.2 =
          WithLp.snd z.2 := by module
      rw [hpeq]
      simpa using hp

private theorem localUpperBoundTranslateMeasurePreserving {d : ℕ}
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurePreserving (localUpperBoundTranslate z₀) volume volume := by
  have hmeas : Measurable (localUpperBoundTranslate z₀) := by
    fun_prop [localUpperBoundTranslate, GKEK.kolmogorovMul,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap : Measure.map (localUpperBoundTranslate z₀) volume = volume := by
    have hfun : (fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation (d := d) 1 (by norm_num) z)) =
        localUpperBoundTranslate z₀ := by
      funext z
      change GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation (d := d) 1 (by norm_num) z) =
          GKEK.kolmogorovMul z₀ z
      rw [localUpperBoundDilationOne]
    rw [← hfun]
    simpa using
      (GKEK.Internal.Regularity.pullbackMapVolume (d := d) 1 (by norm_num) z₀)
  exact ⟨hmeas, hmap⟩

private theorem localUpperBound_transferAE {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (P : ℝ × GKEK.Phase d → Prop)
    (hP : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)), P z) :
    ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      P (localUpperBoundTranslate (GKEK.kolmogorovInv z₀) z) := by
  let Ψ := localUpperBoundTranslate (GKEK.kolmogorovInv z₀)
  let Qc := GKEK.kineticCylinder r hr z₀
  let Q0 := GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  have hmaps : MapsTo Ψ Qc Q0 := by
    intro z hz
    have hz' : z ∈ Ψ ⁻¹' Q0 := by
      rw [localUpperBoundTranslateInvPreimage r hr z₀]
      exact hz
    exact hz'
  have hqmp : QuasiMeasurePreserving Ψ
      (volume.restrict Qc) (volume.restrict Q0) :=
    (MeasurePreserving.quasiMeasurePreserving
      (localUpperBoundTranslateMeasurePreserving (GKEK.kolmogorovInv z₀))).restrict hmaps
  simpa [Ψ, Qc, Q0] using hqmp.ae hP

private theorem localUpperBoundCylinderMeasurable {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem localUpperBound_cylinderVolumeEq {d : ℕ} (R : ℝ)
    (hR : 0 < R) (z₀ : ℝ × GKEK.Phase d) :
    volume (GKEK.kineticCylinder R hR z₀) =
      volume (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  let Φ := localUpperBoundTranslate z₀
  let Qc := GKEK.kineticCylinder R hR z₀
  let Q0 := GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)
  have hMP := localUpperBoundTranslateMeasurePreserving z₀
  have hpre : Φ ⁻¹' Qc = Q0 := by
    simpa [Φ, Qc, Q0] using localUpperBoundTranslatePreimage R hR z₀
  calc
    volume Qc = (Measure.map Φ volume) Qc := by rw [hMP.map_eq]
    _ = volume (Φ ⁻¹' Qc) := Measure.map_apply hMP.measurable
      (localUpperBoundCylinderMeasurable R hR z₀)
    _ = volume Q0 := by rw [hpre]

private theorem localUpperBoundCylinderMono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem localUpperBoundCylinderBounded {d : ℕ} (R : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ R ^ 3 := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ R := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
    have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R - 1)]
    rw [abs_le]
    constructor <;> linarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.fst z.2, WithLp.snd z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by
        have hR3 : R ^ 3 ≤ 1 := pow_le_one₀ hR.le hR1
        linarith [hq', hp', hR1, hR3]

private theorem localUpperBoundCylinderMeasureLtTop {d : ℕ} (R : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1) :
    volume (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) < ⊤ :=
  (localUpperBoundCylinderBounded R hR hR1).measure_lt_top

private theorem localUpperBound_eLpNormTranslate {d : ℕ} {β : Type*}
    [NormedAddCommGroup β] [NormedSpace ℝ β] [MeasurableSpace β] [BorelSpace β]
    (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (g : ℝ × GKEK.Phase d → β) (p : ℝ≥0∞)
    (hg : MemLp g p
      (volume.restrict (GKEK.kineticCylinder r hr z₀))) :
    eLpNorm (fun z => g (localUpperBoundTranslate z₀ z)) p
        (volume.restrict
          (GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0))) =
      eLpNorm g p (volume.restrict (GKEK.kineticCylinder r hr z₀)) := by
  let Qc := GKEK.kineticCylinder r hr z₀
  let Q0 := GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  let Φ := localUpperBoundTranslate z₀
  have hQc : MeasurableSet Qc := localUpperBoundCylinderMeasurable r hr z₀
  have hQ0 : MeasurableSet Q0 :=
    localUpperBoundCylinderMeasurable r hr (0, GKEK.Phase.mk 0 0)
  have hpre : Φ ⁻¹' Qc = Q0 := by
    simpa [Qc, Q0, Φ] using localUpperBoundTranslatePreimage r hr z₀
  have hindicator : (Qc.indicator g) ∘ Φ = Q0.indicator (g ∘ Φ) := by
    funext z
    by_cases hz : z ∈ Q0
    · have hΦz : Φ z ∈ Qc := by
        have hz' : z ∈ Φ ⁻¹' Qc := by simpa [hpre] using hz
        exact hz'
      simp [Function.comp_apply, Set.indicator, hz, hΦz]
    · have hΦz : Φ z ∉ Qc := by
        intro h
        apply hz
        have hz' : z ∈ Φ ⁻¹' Qc := h
        simpa [hpre] using hz'
      simp [Function.comp_apply, Set.indicator, hz, hΦz]
  have hmem : MemLp (Qc.indicator g) p volume :=
    (memLp_indicator_iff_restrict hQc.nullMeasurableSet).2 hg
  calc
    eLpNorm (fun z => g (Φ z)) p (volume.restrict Q0) =
        eLpNorm (Q0.indicator (g ∘ Φ)) p volume := by
          symm
          exact eLpNorm_indicator_eq_eLpNorm_restrict hQ0.nullMeasurableSet
    _ = eLpNorm ((Qc.indicator g) ∘ Φ) p volume := by rw [← hindicator]
    _ = eLpNorm (Qc.indicator g) p volume :=
      eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable
        (localUpperBoundTranslateMeasurePreserving z₀)
    _ = eLpNorm g p (volume.restrict Qc) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hQc.nullMeasurableSet

private theorem localUpperBound_normalize {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d)
    (lam Λ : ℝ) (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : CoefficientClass lam Λ A B S)
    (hH : GKEK.IsKineticCylinderH R hR z₀ f)
    (hweak : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder R hR z₀) A B S f)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder R hR z₀), 0 ≤ f z) :
    let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := localUpperBoundTranslate z₀
    CoefficientClass lam Λ (fun z => A (Φ z)) (fun z => B (Φ z))
      (fun z => S (Φ z)) ∧
    GKEK.IsKineticCylinderH R hR zero (fun z => f (Φ z)) ∧
    GKEK.IsWeakSubsolution (GKEK.kineticOpenCylinder R hR zero)
      (fun z => A (Φ z)) (fun z => B (Φ z)) (fun z => S (Φ z))
      (fun z => f (Φ z)) ∧
    (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder R hR zero),
      0 ≤ f (Φ z)) := by
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := localUpperBoundTranslate z₀
  let QR := GKEK.kineticCylinder R hR z₀
  let Q0 := GKEK.kineticCylinder (d := d) R hR zero
  have hpre : Φ ⁻¹' QR = Q0 := by
    simpa [Φ, QR, Q0, zero] using localUpperBoundTranslatePreimage R hR z₀
  have hmaps : MapsTo Φ Q0 QR := by
    intro z hz
    have hz' : z ∈ Φ ⁻¹' QR := by rw [hpre]; exact hz
    exact hz'
  have hqmp := (MeasurePreserving.quasiMeasurePreserving
    (localUpperBoundTranslateMeasurePreserving z₀)).restrict hmaps
  have hnonneg0 : ∀ᵐ z ∂volume.restrict Q0, 0 ≤ f (Φ z) := by
    simpa [Φ, QR, Q0] using hqmp.ae hnonneg
  rcases hH with ⟨G, hf2, hG2, hweakG⟩
  have hweakG0 : GKEK.HasWeakMomentumGradientSpacetimeOn
      (GKEK.kineticOpenCylinder R hR zero) (fun z => f (Φ z))
      (fun z => G (Φ z)) := by
    have h := GKEK.Internal.Regularity.pullbackWeakMomentumGradientOn
      (d := d) 1 (by norm_num) z₀ (GKEK.kineticOpenCylinder R hR z₀)
      f G hweakG
    have hmapEq : (fun z => GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation (d := d) 1 (by norm_num) z)) = Φ := by
      funext z
      change GKEK.kolmogorovMul z₀
        (GKEK.kineticDilation (d := d) 1 (by norm_num) z) =
        localUpperBoundTranslate z₀ z
      rw [localUpperBoundDilationOne]
      rfl
    rw [hmapEq] at h
    simpa [Φ, zero, localUpperBoundTranslate, localUpperBoundDilationOne,
      localUpperBoundOpenTranslatePreimage, Function.comp_def] using h
  have hf2zero : MemLp (fun z => f (Φ z)) 2 (volume.restrict Q0) := by
    rw [memLp_iff]
    rw [localUpperBound_eLpNormTranslate R hR z₀ f 2 hf2]
    exact hf2.eLpNorm_lt_top
  have hG2zero : MemLp (fun z => G (Φ z)) 2 (volume.restrict Q0) := by
    rw [memLp_iff]
    rw [localUpperBound_eLpNormTranslate R hR z₀ G 2 hG2]
    exact hG2.eLpNorm_lt_top
  have hH0 : GKEK.IsKineticCylinderH R hR zero (fun z => f (Φ z)) :=
    ⟨fun z => G (Φ z), hf2zero, hG2zero, hweakG0⟩
  have hcoef0 : CoefficientClass lam Λ (fun z => A (Φ z))
      (fun z => B (Φ z)) (fun z => S (Φ z)) := by
    have h := GKEK.Internal.Regularity.pullbackCoefficientClass
      (d := d) lam Λ 1 (by norm_num) z₀ A B S hcoef
    simpa [Φ, localUpperBoundTranslate, localUpperBoundDilationOne] using h
  rcases hweak with ⟨Gsub, hsub⟩
  have hsub0 := GKEK.Internal.Regularity.pullbackWeakSubsolutionOn
    (d := d) 1 (by norm_num) z₀ (GKEK.kineticOpenCylinder R hR z₀)
    lam Λ A B S f hcoef Gsub hsub
  have hmapEq : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation (d := d) 1 (by norm_num) z)) = Φ := by
    funext z
    change GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation (d := d) 1 (by norm_num) z) =
      localUpperBoundTranslate z₀ z
    rw [localUpperBoundDilationOne]
    rfl
  rw [hmapEq] at hsub0
  have hweak0 : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder R hR zero)
      (fun z => A (Φ z)) (fun z => B (Φ z)) (fun z => S (Φ z))
      (fun z => f (Φ z)) := by
    refine ⟨fun z => Gsub (Φ z), ?_⟩
    simpa [Φ, zero, localUpperBoundTranslate, localUpperBoundDilationOne,
      localUpperBoundOpenTranslatePreimage, Function.comp_def] using hsub0
  exact ⟨hcoef0, hH0, hweak0, hnonneg0⟩

private theorem localUpperBound_ennrealOfRealBound {α : Type*} [MeasurableSpace α]
    (μInner μOuter : Measure α) (f S : α → ℝ) (p : ℝ≥0∞)
    (C : ℝ) (hC : 0 < C)
    (hf : MemLp f p μOuter) (hS : MemLp S ⊤ μOuter)
    (hbound : ∀ᵐ x ∂μInner,
      max (f x) 0 ≤ C *
        ((eLpNorm f p μOuter).toReal + (eLpNorm S ⊤ μOuter).toReal)) :
    ∀ᵐ x ∂μInner,
      ENNReal.ofReal (max (f x) 0) ≤
        ENNReal.ofReal C * eLpNorm f p μOuter + ENNReal.ofReal C * eLpNorm S ⊤ μOuter := by
  have hFnonneg : 0 ≤ (eLpNorm f p μOuter).toReal := ENNReal.toReal_nonneg
  have hSnonneg : 0 ≤ (eLpNorm S ⊤ μOuter).toReal := ENNReal.toReal_nonneg
  have hF : ENNReal.ofReal (eLpNorm f p μOuter).toReal = eLpNorm f p μOuter :=
    ENNReal.ofReal_toReal hf.eLpNorm_ne_top
  have hS' : ENNReal.ofReal (eLpNorm S ⊤ μOuter).toReal = eLpNorm S ⊤ μOuter :=
    ENNReal.ofReal_toReal hS.eLpNorm_ne_top
  filter_upwards [hbound] with x hx
  calc
    ENNReal.ofReal (max (f x) 0) ≤
        ENNReal.ofReal
          (C * ((eLpNorm f p μOuter).toReal + (eLpNorm S ⊤ μOuter).toReal)) :=
      ENNReal.ofReal_le_ofReal hx
    _ = ENNReal.ofReal C *
          (ENNReal.ofReal (eLpNorm f p μOuter).toReal +
            ENNReal.ofReal (eLpNorm S ⊤ μOuter).toReal) := by
      rw [ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_add hFnonneg hSnonneg]
    _ = ENNReal.ofReal C * eLpNorm f p μOuter +
          ENNReal.ofReal C * eLpNorm S ⊤ μOuter := by rw [hF, hS', mul_add]

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
/-- **The local upper bound for kinetic subsolutions**. The local upper bound follows from
translation normalization, the exponent-two Moser estimate, and the small-exponent estimate. -/
theorem localUpperBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∀ (r R ζ : ℝ) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1) (hζ : 0 < ζ),
    ∃ C : ℝ, 0 < C ∧ ∀ z₀ : ℝ × GKEK.Phase d,
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ),
        CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH R (lt_trans hr hrR) z₀ f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) A B S f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) z₀), 0 ≤ f z) →
        let Qr : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder r hr z₀
        let QR : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder R (lt_trans hr hrR) z₀
        ∀ᵐ z ∂volume.restrict Qr,
          ENNReal.ofReal (max (f z) 0) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QR) +
              ENNReal.ofReal C * eLpNorm S ⊤ (volume.restrict QR) := by
  intro r R ζ hr hrR hR hζ
  have hRpos : 0 < R := lt_trans hr hrR
  by_cases hζsmall : ζ < 2
  · obtain ⟨C, hC, hsmall⟩ :=
      smallExponentLocalBound (d := d) hd lam Λ ζ r R hζ hζsmall hRpos hR hr hrR
    refine ⟨C, hC, ?_⟩
    intro z₀ A B S f hcoef hH hweak hnonneg
    let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := localUpperBoundTranslate z₀
    let QR : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder R (lt_trans hr hrR) z₀
    let Qr : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder r hr z₀
    let QR0 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) R hRpos zero
    let Qr0 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) r hr zero
    have hQR0finite : volume QR0 < ⊤ := by
      simpa [QR0, zero] using localUpperBoundCylinderMeasureLtTop R hRpos hR
    have hQRfinite : volume QR < ⊤ := by
      rw [localUpperBound_cylinderVolumeEq R hRpos z₀]
      exact hQR0finite
    letI instKrThmAOuterFinite : IsFiniteMeasure (volume.restrict QR) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hQRfinite⟩
    rcases hH with ⟨G, hf2, hG2, hgrad⟩
    have hnormal := localUpperBound_normalize R hRpos z₀ lam Λ A B S f hcoef
      ⟨G, hf2, hG2, hgrad⟩ hweak hnonneg
    rcases hnormal with ⟨hcoef0, hH0, hweak0, hnonneg0⟩
    have hFζ : MemLp f (ENNReal.ofReal ζ) (volume.restrict QR) := by
      apply MemLp.mono_exponent hf2
      calc
        ENNReal.ofReal ζ ≤ ENNReal.ofReal 2 :=
          ENNReal.ofReal_le_ofReal (le_of_lt hζsmall)
        _ = (2 : ℝ≥0∞) := by norm_num
    have hSglobal : MemLp S ⊤ volume := by
      have hSbound := hcoef
      rcases hSbound with ⟨_, _, _, _, _, _, hSbound⟩
      simpa [GKEK.EssentiallyBoundedOn] using hSbound
    have hSQR : MemLp S ⊤ (volume.restrict QR) :=
      hSglobal.mono_measure Measure.restrict_le_self
    have hFNorm : eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ)
        (volume.restrict QR0) = eLpNorm f (ENNReal.ofReal ζ)
          (volume.restrict QR) := by
      simpa [Φ, QR, QR0, zero, localUpperBoundTranslate, Function.comp_def] using
        localUpperBound_eLpNormTranslate R hRpos z₀ f (ENNReal.ofReal ζ) hFζ
    have hSNorm : eLpNorm (fun z => S (Φ z)) ⊤ (volume.restrict QR0) =
        eLpNorm S ⊤ (volume.restrict QR) := by
      simpa [Φ, QR, QR0, zero, localUpperBoundTranslate, Function.comp_def] using
        localUpperBound_eLpNormTranslate R hRpos z₀ S ⊤ hSQR
    have hsmallOut := hsmall (fun z => A (Φ z)) (fun z => B (Φ z))
      (fun z => S (Φ z)) (fun z => f (Φ z)) hcoef0 hH0 hweak0 hnonneg0
    have hreal0 : ∀ᵐ z ∂volume.restrict Qr0,
        f (Φ z) ≤ C * ((eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ)
            (volume.restrict QR0)).toReal +
          (eLpNorm (fun z => S (Φ z)) ⊤ (volume.restrict QR0)).toReal) := by
      simpa [Qr0, QR0, zero, Φ] using hsmallOut.2
    have hrealNorm : ∀ᵐ z ∂volume.restrict Qr0,
        f (Φ z) ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
            (volume.restrict QR)).toReal +
          (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
      filter_upwards [hreal0] with z hz
      rw [hFNorm, hSNorm] at hz
      exact hz
    have hQrSub : Qr0 ⊆ QR0 := by
      dsimp [Qr0, QR0, zero]
      exact localUpperBoundCylinderMono hr hRpos (le_of_lt hrR)
    have hnonnegQr : ∀ᵐ z ∂volume.restrict Qr0, 0 ≤ f (Φ z) :=
      ae_mono (Measure.restrict_mono hQrSub le_rfl) hnonneg0
    have hmax0 : ∀ᵐ z ∂volume.restrict Qr0,
        max (f (Φ z)) 0 ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
            (volume.restrict QR)).toReal +
          (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
      filter_upwards [hrealNorm, hnonnegQr] with z hz hnonnegz
      rw [max_eq_left hnonnegz]
      exact hz
    have hmax : ∀ᵐ z ∂volume.restrict Qr,
        max (f z) 0 ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
            (volume.restrict QR)).toReal +
          (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
      have h := localUpperBound_transferAE r hr z₀
        (fun x => max (f (Φ x)) 0 ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
            (volume.restrict QR)).toReal +
          (eLpNorm S ⊤ (volume.restrict QR)).toReal)) hmax0
      filter_upwards [h] with z hz
      simpa [Φ, localUpperBoundTranslate, localUpperBoundMulInvLeft] using hz
    exact localUpperBound_ennrealOfRealBound (volume.restrict Qr)
      (volume.restrict QR) f S
      (ENNReal.ofReal ζ) C hC hFζ hSQR hmax
  · have hζle : 2 ≤ ζ := le_of_not_gt hζsmall
    obtain ⟨CM, hCM, hmoser⟩ := moserLocalBound (d := d) hd lam Λ
    let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let QR0 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) R hRpos zero
    let μ0 : Measure (ℝ × GKEK.Phase d) := volume.restrict QR0
    let α : ℝ := 1 / (2 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal ζ).toReal
    let factor : ℝ≥0∞ := μ0 Set.univ ^ α
    let K : ℝ := max factor.toReal 1
    let D : ℝ := (R - r)⁻¹ ^ 3 * r⁻¹ ^ 2
    let m : ℝ := 4 * (d : ℝ) + 1
    let base : ℝ := CM * Real.rpow D m
    let C : ℝ := base * K
    have hD : 0 < D := by dsimp [D]; positivity
    have hbase : 0 < base := by
      dsimp [base]
      exact mul_pos hCM (Real.rpow_pos_of_pos hD m)
    have hQR0finite : volume QR0 < ⊤ := by
      simpa [QR0, zero] using localUpperBoundCylinderMeasureLtTop R hRpos hR
    have hμ0finite : μ0 Set.univ < ⊤ := by
      simpa [μ0, Measure.restrict_apply_univ] using hQR0finite
    have hα : 0 ≤ α := by
      have hαeq : α = 1 / (2 : ℝ) - 1 / ζ := by
        dsimp [α]
        rw [ENNReal.toReal_ofReal (le_of_lt hζ)]
        norm_num
      have hrec : 1 / ζ ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hζle
      rw [hαeq]
      linarith
    have hfactorFinite : factor < ⊤ := by
      dsimp [factor]
      exact ENNReal.rpow_lt_top_of_nonneg hα (ne_of_lt hμ0finite)
    have hKone : 1 ≤ K := le_max_right _ _
    have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hKone
    have hC : 0 < C := by dsimp [C]; exact mul_pos hbase hKpos
    refine ⟨C, hC, ?_⟩
    intro z₀ A B S f hcoef hH hweak hnonneg
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := localUpperBoundTranslate z₀
    let QR : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder R (lt_trans hr hrR) z₀
    let Qr : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder r hr z₀
    let Qr0 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) r hr zero
    have hQRfinite : volume QR < ⊤ := by
      rw [localUpperBound_cylinderVolumeEq R hRpos z₀]
      exact hQR0finite
    letI instKrThmAOuterFiniteHigh : IsFiniteMeasure (volume.restrict QR) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hQRfinite⟩
    rcases hH with ⟨G, hf2, hG2, hgrad⟩
    have hnormal := localUpperBound_normalize R hRpos z₀ lam Λ A B S f hcoef
      ⟨G, hf2, hG2, hgrad⟩ hweak hnonneg
    rcases hnormal with ⟨hcoef0, hH0, hweak0, hnonneg0⟩
    have hSglobal : MemLp S ⊤ volume := by
      have hSbound := hcoef
      rcases hSbound with ⟨_, _, _, _, _, _, hSbound⟩
      simpa [GKEK.EssentiallyBoundedOn] using hSbound
    have hSQR : MemLp S ⊤ (volume.restrict QR) :=
      hSglobal.mono_measure Measure.restrict_le_self
    by_cases hFNormNotTop : eLpNorm f (ENNReal.ofReal ζ)
        (volume.restrict QR) ≠ ⊤
    · have hFζ : MemLp f (ENNReal.ofReal ζ) (volume.restrict QR) :=
        (memLp_iff).2 (lt_top_iff_ne_top.mpr hFNormNotTop)
      have hFNorm : eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ)
          (volume.restrict QR0) = eLpNorm f (ENNReal.ofReal ζ)
            (volume.restrict QR) := by
        simpa [Φ, QR, QR0, zero, localUpperBoundTranslate, Function.comp_def] using
          localUpperBound_eLpNormTranslate R hRpos z₀ f (ENNReal.ofReal ζ) hFζ
      have hSNorm : eLpNorm (fun z => S (Φ z)) ⊤ (volume.restrict QR0) =
          eLpNorm S ⊤ (volume.restrict QR) := by
        simpa [Φ, QR, QR0, zero, localUpperBoundTranslate, Function.comp_def] using
          localUpperBound_eLpNormTranslate R hRpos z₀ S ⊤ hSQR
      have hFζ0 : MemLp (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0 := by
        rw [memLp_iff, hFNorm]
        exact hFζ.eLpNorm_lt_top
      have hpq : (2 : ℝ≥0∞) ≤ ENNReal.ofReal ζ := by
        calc
          (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          _ ≤ ENNReal.ofReal ζ := ENNReal.ofReal_le_ofReal hζle
      have hcompare : eLpNorm (fun z => f (Φ z)) 2 μ0 ≤
          eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0 * factor := by
        dsimp [factor, μ0, α]
        exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq (by norm_num)
      have hcompareReal : (eLpNorm (fun z => f (Φ z)) 2 μ0).toReal ≤
          (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal * factor.toReal := by
        have h := ENNReal.toReal_mono
          (ENNReal.mul_ne_top hFζ0.eLpNorm_ne_top hfactorFinite.ne) hcompare
        rw [ENNReal.toReal_mul] at h
        exact h
      have hL2le : (eLpNorm (fun z => f (Φ z)) 2 μ0).toReal ≤
          K * (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal := by
        calc
          _ ≤ (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal *
              factor.toReal := hcompareReal
          _ ≤ (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal * K :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) ENNReal.toReal_nonneg
          _ = _ := by ring
      have hSnonneg : 0 ≤ (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal :=
        ENNReal.toReal_nonneg
      have hsum : (eLpNorm (fun z => f (Φ z)) 2 μ0).toReal +
          (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal ≤
          K * ((eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal +
            (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal) := by
        calc
          _ ≤ K * (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal +
              (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal := add_le_add hL2le le_rfl
          _ ≤ K * (eLpNorm (fun z => f (Φ z)) (ENNReal.ofReal ζ) μ0).toReal +
              K * (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal := by
                apply add_le_add le_rfl
                simpa only [one_mul] using
                  (mul_le_mul_of_nonneg_right hKone hSnonneg)
          _ = _ := by ring
      have hmoserBound := hmoser R r hRpos hR hr hrR
        (fun z => A (Φ z)) (fun z => B (Φ z)) (fun z => S (Φ z))
        (fun z => f (Φ z)) hcoef0 hH0 hweak0 hnonneg0
      have hreal0 : ∀ᵐ z ∂volume.restrict Qr0,
          f (Φ z) ≤ base * ((eLpNorm (fun z => f (Φ z)) 2 μ0).toReal +
            (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal) := by
        simpa [base, D, m, μ0, Qr0, QR0, zero, Φ, Function.comp_def] using hmoserBound
      have hrealTarget0 : ∀ᵐ z ∂volume.restrict Qr0,
          f (Φ z) ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
              (volume.restrict QR)).toReal +
            (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
        filter_upwards [hreal0] with z hz
        have hz' : f (Φ z) ≤ C * ((eLpNorm (fun z => f (Φ z))
            (ENNReal.ofReal ζ) μ0).toReal +
          (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal) := by
          calc
            f (Φ z) ≤ base * ((eLpNorm (fun z => f (Φ z)) 2 μ0).toReal +
                (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal) := hz
            _ ≤ base * (K * ((eLpNorm (fun z => f (Φ z))
                (ENNReal.ofReal ζ) μ0).toReal +
              (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal)) :=
                mul_le_mul_of_nonneg_left hsum hbase.le
            _ = C * ((eLpNorm (fun z => f (Φ z))
                (ENNReal.ofReal ζ) μ0).toReal +
              (eLpNorm (fun z => S (Φ z)) ⊤ μ0).toReal) := by dsimp [C]; ring
        simpa [μ0, QR0, hFNorm, hSNorm] using hz'
      have hQrSub : Qr0 ⊆ QR0 := by
        dsimp [Qr0, QR0, zero]
        exact localUpperBoundCylinderMono hr hRpos (le_of_lt hrR)
      have hnonnegQr : ∀ᵐ z ∂volume.restrict Qr0, 0 ≤ f (Φ z) :=
        ae_mono (Measure.restrict_mono hQrSub le_rfl) hnonneg0
      have hmax0 : ∀ᵐ z ∂volume.restrict Qr0,
          max (f (Φ z)) 0 ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
              (volume.restrict QR)).toReal +
            (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
        filter_upwards [hrealTarget0, hnonnegQr] with z hz hnonnegz
        rw [max_eq_left hnonnegz]
        exact hz
      have hmax : ∀ᵐ z ∂volume.restrict Qr,
          max (f z) 0 ≤ C * ((eLpNorm f (ENNReal.ofReal ζ)
              (volume.restrict QR)).toReal +
            (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
        have h := localUpperBound_transferAE r hr z₀
          (fun x => max (f (Φ x)) 0 ≤ C *
            ((eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QR)).toReal +
              (eLpNorm S ⊤ (volume.restrict QR)).toReal)) hmax0
        filter_upwards [h] with z hz
        simpa [Φ, localUpperBoundTranslate, localUpperBoundMulInvLeft] using hz
      exact localUpperBound_ennrealOfRealBound (volume.restrict Qr)
        (volume.restrict QR) f S
        (ENNReal.ofReal ζ) C hC hFζ hSQR hmax
    · have hFtop : eLpNorm f (ENNReal.ofReal ζ)
          (volume.restrict QR) = ⊤ := by
        by_contra hne
        exact hFNormNotTop hne
      have hRhsTop : ENNReal.ofReal C *
          eLpNorm f (ENNReal.ofReal ζ) (volume.restrict QR) +
            ENNReal.ofReal C * eLpNorm S ⊤ (volume.restrict QR) = ⊤ := by
        rw [hFtop]
        simp [ENNReal.mul_top, ENNReal.ofReal_ne_zero_iff.mpr hC]
      filter_upwards with z
      rw [hRhsTop]
      exact le_top

end GKEK.Internal.Regularity

end
