/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.BandIntegrable
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p

/-! # Position derivative of the long-time cutoff kernel -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

private def cutoffPhasePositionInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
      ((1 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod 0)

private def cutoffTimePositionInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod cutoffPhasePositionInjection

private theorem cutoffTimePositionInjection_add {d : ℕ} (t : ℝ)
    (q p : GKEK.Pos d) :
    cutoffTimePositionInjection q + (t, GKEK.Phase.mk 0 p) =
      (t, GKEK.Phase.mk q p) := by
  apply Prod.ext
  · simp [cutoffTimePositionInjection]
  · apply WithLp.ofLp_injective
    simp [cutoffTimePositionInjection, cutoffPhasePositionInjection,
      GKEK.Phase.mk, WithLp.ofLp_add]

private theorem cutoffFderivAffineComp {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : Y → Z) (L : X →L[ℝ] Y) (b : Y) (x : X)
    (hf : DifferentiableAt ℝ f (L x + b)) :
    fderiv ℝ (fun u => f (L u + b)) x =
      (fderiv ℝ f (L x + b)).comp L := by
  have hA : HasFDerivAt (fun u : X => L u + b) L x :=
    (L.hasFDerivAt (x := x)).add_const b
  change fderiv ℝ (f ∘ fun u : X => L u + b) x = _
  rw [fderiv_comp x hf hA.differentiableAt, hA.fderiv]

private theorem cutoffPositionSliceFderiv {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ × GKEK.Phase d → E) (t : ℝ) (q p : GKEK.Pos d)
    (hk : DifferentiableAt ℝ k (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => k (t, GKEK.Phase.mk x p)) q =
      (fderiv ℝ k (t, GKEK.Phase.mk q p)).comp cutoffTimePositionInjection := by
  let b : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hpoint : cutoffTimePositionInjection q + b = (t, GKEK.Phase.mk q p) := by
    simpa [b] using cutoffTimePositionInjection_add t q p
  have hfun : (fun x : GKEK.Pos d => k (t, GKEK.Phase.mk x p)) =
      fun x => k (cutoffTimePositionInjection x + b) := by
    funext x
    congr 1
    exact (cutoffTimePositionInjection_add t x p).symm
  rw [hfun]
  have hk' : DifferentiableAt ℝ k (cutoffTimePositionInjection q + b) := by
    rw [hpoint]
    exact hk
  rw [cutoffFderivAffineComp k cutoffTimePositionInjection b q hk', hpoint]

private noncomputable def cutoffRawPositionFDeriv {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ × GKEK.Phase d → E) :
    ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => k (z.1, GKEK.Phase.mk q z.2.p)) z.2.q

private theorem cutoffRawPositionFDeriv_continuousOn {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℝ × GKEK.Phase d → E)
    (hk : ContDiffOn ℝ 1 k {z | 0 < z.1}) :
    ContinuousOn (cutoffRawPositionFDeriv k) {z | 0 < z.1} := by
  let s : Set (ℝ × GKEK.Phase d) := {z | 0 < z.1}
  have hs : IsOpen s := by
    apply isOpen_lt continuous_const continuous_fst
  have hfull : ContinuousOn (fun z => fderiv ℝ k z) s := by
    exact hk.continuousOn_fderiv_of_isOpen (by simpa [s] using hs) (by norm_num)
  let C : ((ℝ × GKEK.Phase d) →L[ℝ] E) →L[ℝ]
      (GKEK.Pos d →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ (GKEK.Pos d) (ℝ × GKEK.Phase d) E).flip
      cutoffTimePositionInjection
  have hcompC : ContinuousOn (fun z => C (fderiv ℝ k z)) s :=
    C.continuous.comp_continuousOn hfull
  have hcomp : ContinuousOn (fun z => (fderiv ℝ k z).comp cutoffTimePositionInjection) s := by
    convert hcompC using 1
    funext z
    simp [C, ContinuousLinearMap.compL_apply]
  refine hcomp.congr ?_
  intro z hz
  have hz' : z ∈ s := by simpa [s] using hz
  have hkAt : ContDiffAt ℝ 1 k z := by
    exact (hk z hz').contDiffAt (hs.mem_nhds hz')
  have hdiff : DifferentiableAt ℝ k z := hkAt.differentiableAt (by norm_num)
  exact cutoffPositionSliceFderiv k z.1 z.2.q z.2.p hdiff

/-! The cutoff factor is constant on each fixed-time position slice. -/

/-- The shift bound step in the proof of the whole-space translation estimate. -/
theorem measurable_integrable_longCutoff_positionFDeriv {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (τ ε : ℝ) (hε : 0 < ε) (χ : ℝ → ℝ) (hχ : Measurable χ)
    (hχone : ∀ t, t ≤ 1 → χ t = 1)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (k : ℝ × GKEK.Phase d → E)
    (hk : ContDiffOn ℝ 1 k {z | 0 < z.1})
    (b : ℝ → ℝ) (hb : IntegrableOn b (Set.Ioc ε τ) volume)
    (hbound : ∀ t ∈ Set.Ioc ε τ,
      eLpNorm (fun x : GKEK.Phase d =>
        fderiv ℝ (fun q : GKEK.Pos d => k (t, GKEK.Phase.mk q x.p)) x.q)
          1 volume ≤ ENNReal.ofReal (b t)) :
    let kτ : ℝ × GKEK.Phase d → E := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ then k z else 0
    let long : ℝ × GKEK.Phase d → E := fun z => (1 - χ (z.1 / ε)) • kτ z
    let D : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    Measurable D ∧ Integrable D volume := by
  classical
  let kτ : ℝ × GKEK.Phase d → E := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ then k z else 0
  let long : ℝ × GKEK.Phase d → E := fun z => (1 - χ (z.1 / ε)) • kτ z
  let D : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
    fderiv ℝ (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
  change Measurable D ∧ Integrable D volume
  let raw := cutoffRawPositionFDeriv k
  let rawτ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
    if z.1 ∈ Set.Ioc ε τ then raw z else 0
  let c : ℝ × GKEK.Phase d → ℝ := fun z => 1 - χ (z.1 / ε)
  have hrawPos : ContinuousOn raw {z | 0 < z.1} :=
    cutoffRawPositionFDeriv_continuousOn k hk
  have hbandSubset :
      ((Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Set.Ioc ε τ) ⊆
        {z : ℝ × GKEK.Phase d | 0 < z.1} := by
    intro z hz
    exact lt_trans hε hz.1
  have hrawBand : ContinuousOn raw
      ((Prod.fst : ℝ × GKEK.Phase d → ℝ) ⁻¹' Set.Ioc ε τ) :=
    hrawPos.mono hbandSubset
  have hrawBound : ∀ t ∈ Set.Ioc ε τ,
      eLpNorm (fun x : GKEK.Phase d => raw (t, x)) 1 volume ≤ ENNReal.ofReal (b t) := by
    intro t ht
    simpa [raw, cutoffRawPositionFDeriv] using hbound t ht
  have hrawτ : Measurable rawτ ∧ Integrable rawτ volume := by
    have h := measurable_integrable_truncatedTimeKernel
      (s := Set.Ioc ε τ) (hs := measurableSet_Ioc)
      raw hrawBand b hb hrawBound
    simpa [rawτ] using h
  have hc : Measurable c := by
    exact measurable_const.sub (hχ.comp (measurable_fst.div_const ε))
  have hcBound : ∀ z, ‖c z‖ ≤ 1 := by
    intro z
    have hrange := hχrange (z.1 / ε)
    have hcpos : 0 ≤ c z := by dsimp [c]; linarith
    have hcle : c z ≤ 1 := by dsimp [c]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hcpos]
    exact hcle
  have hD_eq : D = fun z => c z • rawτ z := by
    funext z
    by_cases hz : z.1 ∈ Set.Ioc ε τ
    · have ht : 0 < z.1 := lt_trans hε hz.1
      have hslice : (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p)) =
          fun q => c z • k (z.1, GKEK.Phase.mk q z.2.p) := by
        funext q
        simp [long, kτ, c, ht, hz.2]
      calc
        D z = fderiv ℝ (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p))
            z.2.q := rfl
        _ = fderiv ℝ (fun q : GKEK.Pos d => c z • k (z.1, GKEK.Phase.mk q z.2.p))
            z.2.q := by rw [hslice]
        _ = c z • fderiv ℝ (fun q : GKEK.Pos d => k (z.1, GKEK.Phase.mk q z.2.p))
            z.2.q := by
          have h := congrFun
            (fderiv_const_smul_field (𝕜 := ℝ)
              (f := fun q : GKEK.Pos d => k (z.1, GKEK.Phase.mk q z.2.p))
              (c := c z)) z.2.q
          change fderiv ℝ (c z • (fun q : GKEK.Pos d =>
            k (z.1, GKEK.Phase.mk q z.2.p))) z.2.q = _
          exact h
        _ = c z • rawτ z := by
          have hrawτz : rawτ z = raw z := by
            change (if z.1 ∈ Set.Ioc ε τ then raw z else 0) = raw z
            by_cases hmem : z.1 ∈ Set.Ioc ε τ
            · simp [hmem]
            · exact False.elim (hmem hz)
          rw [hrawτz]
          rfl
    · have hzero : (fun q : GKEK.Pos d => long (z.1, GKEK.Phase.mk q z.2.p)) =
          fun _ => (0 : E) := by
        funext q
        by_cases ht : 0 < z.1
        · by_cases hτ : z.1 ≤ τ
          · have hte : z.1 ≤ ε := le_of_not_gt (fun hlt => hz ⟨hlt, hτ⟩)
            have hdiv : z.1 / ε ≤ 1 := by
              have h := div_le_div_of_nonneg_right hte hε.le
              simpa [ne_of_gt hε] using h
            have hc0 : c z = 0 := by simp [c, hχone (z.1 / ε) hdiv]
            simp [long, kτ, c, ht, hτ, hc0]
          · simp [long, kτ, ht, hτ]
        · simp [long, kτ, ht]
      have hD0 : D z = 0 := by simp [D, hzero]
      have hrawτ0 : rawτ z = 0 := by
        change (if z.1 ∈ Set.Ioc ε τ then raw z else 0) = 0
        by_cases hmem : z.1 ∈ Set.Ioc ε τ
        · exact False.elim (hz hmem)
        · simp [hmem]
      rw [hD0, hrawτ0]
      simp
  refine ⟨?_, ?_⟩
  · rw [hD_eq]
    exact hc.smul hrawτ.1
  · rw [hD_eq]
    exact hrawτ.2.bdd_smul 1 hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hcBound)

end GKEK.Internal.Regularity

end
