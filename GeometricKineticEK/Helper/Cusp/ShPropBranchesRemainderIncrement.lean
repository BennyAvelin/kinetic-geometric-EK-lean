/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Std.StdLipschitzLineSections

/-!
# Increment bound for the mixed cusp remainder

The remainder increment step in the proof of Proposition (sh:prop:branches) estimate is the linewise
consequence of the positive general-force bound, extended from almost every transverse fiber to
every point by continuity. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology GKEK.Internal.Cusp
open TopologicalSpace
open scoped Topology

namespace GKEK.Internal.Cusp

private lemma cuspMixedRemainder_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hgconv : ConvexOn ℝ Set.univ g)
    (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspMixedRemainder Ψ U Hstar g G z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
  have hto := WithLp.prod_lipschitzWith_toLp 2 ℝ E
  have hcoord : LocallyLipschitz coord := by
    dsimp [coord]
    exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp hto |>.locallyLipschitz
  have hzeroMap : LipschitzWith 1 (fun z : ℝ × E => ((0 : ℝ), z.2)) := by
    have hfst : LipschitzWith 0 (fun _ : ℝ × E => (0 : ℝ)) := LipschitzWith.const _
    have hsnd : LipschitzWith 1 (fun z : ℝ × E => z.2) := LipschitzWith.prod_snd
    simpa using hfst.prodMk hsnd
  have hzeroCoord : LocallyLipschitz (fun z : ℝ × E => coord (0, z.2)) := by
    exact hcoord.comp hzeroMap.locallyLipschitz
  have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord
  have hu₀ : LocallyLipschitz (fun z : ℝ × E => U (coord (0, z.2))) := hU.comp hzeroCoord
  have hg : LocallyLipschitz (fun z : ℝ × E => g z.1) :=
    hgconv.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hconst : LocallyLipschitz (fun _ : ℝ × E => g 0) := LocallyLipschitz.const _
  have hrepr :
      (fun z : ℝ × E => cuspMixedRemainder Ψ U Hstar g G z.1 z.2) =
        (fun z => U (coord z) - U (coord (0, z.2)) + (g z.1 - g 0)) := by
    funext z
    simp [coord, cuspMixedRemainder, cuspRemainder]
    ring
  rw [hrepr]
  exact (hu₁.sub hu₀).add (hg.sub hconst)

private lemma cuspForceF_integrableOn {a₀ : ℝ} {f D : ℝ → ℝ}
    (controls : CuspForceControls a₀ f D) {δ : ℝ}
    (hδ : 0 < δ ∧ δ < controls.a₁) :
    IntegrableOn controls.F (Ioc 0 δ) volume := by
  let I : Set ℝ := Ico 0 controls.a₁
  let Fext : ℝ → ℝ := fun t => if t ∈ I then controls.F t else 0
  have hFmeas : Measurable Fext := by
    simpa [Fext, I] using
      controls.F_measurable.dite measurable_const measurableSet_Ico
  obtain ⟨M, hM⟩ := controls.F_locally_bounded (Icc 0 δ) isCompact_Icc (by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ.2⟩)
  have ha₁ : 0 < controls.a₁ := lt_trans hδ.1 hδ.2
  have hM_nonneg : 0 ≤ M := by
    have hF0 := controls.F_nonneg 0 ⟨le_rfl, ha₁⟩
    have hbound := hM 0 ⟨le_rfl, hδ.1.le⟩
    linarith
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioc 0 δ)), ‖Fext t‖ ≤ M := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htI : t ∈ I := ⟨le_of_lt ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
    have hFt := hM t ⟨le_of_lt ht.1, ht.2⟩
    have hFnonneg := controls.F_nonneg t htI
    have hval : Fext t = controls.F t := by
      change (if t ∈ I then controls.F t else 0) = controls.F t
      rw [ite_eq_left htI]
    rw [hval, Real.norm_eq_abs, abs_of_nonneg hFnonneg]
    exact hFt
  have hFextInt : Integrable Fext (volume.restrict (Ioc 0 δ)) := by
    exact ⟨hFmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded hbound⟩
  have hEq : controls.F =ᵐ[volume.restrict (Ioc 0 δ)] Fext := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htI : t ∈ I := ⟨le_of_lt ht.1, lt_of_le_of_lt ht.2 hδ.2⟩
    change controls.F t = (if t ∈ I then controls.F t else 0)
    rw [ite_eq_left htI]
  exact hFextInt.congr hEq.symm

private theorem cuspRemainderIncrement_ae {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (δ : ℝ) (hδ : 0 < δ ∧ δ < force.positive.controls.a₁) :
    ∀ᵐ q' ∂(volume.restrict geo.transverseDomain),
      |cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q'| ≤
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * (geo.transverse q') ^ force.positive.controls.b := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let R : ℝ × E → ℝ := fun z =>
    cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse z.1 z.2
  let Iforce : Set ℝ := Ioo 0 force.positive.controls.a₁
  have hRlip : LocallyLipschitz R := by
    simpa [R] using cuspMixedRemainder_locallyLipschitz geo.chart U geo.height
      geo.unstable geo.transverse geo.unstable_convex hstand.lip
  have hIforce : IsOpen Iforce := isOpen_Ioo
  have hY : IsOpen geo.transverseDomain := geo.transverseDomain_open
  have hProd :
      ∀ᵐ z ∂((volume.restrict Iforce).prod (volume.restrict geo.transverseDomain)),
        (|deriv (fun t => cuspMixedRemainder geo.chart U geo.height geo.unstable
            geo.transverse (1 * t) z.2) z.1| ≤
            force.positive.controls.F z.1 + force.positive.controls.C_R *
              (geo.transverse z.2) ^ force.positive.controls.b) ∧
          ‖gradient (fun y => cuspMixedRemainder geo.chart U geo.height geo.unstable
            geo.transverse (1 * z.1) y) z.2‖ ≤ force.positive.controls.J z.1 := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact force.positive.force_bound
  have hSwap :=
    (Measure.measurePreserving_swap (μ := volume.restrict geo.transverseDomain)
      (ν := volume.restrict Iforce)).quasiMeasurePreserving.ae hProd
  have hFib := Measure.ae_ae_of_ae_prod hSwap
  let Idom : Opens ℝ := ⟨Ioo (-geo.radius) geo.radius, isOpen_Ioo⟩
  let Ydom : Opens E := ⟨geo.transverseDomain, hY⟩
  have hRdom : LocallyLipschitzOn ((Idom : Set ℝ) ×ˢ (Ydom : Set E)) R :=
    (locallyLipschitzOn_univ.mpr hRlip).mono (Set.subset_univ _)
  have hSections := GKEK.Internal.Std.lipschitzLineSections Idom Ydom R hRdom
  have hIcc : Icc (0 : ℝ) δ ⊆ (Idom : Set ℝ) := by
    intro t ht
    change t ∈ Ioo (-geo.radius) geo.radius
    constructor
    · have hr : -geo.radius < 0 := neg_lt_zero.mpr geo.radius_pos
      linarith [ht.1]
    · calc
        t ≤ δ := ht.2
        _ < force.positive.controls.a₁ := hδ.2
        _ < geo.radius := force.positive.controls.a₁_lt
  have hFint := cuspForceF_integrableOn force.positive.controls hδ
  have hAE : ∀ᵐ y ∂(volume.restrict geo.transverseDomain),
      |R (δ, y)| ≤ (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
        force.positive.controls.C_R * δ * (geo.transverse y) ^ force.positive.controls.b := by
    filter_upwards [hFib, ae_restrict_mem hY.measurableSet] with y hyFib hy
    have hyForce := hyFib
    have hyForce' : ∀ᵐ t ∂volume.restrict Iforce,
        |deriv (fun s => cuspMixedRemainder geo.chart U geo.height geo.unstable
            geo.transverse (1 * s) y) t| ≤
          force.positive.controls.F t + force.positive.controls.C_R *
            (geo.transverse y) ^ force.positive.controls.b := by
      change ∀ᵐ t ∂volume.restrict Iforce, _ at hyForce
      simpa only [Prod.swap_prod_mk] using hyForce.mono (fun t ht => ht.1)
    have hAEvol : ∀ᵐ t ∂volume, t ∈ Iforce →
        (|deriv (fun s => cuspMixedRemainder geo.chart U geo.height geo.unstable
            geo.transverse (1 * s) y) t| ≤
            force.positive.controls.F t + force.positive.controls.C_R *
              (geo.transverse y) ^ force.positive.controls.b) := by
      exact (ae_restrict_iff' hIforce.measurableSet).1 hyForce'
    have hDerivAE : ∀ᵐ t ∂(volume.restrict (Ioc 0 δ)),
        |deriv (fun s => cuspMixedRemainder geo.chart U geo.height geo.unstable
            geo.transverse (1 * s) y) t| ≤
          force.positive.controls.F t + force.positive.controls.C_R *
            (geo.transverse y) ^ force.positive.controls.b := by
      exact (ae_restrict_iff' measurableSet_Ioc).2 <| hAEvol.mono fun t ht hIoc =>
        ht ⟨hIoc.1, lt_of_le_of_lt hIoc.2 hδ.2⟩
    let w : ℝ → ℝ := fun t => R (t, y)
    have hAC : AbsolutelyContinuousOnInterval w 0 δ := by
      simpa [w, R] using hSections.2.1 y hy 0 δ hδ.1.le hIcc
    have hDerivInt : IntegrableOn (deriv w) (Ioc 0 δ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.1.le).1 hAC.intervalIntegrable_deriv
    have hconst : IntegrableOn
        (fun _ : ℝ => force.positive.controls.C_R * (geo.transverse y) ^
          force.positive.controls.b) (Ioc 0 δ) volume :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hsumInt : IntegrableOn
        (fun t => force.positive.controls.F t +
          force.positive.controls.C_R * (geo.transverse y) ^ force.positive.controls.b)
        (Ioc 0 δ) volume := hFint.add hconst
    have hnormMono : ∫ t in Ioc 0 δ, |deriv w t| ∂volume ≤
        ∫ t in Ioc 0 δ, (force.positive.controls.F t +
          force.positive.controls.C_R * (geo.transverse y) ^ force.positive.controls.b)
          ∂volume := by
      apply MeasureTheory.integral_mono_ae hDerivInt.norm hsumInt
      filter_upwards [hDerivAE] with t ht
      simpa [w, R, mul_one, Real.norm_eq_abs] using ht
    have hFTC : ∫ t in Ioc 0 δ, deriv w t ∂volume = w δ - w 0 := by
      rw [← intervalIntegral.integral_of_le hδ.1.le]
      exact hAC.integral_deriv_eq_sub
    have hAbs : |∫ t in Ioc 0 δ, deriv w t ∂volume| ≤
        ∫ t in Ioc 0 δ, |deriv w t| ∂volume := by
      rw [← intervalIntegral.integral_of_le hδ.1.le,
        ← intervalIntegral.integral_of_le hδ.1.le]
      exact intervalIntegral.abs_integral_le_integral_abs hδ.1.le
    have hSum : ∫ t in Ioc 0 δ,
        (force.positive.controls.F t +
          force.positive.controls.C_R * (geo.transverse y) ^ force.positive.controls.b)
        ∂volume =
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * (geo.transverse y) ^
            force.positive.controls.b := by
      rw [integral_add hFint hconst]
      simp [integral_const, hδ.1.le, smul_eq_mul, mul_assoc, mul_comm]
    have hzero : w 0 = 0 := by simp [w, R, cuspMixedRemainder]
    calc
      |R (δ, y)| = |w δ - w 0| := by
        have hwδ : w δ = R (δ, y) := rfl
        rw [hwδ, hzero]
        simp
      _ = |∫ t in Ioc 0 δ, deriv w t ∂volume| := by rw [hFTC]
      _ ≤ ∫ t in Ioc 0 δ, |deriv w t| ∂volume := hAbs
      _ ≤ ∫ t in Ioc 0 δ,
          (force.positive.controls.F t +
            force.positive.controls.C_R * (geo.transverse y) ^ force.positive.controls.b)
          ∂volume := hnormMono
      _ = _ := hSum
  exact hAE

/-- The remainder increment step in the proof of Proposition (sh:prop:branches): the positive-side
longitudinal force bound controls the mixed remainder increment on every transverse fiber. -/
theorem cuspRemainderIncrement {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (δ : ℝ) (hδ : 0 < δ ∧ δ < force.positive.controls.a₁) :
    ∀ q' ∈ geo.transverseDomain,
      |cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q'| ≤
        (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) +
          force.positive.controls.C_R * δ * (geo.transverse q') ^ force.positive.controls.b := by
  have hAE := cuspRemainderIncrement_ae hd U qa qb hstand geo force δ hδ
  have hRlip : LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse z.1 z.2) :=
    cuspMixedRemainder_locallyLipschitz geo.chart U geo.height geo.unstable geo.transverse
      geo.unstable_convex hstand.lip
  let R : ℝ × EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun z =>
    cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse z.1 z.2
  let defect : EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun y => |R (δ, y)| -
    (∫ t in Ioc 0 δ, force.positive.controls.F t ∂volume) -
      force.positive.controls.C_R * δ * (geo.transverse y) ^ force.positive.controls.b
  have hdefect_cont : Continuous defect := by
    have hRcont : Continuous R := by simpa [R] using hRlip.continuous
    have htrace : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) => R (δ, y)) :=
      hRcont.comp (continuous_const.prodMk continuous_id)
    have hGcont : Continuous geo.transverse := geo.transverse_convex.locallyLipschitz.continuous
    have hpow : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        (geo.transverse y) ^ force.positive.controls.b) := by
      rw [← continuousOn_univ]
      exact hGcont.continuousOn.rpow_const (fun _ _ => Or.inr force.positive.controls.b_pos.le)
    have hconst : Continuous (fun _ : EuclideanSpace ℝ (Fin (d - 1)) =>
        force.positive.controls.C_R * δ) := continuous_const
    have hterm : Continuous (fun y => (force.positive.controls.C_R * δ) *
        (geo.transverse y) ^ force.positive.controls.b) := hconst.mul hpow
    dsimp [defect]
    exact (htrace.abs.sub continuous_const).sub hterm
  have hAEdefect : ∀ᵐ y ∂(volume.restrict geo.transverseDomain), defect y ≤ 0 := by
    filter_upwards [hAE] with y hy
    dsimp [defect, R]
    linarith
  have hdefect : ∀ y ∈ geo.transverseDomain, defect y ≤ 0 := by
    intro y hy
    by_contra hnot
    have hpos : 0 < defect y := lt_of_not_ge hnot
    let V : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
      {z | 0 < defect z} ∩ geo.transverseDomain
    have hVopen : IsOpen V := (isOpen_Ioi.preimage hdefect_cont).inter geo.transverseDomain_open
    have hVne : V.Nonempty := ⟨y, hpos, hy⟩
    have hVpos : (volume.restrict geo.transverseDomain) V > 0 := by
      rw [Measure.restrict_apply hVopen.measurableSet]
      have hVeq : V ∩ geo.transverseDomain = V := inter_eq_left.mpr fun z hz => hz.2
      rw [hVeq]
      exact hVopen.measure_pos volume hVne
    have hVbad : V ⊆ {z | ¬ defect z ≤ 0} := by
      rintro z ⟨hz, _⟩
      exact not_le_of_gt hz
    have hnull : (volume.restrict geo.transverseDomain) {z | ¬ defect z ≤ 0} = 0 :=
      ae_iff.mp hAEdefect
    have hzero := measure_mono_null hVbad hnull
    rw [hzero] at hVpos
    exact (lt_irrefl 0) hVpos
  intro q' hq'
  have h := hdefect q' hq'
  dsimp [defect, R] at h
  linarith

end GKEK.Internal.Cusp

end
