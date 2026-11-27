/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyLocalSliceConvolution

/-!
# Parabolic momentum regularity of the force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private def forceEnergyMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem forceEnergyPhaseMk_qp {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (Pos d × Pos d)).injective
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply,
      WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem forceEnergyPhasePartialEqFDeriv {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d) (i : Fin d)
    (hf : ContDiffAt ℝ ∞ f x) :
    GKEK.phaseMomentumPartial f i x =
      fderiv ℝ f x (forceEnergyMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let dir : Phase d := forceEnergyMomentumDirection i
  let pslice : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hx := forceEnergyPhaseMk_qp x
  have houter : ContDiffAt ℝ ∞ f (Phase.mk x.q x.p) := by
    simpa [hx] using hf
  have hslice : ContDiffAt ℝ ∞ pslice x.p := by
    simpa [pslice, Function.comp_def] using
      (ContDiffAt.comp x.p houter hphase.contDiffAt)
  have hpslice : DifferentiableAt ℝ pslice x.p :=
    hslice.differentiableAt (by simp)
  have hf' : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
  have hcoord : HasDerivAt (fun s : ℝ => pslice (x.p + s • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by
      simpa using hpslice.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hfull := hf'.hasFDerivAt.hasLineDerivAt dir
  have hphaseCoord (s : ℝ) :
      Phase.mk x.q (x.p + s • e) = x + s • dir := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [dir, forceEnergyMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hcurve : (fun s : ℝ => pslice (x.p + s • e)) =
      (fun s => f (x + s • dir)) := by
    funext s
    exact congrArg f (hphaseCoord s)
  have hcoord' := hcoord.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq hcurve.symm)
  have hderiv := hcoord'.unique hfull
  change fderiv ℝ pslice x.p e = fderiv ℝ f x dir
  exact hderiv

private theorem forceEnergyGradientProductLocallyMemLp {d : ℕ}
    (U : Pos d → ℝ) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) D w) :
    LocallyMemLpOn (volume.prod volume) D
      (fun z => w z • gradient U z.2.q) := by
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap (Prod.fst ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  have hV : IsOpen (GKEK.projQ (Prod.snd '' D)) :=
    hqOpen _ (isOpenMap_snd D hD)
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  intro K hK hKD
  let Q : Set (Pos d) := GKEK.projQ (Prod.snd '' K)
  have hQ : IsCompact Q := by
    dsimp [Q, GKEK.projQ]
    exact (hK.image continuous_snd).image hqcont
  have hQV : Q ⊆ GKEK.projQ (Prod.snd '' D) := by
    rintro q ⟨x, ⟨z, hzK, rfl⟩, rfl⟩
    exact ⟨z.2, ⟨z, hKD hzK, rfl⟩, rfl⟩
  obtain ⟨hgradMeas, M, hM, hgradBound⟩ :=
    forceEnergyGradientOnCompact U (GKEK.projQ (Prod.snd '' D)) hV hU Q hQ hQV
  have hW := hw K hK hKD
  have hgradAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q)
      ((volume.prod volume).restrict K) := by
    have hgradAEM0 : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q)
        (volume.prod volume) :=
      (hgradMeas.comp (hqcont.comp continuous_snd).measurable).aestronglyMeasurable
    exact hgradAEM0.mono_measure
      (Measure.restrict_le_self (μ := volume.prod volume) (s := K))
  have hprodAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => w z • gradient U z.2.q)
      ((volume.prod volume).restrict K) := hW.aestronglyMeasurable.smul hgradAEM
  refine hW.of_le_mul (c := M) hprodAEM ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hqz : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  calc
    ‖w z • gradient U z.2.q‖ = ‖w z‖ * ‖gradient U z.2.q‖ := norm_smul _ _
    _ ≤ ‖w z‖ * M := mul_le_mul_of_nonneg_left
      (hgradBound z.2.q hqz) (norm_nonneg _)
    _ = M * ‖w z‖ := mul_comm _ _

private theorem forceEnergyPhaseMollifierContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem forceEnergyPhaseMollifierSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    have := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
    simpa only [dist_zero_right] using this
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem forceEnergyForceSliceContDiffAt {d : ℕ}
    (U : Pos d → ℝ) (F : ℝ × Phase d → Pos d)
    (c : ℝ × Phase d → ℝ) (g : ℝ × Phase d → Pos d)
    (t : ℝ) (x : Phase d) (i : Fin d)
    (hF : ∀ z, F z = c z • gradient U z.2.q - g z)
    (hc : ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x)
    (hg : ContDiffAt ℝ ∞ (fun y : Phase d => g (t, y)) x) :
    ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p := by
  let σ : Pos d → Phase d := fun p => Phase.mk x.q p
  let ℓ : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hx : Phase.mk x.q x.p = x := by
    apply (WithLp.equiv 2 (Pos d × Pos d)).injective
    apply Prod.ext <;>
      simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply,
        WithLp.ofLp_fst, WithLp.ofLp_snd]
  have hσ : ContDiff ℝ ∞ σ := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  let cSlice : Phase d → ℝ := fun y => c (t, y)
  let gSlice : Phase d → Pos d := fun y => g (t, y)
  have hc' : ContDiffAt ℝ ∞ (fun p : Pos d => c (t, σ p)) x.p := by
    have hxσ : σ x.p = x := by
      simpa [σ] using forceEnergyPhaseMk_qp x
    have hc₀ : ContDiffAt ℝ ∞ cSlice (σ x.p) := by
      rw [hxσ]
      exact hc
    have hcComp : ContDiffAt ℝ ∞ (cSlice ∘ σ) x.p :=
      ContDiffAt.comp x.p hc₀ hσ.contDiffAt
    simpa [cSlice, Function.comp_def] using hcComp
  have hg' : ContDiffAt ℝ ∞ (fun p : Pos d => g (t, σ p)) x.p := by
    have hxσ : σ x.p = x := by
      simpa [σ] using forceEnergyPhaseMk_qp x
    have hg₀ : ContDiffAt ℝ ∞ gSlice (σ x.p) := by
      rw [hxσ]
      exact hg
    have hgComp : ContDiffAt ℝ ∞ (gSlice ∘ σ) x.p :=
      ContDiffAt.comp x.p hg₀ hσ.contDiffAt
    simpa [gSlice, Function.comp_def] using hgComp
  have hℓ : ContDiff ℝ ∞ (fun v : Pos d => ℓ v) := ℓ.contDiff
  have hgcoord : ContDiffAt ℝ ∞ (fun p : Pos d => g (t, σ p) i) x.p := by
    have hcoord : ContDiffAt ℝ ∞ (fun p : Pos d => ℓ (g (t, σ p))) x.p := by
      have hcomp : ContDiffAt ℝ ∞ ((fun v : Pos d => ℓ v) ∘
          (fun p : Pos d => g (t, σ p))) x.p :=
        ContDiffAt.comp x.p hℓ.contDiffAt hg'
      simpa [Function.comp_def] using hcomp
    simpa [ℓ, EuclideanSpace.proj, PiLp.proj_apply] using hcoord
  have hconst : ContDiffAt ℝ ∞ (fun _ : Pos d => gradient U x.q i) x.p :=
    contDiffAt_const
  have hformula : (fun p : Pos d => F (t, Phase.mk x.q p) i) =
      (fun p => c (t, σ p) * gradient U x.q i - g (t, σ p) i) := by
    funext p
    have hq : (Phase.mk x.q p).q = x.q := by
      simp [Phase.mk, Phase.q]
    simp [hF, σ, hq, smul_eq_mul]
  rw [hformula]
  exact (hc'.mul hconst).sub hgcoord

private theorem forceEnergyForcePartialFormula {d : ℕ}
    (U : Pos d → ℝ) (F : ℝ × Phase d → Pos d)
    (c : ℝ × Phase d → ℝ) (g : ℝ × Phase d → Pos d)
    (t : ℝ) (x : Phase d) (i : Fin d)
    (hF : ∀ z, F z = c z • gradient U z.2.q - g z)
    (hc : ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x)
    (hg : ContDiffAt ℝ ∞ (fun y : Phase d => g (t, y)) x) :
    GKEK.spacetimeMomentumPartial (fun z => F z i) i (t, x) =
      fderiv ℝ (fun y : Phase d => c (t, y)) x
          (forceEnergyMomentumDirection i) * gradient U x.q i -
        (fderiv ℝ (fun y : Phase d => g (t, y)) x
          (forceEnergyMomentumDirection i)) i := by
  let σ : Pos d → Phase d := fun p => Phase.mk x.q p
  let ℓ : Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  let cSlice : Phase d → ℝ := fun y => c (t, y)
  let gSlice : Phase d → Pos d := fun y => g (t, y)
  let gCoord : Phase d → ℝ := fun y => ℓ (gSlice y)
  let cσ : Pos d → ℝ := cSlice ∘ σ
  let gσ : Pos d → ℝ := gCoord ∘ σ
  have hσ : ContDiff ℝ ∞ σ := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hℓ : ContDiff ℝ ∞ (fun v : Pos d => ℓ v) := ℓ.contDiff
  have hcσ : ContDiffAt ℝ ∞ cσ x.p := by
    have hxσ : σ x.p = x := by
      simpa [σ] using forceEnergyPhaseMk_qp x
    have houter : ContDiffAt ℝ ∞ cSlice (σ x.p) := by
      rw [hxσ]
      exact hc
    have hcomp : ContDiffAt ℝ ∞ (cSlice ∘ σ) x.p :=
      ContDiffAt.comp x.p houter hσ.contDiffAt
    exact hcomp
  have hgCoord : ContDiffAt ℝ ∞ gCoord x := by
    have hcomp : ContDiffAt ℝ ∞ ((fun v : Pos d => ℓ v) ∘ gSlice) x :=
      ContDiffAt.comp x hℓ.contDiffAt hg
    exact hcomp
  have hgσ : ContDiffAt ℝ ∞ gσ x.p := by
    have hxσ : σ x.p = x := by
      simpa [σ] using forceEnergyPhaseMk_qp x
    have houter : ContDiffAt ℝ ∞ gCoord (σ x.p) := by
      rw [hxσ]
      exact hgCoord
    exact ContDiffAt.comp x.p houter hσ.contDiffAt
  have hFslice : ContDiffAt ℝ ∞ (fun p : Pos d => F (t, σ p) i) x.p :=
    forceEnergyForceSliceContDiffAt U F c g t x i hF hc hg
  have hFformula : (fun p : Pos d => F (t, σ p) i) =
      (fun p => cσ p * gradient U x.q i - gσ p) := by
    funext p
    have hq : (σ p).q = x.q := by simp [σ, Phase.mk, Phase.q]
    calc
      F (t, σ p) i = (c (t, σ p) • gradient U (σ p).q - g (t, σ p)) i :=
        congrArg (fun v : Pos d => v i) (hF (t, σ p))
      _ = cσ p * gradient U x.q i - gσ p := by
        change cSlice (σ p) * gradient U x.q i - gCoord (σ p) =
          cσ p * gradient U x.q i - gσ p
        rw [show cSlice (σ p) = cσ p by rfl,
          show gCoord (σ p) = gσ p by rfl]
  have hcdiff : DifferentiableAt ℝ cσ x.p := hcσ.differentiableAt (by simp)
  have hGdiff : DifferentiableAt ℝ gσ x.p := hgσ.differentiableAt (by simp)
  have hFdiff : DifferentiableAt ℝ (fun p : Pos d => F (t, σ p) i) x.p :=
    hFslice.differentiableAt (by simp)
  have hccoord :
      fderiv ℝ cσ x.p (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y : Phase d => c (t, y)) x
          (forceEnergyMomentumDirection i) := by
    have h := forceEnergyPhasePartialEqFDeriv (fun y : Phase d => c (t, y)) x i hc
    simpa [GKEK.phaseMomentumPartial, cσ, cSlice, σ,
      forceEnergyMomentumDirection, Function.comp_def] using h
  have hgcoord :
      fderiv ℝ gσ x.p (EuclideanSpace.single i 1) =
        (fderiv ℝ (fun y : Phase d => g (t, y)) x
          (forceEnergyMomentumDirection i)) i := by
    have h := forceEnergyPhasePartialEqFDeriv gCoord x i hgCoord
    have h1 : fderiv ℝ gσ x.p (EuclideanSpace.single i 1) =
        fderiv ℝ gCoord x (forceEnergyMomentumDirection i) := by
      simpa [GKEK.phaseMomentumPartial, gσ, σ, Function.comp_def] using h
    have hgDiff : DifferentiableAt ℝ gSlice x := hg.differentiableAt (by simp)
    have hcompF := fderiv_comp (x := x) (f := gSlice)
      (g := fun v : Pos d => ℓ v) ℓ.differentiableAt hgDiff
    have hcompF' : fderiv ℝ (fun y : Phase d => ℓ (gSlice y)) x =
        ℓ.comp (fderiv ℝ gSlice x) := by
      simpa only [Function.comp_def, ContinuousLinearMap.fderiv] using hcompF
    have h2 : fderiv ℝ gCoord x (forceEnergyMomentumDirection i) =
        (fderiv ℝ gSlice x (forceEnergyMomentumDirection i)) i := by
      calc
        fderiv ℝ gCoord x (forceEnergyMomentumDirection i) =
            fderiv ℝ (fun y : Phase d => ℓ (gSlice y)) x
              (forceEnergyMomentumDirection i) := rfl
        _ = ℓ (fderiv ℝ gSlice x (forceEnergyMomentumDirection i)) := by
          rw [hcompF']
          simp
        _ = (fderiv ℝ gSlice x (forceEnergyMomentumDirection i)) i := by
          simp [ℓ, EuclideanSpace.proj, PiLp.proj_apply]
    exact h1.trans h2
  change fderiv ℝ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p
      (EuclideanSpace.single i 1) = _
  calc
    fderiv ℝ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p
        (EuclideanSpace.single i 1) =
        fderiv ℝ (fun p : Pos d => cσ p * gradient U x.q i - gσ p) x.p
          (EuclideanSpace.single i 1) := by rw [hFformula]
    _ = fderiv ℝ cσ x.p (EuclideanSpace.single i 1) * gradient U x.q i -
        fderiv ℝ gσ x.p (EuclideanSpace.single i 1) := by
      have hmulDiff : DifferentiableAt ℝ
          (fun p : Pos d => cσ p * (gradient U x.q).ofLp i) x.p :=
        hcdiff.mul_const ((gradient U x.q).ofLp i)
      change fderiv ℝ
          ((fun p : Pos d => cσ p * (gradient U x.q).ofLp i) - gσ) x.p
          (EuclideanSpace.single i 1) = _
      rw [fderiv_sub hmulDiff hGdiff]
      rw [fderiv_mul_const hcdiff ((gradient U x.q).ofLp i)]
      simp only [sub_apply, smul_apply, smul_eq_mul, mul_comm]
    _ = fderiv ℝ (fun y : Phase d => c (t, y)) x
          (forceEnergyMomentumDirection i) * gradient U x.q i -
        (fderiv ℝ (fun y : Phase d => g (t, y)) x
          (forceEnergyMomentumDirection i)) i := by rw [hccoord, hgcoord]

private theorem forceEnergyGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    Measurable (gradient U) ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ M := by
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap (Prod.fst ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  have hV : IsOpen (GKEK.projQ (Prod.snd '' D)) :=
    hqOpen _ (isOpenMap_snd D hD)
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  let Q : Set (Pos d) := GKEK.projQ (Prod.snd '' K)
  have hQ : IsCompact Q := by
    dsimp [Q, GKEK.projQ]
    exact (hK.image continuous_snd).image hqcont
  have hQV : Q ⊆ GKEK.projQ (Prod.snd '' D) := by
    rintro q ⟨x, ⟨z, hzK, rfl⟩, rfl⟩
    exact ⟨z.2, ⟨z, hKD hzK, rfl⟩, rfl⟩
  obtain ⟨hgradMeas, M, hM, hgradBound⟩ :=
    forceEnergyGradientOnCompact U (GKEK.projQ (Prod.snd '' D)) hV hU Q hQ hQV
  refine ⟨hgradMeas, M, hM, ?_⟩
  intro z hz
  have hqz : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  exact hgradBound z.2.q hqz

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the local momentum
regularity of the force commutator. -/
theorem forceEnergyParabolicRegularity {d : ℕ}
    (U : Pos d → ℝ) (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hU : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D)) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r})
    (hguard : ∀ z ∈ K,
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D})
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) D w) :
    let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
    ∃ O : Set (ℝ × Phase d), IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧
      LocallyMemLpOn (volume.prod volume) O F ∧
      (∀ i : Fin d, LocallyMemLpOn (volume.prod volume) O
        (GKEK.spacetimeMomentumPartial (fun z => F z i) i)) ∧
      (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ O → ∀ i,
        ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p) := by
  classical
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
  change ∃ O : Set (ℝ × Phase d), IsOpen O ∧ K ⊆ O ∧ O ⊆ D ∧
    LocallyMemLpOn (volume.prod volume) O F ∧
    (∀ i : Fin d, LocallyMemLpOn (volume.prod volume) O
      (GKEK.spacetimeMomentumPartial (fun z => F z i) i)) ∧
    (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ O → ∀ i,
      ContDiffAt ℝ ∞ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p)
  obtain ⟨K₁, L, hK₁, hKK₁, hL, hLD, hLguard⟩ :=
    forceEnergyGuardedCompactNeighborhood D hD K hK δ.1 hguard
  let O : Set (ℝ × Phase d) := interior K₁
  have hO : IsOpen O := isOpen_interior
  have hKO : K ⊆ O := hKK₁
  have hOD : O ⊆ D := by
    intro z hz
    have hzK₁ : z ∈ K₁ := interior_subset hz
    have hzball : z.2 ∈ Metric.closedBall z.2 δ.1 := by
      rw [Metric.mem_closedBall]
      simp [δ.2.le]
    have hzL : (z.1, z.2) ∈ interior L := hLguard z hzK₁ hzball
    exact hLD (interior_subset hzL)
  have hK₁guard (z : ℝ × Phase d) (hz : z ∈ K₁) :
      Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D} := by
    intro x hx
    exact hLD (interior_subset (hLguard z hz hx))
  let g : ℝ × Phase d → Pos d := fun z => w z • gradient U z.2.q
  have hg : LocallyMemLpOn (volume.prod volume) D g :=
    forceEnergyGradientProductLocallyMemLp U D hD hU w hw
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hk : ContDiff ℝ ∞ k := by
    simpa [k] using forceEnergyPhaseMollifierContDiff φ hφ δ
  have hkK : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa [k] using forceEnergyPhaseMollifierSupport φ hφ δ
  let c : ℝ × Phase d → ℝ := fun z =>
    ∫ y, k (z.2 - y) • w (z.1, y) ∂volume
  let G : ℝ × Phase d → Pos d := fun z =>
    ∫ y, k (z.2 - y) • g (z.1, y) ∂volume
  have hcK₁ : MemLp c 2 ((volume.prod volume).restrict K₁) ∧
      (∀ v : Phase d, MemLp
        (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
        2 ((volume.prod volume).restrict K₁)) ∧
      (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K₁ →
        ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x) := by
    simpa only [c, k] using
      (forceEnergyLocalSliceConvolution D hD K₁ hK₁ δ.1 hK₁guard
        w hw (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
        (forceEnergyPhaseMollifierSupport φ hφ δ))
  have hGK₁ : MemLp G 2 ((volume.prod volume).restrict K₁) ∧
      (∀ v : Phase d, MemLp
        (fun z => fderiv ℝ (fun x => G (z.1, x)) z.2 v)
        2 ((volume.prod volume).restrict K₁)) ∧
      (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K₁ →
        ContDiffAt ℝ ∞ (fun y : Phase d => G (t, y)) x) := by
    simpa only [G, g, k] using
      (forceEnergyLocalSliceConvolution D hD K₁ hK₁ δ.1 hK₁guard
        g hg (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
        (forceEnergyPhaseMollifierSupport φ hφ δ))
  have hcConv (z : ℝ × Phase d) :
      c z = spacetimePhaseMollify φ δ w z.1 z.2 := by
    rw [spacetimePhaseMollify, phaseMollify]
    dsimp [c, k]
    apply integral_congr_ae
    filter_upwards with y
    simp [mul_comm]
  have hGConv (z : ℝ × Phase d) :
      G z = ∫ y, (w (z.1, y) * phaseMollifier φ δ (z.2 - y)) •
        gradient U y.q ∂volume := by
    dsimp [G, g, k]
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_smul, mul_comm]
  have hforce (z : ℝ × Phase d) : F z = c z • gradient U z.2.q - G z := by
    change forceCommutator U φ δ w z.1 z.2 = _
    unfold forceCommutator
    rw [← hcConv z, ← hGConv z]
  have hgoodK₁ : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ K₁ →
      ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x ∧
        ContDiffAt ℝ ∞ (fun y : Phase d => G (t, y)) x := by
    filter_upwards [hcK₁.2.2, hGK₁.2.2] with t hc hG x hx
    exact ⟨hc x hx, hG x hx⟩
  refine ⟨O, hO, hKO, hOD, ?_, ?_, ?_⟩
  · intro J hJ hJO
    have hJguard (z : ℝ × Phase d) (hz : z ∈ J) :
        Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D} := by
      apply hK₁guard z (interior_subset (hJO hz))
    have hcJ := forceEnergyLocalSliceConvolution D hD J hJ δ.1 hJguard
      w hw (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
      (forceEnergyPhaseMollifierSupport φ hφ δ)
    have hGJ := forceEnergyLocalSliceConvolution D hD J hJ δ.1 hJguard
      g hg (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
      (forceEnergyPhaseMollifierSupport φ hφ δ)
    have hcJ' : MemLp c 2 ((volume.prod volume).restrict J) ∧
        (∀ v : Phase d, MemLp
          (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
          2 ((volume.prod volume).restrict J)) ∧
        (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ J →
          ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x) := by
      simpa only [c, k] using hcJ
    have hGJ' : MemLp G 2 ((volume.prod volume).restrict J) ∧
        (∀ v : Phase d, MemLp
          (fun z => fderiv ℝ (fun x => G (z.1, x)) z.2 v)
          2 ((volume.prod volume).restrict J)) ∧
        (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ J →
          ContDiffAt ℝ ∞ (fun y : Phase d => G (t, y)) x) := by
      simpa only [G, g, k] using hGJ
    obtain ⟨hgradMeas, M, hM, hgradBound⟩ :=
      forceEnergyGradientBoundOnCompact U D hD hU J hJ (hJO.trans hOD)
    have hgradAEM : AEStronglyMeasurable
        (fun z : ℝ × Phase d => gradient U z.2.q)
        ((volume.prod volume).restrict J) := by
      have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
        change Continuous (Prod.fst ∘ WithLp.ofLp)
        exact continuous_fst.comp
          (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
      have hAEM : AEStronglyMeasurable
          (fun z : ℝ × Phase d => gradient U z.2.q) (volume.prod volume) :=
        (hgradMeas.comp (hqcont.comp continuous_snd).measurable).aestronglyMeasurable
      exact hAEM.mono_measure
        (Measure.restrict_le_self (μ := volume.prod volume) (s := J))
    have hprodAEM : AEStronglyMeasurable
        (fun z : ℝ × Phase d => c z • gradient U z.2.q)
        ((volume.prod volume).restrict J) := hcJ'.1.aestronglyMeasurable.smul hgradAEM
    have hprod : MemLp (fun z : ℝ × Phase d => c z • gradient U z.2.q) 2
        ((volume.prod volume).restrict J) := by
      apply hcJ'.1.of_le_mul (c := M) hprodAEM
      filter_upwards [ae_restrict_mem hJ.measurableSet] with z hz
      calc
        ‖c z • gradient U z.2.q‖ = ‖c z‖ * ‖gradient U z.2.q‖ := norm_smul _ _
        _ ≤ ‖c z‖ * M := mul_le_mul_of_nonneg_left
          (hgradBound z hz) (norm_nonneg _)
        _ = M * ‖c z‖ := mul_comm _ _
    have hFmem : MemLp F 2 ((volume.prod volume).restrict J) := by
      have hFae : F =ᵐ[((volume.prod volume).restrict J)]
          (fun z => c z • gradient U z.2.q - G z) :=
        Filter.Eventually.of_forall hforce
      exact (hprod.sub hGJ'.1).ae_eq hFae.symm
    refine hFmem
  · intro i J hJ hJO
    have hJguard (z : ℝ × Phase d) (hz : z ∈ J) :
        Metric.closedBall z.2 δ.1 ⊆ {x : Phase d | (z.1, x) ∈ D} := by
      apply hK₁guard z (interior_subset (hJO hz))
    have hcJ := forceEnergyLocalSliceConvolution D hD J hJ δ.1 hJguard
      w hw (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
      (forceEnergyPhaseMollifierSupport φ hφ δ)
    have hGJ := forceEnergyLocalSliceConvolution D hD J hJ δ.1 hJguard
      g hg (phaseMollifier φ δ) (forceEnergyPhaseMollifierContDiff φ hφ δ)
      (forceEnergyPhaseMollifierSupport φ hφ δ)
    have hcJ' : MemLp c 2 ((volume.prod volume).restrict J) ∧
        (∀ v : Phase d, MemLp
          (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
          2 ((volume.prod volume).restrict J)) ∧
        (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ J →
          ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x) := by
      simpa only [c, k] using hcJ
    have hGJ' : MemLp G 2 ((volume.prod volume).restrict J) ∧
        (∀ v : Phase d, MemLp
          (fun z => fderiv ℝ (fun x => G (z.1, x)) z.2 v)
          2 ((volume.prod volume).restrict J)) ∧
        (∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ J →
          ContDiffAt ℝ ∞ (fun y : Phase d => G (t, y)) x) := by
      simpa only [G, g, k] using hGJ
    obtain ⟨hgradMeas, M, hM, hgradBound⟩ :=
      forceEnergyGradientBoundOnCompact U D hD hU J hJ (hJO.trans hOD)
    let μ : Measure (ℝ × Phase d) := (volume.prod volume).restrict J
    let v : Phase d := forceEnergyMomentumDirection i
    let dC : ℝ × Phase d → ℝ := fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v
    let dG : ℝ × Phase d → Pos d := fun z => fderiv ℝ (fun x => G (z.1, x)) z.2 v
    let ℓ : Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hdC : MemLp dC 2 μ := by
      simpa [dC, μ, v] using hcJ'.2.1 v
    have hdG : MemLp dG 2 μ := by
      simpa [dG, μ, v] using hGJ'.2.1 v
    have hgradAEM : AEStronglyMeasurable
        (fun z : ℝ × Phase d => gradient U z.2.q)
        (volume.prod volume) := by
      have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
        change Continuous (Prod.fst ∘ WithLp.ofLp)
        exact continuous_fst.comp
          (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
      exact (hgradMeas.comp (hqcont.comp continuous_snd).measurable).aestronglyMeasurable
    have hgradCoordAEM : AEStronglyMeasurable
        (fun z : ℝ × Phase d => gradient U z.2.q i) μ := by
      have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
        change Continuous (Prod.fst ∘ WithLp.ofLp)
        exact continuous_fst.comp
          (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
      have hgradVecMeas : Measurable
          (fun z : ℝ × Phase d => gradient U z.2.q) :=
        hgradMeas.comp (hqcont.comp continuous_snd).measurable
      have hcoordMeas : Measurable
          (fun z : ℝ × Phase d => ℓ (gradient U z.2.q)) :=
        ℓ.continuous.measurable.comp hgradVecMeas
      have hcoordAEM : AEStronglyMeasurable
          (fun z : ℝ × Phase d => ℓ (gradient U z.2.q)) (volume.prod volume) :=
        hcoordMeas.aestronglyMeasurable
      have hcoordAEM' := hcoordAEM.mono_measure
        (Measure.restrict_le_self (μ := volume.prod volume) (s := J))
      simpa [ℓ, EuclideanSpace.proj, PiLp.proj_apply] using hcoordAEM'
    have hprodAEM : AEStronglyMeasurable
        (fun z : ℝ × Phase d => dC z * gradient U z.2.q i) μ :=
      hdC.aestronglyMeasurable.mul hgradCoordAEM
    have hprod : MemLp (fun z : ℝ × Phase d => dC z * gradient U z.2.q i) 2 μ := by
      apply hdC.of_le_mul (c := M) hprodAEM
      filter_upwards [ae_restrict_mem hJ.measurableSet] with z hz
      have hcoord : ‖gradient U z.2.q i‖ ≤ ‖gradient U z.2.q‖ :=
        PiLp.norm_apply_le (gradient U z.2.q) i
      calc
        ‖dC z * gradient U z.2.q i‖ = ‖dC z‖ * ‖gradient U z.2.q i‖ := norm_mul _ _
        _ ≤ ‖dC z‖ * ‖gradient U z.2.q‖ :=
          mul_le_mul_of_nonneg_left hcoord (norm_nonneg _)
        _ ≤ ‖dC z‖ * M := mul_le_mul_of_nonneg_left
          (hgradBound z hz) (norm_nonneg _)
        _ = M * ‖dC z‖ := mul_comm _ _
    have hGcoord : MemLp (fun z : ℝ × Phase d => (ℓ (dG z))) 2 μ :=
      hdG.continuousLinearMap_comp ℓ
    have hGcoord' : MemLp
        (fun z : ℝ × Phase d => (fderiv ℝ (fun x => G (z.1, x)) z.2 v) i) 2 μ := by
      simpa [dG, v, ℓ, EuclideanSpace.proj, PiLp.proj_apply] using hGcoord
    let rhs : ℝ × Phase d → ℝ :=
      (fun z => dC z * gradient U z.2.q i) - (fun z => ℓ (dG z))
    have hrhs : MemLp rhs 2 μ := by
      simpa [rhs] using hprod.sub hGcoord
    let good : ℝ → Prop := fun t =>
      ∀ x : Phase d, (t, x) ∈ J →
        ContDiffAt ℝ ∞ (fun y : Phase d => c (t, y)) x ∧
          ContDiffAt ℝ ∞ (fun y : Phase d => G (t, y)) x
    have hgood : ∀ᵐ t ∂volume, good t := by
      filter_upwards [hcJ'.2.2, hGJ'.2.2] with t hc hG
      intro x hx
      exact ⟨hc x hx, hG x hx⟩
    have hbad : volume {t : ℝ | ¬ good t} = 0 := (ae_iff).1 hgood
    obtain ⟨N, hbadN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hbad
    let T : Set ℝ := Nᶜ
    have hTmeas : MeasurableSet T := hNmeas.compl
    have hTgood : ∀ t ∈ T, good t := by
      intro t ht
      by_contra hn
      exact ht (hbadN (by simpa [good] using hn))
    have hTae : ∀ᵐ t ∂volume, t ∈ T := by
      rw [ae_iff]
      simpa [T] using hNzero
    have hTprod : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume), z.1 ∈ T := by
      have hrect : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume),
          z ∈ T ×ˢ (Set.univ : Set (Phase d)) := by
        rw [Measure.ae_prod_mem_iff_ae_ae_mem (hTmeas.prod MeasurableSet.univ)]
        filter_upwards [hTae] with t ht
        filter_upwards with x
        exact ⟨ht, mem_univ x⟩
      simpa only [Set.mem_prod, Set.mem_univ, and_true] using hrect
    have hTprodJ : ∀ᵐ z ∂μ, z.1 ∈ T :=
      hTprod.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := volume.prod volume) (s := J)))
    have hgoodJ : ∀ᵐ z ∂μ,
        ContDiffAt ℝ ∞ (fun y : Phase d => c (z.1, y)) z.2 ∧
          ContDiffAt ℝ ∞ (fun y : Phase d => G (z.1, y)) z.2 := by
      filter_upwards [hTprodJ, ae_restrict_mem hJ.measurableSet] with z ht hz
      exact hTgood z.1 ht z.2 hz
    have hpartialEq :
        GKEK.spacetimeMomentumPartial (fun z => F z i) i =ᵐ[μ] rhs := by
      filter_upwards [hgoodJ] with z hz
      exact forceEnergyForcePartialFormula U F c G z.1 z.2 i hforce hz.1 hz.2
    have htarget : MemLp
        (GKEK.spacetimeMomentumPartial (fun z => F z i) i) 2 μ :=
      hrhs.ae_eq hpartialEq.symm
    simpa [μ, O] using htarget
  · filter_upwards [hgoodK₁] with t ht
    intro x hx i
    exact forceEnergyForceSliceContDiffAt U F c G t x i hforce
      (ht x (interior_subset hx)).1 (ht x (interior_subset hx)).2

end GKEK.Internal.Cauchy
