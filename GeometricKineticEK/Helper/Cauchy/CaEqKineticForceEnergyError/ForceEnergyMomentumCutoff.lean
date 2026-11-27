/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Momentum derivative of a smooth cutoff
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem forceEnergyPartialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have ht : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d =>
        (z.1.1, Phase.mk z.1.2.q z.2)) := ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem forceEnergyGradPComponent {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP ψ z i = GKEK.spacetimeMomentumPartial ψ i z := by
  unfold GKEK.gradP GKEK.spacetimeMomentumPartial
  change (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i = _
  calc
    (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem forceEnergyPartialZeroOutsideTsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
  have hslice : z.2.p ∉ tsupport
      (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) := by
    intro hp
    have hpair : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) := by fun_prop
    have hphasecont : Continuous (fun p : Pos d => Phase.mk z.2.q p) := by
      change Continuous (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
      exact ((WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp hpair).continuous
    have hslicecont : Continuous
        (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
      (Continuous.prodMk_right z.1).comp hphasecont
    have hpull := tsupport_comp_subset_preimage
      (f := fun p : Pos d => (z.1, Phase.mk z.2.q p)) ψ hslicecont hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_fst]
      · simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply, WithLp.ofLp_snd]
    exact hz (by simpa [hmk] using hpull)
  change fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p))
    z.2.p (EuclideanSpace.single i 1) = 0
  have hfd : fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p))
      z.2.p = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hslice
  rw [hfd]
  simp

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the momentum derivative of
the smooth cutoff is continuous and supported inside the cutoff support. -/
theorem forceEnergyMomentumCutoff {d : ℕ} (χ : ℝ × Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ) :
    Continuous (GKEK.gradP χ) ∧ tsupport (GKEK.gradP χ) ⊆ tsupport χ := by
  constructor
  · have hcoords : Continuous (fun z => WithLp.ofLp (GKEK.gradP χ z)) := by
      apply continuous_pi
      intro i
      have hi : Continuous (fun z => (GKEK.gradP χ z) i) := by
        convert (forceEnergyPartialContDiff χ hχ i).continuous using 1
        funext z
        exact forceEnergyGradPComponent χ z i
      exact hi
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hcoords
  · change closure (Function.support (GKEK.gradP χ)) ⊆ tsupport χ
    apply closure_minimal
    · intro z hz
      by_contra hzχ
      have hzero : GKEK.gradP χ z = 0 := by
        ext i
        rw [forceEnergyGradPComponent]
        exact forceEnergyPartialZeroOutsideTsupport χ z i hzχ
      exact (Function.mem_support.mp hz) hzero
    · exact isClosed_tsupport (f := χ)

end GKEK.Internal.Cauchy

end
