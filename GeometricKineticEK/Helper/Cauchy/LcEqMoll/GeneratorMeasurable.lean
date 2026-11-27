/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.SliceJetMeasurability
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

import TauCeti.Analysis.Calculus.Gradient

/-!
# Measurability of the kinetic generator on smooth phase slices
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem continuousPhaseQ {d : ℕ} : Continuous (Phase.q (d := d)) := by
  change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
  fun_prop

private theorem continuousPhaseP {d : ℕ} : Continuous (Phase.p (d := d)) := by
  change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
  fun_prop

private theorem continuousPhaseMk {d : ℕ} :
    Continuous (fun x : Pos d × Pos d => Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)

/-- A step in the proof of the mollified equation through the initial time: if a jointly measurable
function has twice continuously differentiable phase slices, then its kinetic generator is
measurable. -/
theorem lionsGenerator_measurable_of_phaseSliceContDiff {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (_hLip : LocallyLipschitz U) (v : ℝ × Phase d → ℝ) (hv : Measurable v)
    (hSmooth : ∀ t, ContDiff ℝ 2 (fun x : Phase d => v (t, x))) :
    Measurable (GKEK.generator U γ ε v) := by
  classical
  let J₁ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 1 (fun x : Phase d => v (z.1, x)) z.2
  let J₂ := fun z : ℝ × Phase d =>
    iteratedFDeriv ℝ 2 (fun x : Phase d => v (z.1, x)) z.2
  have hJ₁ : StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 1 (fun x : Phase d => v (z.1, x)) z.2) := by
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      v hv 1 (fun t => (hSmooth t).of_le (by norm_num))
  have hJ₂ : StronglyMeasurable (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 2 (fun x : Phase d => v (z.1, x)) z.2) := by
    exact GKEK.Internal.Cauchy.lionsStronglyMeasurable_phaseSliceIteratedFDeriv
      v hv 2 hSmooth
  have hpC : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    continuousPhaseP.comp continuous_snd
  have hq : Measurable (fun z : ℝ × Phase d => z.2.q) :=
    (continuousPhaseQ.comp continuous_snd).measurable
  have hp : Measurable (fun z : ℝ × Phase d => z.2.p) :=
    hpC.measurable
  have hgradU : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (TauCeti.measurable_gradient U).comp hq
  have hQdir : Measurable (fun z : ℝ × Phase d => Phase.mk z.2.p (0 : Pos d)) := by
    exact (continuousPhaseMk.comp (hpC.prodMk continuous_const)).measurable
  have hγp : Measurable (fun z : ℝ × Phase d => γ • z.2.p) := by
    exact hp.const_smul γ
  have hforceP : Measurable
      (fun z : ℝ × Phase d => gradient U z.2.q + γ • z.2.p) := by
    exact hgradU.add hγp
  have hforce : Measurable (fun z : ℝ × Phase d =>
      Phase.mk (0 : Pos d) (gradient U z.2.q + γ • z.2.p)) := by
    have hpair : Measurable (fun z : ℝ × Phase d =>
        ((0 : Pos d), gradient U z.2.q + γ • z.2.p)) :=
      measurable_const.prodMk hforceP
    exact continuousPhaseMk.measurable.comp hpair
  have hQtuple : Measurable (fun z : ℝ × Phase d => ![Phase.mk z.2.p 0]) := by
    exact measurable_pi_iff.mpr (fun i => by fin_cases i; simpa using hQdir)
  have hPtuple : Measurable (fun z : ℝ × Phase d =>
      ![Phase.mk 0 (gradient U z.2.q + γ • z.2.p)]) := by
    exact measurable_pi_iff.mpr (fun i => by fin_cases i; simpa using hforce)
  have hJ₁Q : Measurable (fun z : ℝ × Phase d => J₁ z ![Phase.mk z.2.p 0]) := by
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₁.prodMk hQtuple.stronglyMeasurable) |>.measurable
  have hJ₁P : Measurable (fun z : ℝ × Phase d =>
      J₁ z ![Phase.mk 0 (gradient U z.2.q + γ • z.2.p)]) := by
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₁.prodMk hPtuple.stronglyMeasurable) |>.measurable
  have hJ₂diag (i : Fin d) : Measurable (fun z : ℝ × Phase d =>
      J₂ z ![Phase.mk 0 (EuclideanSpace.single i 1),
        Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    have hdir : Measurable (fun _ : ℝ × Phase d =>
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)]) := by
      exact measurable_const
    exact (ContinuousEval.continuous_eval).comp_stronglyMeasurable
      (hJ₂.prodMk hdir.stronglyMeasurable) |>.measurable
  have hLapJet : Measurable (fun z : ℝ × Phase d =>
      ∑ i : Fin d, J₂ z ![Phase.mk 0 (EuclideanSpace.single i 1),
        Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    apply Finset.measurable_fun_sum
    intro i hi
    exact hJ₂diag i
  have hQformula (z : ℝ × Phase d) :
      inner ℝ z.2.p (GKEK.gradQ v z) = J₁ z ![Phase.mk z.2.p 0] := by
    let g : Phase d → ℝ := fun x => v (z.1, x)
    have hphase := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g ((hSmooth z.1).of_le (by norm_num)) z.2 z.2.p 0
    simpa [J₁, g, GKEK.gradQ, iteratedFDeriv_one_apply] using hphase.symm
  have hPformula (z : ℝ × Phase d) :
      inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP v z) =
        J₁ z ![Phase.mk 0 (gradient U z.2.q + γ • z.2.p)] := by
    let g : Phase d → ℝ := fun x => v (z.1, x)
    have hphase := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g ((hSmooth z.1).of_le (by norm_num)) z.2 0
      (gradient U z.2.q + γ • z.2.p)
    simpa [J₁, g, GKEK.gradP, iteratedFDeriv_one_apply] using hphase.symm
  have hLapFormula (z : ℝ × Phase d) :
      GKEK.lapP v z = ∑ i : Fin d, J₂ z
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)] := by
    let g : Phase d → ℝ := fun x => v (z.1, x)
    have hlap := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv g
      (hSmooth z.1) z.2
    simpa [J₂, g, GKEK.lapP] using hlap
  have hgen (z : ℝ × Phase d) :
      GKEK.generator U γ ε v z = J₁ z ![Phase.mk z.2.p 0]
        - J₁ z ![Phase.mk 0 (gradient U z.2.q + γ • z.2.p)]
        + γ * ε * ∑ i : Fin d, J₂ z
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] := by
    rw [GKEK.generator, hQformula z, hPformula z, hLapFormula z]
  rw [show GKEK.generator U γ ε v = fun z =>
      J₁ z ![Phase.mk z.2.p 0]
        - J₁ z ![Phase.mk 0 (gradient U z.2.q + γ • z.2.p)]
        + γ * ε * ∑ i : Fin d, J₂ z
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] from funext hgen]
  exact (hJ₁Q.sub hJ₁P).add (measurable_const.mul hLapJet)

end GKEK.Internal.Cauchy
