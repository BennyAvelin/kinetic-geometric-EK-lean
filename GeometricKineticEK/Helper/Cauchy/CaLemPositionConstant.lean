/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPositionConstantMomentTests

/-!
# Zero momentum gradient forces constancy
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cauchy

/-- Lemma (ca:lem:position-constant): zero distributional momentum gradient and stationarity on a
nonempty open momentum set force an almost everywhere constant. -/
theorem positionConstant {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (V : Set (Pos d)) (hVopen : IsOpen V) (hVnonempty : V.Nonempty)
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w Set.univ volume)
    (hgrad : GKEK.Internal.Cauchy.HasWeakMomentumDerivativeL1On Set.univ w (fun _ => 0))
    (direction : GKEK.KineticOperatorDirection)
    (hstat : GKEK.WeakNegativeGeneratorEquationOn direction
      {x : Phase d | x.p ∈ V} U γ ε w (fun _ => 0)) :
    ∃ c : ℝ, w =ᵐ[volume] fun _ => c := by
  obtain ⟨a, ha, hwa⟩ :=
    GKEK.Internal.Cauchy.positionConstantMomentumIndependence w hw hgrad
  have hwaD : w =ᵐ[volume.restrict {x : Phase d | x.p ∈ V}] (fun x => a x.q) :=
    ae_restrict_of_ae hwa
  rcases hstat with ⟨hDopen, hwD, hzeroD, heq⟩
  have hstat' : GKEK.WeakNegativeGeneratorEquationOn direction
      {x : Phase d | x.p ∈ V} U γ ε (fun x => a x.q) (fun _ => 0) := by
    refine ⟨hDopen, hwD.congr hwaD, hzeroD, ?_⟩
    intro φ hφ hφsupp
    calc
      ∫ x in {x : Phase d | x.p ∈ V},
          a x.q * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume =
          ∫ x in {x : Phase d | x.p ∈ V},
            w x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume := by
              apply integral_congr_ae
              filter_upwards [hwaD] with x hx
              rw [← hx]
      _ = ∫ x in {x : Phase d | x.p ∈ V}, (0 : ℝ) * φ x ∂volume :=
        heq φ hφ hφsupp
  obtain ⟨_, _, _, _, _, _, _, _, c, hconst⟩ :=
    GKEK.Internal.Cauchy.positionConstantMomentTests
      V hVopen hVnonempty U γ ε hγ hε hLip a ha direction hstat'
  have hq : QuasiMeasurePreserving (fun x : Phase d => x.q) volume volume := by
    change QuasiMeasurePreserving (fun x : Phase d => (WithLp.ofLp x).1) volume volume
    exact
      (MeasureTheory.Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (Pos d)))
        (ν := (volume : Measure (Pos d)))).comp
        (WithLp.volume_preserving_ofLp (Pos d) (Pos d) :
          MeasurePreserving (@WithLp.ofLp 2 (Pos d × Pos d))).quasiMeasurePreserving
  have hconstQ : (fun x : Phase d => a x.q) =ᵐ[volume] (fun _ => c) := by
    simpa only [Function.comp_def] using hq.ae_eq_comp hconst
  exact ⟨c, hwa.trans hconstQ⟩

end GKEK.Internal.Cauchy

end
