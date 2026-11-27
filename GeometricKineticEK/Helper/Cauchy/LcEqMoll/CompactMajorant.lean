/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.GeneratorJetBound
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.CommForceBound

/-!
# A compact time majorant for the mollified equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Laplacian

namespace GKEK.Internal.Cauchy

private theorem compactMajorant_abs_sub_sub_add (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have hbc : |b + c| ≤ |b| + |c| := by
    simpa [sub_eq_add_neg] using abs_sub b (-c)
  calc
    |a - b - c + d| = |a - (b + c - d)| := by congr 1; ring
    _ ≤ |a| + |b + c - d| := abs_sub _ _
    _ ≤ |a| + (|b + c| + |d|) := by
      calc
        |a| + |b + c - d| = |b + c - d| + |a| := by ring
        _ ≤ (|b + c| + |d|) + |a| := add_le_add_left (abs_sub (b + c) d) |a|
        _ = |a| + (|b + c| + |d|) := by ring
    _ ≤ |a| + (|b| + |c| + |d|) := by
      gcongr
    _ = |a| + |b| + |c| + |d| := by ring

private theorem compactMajorant_generatorSlice {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (f : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    GKEK.generator U γ ε f (t, x) =
      GKEK.generator U γ ε (fun z => f (t, z.2)) (0, x) := by
  simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- A step in the proof of the mollified equation through the initial time; one time `L²` majorant
controls all terms of the mollified equation on each compact phase set. -/
theorem lionsMollifiedEquation_compactMajorant {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (w r v D : ℝ × Phase d → ℝ)
    (hw : MemLp w 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hRaw : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ∀ x, v (t, x) = spacetimePhaseMollify φ δ w t x)
    (hDerivative : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      D (t, x) =
        (∫ y, w (t, y) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) +
          spacetimePhaseMollify φ δ r t x)
    (hEq : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x,
      D (t, x) = GKEK.generator U γ ε v (t, x) +
        spacetimePhaseMollify φ δ r t x - commutator w .forward γ φ δ t x +
          momentumDivergence (fun z => forceCommutator U φ δ w z.1 z.2) (t, x))
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ M : ℝ → ℝ, MemLp M 2 (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x ∈ K,
        0 ≤ M t ∧ |v (t, x)| ≤ M t ∧ |D (t, x)| ≤ M t ∧
        |GKEK.generator U γ ε v (t, x)| ≤ M t ∧
        |spacetimePhaseMollify φ δ r t x| ≤ M t ∧
        |commutator w .forward γ φ δ t x| ≤ M t ∧
        |momentumDivergence (fun z => forceCommutator U φ δ w z.1 z.2) (t, x)| ≤ M t ∧
        ‖forceCommutator U φ δ w t x‖ ≤ M t := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let R : ℝ := δ.1 + 1
  let K₁ : Set (Phase d) := {y | ∃ x ∈ K, dist y x ≤ R}
  let normW (t : ℝ) : ℝ≥0∞ := eLpNorm (fun y => w (t, y)) 2 (volume.restrict K₁)
  let normR (t : ℝ) : ℝ≥0∞ := eLpNorm (fun y => r (t, y)) 2 (volume.restrict K₁)
  let E (t : ℝ) : ℝ≥0∞ := normW t + normR t
  let A (t : ℝ) : ℝ := (E t).toReal
  have hRpos : 0 < R := by dsimp [R]; linarith [δ.2]
  have hδR : δ.1 ≤ R := by dsimp [R]; linarith [δ.2]
  have hK₁compact : IsCompact K₁ := by
    have hcthickening : K₁ = Metric.cthickening R K := by
      rw [hK.cthickening_eq_biUnion_closedBall hRpos.le]
      ext y
      simp [K₁, Metric.mem_closedBall]
    rw [hcthickening]
    exact hK.cthickening
  have hK₁def : K₁ = {x | ∃ y ∈ K, dist x y ≤ R} := rfl
  obtain ⟨Ck, hCk, hSliceAll⟩ :=
    lionsSliceBoundOfRadius hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ R
      K K₁ hK hK₁compact hK₁def hδR
  obtain ⟨S, hSnull, hSregular, hSbound, hStime⟩ := hSliceAll w r hw hr
  obtain ⟨S₀, hS₀null, hS₀regular, hS₀bound, _hS₀time⟩ :=
    hSliceAll (fun _ => (0 : ℝ)) r (by simp) hr
  have hSae : ∀ᵐ t ∂μ, t ∈ S := by
    simpa [μ] using (ae_iff.mpr hSnull)
  have hS₀ae : ∀ᵐ t ∂μ, t ∈ S₀ := by
    simpa [μ] using (ae_iff.mpr hS₀null)
  have hEtime : MemLp E 2 μ := by
    simpa [E, normW, normR, μ] using hStime
  have hEfinite : ∀ᵐ t ∂μ, E t ≠ ⊤ := by
    filter_upwards [hSae] with t ht
    obtain ⟨_, _, hwSlice, hrSlice⟩ := hSregular t ht
    have hwne : normW t ≠ ⊤ := by
      simpa [normW] using hwSlice.eLpNorm_ne_top
    have hrne : normR t ≠ ⊤ := by
      simpa [normR] using hrSlice.eLpNorm_ne_top
    exact (ENNReal.add_ne_top).2 ⟨hwne, hrne⟩
  have hAeq : ∀ᵐ t ∂μ, A t = (normW t).toReal + (normR t).toReal := by
    filter_upwards [hEfinite] with t ht
    have htparts := (ENNReal.add_ne_top.mp (by simpa [E] using ht))
    simp [A, E, ENNReal.toReal_add htparts.1 htparts.2]
  have hAmeas : AEStronglyMeasurable A μ := by
    apply AEMeasurable.aestronglyMeasurable
    exact ENNReal.measurable_toReal.comp_aemeasurable hEtime.aestronglyMeasurable.aemeasurable
  have hAenorm : ∀ᵐ t ∂μ, ‖A t‖ₑ ≤ ‖E t‖ₑ := by
    filter_upwards [hEfinite] with t ht
    have hreal := ENNReal.ofReal_toReal ht
    simpa [A, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
      (le_of_eq hreal)
  have hAMemLp : MemLp A 2 μ := hEtime.of_le_eNorm hAmeas hAenorm
  obtain ⟨Cgen, hCgen, hGeneratorBound⟩ :=
    lionsGenerator_bound_of_phaseJets U γ ε hγ hε hLip K hK
  obtain ⟨Cforce, hCforce, hCommForceBound⟩ :=
    lionsCommForce_bound_on_compact U γ hγ hLip φ hφ δ R hδR K hK
  let CgenTotal : ℝ := Cgen * (Ck 1 + Ck 2)
  let Ctotal : ℝ := Ck 0 + CgenTotal + Ck 0 + Cforce
  let M : ℝ → ℝ := fun t => Ctotal * A t
  have hCgenTotal : 0 ≤ CgenTotal := by
    dsimp [CgenTotal]
    exact mul_nonneg hCgen (add_nonneg (hCk 1) (hCk 2))
  have hCtotal : 0 ≤ Ctotal := by
    dsimp [Ctotal]
    linarith [hCgenTotal, hCk 0, hCforce]
  have hCk0le : Ck 0 ≤ Ctotal := by
    dsimp [Ctotal]
    linarith [hCgenTotal, hCk 0, hCforce]
  have hCgenTotalLe : CgenTotal ≤ Ctotal := by
    dsimp [Ctotal]
    linarith [hCgenTotal, hCk 0, hCforce]
  have hCforceLe : Cforce ≤ Ctotal := by
    dsimp [Ctotal]
    linarith [hCgenTotal, hCk 0, hCforce]
  have hMmem : MemLp M 2 μ := by
    simpa [M] using hAMemLp.const_mul Ctotal
  refine ⟨M, ?_, ?_⟩
  · simpa [μ] using hMmem
  · filter_upwards [hSae, hS₀ae, hRaw, hDerivative, hEq, hAeq] with
      t ht ht₀ hRawt hDerivativet hEqt hAeqt
    intro x hx
    obtain ⟨hWsmooth, hDsmooth, hwSlice, hrSlice⟩ := hSregular t ht
    have hSourceRegular := hS₀regular t ht₀
    have hWmSmooth : ContDiff ℝ ∞ (fun y => phaseMollify φ δ (fun z => w (t, z)) y) := by
      simpa using hWsmooth
    have htimeNormW : normW t = (eLpNorm (fun y => w (t, y)) 2
        (volume.restrict K₁)) := rfl
    have htimeNormR : normR t = (eLpNorm (fun y => r (t, y)) 2
        (volume.restrict K₁)) := rfl
    have hNwNonneg : 0 ≤ (normW t).toReal := ENNReal.toReal_nonneg
    have hNrNonneg : 0 ≤ (normR t).toReal := ENNReal.toReal_nonneg
    have hAnonneg : 0 ≤ A t := ENNReal.toReal_nonneg
    have hNwLe : (normW t).toReal ≤ A t := by
      rw [hAeqt]
      exact le_add_of_nonneg_right hNrNonneg
    have hNrLe : (normR t).toReal ≤ A t := by
      rw [hAeqt]
      exact le_add_of_nonneg_left hNwNonneg
    have hJetPair (k : ℕ) :
        ‖iteratedFDeriv ℝ k
            (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ +
          ‖iteratedFDeriv ℝ k
            (fun y => (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
              (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
              phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
          Ck k * (normW t).toReal + Ck k * (normR t).toReal := by
      simpa [normW, normR] using hSbound k t ht x hx
    have hJetW (k : ℕ) :
        ‖iteratedFDeriv ℝ k
          (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ ≤ Ck k * A t := by
      have hleft :
          ‖iteratedFDeriv ℝ k
            (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ ≤
            ‖iteratedFDeriv ℝ k
                (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ +
              ‖iteratedFDeriv ℝ k
                (fun y => (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
                  (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
                  phaseMollify φ δ (fun z => r (t, z)) y) x‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      calc
        _ ≤ _ := hleft.trans (hJetPair k)
        _ = Ck k * A t := by rw [hAeqt]; ring
    have hJetD (k : ℕ) :
        ‖iteratedFDeriv ℝ k
          (fun y => (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
            phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤ Ck k * A t := by
      have hleft :
          ‖iteratedFDeriv ℝ k
              (fun y => (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
                (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
                phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
            ‖iteratedFDeriv ℝ k
                (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ +
              ‖iteratedFDeriv ℝ k
                (fun y => (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
                  (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
                  phaseMollify φ δ (fun z => r (t, z)) y) x‖ :=
        le_add_of_nonneg_left (norm_nonneg _)
      calc
        _ ≤ _ := hleft.trans (hJetPair k)
        _ = Ck k * A t := by rw [hAeqt]; ring
    have hWvalue : |v (t, x)| ≤ Ck 0 * A t := by
      have h := hJetW 0
      have hRawx : v (t, x) = phaseMollify φ δ (fun z => w (t, z)) x := by
        simpa [spacetimePhaseMollify] using hRawt x
      rw [hRawx]
      simpa using h
    have hDvalue : |D (t, x)| ≤ Ck 0 * A t := by
      have h := hJetD 0
      have hDx : D (t, x) =
          (∫ z, w (t, z) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) z ∂volume) +
            phaseMollify φ δ (fun z => r (t, z)) x := by
        simpa [spacetimePhaseMollify] using hDerivativet x
      rw [hDx]
      simpa using h
    have hSourceValue :
        |spacetimePhaseMollify φ δ r t x| ≤ Ck 0 * A t := by
      have hsourceJet :
          ‖iteratedFDeriv ℝ 0
            (fun y => phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
            Ck 0 * (normR t).toReal := by
        have hpair := hS₀bound 0 t ht₀ x hx
        have hextract :
            ‖iteratedFDeriv ℝ 0
              (fun y => phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
              ‖iteratedFDeriv ℝ 0
                (fun y => (∫ z, (0 : ℝ) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
                  (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
                  phaseMollify φ δ (fun z => r (t, z)) y) x‖ := by
          have hzero :
              (fun y => (∫ z, (0 : ℝ) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
                (fun y₀ => phaseMollifier φ δ (y - y₀)) z ∂volume) +
                phaseMollify φ δ (fun z => r (t, z)) y) =
              fun y => phaseMollify φ δ (fun z => r (t, z)) y := by
            funext y
            simp
          rw [hzero]
        have hpairD :=
          (le_add_of_nonneg_left (norm_nonneg _)).trans hpair
        have hpair' := hextract.trans hpairD
        simpa [normW, normR, eLpNorm_zero, iteratedFDeriv_zero_apply] using hpair'
      have hsourceEq : spacetimePhaseMollify φ δ r t x =
          phaseMollify φ δ (fun z => r (t, z)) x := by
        rfl
      rw [hsourceEq]
      have h := hsourceJet
      simpa [iteratedFDeriv_zero_apply] using
        h.trans (mul_le_mul_of_nonneg_left hNrLe (hCk 0))
    have hGeneratorValue :
        |GKEK.generator U γ ε v (t, x)| ≤ CgenTotal * A t := by
      have hWm2 : ContDiff ℝ 2
          (fun y => phaseMollify φ δ (fun z => w (t, z)) y) :=
        hWmSmooth.of_le (by norm_num)
      have hGeneratorSlice : GKEK.generator U γ ε v (t, x) =
          GKEK.generator U γ ε
            (fun z => (phaseMollify φ δ (fun y => w (t, y))) z.2) (0, x) := by
        calc
          _ = GKEK.generator U γ ε (fun z => v (t, z.2)) (0, x) :=
            compactMajorant_generatorSlice U γ ε v t x
          _ = GKEK.generator U γ ε
              (fun z => (phaseMollify φ δ (fun y => w (t, y))) z.2) (0, x) := by
            congr 1
            funext z
            simpa [spacetimePhaseMollify] using hRawt z.2
      have hGbound := hGeneratorBound
        (fun y => phaseMollify φ δ (fun z => w (t, z)) y) hWm2 x hx
      have hFderiv :
          ‖fderiv ℝ (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ ≤
            Ck 1 * A t := by
        rw [← norm_iteratedFDeriv_one]
        exact hJetW 1
      have hSecond :
          ‖iteratedFDeriv ℝ 2
            (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ ≤ Ck 2 * A t :=
        hJetW 2
      rw [hGeneratorSlice]
      calc
        _ ≤ Cgen *
            (‖fderiv ℝ (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖ +
              ‖iteratedFDeriv ℝ 2
                (fun y => phaseMollify φ δ (fun z => w (t, z)) y) x‖) := hGbound
        _ ≤ Cgen * (Ck 1 * A t + Ck 2 * A t) :=
          mul_le_mul_of_nonneg_left (add_le_add hFderiv hSecond) hCgen
        _ = CgenTotal * A t := by dsimp [CgenTotal]; ring
    obtain ⟨hCommBound, hForceBound⟩ := hCommForceBound w t hwSlice x hx
    have hCommValue : |commutator w .forward γ φ δ t x| ≤ Cforce * A t := by
      exact hCommBound.trans
        (mul_le_mul_of_nonneg_left hNwLe hCforce)
    have hForceValue : ‖forceCommutator U φ δ w t x‖ ≤ Cforce * A t := by
      exact hForceBound.trans
        (mul_le_mul_of_nonneg_left hNwLe hCforce)
    have hDivEq : momentumDivergence (fun z => forceCommutator U φ δ w z.1 z.2)
        (t, x) = D (t, x) - GKEK.generator U γ ε v (t, x) -
          spacetimePhaseMollify φ δ r t x + commutator w .forward γ φ δ t x := by
      linarith [hEqt x]
    have hDivValue :
        |momentumDivergence (fun z => forceCommutator U φ δ w z.1 z.2) (t, x)| ≤
          Ctotal * A t := by
      rw [hDivEq]
      calc
        _ ≤ |D (t, x)| + |GKEK.generator U γ ε v (t, x)| +
            |spacetimePhaseMollify φ δ r t x| +
            |commutator w .forward γ φ δ t x| :=
              compactMajorant_abs_sub_sub_add _ _ _ _
        _ ≤ Ck 0 * A t + CgenTotal * A t + Ck 0 * A t + Cforce * A t :=
          add_le_add (add_le_add (add_le_add hDvalue hGeneratorValue) hSourceValue)
            hCommValue
        _ = Ctotal * A t := by dsimp [Ctotal]; ring
    have hMnonneg : 0 ≤ M t := mul_nonneg hCtotal (ENNReal.toReal_nonneg)
    have hWle : |v (t, x)| ≤ M t := by
      exact hWvalue.trans (mul_le_mul_of_nonneg_right hCk0le hAnonneg)
    have hDle : |D (t, x)| ≤ M t := by
      exact hDvalue.trans (mul_le_mul_of_nonneg_right hCk0le hAnonneg)
    have hGenle : |GKEK.generator U γ ε v (t, x)| ≤ M t := by
      exact hGeneratorValue.trans (mul_le_mul_of_nonneg_right hCgenTotalLe hAnonneg)
    have hSourceLe : |spacetimePhaseMollify φ δ r t x| ≤ M t := by
      exact hSourceValue.trans (mul_le_mul_of_nonneg_right hCk0le hAnonneg)
    have hCommLe : |commutator w .forward γ φ δ t x| ≤ M t := by
      exact hCommValue.trans (mul_le_mul_of_nonneg_right hCforceLe hAnonneg)
    have hForceLe : ‖forceCommutator U φ δ w t x‖ ≤ M t := by
      exact hForceValue.trans (mul_le_mul_of_nonneg_right hCforceLe hAnonneg)
    exact ⟨hMnonneg, hWle, hDle, hGenle, hSourceLe, hCommLe, hDivValue, hForceLe⟩

end GKEK.Internal.Cauchy

end
