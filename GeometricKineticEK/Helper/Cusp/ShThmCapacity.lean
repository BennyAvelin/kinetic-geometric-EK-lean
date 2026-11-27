/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranches
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityCanonicalFlux
public import GeometricKineticEK.Helper.Cusp.ShThmCapacityCutSqueeze

/-! # Capacity and branch limits at general-force cusp saddles (Theorem (sh:thm:capacity))

.

The finite source family is the one of the canonical flux step in the proof of Theorem
(sh:thm:capacity) (`cuspCanonicalFluxAsymptotic`). Its mass `c_ε` satisfies
`c_ε ~ ε (2πε)^{(d-1)/2} e^{-H_*/ε} I_{W,ε}` and `I_{W,ε} ~ I_{G,ε}`, hence
`c_ε ~ cuspCapacityScale`. The family of the cut squeeze step in the proof of Theorem
(sh:thm:capacity) (`cuspCapacityCutSqueeze`) has the same adjoint boundary measure at every positive
noise by the uniqueness field of `IsAdjointBoundarySource` (both use the same
`selectedAdjointPotential`), so the two masses agree, and the squeeze
`c_ε ≤ capCusp ≤ (upper bound)` with `(upper bound) / c_ε → 1` gives the limit of
`capCusp / cuspCapacityScale`. The two branch limits are Proposition (sh:prop:branches)
(`cuspTwoBranchLimits`). -/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Cusp

/-! ### Elementary limit lemmas -/

section Limits

/-- Product of the two real ratio limits: `c/(D I_W) → 1` and `I_W/I_G → 1` give `c/(D I_G) → 1`
whenever `D` is eventually nonzero. -/
private lemma capThm_ratio_mul {l : Filter ℝ} {c D IW IG : ℝ → ℝ}
    (hD : ∀ᶠ ε in l, D ε ≠ 0)
    (hc : Tendsto (fun ε => c ε / (D ε * IW ε)) l (𝓝 1))
    (hr : Tendsto (fun ε => IW ε / IG ε) l (𝓝 1)) :
    Tendsto (fun ε => c ε / (D ε * IG ε)) l (𝓝 1) := by
  have h := hc.mul hr
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hD, hr.eventually_ne one_ne_zero] with ε hDε hne
  obtain ⟨hIW, hIG⟩ := div_ne_zero_iff.mp hne
  field_simp

/-- Passing a real ratio limit to the extended-real quotient `c / ofReal S`, when `c` is finite
and `S` positive. -/
private lemma capThm_ennreal_div {l : Filter ℝ} {c : ℝ → ℝ≥0∞} {S : ℝ → ℝ}
    (hc : ∀ᶠ ε in l, c ε < ⊤) (hS : ∀ᶠ ε in l, 0 < S ε)
    (h : Tendsto (fun ε => (c ε).toReal / S ε) l (𝓝 1)) :
    Tendsto (fun ε => c ε / ENNReal.ofReal (S ε)) l (𝓝 1) := by
  have h1 := (ENNReal.tendsto_ofReal h)
  rw [ENNReal.ofReal_one] at h1
  refine h1.congr' ?_
  filter_upwards [hc, hS] with ε h1 h2
  rw [ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_toReal h1.ne]

/-- The upper bound over the scale tends to one: it is the ratio `Up / c'` times `c / S`, where `c'`
and `c` agree eventually. -/
private lemma capThm_upper_ratio {l : Filter ℝ} {c c' Up S : ℝ → ℝ}
    (hcc : ∀ᶠ ε in l, c' ε = c ε) (hc : ∀ᶠ ε in l, c ε ≠ 0)
    (h1 : Tendsto (fun ε => Up ε / c' ε) l (𝓝 1))
    (h2 : Tendsto (fun ε => c ε / S ε) l (𝓝 1)) :
    Tendsto (fun ε => Up ε / S ε) l (𝓝 1) := by
  have h := h1.mul h2
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hcc, hc] with ε hcc' hcε
  rw [hcc', div_mul_div_cancel₀ hcε]

/-- Uniqueness of the adjoint boundary measure from `IsAdjointBoundarySource`. -/
private lemma capThm_adjoint_unique {d : ℕ} {U : Pos d → ℝ} {γ ε : ℝ} {A B : Set (Phase d)}
    {hStar : Phase d → ℝ} {ηA ηB ηA' ηB' : Measure (Phase d)}
    (h : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B hStar ηA ηB)
    (h' : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B hStar ηA' ηB') :
    ηA' = ηA :=
  (h.2.2.2.2.2.2 ηA' ηB' h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2.2.1).1

end Limits

/-! ### The main theorem -/

section Main

/-- The limit of the source mass over the capacity scale, from the canonical-flux asymptotics. -/
private lemma capThm_mass_ratio {d : ℕ} (geo_height geo_radius : ℝ)
    (G W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (c : ℝ → ℝ≥0∞)
    (hmass : Tendsto (fun ε => (c ε).toReal /
      (ε * Real.exp (-geo_height / ε) * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) *
        ∫ y in {y | G y < geo_radius}, Real.exp (-W y / ε) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1))
    (hratio : Tendsto (fun ε => (∫ y in {y | G y < geo_radius}, Real.exp (-W y / ε) ∂volume) /
      (∫ y in {y | G y < geo_radius}, Real.exp (-G y / ε) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1)) :
    Tendsto (fun ε => (c ε).toReal / cuspCapacityScale geo_height geo_radius ε G)
      (nhdsWithin 0 (Ioi 0)) (𝓝 1) := by
  have hD : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0),
      ε * Real.exp (-geo_height / ε) * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    positivity
  have h := capThm_ratio_mul hD (by simpa [mul_assoc] using hmass) hratio
  simpa [cuspCapacityScale, mul_comm, mul_left_comm, mul_assoc] using h

/-- The capacity scale is eventually positive, since `I_W / I_G → 1`. -/
private lemma capThm_scale_pos {d : ℕ} (geo_height geo_radius : ℝ)
    (G W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hratio : Tendsto (fun ε => (∫ y in {y | G y < geo_radius}, Real.exp (-W y / ε) ∂volume) /
      (∫ y in {y | G y < geo_radius}, Real.exp (-G y / ε) ∂volume))
      (nhdsWithin 0 (Ioi 0)) (𝓝 1)) :
    ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < cuspCapacityScale geo_height geo_radius ε G := by
  filter_upwards [self_mem_nhdsWithin, hratio.eventually_ne one_ne_zero] with ε (hε : 0 < ε) hne
  obtain ⟨-, hIG⟩ := div_ne_zero_iff.mp hne
  have hnn : 0 ≤ ∫ y in {y | G y < geo_radius}, Real.exp (-G y / ε) ∂volume :=
    integral_nonneg fun y => (Real.exp_pos _).le
  have hpos := lt_of_le_of_ne hnn (Ne.symm hIG)
  unfold cuspCapacityScale
  positivity

/-- Squeeze for the configuration capacity over the capacity scale. -/
private lemma capThm_squeeze {l : Filter ℝ} {c cap : ℝ → ℝ≥0∞} {Up S : ℝ → ℝ}
    (hlow : ∀ᶠ ε in l, c ε ≤ cap ε) (hup : ∀ᶠ ε in l, cap ε ≤ ENNReal.ofReal (Up ε))
    (hS : ∀ᶠ ε in l, 0 < S ε)
    (hc : Tendsto (fun ε => c ε / ENNReal.ofReal (S ε)) l (𝓝 1))
    (hU : Tendsto (fun ε => Up ε / S ε) l (𝓝 1)) :
    Tendsto (fun ε => cap ε / ENNReal.ofReal (S ε)) l (𝓝 1) := by
  have hg := ENNReal.tendsto_ofReal hU
  rw [ENNReal.ofReal_one] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hc hg ?_ ?_
  · filter_upwards [hlow] with ε h using ENNReal.div_le_div_right h _
  · filter_upwards [hup, hS] with ε h h2
    rw [ENNReal.ofReal_div_of_pos h2]
    exact ENNReal.div_le_div_right h _

/-- Theorem (sh:thm:capacity). There is one finite family of forward and adjoint boundary-source
measures, with the common mass `c_ε = sourceCapacityMass A (ηA ε) = μA ε (frontier A)` finite for
every `ε > 0`, such that, as `ε ↓ 0`, `c_ε ~ cuspCapacityScale` and `capCusp ~ cuspCapacityScale`
(`ε (2πε)^{(d-1)/2} e^{-H_*/ε} ∫_Y e^{-G/ε}`), and for every `P > 0`, `0 ≤ T` the positive and
negative thermal branch suprema of the Wells selector tend to zero. -/
theorem cuspCapacityAndBranches {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb)
    (lam γ : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam)
    (hγ : 0 < γ) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
      (∀ ε, 0 < ε →
        IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
        IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
        μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
        ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
        (∀ φ, GKEK.IsPhaseTest φ →
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
              (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
      Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      Filter.Tendsto
        (fun ε => GKEK.capCusp hd U A B ε /
          ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
        (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
      (∀ P T, 0 < P → 0 ≤ T →
        Filter.Tendsto (fun ε => cuspPositiveBranchSup geo.chart
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (fun ε => cuspNegativeBranchSup geo.chart
          (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
          {y | geo.transverse y < geo.saddleRadius}
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
          (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  classical
  obtain ⟨μA, μB, ηA, ηB, hpack, -, hmass, hratio⟩ := cuspCanonicalFluxAsymptotic hd U qa qb geo
    hsharp hstand lam γ hlam hlevel hγ A B hA hB hAB force
  obtain ⟨μA', μB', ηA', ηB', hpack', ε₀, hε₀, -, hbd, hUp⟩ := cuspCapacityCutSqueeze hd U qa qb
    geo hsharp hstand lam γ hlam hlevel hγ A B hA hB hAB force
  obtain ⟨-, hbranch⟩ := cuspTwoBranchLimits hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
  have hηeq : ∀ ε, 0 < ε → ηA' ε = ηA ε := fun ε hε => by
    obtain ⟨-, -, -, -, -, -, -, -, -, hadj, -⟩ := hpack ε hε
    obtain ⟨-, -, -, -, -, -, -, -, -, hadj', -⟩ := hpack' ε hε
    exact capThm_adjoint_unique hadj hadj'
  have hfin : ∀ ε, 0 < ε → GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ := by
    intro ε hε
    obtain ⟨hfμ, -, -, -, -, -, -, -, -, -, hm⟩ := hpack ε hε
    rw [hm]
    exact measure_lt_top _ _
  have hS := capThm_scale_pos geo.height geo.saddleRadius geo.transverse _ hratio
  have hlimR := capThm_mass_ratio geo.height geo.saddleRadius geo.transverse
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
    (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)) hmass hratio
  have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
  have hlimE := capThm_ennreal_div
    (c := fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (by filter_upwards [hpos] with ε hε using hfin ε hε) hS hlimR
  refine ⟨μA, μB, ηA, ηB, hpack, hfin, hlimE, ?_, hbranch⟩
  have hεmem : Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := Ioo_mem_nhdsGT hε₀
  have hUp' := hUp.mono_left (nhdsWithin_le_of_mem hεmem)
  have hIoo : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε ∈ Ioo 0 ε₀ := hεmem
  have hUpR := capThm_upper_ratio
    (c := fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal)
    (S := fun ε => cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse)
    (by filter_upwards [hpos] with ε hε using by rw [hηeq ε hε])
    (by
      filter_upwards [hIoo, hpos] with ε hεI hε
      rw [← hηeq ε hε]
      exact (hbd ε hε hεI.2).2.2.1.ne')
    hUp' hlimR
  refine capThm_squeeze (c := fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    ?_ ?_ hS hlimE hUpR
  · filter_upwards [hIoo, hpos] with ε hεI hε
    rw [← hηeq ε hε]
    exact (hbd ε hε hεI.2).1
  · filter_upwards [hIoo, hpos] with ε hεI hε
    exact (hbd ε hε hεI.2).2.1

end Main

end GKEK.Internal.Cusp
