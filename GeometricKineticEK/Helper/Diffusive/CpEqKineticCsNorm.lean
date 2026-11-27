/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProductComparisonPremise
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison
public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail
public import GeometricKineticEK.Helper.Diffusive.CgEqProfileIntegrals
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals
public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.AffineVolume
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.DerivativeData
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.FieldEnergyInChart
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.ProductAverage
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.ProductMass

/-! # Normalization of the kinetic Cauchy--Schwarz trial field -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

-- Extract the profile witness already supplied by the frozen saddle.
/-- Equation (cp:eq:kinetic-cs-norm), profile assumptions. This exposes the profile-source witness
already contained in a frozen diffusive saddle. -/
theorem kineticCsNormProfileSourceRaw {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) :
    ∃ r0 g G omegaMod,
      GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E P Hstar a rstar
        r0 IY g G omegaMod := by
  rcases hSaddle.profiles with
    ⟨r0, g, G, omegaMod, hr0, hgconv, hGconv, hgnonneg, hGnonneg,
      hgzero, hGzero, hgbounded, hGBounded, hHstar, hωmono, hωnonneg,
      hωzero, hωlim, hsplit, hrstar, h4r, hωeighth, hIY, _, _⟩
  exact ⟨r0, g, G, omegaMod,
    ⟨hSaddle.chart,
      ⟨hr0, hgconv, hGconv, hgnonneg⟩,
      ⟨hGnonneg, hgzero, hGzero, hgbounded⟩,
      ⟨hGBounded, hHstar, hωmono, hωnonneg⟩,
      ⟨hωzero, hωlim, hsplit, hrstar⟩,
      ⟨h4r, hωeighth, hIY⟩⟩⟩

private theorem kineticCsNormRadiusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta selectedSaddleProfileRadius
  rfl
private theorem kineticCsNormLongitudinalChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta selectedSaddleLongitudinalProfile
  rfl
private theorem kineticCsNormTransverseChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta selectedSaddleTransverseProfile
  rfl
private theorem kineticCsNormModulusChooseEq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta selectedSaddleProfileModulus
  rfl
set_option maxHeartbeats 400000 in
-- The selected saddle clauses pass through four nested existential projections; this bound lets
-- the clause-by-clause conversion elaborate within the raised heartbeat budget.
/-- Equation (cp:eq:kinetic-cs-norm), selected profile assumptions. Packages the profile clauses
from the frozen saddle without changing their deterministic choices. -/
theorem kineticCsNormSelectedProfileSource {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E P Hs a rs
      (selectedSaddleProfileRadius hS) I (selectedSaddleLongitudinalProfile hS)
      (selectedSaddleTransverseProfile hS) (selectedSaddleProfileModulus hS) := by
  classical
  let r₀ := selectedSaddleProfileRadius hS
  let g := selectedSaddleLongitudinalProfile hS
  let G := selectedSaddleTransverseProfile hS
  let omegaMod := selectedSaddleProfileModulus hS
  have h1 : 0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ ∀ s, 0 ≤ g s := by
    simpa [r₀, g, G] using selectedSaddleProfileAssumptions hS
  have h2 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} := by
    simpa [r₀, g, G] using selectedSaddleProfileTail4 hS
  have h3 : Bornology.IsBounded {y | G y < r₀} ∧ Hs = GKEK.ham U z ∧
      MonotoneOn omegaMod (Icc 0 r₀) ∧ ∀ t ∈ Icc 0 r₀, 0 ≤ omegaMod t := by
    rcases selectedSaddleProfileTail8 hS with
      ⟨hGBoundedRaw, hHs, hωmonoRaw, hωnonnegRaw⟩
    refine ⟨?_, hHs, ?_, ?_⟩
    · simpa only [r₀, G, selectedSaddleProfileRadius,
        selectedSaddleTransverseProfile] using hGBoundedRaw
    · change MonotoneOn (selectedSaddleProfileModulus hS)
        (Icc 0 (selectedSaddleProfileRadius hS))
      rw [kineticCsNormRadiusChooseEq hS, kineticCsNormModulusChooseEq hS]
      exact hωmonoRaw
    · intro t ht
      change t ∈ Icc 0 (selectedSaddleProfileRadius hS) at ht
      change 0 ≤ selectedSaddleProfileModulus hS t
      rw [kineticCsNormRadiusChooseEq hS] at ht
      rw [kineticCsNormModulusChooseEq hS]
      exact hωnonnegRaw t ht
  have h4 : omegaMod 0 = 0 ∧ Tendsto (fun t => omegaMod t / t) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          omegaMod (g s) + omegaMod (G y)) ∧ 0 < rs := by
    rcases selectedSaddleProfileTail12 hS with
      ⟨hωzeroRaw, hωtendRaw, hremboundRaw, hrs⟩
    refine ⟨?_, ?_, ?_, hrs⟩
    · change selectedSaddleProfileModulus hS 0 = 0
      rw [kineticCsNormModulusChooseEq hS]
      exact hωzeroRaw
    · change Tendsto (fun t => selectedSaddleProfileModulus hS t / t) (𝓝[>] 0) (𝓝 0)
      rw [kineticCsNormModulusChooseEq hS]
      exact hωtendRaw
    · intro s y hgs hGy
      change selectedSaddleLongitudinalProfile hS s <
        selectedSaddleProfileRadius hS at hgs
      change selectedSaddleTransverseProfile hS y <
        selectedSaddleProfileRadius hS at hGy
      rw [kineticCsNormRadiusChooseEq hS] at hgs hGy
      rw [kineticCsNormLongitudinalChooseEq hS] at hgs
      rw [kineticCsNormTransverseChooseEq hS] at hGy
      change |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
        (Hs - selectedSaddleLongitudinalProfile hS s +
          selectedSaddleTransverseProfile hS y)| ≤
          selectedSaddleProfileModulus hS (selectedSaddleLongitudinalProfile hS s) +
            selectedSaddleProfileModulus hS (selectedSaddleTransverseProfile hS y)
      rw [kineticCsNormLongitudinalChooseEq hS, kineticCsNormTransverseChooseEq hS,
        kineticCsNormModulusChooseEq hS]
      exact hremboundRaw s y hgs hGy
  rcases selectedSaddleProfileTail16 hS with ⟨h4rsRaw, hωboundRaw, hIraw, _⟩
  have h4rs : 4 * rs < r₀ := by
    change 4 * rs < selectedSaddleProfileRadius hS
    rw [kineticCsNormRadiusChooseEq hS]
    exact h4rsRaw
  have hωbound : ∀ t ∈ Icc 0 (4 * rs), omegaMod t ≤ t / 8 := by
    intro t ht
    change selectedSaddleProfileModulus hS t ≤ t / 8
    rw [kineticCsNormModulusChooseEq hS]
    exact hωboundRaw t ht
  have hI : I = ({s | g s < 4 * rs}, {y | G y < rs}) := by
    change I = ({s | selectedSaddleLongitudinalProfile hS s < 4 * rs},
      {y | selectedSaddleTransverseProfile hS y < rs})
    rw [kineticCsNormLongitudinalChooseEq hS, kineticCsNormTransverseChooseEq hS]
    exact hIraw
  simpa only [r₀, g, G, omegaMod] using
    (show DiffusiveProfileSource hd U γ qa qb z n E P Hs a rs r₀ I g G omegaMod from
      ⟨hS.chart, h1, h2, h3, h4, ⟨h4rs, hωbound, hI⟩⟩)

private theorem kineticCsNormDeltaRatio {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    Tendsto (fun ε => selectedSaddleDefectScale hS ε / ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hSpec := selectedSaddleDefectScale_spec hS
  unfold saddleDefectSpec at hSpec
  rcases hSpec with ⟨_, _, _, hratio, _⟩
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have hlog' : Tendsto (fun ε : ℝ => Real.log (ε⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have heq : (fun ε : ℝ => Real.log (1 / ε)) = fun ε => Real.log (ε⁻¹) := by
      funext ε
      congr 1
      simp [one_div]
    rw [heq]
    exact hlog'
  have hprod := hratio.atTop_mul_atTop₀ hlog
  apply (tendsto_congr' ?_).mp hprod
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)] with ε hε hεlog
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlogne : Real.log (1 / ε) ≠ 0 := ne_of_gt hεlog
  field_simp [hεne, hlogne]

private theorem kineticCsNormProfileDerivative (theta : KineticProfileCutoff)
    (g : ℝ → ℝ) (delta : ℝ → ℝ) (I : Set ℝ) (sMinus sPlus epsilon L : ℝ)
    (hI : I = Set.Ioo sMinus sPlus) (hdelta : 0 < delta epsilon)
    (hLdef : L = ∫ s in I,
      theta.toFun (g s / delta epsilon) * Real.exp (-g s / epsilon))
    (hgconv : ConvexOn ℝ Set.univ g) (hgnn : ∀ s, 0 ≤ g s)
    (s : ℝ) (hs : s ∈ I) :
    deriv (fun t => (kineticCsProfileTerms theta g delta I sMinus sPlus epsilon).2.2 t) s =
      -(theta.toFun (g s / delta epsilon) * Real.exp (-g s / epsilon)) / L := by
  let k : ℝ → ℝ := fun t => theta.toFun (g t / delta epsilon) * Real.exp (-g t / epsilon)
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hargcont : Continuous (fun t : ℝ => g t / delta epsilon) := hgcont.div_const _
  have hargnonneg : ∀ t, g t / delta epsilon ∈ Set.Ici (0 : ℝ) := by
    intro t
    exact Set.mem_Ici.mpr (div_nonneg (hgnn t) hdelta.le)
  have hthetaCont : ContinuousOn theta.toFun (Set.Ici (0 : ℝ)) := theta.smooth.continuousOn
  have hcomp : ContinuousOn (fun t : ℝ => theta.toFun (g t / delta epsilon)) Set.univ :=
    hthetaCont.comp hargcont.continuousOn (by intro t ht; exact hargnonneg t)
  have hthetaComp : Continuous (fun t : ℝ => theta.toFun (g t / delta epsilon)) :=
    continuousOn_univ.mp hcomp
  have hexp : Continuous (fun t : ℝ => Real.exp (-g t / epsilon)) := by fun_prop
  have hkcont : Continuous k := hthetaComp.mul hexp
  have hint : IntervalIntegrable k volume s sPlus := hkcont.intervalIntegrable _ _
  have hprimitive : HasDerivAt (fun u : ℝ => (∫ t in u..sPlus, k t) / L)
      (-k s / L) s := by
    exact (intervalIntegral.integral_hasDerivAt_left hint
      (hkcont.stronglyMeasurableAtFilter volume (𝓝 s)) hkcont.continuousAt).div_const L
  have hIopen : IsOpen I := by rw [hI]; exact isOpen_Ioo
  have hs' : s ∈ Set.Ioo sMinus sPlus := by simpa [hI] using hs
  have hsnhds : I ∈ 𝓝 s := hIopen.mem_nhds (by simpa [hI] using hs')
  have heq :
      (fun t : ℝ => (kineticCsProfileTerms theta g delta I sMinus sPlus epsilon).2.2 t) =ᶠ[𝓝 s]
      (fun u => (∫ t in u..sPlus, k t) / L) := by
    filter_upwards [hsnhds] with t ht
    simp [kineticCsProfileTerms, k, hLdef, ht]
  have hderiv := hprimitive.congr_of_eventuallyEq heq
  rw [hderiv.deriv]

private theorem kineticCsNormIntegralPos {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] [FiniteDimensional ℝ α] [MeasureSpace α]
    [BorelSpace α] [SecondCountableTopology α] [ProperSpace α]
    [Measure.IsOpenPosMeasure (volume : Measure α)]
    [IsFiniteMeasureOnCompacts (volume : Measure α)]
    (K : Set α) (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K)
    (hKnonempty : K.Nonempty) (f : α → ℝ) (hfcont : Continuous f)
    (hfnn : ∀ x, 0 ≤ f x) (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    0 < ∫ x in K, Real.exp (-f x / epsilon) := by
  have hcont : Continuous (fun x : α => Real.exp (-f x / epsilon)) :=
    Real.continuous_exp.comp (hfcont.neg.div_const epsilon)
  have hmeas : AEStronglyMeasurable (fun x : α => Real.exp (-f x / epsilon))
      (volume.restrict K) := hcont.aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict K),
      ‖Real.exp (-f x / epsilon)‖ ≤ 1 := by
    filter_upwards with x
    have harg : -f x / epsilon ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hfnn x)) hepsilon.le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hfi : Integrable (fun x : α => Real.exp (-f x / epsilon)) (volume.restrict K) :=
    IntegrableOn.of_bound hKbounded.measure_lt_top hmeas 1 hbound
  have hmeasure : 0 < (volume.restrict K)
      (Function.support fun x : α => Real.exp (-f x / epsilon)) := by
    have hsupp : Function.support (fun x : α => Real.exp (-f x / epsilon)) = Set.univ := by
      ext x
      simp [Real.exp_ne_zero]
    rw [hsupp]
    simpa using hKopen.measure_pos (volume : Measure α) hKnonempty
  exact (integral_pos_iff_support_of_nonneg (fun x => (Real.exp_nonneg _)) hfi).2 hmeasure

private theorem kineticCsNormLongMassPos (theta : KineticProfileCutoff) (g : ℝ → ℝ)
    (delta : ℝ → ℝ) (I : Set ℝ) (epsilon : ℝ) (rtilde : ℝ)
    (hI : I = {s | g s < 4 * rtilde}) (hrtilde : 0 < rtilde)
    (hdelta : 0 < delta epsilon) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnn : ∀ s, 0 ≤ g s) (hgzero : g 0 = 0)
    (hgbounded : Bornology.IsBounded I) (hepsilon : 0 < epsilon) :
    0 < (kineticCsProfileTerms theta g delta I 0 1 epsilon).2.1 := by
  let k : ℝ → ℝ := fun s => theta.toFun (g s / delta epsilon) * Real.exp (-g s / epsilon)
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hargcont : Continuous (fun s : ℝ => g s / delta epsilon) := hgcont.div_const _
  have hargnonneg : ∀ s, g s / delta epsilon ∈ Set.Ici (0 : ℝ) := by
    intro s
    exact Set.mem_Ici.mpr (div_nonneg (hgnn s) hdelta.le)
  have hthetaCont : ContinuousOn theta.toFun (Set.Ici (0 : ℝ)) := theta.smooth.continuousOn
  have hcomp : ContinuousOn (fun s : ℝ => theta.toFun (g s / delta epsilon)) Set.univ :=
    hthetaCont.comp hargcont.continuousOn (by intro s hs; exact hargnonneg s)
  have hthetaComp : Continuous (fun s : ℝ => theta.toFun (g s / delta epsilon)) :=
    continuousOn_univ.mp hcomp
  have hkcont : Continuous k := by
    exact hthetaComp.mul (by fun_prop)
  have hIopen : IsOpen I := by
    rw [hI]
    exact isOpen_lt hgcont continuous_const
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hI]
    simp [hgzero, hrtilde]
  have hθzero : theta.toFun (g 0 / delta epsilon) = 1 := by
    have harg : g 0 / delta epsilon = 0 := by rw [hgzero]; simp
    rw [harg]
    exact theta.one 0 ⟨by norm_num, by norm_num⟩
  have hkzero : k 0 ≠ 0 := by
    simp [k, hθzero, Real.exp_ne_zero]
  have hsupportOpen : IsOpen (Function.support k) := by
    change IsOpen (k ⁻¹' ({0}ᶜ))
    exact (isOpen_compl_iff.mpr isClosed_singleton).preimage hkcont
  have hhit : (I ∩ Function.support k).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [mem_inter_iff, Function.mem_support]
    exact ⟨hIzero, hkzero⟩
  have hmeasure : 0 < (volume.restrict I) (Function.support k) := by
    have hmeasure' : 0 < volume (I ∩ Function.support k) :=
      (hIopen.inter hsupportOpen).measure_pos volume hhit
    rw [Measure.restrict_apply hsupportOpen.measurableSet, inter_comm]
    exact hmeasure'
  have hkmeas : AEStronglyMeasurable k (volume.restrict I) := hkcont.aestronglyMeasurable
  have hkbound : ∀ᵐ s ∂(volume.restrict I), ‖k s‖ ≤ 1 := by
    filter_upwards with s
    have hθ : 0 ≤ theta.toFun (g s / delta epsilon) ∧
        theta.toFun (g s / delta epsilon) ≤ 1 := theta.range _ (hargnonneg s)
    have hexp : 0 ≤ Real.exp (-g s / epsilon) ∧ Real.exp (-g s / epsilon) ≤ 1 := by
      constructor
      · exact Real.exp_nonneg _
      · apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnn s)) hepsilon.le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1 hexp.1)]
    nlinarith [hθ.1, hθ.2, hexp.1, hexp.2]
  have hkint : Integrable k (volume.restrict I) :=
    IntegrableOn.of_bound hgbounded.measure_lt_top hkmeas 1 hkbound
  have hpos := (integral_pos_iff_support_of_nonneg
    (fun s => mul_nonneg (theta.range _ (hargnonneg s)).1 (Real.exp_nonneg _)) hkint).2 hmeasure
  simpa [kineticCsProfileTerms, k] using hpos

private noncomputable def kineticCsNormFinOneIso :
    EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := {
    toFun := fun x => x 0
    invFun := fun r => EuclideanSpace.single 0 r
    left_inv := by
      intro x
      ext i
      fin_cases i
      simp [EuclideanSpace.single]
    right_inv := by intro r; simp
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl
  }
  norm_map' := by
    intro x
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    change |x.ofLp 0| = √(∑ i : Fin 1, ‖x.ofLp i‖ ^ 2)
    rw [Fin.sum_univ_one]
    rw [Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
    simp

private theorem kineticCsNormExponentialTail (delta : ℝ → ℝ)
    (hdeltaRatio : Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε : ℝ => (4 : ℝ) * Real.exp (-delta ε / (4 * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hquarter : Tendsto (fun ε => (delta ε / ε) / 4)
      (𝓝[>] (0 : ℝ)) atTop := hdeltaRatio.atTop_div_const (by norm_num)
  have harg : Tendsto (fun ε => -((delta ε / ε) / 4))
      (𝓝[>] (0 : ℝ)) atBot := tendsto_neg_atTop_atBot.comp hquarter
  have hexp := Real.tendsto_exp_atBot.comp harg
  have heq : Tendsto (fun ε : ℝ => Real.exp (-delta ε / (4 * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (tendsto_congr' ?_).mp hexp
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεne : ε ≠ 0 := ne_of_gt hε
    apply congrArg Real.exp
    field_simp [hεne]
  simpa only [mul_zero] using
    (tendsto_const_nhds.mul heq : Tendsto (fun ε : ℝ => (4 : ℝ) *
      Real.exp (-delta ε / (4 * ε))) (𝓝[>] (0 : ℝ)) (𝓝 ((4 : ℝ) * 0)))

private theorem kineticCsNormLongRatio (theta : KineticProfileCutoff) (g : ℝ → ℝ)
    (delta : ℝ → ℝ) (I : Set ℝ) (sMinus sPlus r₀ rtilde : ℝ)
    (hI : I = {s | g s < 4 * rtilde}) (hrtilde : 0 < rtilde)
    (h4r : 4 * rtilde < r₀) (hgconv : ConvexOn ℝ Set.univ g)
    (hgnn : ∀ s, 0 ≤ g s) (hgzero : g 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hdeltaPos : ∀ ε, 0 < ε → 0 < delta ε)
    (hdeltaRatio : Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 ∧
      0 < profileIntegral g I ε) ∧
      Tendsto (fun ε =>
        (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 / profileIntegral g I ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    rw [hI]
    exact isOpen_lt hgcont continuous_const
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hI]
    simp [hgzero, hrtilde]
  have hIconv : Convex ℝ I := by
    simpa [hI] using hgconv.quasiconvexOn.convex_lt (4 * rtilde)
  have hIbounded : Bornology.IsBounded I := by
    apply hgbounded.subset
    intro s hs
    rw [hI] at hs
    exact lt_trans hs h4r
  have hIepsPos (ε : ℝ) (hε : 0 < ε) : 0 < profileIntegral g I ε := by
    have hpos := kineticCsNormIntegralPos I hIopen hIbounded ⟨0, hIzero⟩ g hgcont
      hgnn ε hε
    simpa [profileIntegral] using hpos
  let iso := kineticCsNormFinOneIso
  let K : Set (EuclideanSpace ℝ (Fin 1)) := iso ⁻¹' I
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => g (iso x)
  have hKopen : IsOpen K := hIopen.preimage iso.continuous
  have hKbounded : Bornology.IsBounded K := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hIbounded
    apply (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))).2
    refine ⟨R, ?_⟩
    intro x hx
    have hxR := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at hxR ⊢
    simpa [iso.norm_map] using hxR
  have hKconvex : Convex ℝ K := by
    exact hIconv.linear_preimage iso.toLinearMap
  have hKzero : (0 : EuclideanSpace ℝ (Fin 1)) ∈ K := by
    change iso 0 ∈ I
    simpa using hIzero
  have hfconvex : ConvexOn ℝ K f := by
    refine ⟨hKconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    change g (iso (a • x + b • y)) ≤ a • g (iso x) + b • g (iso y)
    rw [map_add, map_smul, map_smul]
    exact hgconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hfnonneg : ∀ x ∈ K, 0 ≤ f x := fun x hx => hgnn (iso x)
  have hfzero : f 0 = 0 := by simp [f, hgzero]
  have hZmap (ε : ℝ) :
      (∫ x in K, Real.exp (-f x / ε)) = profileIntegral g I ε := by
    let hmp := iso.measurePreserving.restrict_preimage hIopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-g s / ε))
    simpa [K, f, profileIntegral] using hmap
  have hbaseInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun s : ℝ => Real.exp (-g s / ε)) (volume.restrict I) := by
    have hcont : Continuous (fun s : ℝ => Real.exp (-g s / ε)) := by fun_prop
    have hbound : ∀ᵐ s ∂(volume.restrict I), ‖Real.exp (-g s / ε)‖ ≤ 1 := by
      filter_upwards with s
      have harg : -g s / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnn s)) hε.le
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
        (Real.exp_le_one_iff.mpr harg)
    exact IntegrableOn.of_bound hIbounded.measure_lt_top hcont.aestronglyMeasurable 1 hbound
  have hcutInt (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun s : ℝ => theta.toFun (g s / delta ε) * Real.exp (-g s / ε))
        (volume.restrict I) := by
    have hcont : Continuous (fun s : ℝ =>
        theta.toFun (g s / delta ε) * Real.exp (-g s / ε)) := by
      have hargcont : Continuous (fun s : ℝ => g s / delta ε) := hgcont.div_const _
      have hargnn : ∀ s, g s / delta ε ∈ Ici (0 : ℝ) := fun s =>
        Set.mem_Ici.mpr (div_nonneg (hgnn s) (hdeltaPos ε hε).le)
      have hθcont := continuousOn_univ.mp
        (theta.smooth.continuousOn.comp hargcont.continuousOn
          (by intro s hs; exact hargnn s))
      exact hθcont.mul (by fun_prop)
    have hbound : ∀ᵐ s ∂(volume.restrict I),
        ‖theta.toFun (g s / delta ε) * Real.exp (-g s / ε)‖ ≤ 1 := by
      filter_upwards with s
      have hθ := theta.range (g s / delta ε)
        (Set.mem_Ici.mpr (div_nonneg (hgnn s) (hdeltaPos ε hε).le))
      have harg : -g s / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnn s)) hε.le
      have he : 0 ≤ Real.exp (-g s / ε) ∧ Real.exp (-g s / ε) ≤ 1 :=
        ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr harg⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hθ.1 he.1)]
      nlinarith [hθ.1, hθ.2, he.1, he.2]
    exact IntegrableOn.of_bound hIbounded.measure_lt_top hcont.aestronglyMeasurable 1 hbound
  have hLpos (ε : ℝ) (hε : 0 < ε) :
      0 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 := by
    have hδε := hdeltaPos ε hε
    exact kineticCsNormLongMassPos theta g delta I ε rtilde hI hrtilde hδε hgconv
      hgnn hgzero hIbounded hε
  have hposEventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 ∧
      0 < profileIntegral g I ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨hLpos ε hε, hIepsPos ε hε⟩
  have htailMap (ε : ℝ) :
      (∫ x in {x ∈ K | delta ε < f x}, Real.exp (-f x / ε)) =
        ∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε) := by
    let T : Set ℝ := {s ∈ I | delta ε < g s}
    have hTopen : IsOpen T := by
      change IsOpen (I ∩ {s | delta ε < g s})
      exact hIopen.inter (isOpen_lt continuous_const hgcont)
    have hpre : {x ∈ K | delta ε < f x} = iso ⁻¹' T := by
      ext x
      simp [K, f, T]
    let hmp := iso.measurePreserving.restrict_preimage hTopen.measurableSet
    have hmap := hmp.integral_comp iso.toHomeomorph.measurableEmbedding
      (fun s : ℝ => Real.exp (-g s / ε))
    rw [hpre]
    simpa [f, T] using hmap
  have htailBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ (∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε)) /
          profileIntegral g I ε ∧
      (∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε)) /
          profileIntegral g I ε ≤ 4 * Real.exp (-delta ε / (4 * ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hZ : 0 < ∫ x in K, Real.exp (-f x / ε) := by
      rw [hZmap ε]
      exact hIepsPos ε hε
    have ht := tiltedTail (N := 1) K hKopen hKconvex hKzero f hfconvex
      hfnonneg hfzero ε hε hZ 0 ⟨by norm_num, by norm_num⟩ (delta ε) (hdeltaPos ε hε)
    constructor
    · exact div_nonneg (integral_nonneg (fun s => Real.exp_nonneg _))
        (le_of_lt (hIepsPos ε hε))
    · have htail := ht.1.trans ht.2
      simpa [hZmap ε, htailMap ε, pow_one] using htail
  have htailTendsto : Tendsto
      (fun ε => (∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε)) /
        profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_nonneg (integral_nonneg (fun s => Real.exp_nonneg _))
        (le_of_lt (hIepsPos ε hε))
    · filter_upwards [htailBound] with ε hε
      exact hε.2
    · exact kineticCsNormExponentialTail delta hdeltaRatio
  have hremTendsto : Tendsto
      (fun ε =>
        (profileIntegral g I ε - (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1) /
          profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hLle : (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 ≤
          profileIntegral g I ε := by
        dsimp [profileIntegral, kineticCsProfileTerms]
        apply setIntegral_mono_on (hcutInt ε hε) (hbaseInt ε hε) hIopen.measurableSet
        intro s hs
        have hθ := theta.range (g s / delta ε)
          (Set.mem_Ici.mpr (div_nonneg (hgnn s) (hdeltaPos ε hε).le))
        simpa using mul_le_mul_of_nonneg_right hθ.2 (Real.exp_nonneg _)
      exact div_nonneg (sub_nonneg.mpr hLle) (le_of_lt (hIepsPos ε hε))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hLdiff : profileIntegral g I ε -
          (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 ≤
          ∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε) := by
        let q : ℝ → ℝ := fun s =>
          (1 - theta.toFun (g s / delta ε)) * Real.exp (-g s / ε)
        let tail : Set ℝ := {s | delta ε < g s}
        have hθcont : Continuous (fun s : ℝ => theta.toFun (g s / delta ε)) := by
          have hargcont : Continuous (fun s : ℝ => g s / delta ε) := hgcont.div_const _
          have hargnn : ∀ s, g s / delta ε ∈ Ici (0 : ℝ) := fun s =>
            Set.mem_Ici.mpr (div_nonneg (hgnn s) (hdeltaPos ε hε).le)
          exact continuousOn_univ.mp
            (theta.smooth.continuousOn.comp hargcont.continuousOn
              (by intro s hs; exact hargnn s))
        have hqcont : Continuous q := by
          dsimp [q]
          exact (continuous_const.sub hθcont).mul (by fun_prop)
        have hθbounds (s : ℝ) :
            0 ≤ theta.toFun (g s / delta ε) ∧ theta.toFun (g s / delta ε) ≤ 1 :=
          theta.range _ (Set.mem_Ici.mpr (div_nonneg (hgnn s) (hdeltaPos ε hε).le))
        have hqbounds : ∀ s, 0 ≤ q s ∧ q s ≤ 1 := by
          intro s
          have he : 0 ≤ Real.exp (-g s / ε) ∧ Real.exp (-g s / ε) ≤ 1 := by
            constructor
            · exact Real.exp_nonneg _
            · apply Real.exp_le_one_iff.mpr
              exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnn s)) hε.le
          constructor
          · dsimp [q]
            exact mul_nonneg (by linarith [(hθbounds s).2]) he.1
          · dsimp [q]
            have hfirst : 1 - theta.toFun (g s / delta ε) ≤ 1 := by linarith [(hθbounds s).1]
            nlinarith [he.1, he.2, (hθbounds s).1, (hθbounds s).2]
        have htailMeas : MeasurableSet tail :=
          (isOpen_lt continuous_const hgcont).measurableSet
        have hqint : Integrable q (volume.restrict I) := by
          have hmeas : AEStronglyMeasurable q (volume.restrict I) :=
            hqcont.aestronglyMeasurable
          have hbound : ∀ᵐ s ∂(volume.restrict I), ‖q s‖ ≤ 1 := by
            filter_upwards with s
            rw [Real.norm_eq_abs, abs_of_nonneg (hqbounds s).1]
            exact (hqbounds s).2
          exact IntegrableOn.of_bound hIbounded.measure_lt_top hmeas 1 hbound
        have hupperInt : Integrable (fun s : ℝ => tail.indicator
            (fun t => Real.exp (-g t / ε)) s) (volume.restrict I) := by
          have hmeas : AEStronglyMeasurable (fun s : ℝ => tail.indicator
              (fun t => Real.exp (-g t / ε)) s) (volume.restrict I) := by
            have hcont : Continuous (fun s : ℝ => Real.exp (-g s / ε)) := by fun_prop
            exact hcont.aestronglyMeasurable.indicator htailMeas
          have hbound : ∀ᵐ s ∂(volume.restrict I), ‖tail.indicator
              (fun t => Real.exp (-g t / ε)) s‖ ≤ 1 := by
            filter_upwards with s
            by_cases hs : s ∈ tail
            · have harg : -g s / ε ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnn s)) hε.le
              simpa [hs, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
                (Real.exp_le_one_iff.mpr harg)
            · simp [hs]
          exact IntegrableOn.of_bound hIbounded.measure_lt_top hmeas 1 hbound
        have hpoint : ∀ s, q s ≤ tail.indicator
            (fun t => Real.exp (-g t / ε)) s := by
          intro s
          by_cases hs : s ∈ tail
          · simp [tail, hs, q]
            have hθ := hθbounds s
            have he : 0 ≤ Real.exp (-g s / ε) := Real.exp_nonneg _
            nlinarith
          · have hgs : g s ≤ delta ε := le_of_not_gt hs
            have hargle : g s / delta ε ≤ 1 := (div_le_one (hdeltaPos ε hε)).2 hgs
            have hone : theta.toFun (g s / delta ε) = 1 := by
              apply theta.one
              exact ⟨div_nonneg (hgnn s) (hdeltaPos ε hε).le, hargle⟩
            simp [tail, hs, q, hone]
        have hintmono : (∫ s in I, q s) ≤
            ∫ s in I, tail.indicator (fun t => Real.exp (-g t / ε)) s :=
          integral_mono_ae hqint hupperInt (Filter.Eventually.of_forall hpoint)
        have hdiff : profileIntegral g I ε -
            (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 = ∫ s in I, q s := by
          rw [profileIntegral]
          simp only [kineticCsProfileTerms]
          rw [← integral_sub (hbaseInt ε hε) (hcutInt ε hε)]
          congr 1
          ext s
          dsimp [q]
          ring
        have htail : ∫ s in I, tail.indicator
            (fun t => Real.exp (-g t / ε)) s =
            ∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε) := by
          rw [setIntegral_indicator htailMeas]
          have hset : I ∩ tail = {s ∈ I | delta ε < g s} := by
            ext s
            simp [tail]
          rw [hset]
        rw [hdiff]
        calc
          (∫ s in I, q s) ≤ ∫ s in I, tail.indicator (fun t => Real.exp (-g t / ε)) s := hintmono
          _ = ∫ s in {s ∈ I | delta ε < g s}, Real.exp (-g s / ε) := htail
      have hIpos := hIepsPos ε hε
      exact (div_le_div_of_nonneg_right hLdiff hIpos.le)
    · simpa using htailTendsto
  have hratioTendsto : Tendsto
      (fun ε => (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
        profileIntegral g I ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsub : Tendsto
        (fun ε => (profileIntegral g I ε -
          (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1) /
            profileIntegral g I ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := hremTendsto
    have hmain : Tendsto (fun ε : ℝ => (1 : ℝ) -
        (profileIntegral g I ε -
          (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1) /
            profileIntegral g I ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hsub)
    apply (tendsto_congr' ?_).mp hmain
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hZne : profileIntegral g I ε ≠ 0 := ne_of_gt (hIepsPos ε hε)
    field_simp [hZne]
    ring
  exact ⟨hposEventually, hratioTendsto⟩

private theorem kineticCsNormLinearMeasurePreserving {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hnorm : e.toLinearMap.normDet = 1) : MeasurePreserving e volume volume := by
  refine ⟨e.continuous.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply e.continuous.measurable hs]
  have hi := e.toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (e ⁻¹' s)
  have himage : e.toLinearMap '' (e ⁻¹' s) = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      change e (e.symm x) ∈ s
      simpa using hx
  rw [himage, hnorm] at hi
  simp only [ENNReal.ofReal_one, one_mul] at hi
  have hmeasure : Measure.euclideanHausdorffMeasure (Module.finrank ℝ E) =
      (volume : Measure F) := by
    rw [hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rw [hmeasure] at hi
  simpa using hi.symm

private theorem kineticCsNormAffineChartMeasurePreserving {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (γ : ℝ) (hγ : 0 < γ) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (a : ℝ)
    (hSaddle : ∀ s y,
      P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y)
    (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2) :
    MeasurePreserving (fun c : GKEK.Chart (2 * d - 1) => z + P c) volume volume := by
  have hphase : Module.finrank ℝ (GKEK.Phase d) = d + d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
  have hdpos : 0 < d := by rw [hphase] at hd; omega
  have hPnorm := GKEK.Internal.Assembly.ekChartNormDet
    γ hγ n E P a hn hnp hE ha hSaddle
  have hchartDim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
          Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp
      _ = 2 * d := by omega
  have hphaseDim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    rw [hd]
    omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := hchartDim.trans hphaseDim.symm
  have hPMP := kineticCsNormLinearMeasurePreserving P hdim hPnorm
  have htrans : MeasurePreserving (fun x : GKEK.Phase d => z + x) volume volume :=
    measurePreserving_add_left volume z
  exact htrans.comp hPMP

/-- Equation (cp:eq:kinetic-cs-norm), the mass positivity and longitudinal normalization clauses. -/
theorem kineticCsNormMassBounds {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let profiles := fun ε => kineticCsProfileTerms theta g delta I sMinus sPlus ε
    let L := fun ε => (profiles ε).2.1
    let Iε := fun ε => profileIntegral g I ε
    let Zε := fun ε => transverseProfileIntegral G Y ε
    let Kε := fun ε => modelCapacity ε a Hstar (Zε ε) (Iε ε)
    (∀ ε, 0 < ε → 0 < L ε ∧ 0 < Iε ε ∧ 0 < Zε ε ∧ 0 < Kε ε) ∧
      Tendsto (fun ε => L ε / Iε ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let profiles := fun ε => kineticCsProfileTerms theta g delta I sMinus sPlus ε
  let L := fun ε => (profiles ε).2.1
  let Iε := fun ε => profileIntegral g I ε
  let Zε := fun ε => transverseProfileIntegral G Y ε
  let Kε := fun ε => modelCapacity ε a Hstar (Zε ε) (Iε ε)
  rcases selectedSaddleProfileAssumptions hSaddle with ⟨hr₀, hgconv, hGconv, hgnn⟩
  rcases selectedSaddleProfileTail4 hSaddle with ⟨hGnn, hgzero, hGzero, hgbounded⟩
  rcases selectedSaddleProfileTail8 hSaddle with ⟨hGBoundedRaw, _, _, _⟩
  rcases selectedSaddleProfileTail16 hSaddle with ⟨h4rstar, _, _, _⟩
  have h4rstar' : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    rw [kineticCsNormRadiusChooseEq hSaddle]
    exact h4rstar
  have h4r : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by
    nlinarith [hScale.1, hScale.2, h4rstar']
  have hr : rtilde < selectedSaddleProfileRadius hSaddle := by nlinarith [h4r]
  have hIeq : I = {s | g s < 4 * rtilde} := by simpa [g] using hIY.1
  have hYeq : Y = {y | G y < rtilde} := by simpa [G] using hIY.2
  have hGBounded : Bornology.IsBounded {y | G y < selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hGBoundedRaw
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by rw [hIeq]; exact isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by rw [hYeq]; exact isOpen_lt hGcont continuous_const
  have hIbdd : Bornology.IsBounded I := by
    apply hgbounded.subset
    intro s hs
    rw [hIeq] at hs
    exact lt_trans hs h4r
  have hYbdd : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    rw [hYeq] at hy
    exact lt_trans hy hr
  have hIzero : (0 : ℝ) ∈ I := by
    rw [hIeq]
    change selectedSaddleLongitudinalProfile hSaddle 0 < 4 * rtilde
    rw [hgzero]
    nlinarith [hScale.1]
  have hYzero : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ Y := by
    rw [hYeq]
    change selectedSaddleTransverseProfile hSaddle 0 < rtilde
    rw [hGzero]
    exact hScale.1
  have hIpos (ε : ℝ) (hε : 0 < ε) : 0 < Iε ε := by
    have hp := kineticCsNormIntegralPos I hIopen hIbdd ⟨0, hIzero⟩ g hgcont hgnn ε hε
    simpa [Iε, profileIntegral] using hp
  have hZpos (ε : ℝ) (hε : 0 < ε) : 0 < Zε ε := by
    have hp := kineticCsNormIntegralPos Y hYopen hYbdd ⟨0, hYzero⟩ G hGcont hGnn ε hε
    simpa [Zε, transverseProfileIntegral] using hp
  rcases hSaddle.chart with ⟨_, hnp, _, ha, _⟩
  have hapos : 0 < a := by
    rw [ha]
    exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hnp) 2)
  have hSpec := selectedSaddleDefectScale_spec hSaddle
  unfold saddleDefectSpec at hSpec
  rcases hSpec with ⟨hδpos, _, _, _, _⟩
  have hδpositive : ∀ ε, 0 < ε → 0 < delta ε := fun ε hε => hδpos ε hε
  have hδratio : Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [delta] using kineticCsNormDeltaRatio hSaddle
  have hLong := kineticCsNormLongRatio theta g delta I sMinus sPlus
    (selectedSaddleProfileRadius hSaddle) rtilde hIeq hScale.1 h4r hgconv hgnn
    hgzero hgbounded hδpositive hδratio
  have hLpos (ε : ℝ) (hε : 0 < ε) : 0 < L ε := by
    have hp := kineticCsNormLongMassPos theta g delta I ε rtilde hIeq hScale.1
      (hδpositive ε hε) hgconv hgnn hgzero hIbdd hε
    simpa only [profiles, L, kineticCsProfileTerms] using hp
  have hKpos (ε : ℝ) (hε : 0 < ε) : 0 < Kε ε := by
    dsimp [Kε, modelCapacity]
    apply div_pos
    · exact mul_pos (mul_pos (mul_pos hε hapos) (Real.exp_pos _)) (hZpos ε hε)
    · exact hIpos ε hε
  have hpos (ε : ℝ) (hε : 0 < ε) :
      0 < L ε ∧ 0 < Iε ε ∧ 0 < Zε ε ∧ 0 < Kε ε :=
    ⟨hLpos ε hε, hIpos ε hε, hZpos ε hε, hKpos ε hε⟩
  constructor
  · intro ε hε
    exact hpos ε hε
  · simpa [profiles, L, Iε] using hLong.2

set_option linter.unusedVariables false in
/-- Equation (cp:eq:kinetic-cs-norm), the full kinetic Cauchy--Schwarz normalization. The affine
chart energy identity and product average assemble into the limiting energy ratio. -/
theorem kineticCsNorm {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let profiles := fun ε => kineticCsProfileTerms theta g delta I sMinus sPlus ε
    let psi := fun ε s => (profiles ε).1 s
    let L := fun ε => (profiles ε).2.1
    let fLong := fun ε => (profiles ε).2.2
    let Iε := fun ε => profileIntegral g I ε
    let Zε := fun ε => transverseProfileIntegral G Y ε
    let Kε := fun ε => modelCapacity ε a Hstar (Zε ε) (Iε ε)
    let x := fun ε => kineticCsField z P I Y chi (fLong ε) n
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < L ε ∧ 0 < Iε ε ∧ 0 < Zε ε ∧ 0 < Kε ε) ∧
      Tendsto (fun ε => L ε / Iε ε) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε => ε *
        (∫ v, inner ℝ (x ε v) (GKEK.Sγ γ (x ε v)) ∂GKEK.gibbs U ε) / Kε ε)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let profiles := fun ε => kineticCsProfileTerms theta g delta I sMinus sPlus ε
  let psi := fun ε s => (profiles ε).1 s
  let L := fun ε => (profiles ε).2.1
  let fLong := fun ε => (profiles ε).2.2
  let Iε := fun ε => profileIntegral g I ε
  let Zε := fun ε => transverseProfileIntegral G Y ε
  let Kε := fun ε => modelCapacity ε a Hstar (Zε ε) (Iε ε)
  let x := fun ε => kineticCsField z P I Y chi (fLong ε) n
  let J := fun ε => ∫ c in I ×ˢ Y,
    chi c.2 ^ 2 * psi ε c.1 ^ 2 *
      Real.exp (-(GKEK.ham U (z + P (WithLp.toLp 2 c)) -
        (Hstar - g c.1 + G c.2)) / ε) *
      Real.exp (-(g c.1 + G c.2) / ε)
  let M := fun ε => ∫ c in I ×ˢ Y, Real.exp (-(g c.1 + G c.2) / ε)
  have hMass := kineticCsNormMassBounds hd U γ a hγ qa qb z n E P I Y Hstar rstar
    IY hSaddle rtilde hScale hIY theta sMinus sPlus
  have hIeq : I = {s | g s < 4 * rtilde} := by simpa [g] using hIY.1
  have hYeq : Y = {y | G y < rtilde} := by simpa [G] using hIY.2
  rcases selectedSaddleProfileAssumptions hSaddle with ⟨hr₀, hgconv, hGconv, hgnn⟩
  rcases selectedSaddleProfileTail4 hSaddle with ⟨hGnn, hgzero, hGzero, hgbounded⟩
  rcases selectedSaddleProfileTail8 hSaddle with ⟨hGBoundedRaw, _, _, _⟩
  rcases selectedSaddleProfileTail16 hSaddle with ⟨h4rstar, _, _, _⟩
  have h4rstar' : 4 * rstar < selectedSaddleProfileRadius hSaddle := by
    rw [kineticCsNormRadiusChooseEq hSaddle]
    exact h4rstar
  have h4r : 4 * rtilde < selectedSaddleProfileRadius hSaddle := by
    nlinarith [hScale.1, hScale.2, h4rstar']
  have hr : rtilde < selectedSaddleProfileRadius hSaddle := by nlinarith [h4r]
  have hGBounded : Bornology.IsBounded {y | G y < selectedSaddleProfileRadius hSaddle} := by
    simpa only [G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hGBoundedRaw
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by rw [hIeq]; exact isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by rw [hYeq]; exact isOpen_lt hGcont continuous_const
  have hIb : Bornology.IsBounded I := by
    apply hgbounded.subset
    intro s hs
    rw [hIeq] at hs
    exact lt_trans hs h4r
  have hIm : MeasurableSet I := hIopen.measurableSet
  have hYm : MeasurableSet Y := hYopen.measurableSet
  have hSpec := selectedSaddleDefectScale_spec hSaddle
  unfold saddleDefectSpec at hSpec
  rcases hSpec with ⟨hδpos, _, hδzero, hδratio, _⟩
  have hδpositive : ∀ ε, 0 < ε → 0 < delta ε := fun ε hε => hδpos ε hε
  have hProfiles := kineticCsNormSelectedProfileSource hSaddle
  have hScale' : 0 < rtilde ∧ rtilde < rstar := by
    refine ⟨hScale.1, ?_⟩
    nlinarith [hScale.1, hScale.2]
  have hAvg := kineticCsNormProductAverage hStanding.lip hγ hProfiles rtilde hScale'
    theta delta hδpos hδzero hδratio chi hchi.1.continuous hchi.2.2.2.1
    (by intro y hy; exact hchi.2.2.2.2.1 y (by simpa [G] using hy))
  have hProdMass (ε : ℝ) (hε : 0 < ε) : M ε = Iε ε * Zε ε := by
    exact kineticCsNormProductMass I Y g G ε hε
      (hMass.1 ε hε).2.1 (hMass.1 ε hε).2.2.1
  have hAvg' : Tendsto (fun ε => J ε / (Iε ε * Zε ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply (tendsto_congr' ?_).mp hAvg
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hProdMass ε hε]
    simp [J, M, psi, profiles, kineticCsProfileTerms, g, G, delta, hIeq, hYeq]
  rcases hSaddle.chart with ⟨hn, hnp, hE, ha, hP⟩
  have hVol := kineticCsNormAffineVolume hd γ hγ z n E P a hn hnp hE ha hP
  have hapos : 0 < a := by
    rw [ha]
    exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hnp) 2)
  have hEnergyEq (ε : ℝ) (hε : 0 < ε) :
      (∫ v, inner ℝ (x ε v) (GKEK.Sγ γ (x ε v)) ∂GKEK.gibbs U ε) =
        (a * Real.exp (-Hstar / ε) / L ε ^ 2) * J ε := by
    have hData := kineticCsNormDerivativeData theta g delta I sMinus sPlus ε hEnds.1
      hε (hδpositive ε hε) hgconv hgnn (hMass.1 ε hε).1
    have hDeriv : ∀ s ∈ I,
        HasDerivAt (fLong ε) (-(psi ε s * Real.exp (-g s / ε)) / L ε) s := by
      simpa [profiles, psi, fLong, L, kineticCsProfileTerms] using hData.2
    have hChart := kineticCsNormFieldEnergyInChart U hStanding.lip γ ε hγ hε z n P
      hVol a Hstar (L ε) ha (hMass.1 ε hε).1 I hIm hIb Y hYm chi
      hchi.1.continuous hchi.2.1 g (psi ε) (fLong ε) hgcont hData.1
      G hGcont hDeriv
    simpa [x, J, g, G, psi, L, fLong, profiles] using hChart.2
  have hInv : Tendsto (fun ε => (L ε / Iε ε)⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using hMass.2.inv₀ (by norm_num)
  have hTargetLimit : Tendsto
      (fun ε => (L ε / Iε ε)⁻¹ ^ 2 * (J ε / (Iε ε * Zε ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    convert (hInv.pow 2).mul hAvg' using 1
    norm_num
  have hEnergyRatio (ε : ℝ) (hε : 0 < ε) :
      ε * (∫ v, inner ℝ (x ε v) (GKEK.Sγ γ (x ε v)) ∂GKEK.gibbs U ε) / Kε ε =
        (L ε / Iε ε)⁻¹ ^ 2 * (J ε / (Iε ε * Zε ε)) := by
    rw [hEnergyEq ε hε]
    dsimp [Kε, modelCapacity]
    have hp := hMass.1 ε hε
    field_simp [ne_of_gt hε, ne_of_gt hapos, ne_of_gt (hp.1),
      ne_of_gt hp.2.1, ne_of_gt hp.2.2.1]
  have hEnergyLimit : Tendsto
      (fun ε => ε *
        (∫ v, inner ℝ (x ε v) (GKEK.Sγ γ (x ε v)) ∂GKEK.gibbs U ε) / Kε ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply (tendsto_congr' ?_).mp hTargetLimit
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hEnergyRatio ε hε).symm
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hMass.1 ε hε
  constructor
  · exact hMass.2
  · exact hEnergyLimit

end GKEK.Internal.Diffusive
