/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsLifting
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProfileMassLowerBounds
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsRemainderSupport.ProfileRegularity
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsRemainderSupport.ProfileDerivativeBound
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsRemainderSupport.FixedCoefficients
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsRemainderSupport.WeakDerivativeBound
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # The lifting stage for the kinetic Cauchy--Schwarz correction -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace GKEK.Internal.Diffusive

/-- The separator and regular lift stage of equation (cp:eq:kinetic-cs-remainder-support), using the
endpoint data of the reduced bridge. -/
theorem kineticCsRemainderSupportLiftingStage {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (hStanding : GKEK.Standing U qa qb)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : AccessGeometry U z P (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    let delta := selectedSaddleDefectScale hSaddle
    let profiles := fun ε => kineticCsProfileTerms theta
      (selectedSaddleLongitudinalProfile hSaddle) delta I sMinus sPlus ε
    ∃ zeta : GKEK.Phase d → ℝ,
      HasCompactSupport zeta ∧ ContDiff ℝ 2 zeta ∧
      (∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, zeta x = 1) ∧ (∀ x ∈ B, zeta x = 0) ∧
      (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
        A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
        (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0)) ∧
      (∀ s ∈ I, ∀ y ∈ Y, zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
      tsupport (gradient zeta) \ N ⊆
        {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
        ∃ u : GKEK.Phase d → ℝ,
          u = kineticCsLifting z P I Y chi (profiles ε).2.2 phi₀ zeta ∧
          HasCompactSupport u ∧ ContDiff ℝ 1 u ∧
          (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
          (∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) ∧
          (∃ K₀, IsCompact K₀ ∧ ∀ x ∉ K₀, u x = zeta x) ∧
          (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
            A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
            (∀ x ∈ OA, u x = 1) ∧ (∀ x ∈ OB, u x = 0)) ∧
          ∃ Wglue : Set (GKEK.Phase d), IsOpen Wglue ∧ frontier N ⊆ Wglue ∧
            ∀ x ∈ Wglue, u x = zeta x := by
  let hEnds' : I = Set.Ioo sMinus sPlus ∧
      I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde :=
    ⟨hEnds.1, hIY.1, hEnds.2.1, hEnds.2.2⟩
  exact kineticCsLiftingProperties hd U γ hγ qa qb lam hLevel hStanding A B hA hB
    z n E P Hstar a rstar IY hSaddle rtilde hScale I Y N phi₀ scMinus scPlus hAccess
    theta sMinus sPlus hEnds' chi hchi

/-- The correction to the longitudinal field has fixed compact support in the bridge together with
the fixed separator support, equation (cp:eq:kinetic-cs-remainder-support). -/
theorem kineticCsRemainderCorrectionCompactSupport {d : ℕ}
    (N : Set (GKEK.Phase d))
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong phi₀ : ℝ → ℝ) (zeta u : GKEK.Phase d → ℝ)
    (n : GKEK.Phase d)
    (hNdef : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)))
    (hN : IsCompact (closure N))
    (hzeta : HasCompactSupport zeta)
    (hu : u = kineticCsLifting z P I Y chi fLong phi₀ zeta) :
    HasCompactSupport (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) ∧
      tsupport (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) ⊆
        closure N ∪ tsupport zeta := by
  classical
  let K : Set (GKEK.Phase d) := closure N ∪ tsupport zeta
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hN.union (show IsCompact (tsupport zeta) from hzeta)
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hzero : ∀ x, x ∉ K →
      gradient u x - kineticCsField z P I Y chi fLong n x = 0 := by
    intro x hxK
    have hx : x ∉ closure N ∪ tsupport zeta := by simpa [K] using hxK
    have hxNclosure : x ∉ closure N := by
      intro hx'
      exact hx (Or.inl hx')
    have hxZ : x ∉ tsupport zeta := by
      intro hx'
      exact hx (Or.inr hx')
    have hxN : x ∉ N := fun hx' => hxNclosure (subset_closure hx')
    have hxnb : (closure N)ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hxNclosure
    have hUeq : u =ᶠ[𝓝 x] zeta := by
      filter_upwards [hxnb] with y hy
      have hyN : y ∉ N := fun hy' => hy (subset_closure hy')
      have hyChart : y ∉
          (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
        rw [← hNdef]
        exact hyN
      rw [hu]
      change (if y ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) then
        _ else zeta y) = zeta y
      rw [ite_eq_right hyChart]
    have hgradEq : gradient u x = gradient zeta x := hUeq.gradient_eq
    have hzetaEq : zeta =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hxZ
    have hgradZero : gradient zeta x = 0 := by
      have h := hzetaEq.gradient_eq
      simpa using h
    have hfieldZero : kineticCsField z P I Y chi fLong n x = 0 := by
      have hxChart : x ∉
          (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
        rw [← hNdef]
        exact hxN
      change (if x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) then
        _ else 0) = 0
      rw [ite_eq_right hxChart]
    rw [hgradEq, hgradZero, hfieldZero]
    simp
  have hsupport : Function.support
      (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) ⊆ K := by
    intro x hx
    by_contra hxK
    exact (Function.mem_support.mp hx) (hzero x hxK)
  have hcompact := HasCompactSupport.of_support_subset_isCompact hKcompact hsupport
  have htsupport : tsupport
      (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) ⊆ K := by
    rw [tsupport]
    exact closure_minimal hsupport hKclosed
  exact ⟨hcompact, by simpa [K] using htsupport⟩

set_option linter.style.haveILetI false in
/-- The reduced bridge has compact closure, using the selected profile sublevel bounds (equation
(cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderBridgeCompactClosure {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (N : Set (GKEK.Phase d))
    (hNdef : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) :
    IsCompact (closure N) := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let r0 := selectedSaddleProfileRadius hSaddle
  have hTail4 := selectedSaddleProfileTail4 hSaddle
  have hTail8 := selectedSaddleProfileTail8 hSaddle
  have hTail16 := selectedSaddleProfileTail16 hSaddle
  have hRadiusEq : selectedSaddleProfileRadius hSaddle = Classical.choose hSaddle.profiles := by
    delta selectedSaddleProfileRadius
    rfl
  have hGEq : selectedSaddleTransverseProfile hSaddle =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hSaddle.profiles)) := by
    delta selectedSaddleTransverseProfile
    rfl
  have h4rstar : 4 * rstar < r0 := by
    change 4 * rstar < selectedSaddleProfileRadius hSaddle
    rw [hRadiusEq]
    exact hTail16.1
  have h4rtilde : 4 * rtilde < r0 := by
    change 4 * rtilde < selectedSaddleProfileRadius hSaddle
    rw [hRadiusEq]
    nlinarith [hScale.1, hScale.2, h4rstar]
  have hgBounded : Bornology.IsBounded {s | g s < r0} := by
    change Bornology.IsBounded {s |
      selectedSaddleLongitudinalProfile hSaddle s < selectedSaddleProfileRadius hSaddle}
    exact hTail4.2.2.2
  have hGBounded : Bornology.IsBounded {y | G y < r0} := by
    change Bornology.IsBounded {y |
      selectedSaddleTransverseProfile hSaddle y < selectedSaddleProfileRadius hSaddle}
    rw [hGEq, hRadiusEq]
    exact hTail8.1
  have hIbdd : Bornology.IsBounded I := by
    apply hgBounded.subset
    intro s hs
    rw [hIY.1] at hs
    exact lt_trans hs h4rtilde
  have hYbdd : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    rw [hIY.2] at hy
    change selectedSaddleTransverseProfile hSaddle y < rtilde at hy
    exact lt_trans hy (by nlinarith [hScale.1, hScale.2, h4rtilde])
  have hIcompact : IsCompact (closure I) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hIbdd.closure
  have hYcompact : IsCompact (closure Y) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hYbdd.closure
  have hProductCompact : IsCompact (closure I ×ˢ closure Y) := hIcompact.prod hYcompact
  have hChartCompact : IsCompact ((WithLp.toLp 2) '' (closure I ×ˢ closure Y)) := by
    apply hProductCompact.image
    fun_prop
  have hImageCompact : IsCompact
      ((fun c => z + P c) '' ((WithLp.toLp 2) '' (closure I ×ˢ closure Y))) := by
    apply hChartCompact.image
    fun_prop
  have hNsub : N ⊆
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (closure I ×ˢ closure Y)) := by
    rw [hNdef]
    apply Set.image_mono
    apply Set.image_mono
    exact Set.prod_mono subset_closure subset_closure
  exact hImageCompact.of_isClosed_subset isClosed_closure
    (closure_minimal hNsub hImageCompact.isClosed)

set_option linter.style.haveILetI false in
/-- The longitudinal normalization has a fixed polynomial lower bound for small positive `epsilon`,
equation (cp:eq:kinetic-cs-remainder-support). -/
theorem kineticCsRemainderLongMassLowerBound {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    ∃ c epsilon₀ : ℝ, 0 < c ∧ 0 < epsilon₀ ∧ ∀ ε, 0 < ε → ε < epsilon₀ →
      c * ε ≤ (kineticCsProfileTerms theta (selectedSaddleLongitudinalProfile hSaddle)
        (selectedSaddleDefectScale hSaddle) I sMinus sPlus ε).2.1 := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let delta := selectedSaddleDefectScale hSaddle
  let r0 := selectedSaddleProfileRadius hSaddle
  have hAssumptions := selectedSaddleProfileAssumptions hSaddle
  have hTail4 := selectedSaddleProfileTail4 hSaddle
  have hTail8 := selectedSaddleProfileTail8 hSaddle
  have hTail16 := selectedSaddleProfileTail16 hSaddle
  have hRadiusEq : selectedSaddleProfileRadius hSaddle = Classical.choose hSaddle.profiles := by
    delta selectedSaddleProfileRadius
    rfl
  have hGEq : selectedSaddleTransverseProfile hSaddle =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hSaddle.profiles)) := by
    delta selectedSaddleTransverseProfile
    rfl
  have hgconv : ConvexOn ℝ Set.univ g := by simpa only [g] using hAssumptions.2.1
  have hGconv : ConvexOn ℝ Set.univ G := by simpa only [G] using hAssumptions.2.2.1
  have hgnonneg : ∀ s, 0 ≤ g s := by simpa only [g] using hAssumptions.2.2.2
  have hGnonneg : ∀ y, 0 ≤ G y := by simpa only [G] using hTail4.1
  have hgzero : g 0 = 0 := by simpa only [g] using hTail4.2.1
  have hGzero : G 0 = 0 := by simpa only [G] using hTail4.2.2.1
  have hgBounded : Bornology.IsBounded {s | g s < r0} := by
    change Bornology.IsBounded {s |
      selectedSaddleLongitudinalProfile hSaddle s < selectedSaddleProfileRadius hSaddle}
    exact hTail4.2.2.2
  have hGBounded : Bornology.IsBounded {y | G y < r0} := by
    change Bornology.IsBounded {y |
      selectedSaddleTransverseProfile hSaddle y < selectedSaddleProfileRadius hSaddle}
    rw [hGEq, hRadiusEq]
    exact hTail8.1
  have h4rstar : 4 * rstar < r0 := by
    change 4 * rstar < selectedSaddleProfileRadius hSaddle
    rw [hRadiusEq]
    exact hTail16.1
  have h4rtilde : 4 * rtilde < r0 := by
    change 4 * rtilde < selectedSaddleProfileRadius hSaddle
    rw [hRadiusEq]
    nlinarith [hScale.1, hScale.2, h4rstar]
  have hdpos : 0 < d := by
    have hp : 0 < Module.finrank ℝ (GKEK.Pos d) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨n.p, hSaddle.chart.2.1⟩
    simpa only [GKEK.Pos, finrank_euclideanSpace_fin] using hp
  obtain ⟨cmass, epsilonMass, hcmass, hepsilonMass, hmass⟩ :=
    profileMassLowerBounds hdpos g G r0 rtilde ⟨hScale.1, h4rtilde⟩
      hgconv hGconv hgnonneg hGnonneg hgzero hGzero hgBounded hGBounded
  let hEndsLift : I = Set.Ioo sMinus sPlus ∧
      I = {s | g s < 4 * rtilde} ∧ g sMinus = 4 * rtilde ∧ g sPlus = 4 * rtilde :=
    ⟨hEnds.1, hIY.1, hEnds.2.1, hEnds.2.2⟩
  letI kineticCsRemainderMassBoundPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  have hNorm := kineticCsNorm hd U γ a hγ qa qb z n E P I Y Hstar rstar IY
    hStanding hSaddle rtilde hScale hIY theta sMinus sPlus hEndsLift chi hchi
  have hRatio : Tendsto
      (fun ε => (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
        profileIntegral g I ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [g, delta] using hNorm.2.1
  have hRatioEventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      1 / 2 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
        profileIntegral g I ε := by
    filter_upwards [hRatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
      with ε hε
    exact hε
  have hRatioEventually' : ∀ᶠ ε in 𝓝 (0 : ℝ), ε ∈ Set.Ioi 0 →
      1 / 2 < (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
        profileIntegral g I ε := eventually_nhdsWithin_iff.mp hRatioEventually
  obtain ⟨epsilonRatio, hepsilonRatio, hRatioNear⟩ :=
    Metric.eventually_nhds_iff.mp hRatioEventually'
  have hmassI (ε : ℝ) (hε : 0 < ε) (hεlt : ε < epsilonMass) :
      cmass * ε ≤ profileIntegral g I ε := by
    have h := (hmass ε hε hεlt).1
    unfold profileIntegral
    rw [hIY.1]
    exact h
  have hLlower (ε : ℝ) (hε : 0 < ε)
      (hεmass : ε < epsilonMass) (hεratio : ε < epsilonRatio) :
      (cmass / 2) * ε ≤ (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 := by
    have hI := hmassI ε hε hεmass
    have hIpos : 0 < profileIntegral g I ε :=
      lt_of_lt_of_le (mul_pos hcmass hε) hI
    have hR : 1 / 2 <
        (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
          profileIntegral g I ε := by
      have hdist : dist ε 0 < epsilonRatio := by
        simpa [Real.dist_eq, abs_of_pos hε] using hεratio
      exact hRatioNear hdist hε
    calc
      (cmass / 2) * ε ≤ (1 / 2) * profileIntegral g I ε := by nlinarith [hI]
      _ ≤ ((kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 /
          profileIntegral g I ε) * profileIntegral g I ε :=
        mul_le_mul_of_nonneg_right hR.le hIpos.le
      _ = (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 := by
        field_simp [ne_of_gt hIpos]
  let epsilon₀ := min (epsilonMass / 2) (epsilonRatio / 2)
  have hepsilon₀ : 0 < epsilon₀ := by
    dsimp [epsilon₀]
    positivity
  refine ⟨cmass / 2, epsilon₀, by positivity, hepsilon₀, ?_⟩
  intro ε hε hεlt
  have hεmass : ε < epsilonMass := by
    have hle : epsilon₀ ≤ epsilonMass / 2 := min_le_left _ _
    dsimp [epsilon₀] at hεlt
    nlinarith only [hεlt, hle, hepsilonMass]
  have hεratio : ε < epsilonRatio := by
    have hle : epsilon₀ ≤ epsilonRatio / 2 := min_le_right _ _
    dsimp [epsilon₀] at hεlt
    nlinarith only [hεlt, hle, hepsilonRatio]
  exact hLlower ε hε hεmass hεratio

/-- The inner cutoff error region lies above the target energy level, by the fixed-neck estimate
(equation (cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderBridgeEnergyGap {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hgs : selectedSaddleLongitudinalProfile hSaddle s ≤ rtilde / 8)
    (hGyLo : rtilde / 2 ≤ selectedSaddleTransverseProfile hSaddle y)
    (hGy : selectedSaddleTransverseProfile hSaddle y ≤ rtilde) :
    Hstar + rtilde / 4 ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
  classical
  let r0 := selectedSaddleProfileRadius hSaddle
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  let omegaMod := selectedSaddleProfileModulus hSaddle
  have hSource := kineticCsNormSelectedProfileSource hSaddle
  rcases hSource.profiles1 with ⟨_, hgconv, hGconv, hgnonneg⟩
  rcases hSource.profiles2 with ⟨hGnonneg, _, _, _⟩
  rcases hSource.profiles4 with ⟨_, _, hsplitErr, hrstarPos⟩
  rcases hSource.profiles5 with ⟨h4r, hmod, _⟩
  have h4rstar : 4 * rstar < r0 := by
    simpa [r0] using h4r
  have hg4 : g s ≤ 4 * rstar := by
    calc
      g s ≤ rtilde / 8 := hgs
      _ ≤ 4 * rtilde := by nlinarith [hScale.1]
      _ ≤ 4 * rstar := by nlinarith [hScale.2]
  have hGstar : G y ≤ rstar := by
    calc
      G y ≤ rtilde := hGy
      _ ≤ rstar := by nlinarith [hScale.1, hScale.2]
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hsplit : ∀ s y, g s < r0 → G y < r0 →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y := by
    intro s y _ _
    dsimp [Φ, R]
    ring
  have hR : ∀ s y, g s < r0 → G y < r0 →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y) := by
    intro s y hs hy
    exact hsplitErr s y hs hy
  have hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8 := by
    intro t ht0 ht4
    exact hmod t ⟨ht0, ht4⟩
  have hneck := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod r0 rstar Hstar
    hrstarPos h4rstar Φ hsplit hR hmodulus
    (hgnonneg s) hg4 (hGnonneg y) hGstar
  have hnumeric : Hstar + rtilde / 4 ≤ Hstar - 9 * g s / 8 + 7 * G y / 8 := by
    dsimp [g, G]
    nlinarith [hgs, hGyLo]
  exact hnumeric.trans (by simpa [Φ] using hneck.1)


/-- The longitudinal lift correction is compactly supported in the inner core, hence inside the
reduced bridge (equation (cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderLongitudinalModificationSupport
    (g : ℝ → ℝ) (r : ℝ) (I : Set ℝ) (scMinus scPlus : ℝ)
    (fLong phi₀ : ℝ → ℝ)
    (hg : Continuous g) (hr : 0 < r) (hsc : scMinus < scPlus)
    (hI : I = {s | g s < 4 * r})
    (hCore : {s | g s < r / 8} = Set.Ioo scMinus scPlus)
    (hfLeft : ∀ s ≤ scMinus, fLong s = 1)
    (hphiLeft : ∀ s ≤ scMinus, phi₀ s = 1)
    (hfRight : ∀ s ≥ scPlus, fLong s = 0)
    (hphiRight : ∀ s ≥ scPlus, phi₀ s = 0) :
    HasCompactSupport (fun s => fLong s - phi₀ s) ∧
      tsupport (fun s => fLong s - phi₀ s) ⊆ I := by
  classical
  have hsupport : Function.support (fun s => fLong s - phi₀ s) ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    have hsne : fLong s - phi₀ s ≠ 0 := Function.mem_support.mp hs
    constructor
    · by_contra hleft
      have hzero : fLong s - phi₀ s = 0 := by
        rw [hfLeft s (le_of_lt (lt_of_not_ge hleft)),
          hphiLeft s (le_of_lt (lt_of_not_ge hleft))]
        ring
      exact hsne hzero
    · by_contra hright
      have hzero : fLong s - phi₀ s = 0 := by
        have hsright : scPlus ≤ s := le_of_lt (lt_of_not_ge hright)
        rw [hfRight s hsright, hphiRight s hsright]
        ring
      exact hsne hzero
  have hcompact : HasCompactSupport (fun s => fLong s - phi₀ s) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupport
  have htsIcc : tsupport (fun s => fLong s - phi₀ s) ⊆ Set.Icc scMinus scPlus := by
    rw [tsupport]
    exact closure_minimal hsupport isClosed_Icc
  have hclosed : IsClosed {s | g s ≤ r / 8} := isClosed_le hg continuous_const
  have hcoreSub : Set.Ioo scMinus scPlus ⊆ {s | g s ≤ r / 8} := by
    intro s hs
    have hs' : s ∈ {t | g t < r / 8} := by rw [hCore]; exact hs
    change g s < r / 8 at hs'
    exact le_of_lt hs'
  have hcoreClosure : closure (Set.Ioo scMinus scPlus) ⊆ {s | g s ≤ r / 8} :=
    closure_minimal hcoreSub hclosed
  have hcc : closure (Set.Ioo scMinus scPlus) = Set.Icc scMinus scPlus :=
    closure_Ioo (ne_of_lt hsc)
  have hccsub : Set.Icc scMinus scPlus ⊆ I := by
    intro s hs
    rw [hI]
    change g s < 4 * r
    have hgsmall : g s ≤ r / 8 := by
      have hs' : s ∈ closure (Set.Ioo scMinus scPlus) := by rw [hcc]; exact hs
      exact hcoreClosure hs'
    nlinarith
  exact ⟨hcompact, htsIcc.trans hccsub⟩

/-- The scalar lifting modification has compact support strictly inside the bridge when its
longitudinal and transverse factors do (equation (cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderLiftDifferenceSupport {d : ℕ}
    (N : Set (GKEK.Phase d))
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong phi₀ : ℝ → ℝ) (zeta u : GKEK.Phase d → ℝ)
    (hNdef : N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)))
    (hu : u = kineticCsLifting z P I Y chi fLong phi₀ zeta)
    (hZbridge : ∀ s ∈ I, ∀ y ∈ Y,
      zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s)
    (hqCompact : HasCompactSupport (fun s => fLong s - phi₀ s))
    (hqSupport : tsupport (fun s => fLong s - phi₀ s) ⊆ I)
    (hchiCompact : HasCompactSupport chi)
    (hchiSupport : tsupport chi ⊆ Y) :
    HasCompactSupport (fun x => u x - zeta x) ∧
      tsupport (fun x => u x - zeta x) ⊆ N := by
  classical
  let q : ℝ → ℝ := fun s => fLong s - phi₀ s
  let T : Set (GKEK.Chart (2 * d - 1)) :=
    (WithLp.toLp 2) '' (tsupport q ×ˢ tsupport chi)
  let K : Set (GKEK.Phase d) := (fun c => z + P c) '' T
  have hProduct : IsCompact (tsupport q ×ˢ tsupport chi) := hqCompact.prod hchiCompact
  have hT : IsCompact T := by
    apply hProduct.image
    fun_prop
  have hK : IsCompact K := by
    apply hT.image
    fun_prop
  have hKsubN : K ⊆ N := by
    rw [hNdef]
    exact Set.image_mono (Set.image_mono (Set.prod_mono hqSupport hchiSupport))
  have hsupport : Function.support (fun x => u x - zeta x) ⊆ K := by
    intro x hx
    have hxne : u x - zeta x ≠ 0 := Function.mem_support.mp hx
    by_cases hxN : x ∈ N
    · have hxChart : x ∈
          (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
        rw [← hNdef]
        exact hxN
      have hxInBridge := hxChart
      rcases hxChart with ⟨c, hc, hxc⟩
      rcases hc with ⟨v, hv, hvc⟩
      rcases v with ⟨s, y⟩
      have hcoord : P.symm (x - z) = WithLp.toLp 2 (s, y) := by
        rw [← hxc, hvc]
        simp
      have hxEq : z + P (WithLp.toLp 2 (s, y)) = x :=
        (congrArg (fun c => z + P c) hvc).trans hxc
      have hfirst : (WithLp.ofLp (P.symm (x - z))).1 = s := by rw [hcoord]
      have hsecond : (WithLp.ofLp (P.symm (x - z))).2 = y := by rw [hcoord]
      have hzeta : zeta x = phi₀ s := by
        have h := hZbridge s hv.1 y hv.2
        rw [hxEq] at h
        exact h
      have huval : u x = phi₀ s + chi y * (fLong s - phi₀ s) := by
        rw [hu]
        change (if x ∈ (fun c => z + P c) ''
            ((WithLp.toLp 2) '' (I ×ˢ Y)) then
              let c := P.symm (x - z)
              let sy := WithLp.ofLp c
              phi₀ sy.1 + chi sy.2 * (fLong sy.1 - phi₀ sy.1)
            else zeta x) = _
        simp [hxInBridge, hcoord]
      have hprodne : q s * chi y ≠ 0 := by
        rw [show u x - zeta x = q s * chi y by rw [huval, hzeta]; dsimp [q]; ring] at hxne
        exact hxne
      have hqne : q s ≠ 0 := by
        intro hzero
        exact hprodne (by simp [hzero])
      have hchine : chi y ≠ 0 := by
        intro hzero
        exact hprodne (by simp [hzero])
      have hsT : s ∈ tsupport q := subset_tsupport _ hqne
      have hyT : y ∈ tsupport chi := subset_tsupport _ hchine
      have hpair : (WithLp.toLp 2 (s, y)) ∈ T := by
        exact ⟨(s, y), ⟨hsT, hyT⟩, rfl⟩
      exact ⟨WithLp.toLp 2 (s, y), hpair, hxEq⟩
    · have huval : u x = zeta x := by
        rw [hu]
        have hxChart : x ∉
            (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
          rw [← hNdef]
          exact hxN
        change (if x ∈ (fun c => z + P c) ''
            ((WithLp.toLp 2) '' (I ×ˢ Y)) then _ else zeta x) = zeta x
        rw [ite_eq_right hxChart]
      rw [huval] at hxne
      exact False.elim (hxne (sub_self _))
  have hcompact : HasCompactSupport (fun x => u x - zeta x) :=
    HasCompactSupport.of_support_subset_isCompact hK hsupport
  have htsupport : tsupport (fun x => u x - zeta x) ⊆ K := by
    rw [tsupport]
    exact closure_minimal hsupport hK.isClosed
  exact ⟨hcompact, htsupport.trans hKsubN⟩

/-- Differentiation preserves the strict bridge localization of a `C¹` lifting modification
(equation (cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderGradientDifferenceSupport {d : ℕ}
    (N : Set (GKEK.Phase d)) (u zeta : GKEK.Phase d → ℝ)
    (hu : ContDiff ℝ 1 u) (hzeta : ContDiff ℝ 1 zeta)
    (hSupport : tsupport (fun x => u x - zeta x) ⊆ N) :
    tsupport (fun x => gradient u x - gradient zeta x) ⊆ N := by
  classical
  let F : GKEK.Phase d → ℝ := fun x => u x - zeta x
  have hgradSub (x : GKEK.Phase d) :
      gradient F x = gradient u x - gradient zeta x := by
    apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
    rw [toDual_gradient, map_sub, toDual_gradient, toDual_gradient]
    change fderiv ℝ (u - zeta) x = fderiv ℝ u x - fderiv ℝ zeta x
    exact fderiv_sub (hu.differentiable one_ne_zero x)
      (hzeta.differentiable one_ne_zero x)
  have hpoint : Function.support (gradient F) ⊆ tsupport F := by
    intro x hx
    by_contra hxnot
    have hfd : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ hxnot
    have hgrad : gradient F x = 0 := by
      apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
      rw [toDual_gradient, hfd]
      simp
    exact (Function.mem_support.mp hx) hgrad
  have hgradTs : tsupport (gradient F) ⊆ tsupport F := by
    rw [tsupport]
    exact closure_minimal hpoint (show IsClosed (tsupport F) from isClosed_tsupport (f := F))
  have hFsupport : tsupport F ⊆ N := by
    simpa only [F] using hSupport
  have heq : gradient F = fun x => gradient u x - gradient zeta x := funext hgradSub
  rw [heq] at hgradTs
  exact hgradTs.trans hFsupport

/-- The zero-extended longitudinal trial field has support strictly inside the bridge when its
scalar derivative and transverse cutoff do (equation (cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderFieldSupportSubsetBridge {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (fLong : ℝ → ℝ)
    (n : GKEK.Phase d)
    (hDerCompact : HasCompactSupport (deriv fLong))
    (hDerSupport : tsupport (deriv fLong) ⊆ I)
    (hChiCompact : HasCompactSupport chi) (hChiSupport : tsupport chi ⊆ Y) :
    tsupport (kineticCsField z P I Y chi fLong n) ⊆
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
  classical
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
  let T : Set (GKEK.Chart (2 * d - 1)) :=
    (WithLp.toLp 2) '' (tsupport (deriv fLong) ×ˢ tsupport chi)
  let K : Set (GKEK.Phase d) := (fun c => z + P c) '' T
  have hProduct : IsCompact (tsupport (deriv fLong) ×ˢ tsupport chi) :=
    hDerCompact.prod hChiCompact
  have hT : IsCompact T := by
    apply hProduct.image
    fun_prop
  have hK : IsCompact K := by
    apply hT.image
    fun_prop
  have hKsubN : K ⊆ N := by
    dsimp [K, T, N]
    exact Set.image_mono (Set.image_mono (Set.prod_mono hDerSupport hChiSupport))
  have hsupport : Function.support (kineticCsField z P I Y chi fLong n) ⊆ K := by
    intro x hx
    have hxne : kineticCsField z P I Y chi fLong n x ≠ 0 := Function.mem_support.mp hx
    have hxChart : x ∈ N := by
      by_contra hxN
      apply hxne
      change (if x ∈ N then _ else 0) = 0
      rw [ite_eq_right hxN]
    have hxInBridge := hxChart
    rcases hxChart with ⟨c, hc, hxc⟩
    rcases hc with ⟨v, hv, hvc⟩
    rcases v with ⟨s, y⟩
    have hcoord : P.symm (x - z) = WithLp.toLp 2 (s, y) := by
      rw [← hxc, hvc]
      simp
    have hxEq : z + P (WithLp.toLp 2 (s, y)) = x :=
      (congrArg (fun c => z + P c) hvc).trans hxc
    have hvalue : kineticCsField z P I Y chi fLong n x =
        (chi y * deriv fLong s) • n := by
      change (if x ∈ N then
        let c := P.symm (x - z)
        let sy := WithLp.ofLp c
        (chi sy.2 * deriv fLong sy.1) • n else 0) = _
      simp [hxInBridge, N, hcoord]
    have hscalar : chi y * deriv fLong s ≠ 0 := by
      intro hzero
      apply hxne
      rw [hvalue, hzero]
      simp
    have hchi : chi y ≠ 0 := by
      intro hzero
      exact hscalar (by simp [hzero])
    have hderiv : deriv fLong s ≠ 0 := by
      intro hzero
      exact hscalar (by simp [hzero])
    have hpair : (WithLp.toLp 2 (s, y)) ∈ T := by
      exact ⟨(s, y), ⟨subset_tsupport _ hderiv, subset_tsupport _ hchi⟩, rfl⟩
    exact ⟨WithLp.toLp 2 (s, y), hpair, hxEq⟩
  have htsupport : tsupport (kineticCsField z P I Y chi fLong n) ⊆ K := by
    rw [tsupport]
    exact closure_minimal hsupport hK.isClosed
  exact htsupport.trans hKsubN

/-- The exterior part of the correction support follows from the separator gap once both bridge
modifications are supported strictly inside the bridge (equation
(cp:eq:kinetic-cs-remainder-support)). -/
theorem kineticCsRemainderExteriorHighEnergySupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (Hstar rtilde : ℝ)
    (N : Set (GKEK.Phase d))
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong : ℝ → ℝ) (zeta u : GKEK.Phase d → ℝ)
    (n : GKEK.Phase d)
    (hDiffSupport : tsupport (fun x => gradient u x - gradient zeta x) ⊆ N)
    (hFieldSupport : tsupport (kineticCsField z P I Y chi fLong n) ⊆ N)
    (hZgradient : tsupport (gradient zeta) \ N ⊆
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x}) :
    tsupport (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) \ N ⊆
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} := by
  classical
  intro x hx
  by_contra hxEnergy
  have hxN : x ∉ N := hx.2
  have hxZ : x ∉ tsupport (gradient zeta) := by
    intro hxZ
    exact hxEnergy (hZgradient ⟨hxZ, hxN⟩)
  have hxZzero : gradient zeta =ᶠ[𝓝 x] fun _ => (0 : GKEK.Phase d) :=
    notMem_tsupport_iff_eventuallyEq.mp hxZ
  have hxDiffNot : x ∉ tsupport (fun y => gradient u y - gradient zeta y) :=
    fun h => hxN (hDiffSupport h)
  have hxDiffzero : (fun y => gradient u y - gradient zeta y) =ᶠ[𝓝 x]
      fun _ => (0 : GKEK.Phase d) :=
    notMem_tsupport_iff_eventuallyEq.mp hxDiffNot
  have hxFieldNot : x ∉ tsupport (kineticCsField z P I Y chi fLong n) :=
    fun h => hxN (hFieldSupport h)
  have hxFieldzero : kineticCsField z P I Y chi fLong n =ᶠ[𝓝 x]
      fun _ => (0 : GKEK.Phase d) :=
    notMem_tsupport_iff_eventuallyEq.mp hxFieldNot
  have hzero : (fun y => gradient u y - kineticCsField z P I Y chi fLong n y) =ᶠ[𝓝 x]
      fun _ => (0 : GKEK.Phase d) := by
    filter_upwards [hxZzero, hxDiffzero, hxFieldzero] with y hyZ hyDiff hyField
    have hyU : gradient u y = gradient zeta y := sub_eq_zero.mp hyDiff
    rw [hyU, hyZ, hyField]
    simp
  have hxNot : x ∉ tsupport
      (fun y => gradient u y - kineticCsField z P I Y chi fLong n y) :=
    notMem_tsupport_iff_eventuallyEq.mpr hzero
  exact hxNot hx.1

private theorem kineticCsRemainderInnerM {d : ℕ} (γ : ℝ) (n : GKEK.Phase d) :
    inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
  simp [GKEK.Mγ, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]

private theorem kineticCsRemainderSaddleCoordinate {d : ℕ} (γ a : ℝ) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (_hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • (a⁻¹ • GKEK.Mγ γ n) + E y)
    (hγ : 0 < γ) :
    ∀ x, (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z) := by
  have haPos : 0 < a := by
    rw [ha]
    positivity
  have hMw : inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1 := by
    rw [inner_smul_right, kineticCsRemainderInnerM, ha]
    field_simp
  intro x
  let c : GKEK.Chart (2 * d - 1) := P.symm (x-z)
  let sy := WithLp.ofLp c
  have hsy : WithLp.toLp 2 (sy.1, sy.2) = c := WithLp.toLp_ofLp 2 c
  have hc : P c = sy.1 • (a⁻¹ • GKEK.Mγ γ n) + E sy.2 := by
    rw [← hsy, hP]
  have hh := congrArg (inner ℝ n) hc
  have hpc : P c = x-z := by
    dsimp [c]
    simp
  rw [hpc] at hh
  rw [inner_add_right, inner_smul_right, hE, add_zero, hMw] at hh
  simpa [sy, c] using hh.symm

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientAffine {d : ℕ} (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (n : GKEK.Phase d) (c : ℝ) (x : GKEK.Phase d) :
    gradient (fun y : GKEK.Phase d => f (c + inner ℝ n y)) x =
      deriv f (c + inner ℝ n x) • n := by
  letI kineticCsRemainderGradientAffinePhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  let L : GKEK.Phase d →L[ℝ] ℝ := innerSL ℝ n
  have hL : HasFDerivAt (fun y : GKEK.Phase d => c + inner ℝ n y) L x := by
    simpa [L, innerSL_apply_apply] using (L.hasFDerivAt (x := x)).const_add c
  have hf' : HasDerivAt f (deriv f (c + inner ℝ n x)) (c + inner ℝ n x) :=
    (hf.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasFDerivAt (fun y : GKEK.Phase d => f (c + inner ℝ n y))
      ((deriv f (c + inner ℝ n x)) • L) x := by
    convert hf'.hasFDerivAt.comp x hL using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      ring
  rw [gradient, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  have hdual : (InnerProductSpace.toDual ℝ (GKEK.Phase d)) n = innerSL ℝ n := by
    ext y
    simp [innerSL_apply_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply, map_smul, L]
  rw [← hdual]

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientMul {d : ℕ} (f g : GKEK.Phase d → ℝ)
    {x : GKEK.Phase d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      f x • gradient g x + g x • gradient f x := by
  letI kineticCsRemainderGradientMulPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  rw [toDual_gradient]
  change fderiv ℝ (f * g) x = _
  rw [fderiv_mul hf hg, map_add, map_smul, map_smul,
    ← toDual_gradient, ← toDual_gradient]


set_option linter.style.haveILetI false in
private theorem kineticCsRemainderGradientAdd {d : ℕ} (f g : GKEK.Phase d → ℝ)
    {x : GKEK.Phase d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y + g y) x = gradient f x + gradient g x := by
  letI kineticCsRemainderGradientAddPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  apply (InnerProductSpace.toDual ℝ (GKEK.Phase d)).injective
  rw [toDual_gradient]
  change fderiv ℝ (f + g) x = _
  rw [fderiv_add hf hg, map_add, ← toDual_gradient, ← toDual_gradient]

private theorem kineticCsRemainderCoreProfileSupport
    (g : ℝ → ℝ) (r scMinus scPlus : ℝ) (f phi : ℝ → ℝ)
    (hg : Continuous g) (hsc : scMinus < scPlus)
    (hCore : {s | g s < r / 8} = Set.Ioo scMinus scPlus)
    (hfLeft : ∀ s ≤ scMinus, f s = 1) (hfRight : ∀ s ≥ scPlus, f s = 0)
    (hphiLeft : ∀ s ≤ scMinus, phi s = 1) (hphiRight : ∀ s ≥ scPlus, phi s = 0) :
    tsupport (fun s => f s - phi s) ⊆ {s | g s ≤ r / 8} ∧
      (∀ s, deriv phi s ≠ 0 → g s ≤ r / 8) := by
  have hqSupport : Function.support (fun s => f s - phi s) ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    constructor
    · by_contra h
      have hleft : s < scMinus := lt_of_not_ge h
      have hzero : f s - phi s = 0 := by rw [hfLeft s hleft.le, hphiLeft s hleft.le]; ring
      exact hs hzero
    · by_contra h
      have hright : scPlus < s := lt_of_not_ge h
      have hzero : f s - phi s = 0 := by rw [hfRight s hright.le, hphiRight s hright.le]; ring
      exact hs hzero
  have hqTsupport : tsupport (fun s => f s - phi s) ⊆ Set.Icc scMinus scPlus := by
    rw [tsupport]
    exact closure_minimal hqSupport isClosed_Icc
  have hclosed : IsClosed {s | g s ≤ r / 8} := isClosed_le hg continuous_const
  have hcoreClosure : closure {s | g s < r / 8} = Set.Icc scMinus scPlus := by
    rw [hCore]
    exact closure_Ioo (ne_of_lt hsc)
  have hclosureSub : closure {s | g s < r / 8} ⊆ {s | g s ≤ r / 8} := by
    apply closure_minimal
    · intro s hs
      change g s < r / 8 at hs
      exact le_of_lt hs
    · exact hclosed
  have hIccSub : Set.Icc scMinus scPlus ⊆ {s | g s ≤ r / 8} := by
    rw [← hcoreClosure]
    exact hclosureSub
  have hphiSupport : Function.support (deriv phi) ⊆ Set.Icc scMinus scPlus := by
    intro s hs
    constructor
    · by_contra h
      have hleft : s < scMinus := lt_of_not_ge h
      have heq : phi =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds hleft] with t ht
        exact hphiLeft t ht.le
      have hzero : deriv phi s = 0 :=
        (hasDerivAt_const (c := (1 : ℝ)) s).congr_of_eventuallyEq heq |>.deriv
      exact hs hzero
    · by_contra h
      have hright : scPlus < s := lt_of_not_ge h
      have heq : phi =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hright] with t ht
        exact hphiRight t ht.le
      have hzero : deriv phi s = 0 :=
        (hasDerivAt_const (c := (0 : ℝ)) s).congr_of_eventuallyEq heq |>.deriv
      exact hs hzero
  refine ⟨fun s hs => hIccSub (hqTsupport hs), ?_⟩
  intro s hderiv
  exact hIccSub (hphiSupport (Function.mem_support.mpr hderiv))

set_option linter.style.haveILetI false in
private theorem kineticCsRemainderInnerBridgeHighEnergySupport {d : ℕ}
    (H : GKEK.Phase d → ℝ) (Hstar r : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hg : Continuous g) (hG : Continuous G)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIopen : IsOpen I) (hYopen : IsOpen Y)
    (hYbound : ∀ y ∈ Y, G y ≤ r)
    (n : GKEK.Phase d) (_hn : ‖n‖ = 1)
    (phi f : ℝ → ℝ) (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hphi : ContDiff ℝ 1 phi) (hf : ContDiff ℝ 1 f)
    (hchi : ContDiff ℝ ∞ chi)
    (hchiOne : ∀ y, G y ≤ r / 2 → chi y = 1)
    (hphiDerivCore : ∀ s, deriv phi s ≠ 0 → g s ≤ r / 8)
    (hqCore : tsupport (fun s => f s - phi s) ⊆ {s | g s ≤ r / 8})
    (u zeta : GKEK.Phase d → ℝ)
    (hu : u = kineticCsLifting z P I Y chi f phi zeta)
    (hCoord : ∀ x, (WithLp.ofLp (P.symm (x - z))).1 = inner ℝ n (x - z))
    (hGap : ∀ s y, g s ≤ r / 8 → r / 2 ≤ G y → G y ≤ r →
      Hstar + r / 4 ≤ H (z + P (WithLp.toLp 2 (s, y)))) :
    tsupport (fun x => gradient u x - kineticCsField z P I Y chi f n x) ∩
      ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) ⊆
      {x | Hstar + r / 4 ≤ H x} := by
  classical
  letI kineticCsRemainderPhaseContinuousSMul :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
  let s : GKEK.Phase d → ℝ := fun x => inner ℝ n (x-z)
  let y : GKEK.Phase d → EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    fun x => (WithLp.ofLp (P.symm (x-z))).2
  let chiX : GKEK.Phase d → ℝ := chi ∘ y
  let q : ℝ → ℝ := fun s => f s - phi s
  let qX : GKEK.Phase d → ℝ := q ∘ s
  let phiX : GKEK.Phase d → ℝ := phi ∘ s
  let F : GKEK.Phase d → ℝ := fun x => phiX x + chiX x * qX x
  let X : GKEK.Phase d → GKEK.Phase d := kineticCsField z P I Y chi f n
  let correction : GKEK.Phase d → GKEK.Phase d := fun x => gradient u x - X x
  have hscoord (x : GKEK.Phase d) :
      (WithLp.ofLp (P.symm (x-z))).1 = s x := by simpa [s] using hCoord x
  have hscont : ContDiff ℝ ∞ s := by
    dsimp [s]
    exact (innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)
  let T : GKEK.Phase d →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    (WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      P.symm.toContinuousLinearMap
  have hycont : ContDiff ℝ ∞ y := by
    dsimp [y, T]
    exact T.contDiff.comp (contDiff_id.sub contDiff_const)
  have hy1 : ContDiff ℝ 1 y := hycont.of_le (by norm_num)
  have hs1 : ContDiff ℝ 1 s := hscont.of_le (by norm_num)
  have hchiXcont : ContDiff ℝ 1 chiX := by
    dsimp [chiX]
    exact (hchi.of_le (by norm_num)).comp hy1
  have hqC1 : ContDiff ℝ 1 q := by
    dsimp [q]
    exact hf.sub hphi
  have hqXcont : ContDiff ℝ 1 qX := by
    dsimp [qX]
    exact hqC1.comp hs1
  have hphiXcont : ContDiff ℝ 1 phiX := by
    dsimp [phiX]
    exact hphi.comp hs1
  have hFcont : ContDiff ℝ 1 F := by
    dsimp [F]
    exact hphiXcont.add (hchiXcont.mul hqXcont)
  have hNopen : IsOpen N := by
    have hprod : IsOpen (I ×ˢ Y) := hIopen.prod hYopen
    have hchart : IsOpen ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
      change IsOpen ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm '' (I ×ˢ Y))
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.isOpenMap _ hprod
    have hP : IsOpen (P '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := P.isOpenMap _ hchart
    have hEq : N = Homeomorph.addLeft z '' (P '' ((WithLp.toLp 2) '' (I ×ˢ Y))) := by
      ext x
      simp [N, Set.image_image]
    rw [hEq]
    exact (Homeomorph.addLeft z).isOpenMap _ hP
  have hFgrad (x : GKEK.Phase d) :
      gradient F x = deriv phi (s x) • n +
        chiX x • (deriv f (s x) - deriv phi (s x)) • n +
        qX x • gradient chiX x := by
    have hsEq : s = fun v : GKEK.Phase d => -inner ℝ n z + inner ℝ n v := by
      funext v
      dsimp [s]
      calc
        inner ℝ n (v-z) = inner ℝ n v - inner ℝ n z := inner_sub_right _ _ _
        _ = -inner ℝ n z + inner ℝ n v := by ring
    have hsEqx : s x = -inner ℝ n z + inner ℝ n x := congrFun hsEq x
    have hphiGrad : gradient phiX x = deriv phi (s x) • n := by
      have hfun : phiX = fun v => phi (-inner ℝ n z + inner ℝ n v) := by
        funext v
        change phi (s v) = phi (-inner ℝ n z + inner ℝ n v)
        rw [hsEq]
      rw [hfun]
      have h := kineticCsRemainderGradientAffine (d := d) phi hphi n (-inner ℝ n z) x
      rw [← hsEqx] at h
      exact h
    have hqGrad : gradient qX x =
        (deriv f (s x) - deriv phi (s x)) • n := by
      have hderiv (t : ℝ) : deriv q t = deriv f t - deriv phi t := by
        dsimp [q]
        exact deriv_sub (hf.differentiable one_ne_zero t)
          (hphi.differentiable one_ne_zero t)
      have hfun : qX = fun v => q (-inner ℝ n z + inner ℝ n v) := by
        funext v
        change q (s v) = q (-inner ℝ n z + inner ℝ n v)
        rw [hsEq]
      rw [hfun]
      have h := kineticCsRemainderGradientAffine (d := d) q hqC1 n (-inner ℝ n z) x
      rw [← hsEqx] at h
      simpa [hderiv] using h
    have hmul := kineticCsRemainderGradientMul chiX qX (hchiXcont.differentiable one_ne_zero x)
      (hqXcont.differentiable one_ne_zero x)
    have hadd := kineticCsRemainderGradientAdd phiX (fun v => chiX v * qX v)
      (hphiXcont.differentiable one_ne_zero x)
      ((hchiXcont.mul hqXcont).differentiable one_ne_zero x)
    rw [show F = fun v => phiX v + chiX v * qX v by rfl, hadd, hphiGrad, hmul, hqGrad]
    module
  have hUeq (x : GKEK.Phase d) (hx : x ∈ N) : u x = F x := by
    rw [hu]
    change (if x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) then
      let c := P.symm (x-z); let sy := WithLp.ofLp c;
      phi sy.1 + chi sy.2 * (f sy.1 - phi sy.1) else zeta x) = F x
    rw [ite_eq_left hx]
    change phi ((WithLp.ofLp (P.symm (x-z))).1) +
      chi ((WithLp.ofLp (P.symm (x-z))).2) *
        (f ((WithLp.ofLp (P.symm (x-z))).1) - phi ((WithLp.ofLp (P.symm (x-z))).1)) = _
    rw [hscoord x]
    rfl
  have hXval (x : GKEK.Phase d) (hx : x ∈ N) :
      X x = (chiX x * deriv f (s x)) • n := by
    change (if x ∈ (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) then _ else 0) = _
    rw [ite_eq_left hx]
    change (chi ((WithLp.ofLp (P.symm (x-z))).2) *
      deriv f ((WithLp.ofLp (P.symm (x-z))).1)) • n = _
    rw [hscoord x]
    rfl
  have hGcomp : Continuous (fun x => G (y x)) := hG.comp hycont.continuous
  have hRclosed : IsClosed {x : GKEK.Phase d |
      g (s x) ≤ r / 8 ∧ r / 2 ≤ G (y x) ∧ G (y x) ≤ r} := by
    exact (isClosed_le (hg.comp hscont.continuous) continuous_const).inter
      ((isClosed_le continuous_const hGcomp).inter (isClosed_le hGcomp continuous_const))
  have hSupportRegion : Function.support correction ∩ N ⊆
      {x : GKEK.Phase d | g (s x) ≤ r / 8 ∧ r / 2 ≤ G (y x) ∧ G (y x) ≤ r} := by
    intro x hx
    rcases hx with ⟨hxSupp, hxN⟩
    have hxNonzero : correction x ≠ 0 := Function.mem_support.mp hxSupp
    have hgradLocal : gradient u x = gradient F x := by
      have hEq : u =ᶠ[𝓝 x] F := by
        filter_upwards [hNopen.mem_nhds hxN] with v hv
        exact hUeq v hv
      exact hEq.gradient_eq
    have hxCorFormula : correction x =
        ((1 - chiX x) * deriv phi (s x)) • n + qX x • gradient chiX x := by
      change gradient u x - X x = _
      rw [hgradLocal, hFgrad x, hXval x hxN]
      module
    have hterms :
        ((1 - chiX x) * deriv phi (s x)) • n ≠ 0 ∨
          qX x • gradient chiX x ≠ 0 := by
      by_cases h1 : ((1 - chiX x) * deriv phi (s x)) • n = 0
      · by_cases h2 : qX x • gradient chiX x = 0
        · rw [h1, h2] at hxCorFormula
          exact False.elim (hxNonzero (by simpa [correction] using hxCorFormula))
        · exact Or.inr h2
      · exact Or.inl h1
    rcases hterms with hterm | hterm
    · have hcoef : (1 - chiX x) * deriv phi (s x) ≠ 0 := by
        intro hz
        apply hterm
        simp [hz]
      have hphiDeriv : deriv phi (s x) ≠ 0 := by
        intro hz
        exact hcoef (by simp [hz])
      have hchiNe : chiX x ≠ 1 := by
        intro hz
        exact hcoef (by simp [hz])
      have hsSmall := hphiDerivCore (s x) hphiDeriv
      have hyLarge : r / 2 ≤ G (y x) := by
        by_contra hnot
        have hylt : G (y x) ≤ r / 2 := le_of_lt (lt_of_not_ge hnot)
        have hchiVal := hchiOne (y x) hylt
        exact hchiNe (by simpa [chiX, y] using hchiVal)
      have hyUp : G (y x) ≤ r := by
        rcases hxN with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
        rcases v with ⟨s', y'⟩
        change z + P c = x at hxc
        have hpc : x-z = P c := by
          calc
            x-z = (z + P c) - z := by rw [← hxc]
            _ = P c := by abel
        have hcv : P.symm (x-z) = WithLp.toLp 2 (s', y') := by
          calc
            P.symm (x-z) = P.symm (P c) := congrArg P.symm hpc
            _ = c := P.symm_apply_apply c
            _ = WithLp.toLp 2 (s', y') := hvc.symm
        have hycoord : y x = y' := by
          dsimp [y]
          rw [hcv]
          rfl
        simpa [hycoord] using hYbound y' hv.2
      exact ⟨hsSmall, hyLarge, hyUp⟩
    · have hqX : qX x ≠ 0 := by
        intro hz
        apply hterm
        simp [hz]
      have hq : q (s x) ≠ 0 := hqX
      have hsSmall := hqCore (subset_tsupport _ hq)
      have hyGrad : gradient chiX x ≠ 0 := by
        intro hz
        exact hterm (by simp [hz])
      have hyLarge : r / 2 ≤ G (y x) := by
        by_contra hnot
        have hylt : G (y x) < r / 2 := lt_of_not_ge hnot
        have hlocal : chiX =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          have hmem : {v : GKEK.Phase d | G (y v) < r / 2} ∈ 𝓝 x :=
            isOpen_lt hGcomp continuous_const |>.mem_nhds hylt
          filter_upwards [hmem] with v hv
          simpa [chiX, y] using hchiOne (y v) (le_of_lt hv)
        have hgrad := hlocal.gradient_eq
        have : gradient chiX x = 0 := by simpa using hgrad
        exact hyGrad this
      have hyUp : G (y x) ≤ r := by
        rcases hxN with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
        rcases v with ⟨s', y'⟩
        change z + P c = x at hxc
        have hpc : x-z = P c := by
          calc
            x-z = (z + P c) - z := by rw [← hxc]
            _ = P c := by abel
        have hcv : P.symm (x-z) = WithLp.toLp 2 (s', y') := by
          calc
            P.symm (x-z) = P.symm (P c) := congrArg P.symm hpc
            _ = c := P.symm_apply_apply c
            _ = WithLp.toLp 2 (s', y') := hvc.symm
        have hycoord : y x = y' := by
          dsimp [y]
          rw [hcv]
          rfl
        simpa [hycoord] using hYbound y' hv.2
      exact ⟨hsSmall, hyLarge, hyUp⟩
  have hRegionClosure : closure (Function.support correction ∩ N) ⊆
      {x : GKEK.Phase d | g (s x) ≤ r / 8 ∧ r / 2 ≤ G (y x) ∧ G (y x) ≤ r} :=
    closure_minimal hSupportRegion hRclosed
  intro x hx
  rcases hx with ⟨hxTs, hxN⟩
  have hxSupportClosure : x ∈ closure (Function.support correction) := by
    rw [tsupport] at hxTs
    exact hxTs
  have hxClosure : x ∈ closure (Function.support correction ∩ N) := by
    rw [mem_closure_iff_nhds] at hxSupportClosure ⊢
    intro t ht
    have ht' : t ∩ N ∈ 𝓝 x := Filter.inter_mem ht (hNopen.mem_nhds hxN)
    have hne : ((t ∩ N) ∩ Function.support correction).Nonempty :=
      hxSupportClosure (t ∩ N) ht'
    rcases hne with ⟨y', hy'⟩
    exact ⟨y', ⟨hy'.1.1, ⟨hy'.2, hy'.1.2⟩⟩⟩
  have hreg := hRegionClosure hxClosure
  rcases hxN with ⟨c, ⟨v, hv, hvc⟩, hxc⟩
  rcases v with ⟨s', y'⟩
  change z + P c = x at hxc
  have hpc : x-z = P c := by
    calc
      x-z = (z + P c) - z := by rw [← hxc]
      _ = P c := by abel
  have hcv : P.symm (x-z) = WithLp.toLp 2 (s', y') := by
    calc
      P.symm (x-z) = P.symm (P c) := congrArg P.symm hpc
      _ = c := P.symm_apply_apply c
      _ = WithLp.toLp 2 (s', y') := hvc.symm
  have hscoord' : s x = s' := by
    have h := hscoord x
    dsimp [s] at h
    rw [hcv] at h
    exact h.symm
  have hycoord : y x = y' := by
    dsimp [y]
    rw [hcv]
    rfl
  have hpair : (s x, y x) = (s', y') := Prod.ext hscoord' hycoord
  have hxEq : x = z + P (WithLp.toLp 2 (s x, y x)) := by
    have hpairLp : WithLp.toLp 2 (s x, y x) = WithLp.toLp 2 (s', y') :=
      congrArg (WithLp.toLp 2) hpair
    have hchartEq : P (WithLp.toLp 2 (s x, y x)) = x-z := by
      calc
        P (WithLp.toLp 2 (s x, y x)) = P (WithLp.toLp 2 (s', y')) := congrArg P hpairLp
        _ = P (P.symm (x-z)) := congrArg P hcv.symm
        _ = x-z := P.apply_symm_apply _
    calc
      x = z + (x-z) := by abel
      _ = z + P (WithLp.toLp 2 (s x, y x)) := by rw [hchartEq]
  have hEnergy := hGap (s x) (y x) hreg.1 hreg.2.1 hreg.2.2
  exact hEnergy.trans_eq (congrArg H hxEq.symm)


set_option linter.style.haveILetI false in
private theorem kineticCsRemainderInnerBridgeHighEnergySupportOfAccess {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (A B : Set (GKEK.Phase d))
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (N : Set (GKEK.Phase d)) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ)
    (hAccess : AccessGeometry U z P (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0))
    (fLong : ℝ → ℝ) (hf : ContDiff ℝ 1 fLong)
    (hfCoreLeft : ∀ s ≤ scMinus, fLong s = 1)
    (hfCoreRight : ∀ s ≥ scPlus, fLong s = 0)
    (u zeta : GKEK.Phase d → ℝ)
    (hu : u = kineticCsLifting z P I Y chi fLong phi₀ zeta) :
    tsupport (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) ∩ N ⊆
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} := by
  classical
  let g := selectedSaddleLongitudinalProfile hSaddle
  let G := selectedSaddleTransverseProfile hSaddle
  have hAssumptions := selectedSaddleProfileAssumptions hSaddle
  have hgcont : Continuous g := by
    have h := hAssumptions.2.1.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using h
  have hGcont : Continuous G := by
    have h := hAssumptions.2.2.1.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using h
  have hIopen : IsOpen I := by
    rw [hIY.1]
    exact isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by
    rw [hIY.2]
    exact isOpen_lt hGcont continuous_const
  rcases hAccess with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCore, hNdef,
    hphiSmooth, _, hphiLeft, hphiRight, _, _, _, _, _, _⟩
  have hgzero : g 0 = 0 := by
    simpa [g] using (selectedSaddleProfileTail4 hSaddle).2.1
  have hzero : (0 : ℝ) ∈ {s | g s < rtilde / 8} := by
    change g 0 < rtilde / 8
    rw [hgzero]
    positivity
  rw [hCore] at hzero
  have hsc : scMinus < scPlus := lt_trans hzero.1 hzero.2
  have hphiC1 : ContDiff ℝ 1 phi₀ := hphiSmooth.of_le (by norm_num)
  have hcoreSupport := kineticCsRemainderCoreProfileSupport g rtilde scMinus scPlus
    fLong phi₀ hgcont hsc hCore hfCoreLeft hfCoreRight hphiLeft hphiRight
  have hCoord := kineticCsRemainderSaddleCoordinate γ a z n E P hSaddle.chart.1
    hSaddle.chart.2.1 hSaddle.chart.2.2.1 hSaddle.chart.2.2.2.1
    hSaddle.chart.2.2.2.2 hγ
  have hGap : ∀ s y, g s ≤ rtilde / 8 → rtilde / 2 ≤ G y → G y ≤ rtilde →
      Hstar + rtilde / 4 ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
    intro s y hgs hGyLo hGy
    exact kineticCsRemainderBridgeEnergyGap hd U γ qa qb z n E P Hstar a rstar IY
      hSaddle rtilde hScale hgs hGyLo hGy
  have hNbound : ∀ y ∈ Y, G y ≤ rtilde := by
    intro y hy
    rw [hIY.2] at hy
    exact le_of_lt hy
  have hCoordSupport := kineticCsRemainderInnerBridgeHighEnergySupport
    (GKEK.ham U) Hstar rtilde g G hgcont hGcont z P I Y hIopen hYopen hNbound
    n hSaddle.chart.1 phi₀ fLong chi hphiC1 hf hchi.1 hchi.2.2.2.2.1
    hcoreSupport.2 hcoreSupport.1 u zeta hu hCoord hGap
  simpa [hNdef] using hCoordSupport

set_option linter.style.haveILetI false in
/-- The fixed-support kinetic Cauchy--Schwarz correction, including its uniform weak derivative
bound, equation (cp:eq:kinetic-cs-remainder-support). -/
theorem kineticCsRemainderSupport {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (_hAB : Disjoint A B)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | selectedSaddleLongitudinalProfile hSaddle s < 4 * rtilde} ∧
      Y = {y | selectedSaddleTransverseProfile hSaddle y < rtilde})
    (_hTerminalPlacement : Disjoint (A ∪ B)
      (closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (N : Set (GKEK.Phase d))
    (hAccess : AccessGeometry U z P (selectedSaddleLongitudinalProfile hSaddle)
      (selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus)
    (theta : KineticProfileCutoff) (sMinus sPlus : ℝ)
    (hEnds : I = Set.Ioo sMinus sPlus ∧
      selectedSaddleLongitudinalProfile hSaddle sMinus = 4 * rtilde ∧
      selectedSaddleLongitudinalProfile hSaddle sPlus = 4 * rtilde)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y, selectedSaddleTransverseProfile hSaddle y ≤ rtilde / 2 → chi y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ selectedSaddleTransverseProfile hSaddle y → chi y = 0)) :
    let delta := selectedSaddleDefectScale hSaddle
    ∃ K₀ : Set (GKEK.Phase d), ∃ C N₀ ε₀ : ℝ,
      IsCompact K₀ ∧ 0 < C ∧ 0 ≤ N₀ ∧ 0 < ε₀ ∧
      ∃ zeta : GKEK.Phase d → ℝ,
        HasCompactSupport zeta ∧ ContDiff ℝ 2 zeta ∧
        (∀ x, zeta x ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ x ∈ A, zeta x = 1) ∧ (∀ x ∈ B, zeta x = 0) ∧
        (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
          A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
          (∀ x ∈ OA, zeta x = 1) ∧ (∀ x ∈ OB, zeta x = 0)) ∧
        (∀ s ∈ I, ∀ y ∈ Y, zeta (z + P (WithLp.toLp 2 (s, y))) = phi₀ s) ∧
        tsupport (gradient zeta) \ N ⊆
          {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} ∧
        ∀ ε, 0 < ε → ε ≤ ε₀ →
          let fLong := (kineticCsProfileTerms theta
            (selectedSaddleLongitudinalProfile hSaddle) delta I sMinus sPlus ε).2.2
          let u := kineticCsLifting z P I Y chi fLong phi₀ zeta
          let X := kineticCsField z P I Y chi fLong n
          let correction := fun x => gradient u x - X x
          HasCompactSupport u ∧ ContDiff ℝ 1 u ∧
          (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
          (∃ C₁, LipschitzOnWith C₁ (fderiv ℝ u) Set.univ) ∧
          (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
            A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
            (∀ x ∈ OA, u x = 1) ∧ (∀ x ∈ OB, u x = 0)) ∧
          tsupport correction ⊆ K₀ ∩
            {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} ∧
          ∃ Wglue : Set (GKEK.Phase d), IsOpen Wglue ∧ frontier N ⊆ Wglue ∧
            (∀ x ∈ Wglue, u x = zeta x) ∧
            ∃ D : GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d,
              TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ correction D ∧
              ∀ᵐ x ∂volume, ‖correction x‖ + ‖D x‖ ≤ C * ε ^ (-N₀) := by
  classical
  dsimp only
  let delta := selectedSaddleDefectScale hSaddle
  let g := selectedSaddleLongitudinalProfile hSaddle
  have hAccessOriginal := hAccess
  rcases hAccess with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hCore, hNdef,
    hphiSmooth, _, hphiLeft, hphiRight, _, _, _, _, _, _⟩
  have hAssumptions := selectedSaddleProfileAssumptions hSaddle
  have hgConv : ConvexOn ℝ Set.univ g := by simpa [g] using hAssumptions.2.1
  have hgLip : LocallyLipschitz g := hgConv.locallyLipschitz
  have hgNonneg : ∀ s, 0 ≤ g s := by simpa [g] using hAssumptions.2.2.2
  have hgZero : g 0 = 0 := by
    simpa [g] using (selectedSaddleProfileTail4 hSaddle).2.1
  have hgContinuous : Continuous g := by
    have h := hgConv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using h
  have hDeltaPos : ∀ ε, 0 < ε → 0 < delta ε := by
    intro ε hε
    simpa [delta] using (selectedSaddleDefectScale_spec hSaddle).1 ε hε
  have hDeltaTend : Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [delta] using (selectedSaddleDefectScale_spec hSaddle).2.2.1
  obtain ⟨tau, htau, hProfileEventually⟩ :=
    kinetic_cs_profile_eventually_regular theta g delta I sMinus sPlus scMinus scPlus
      rtilde hScale.1 hEnds.1 hIY.1 hCore hgLip hgNonneg hgZero hDeltaPos hDeltaTend
  have hdpos : 0 < d := by
    have hp : 0 < Module.finrank ℝ (GKEK.Pos d) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨n.p, hSaddle.chart.2.1⟩
    simpa only [GKEK.Pos, finrank_euclideanSpace_fin] using hp
  obtain ⟨cmass, epsMass, hcmass, hepsMass, hmass⟩ :=
    kineticCsRemainderLongMassLowerBound hd U γ hγ qa qb z n E P Hstar a rstar IY
      hStanding hSaddle rtilde hScale I Y hIY theta sMinus sPlus hEnds chi hchi
  obtain ⟨zeta, hZcompact, hZsmooth, hZrange, hZA, hZB, hZterms, hZbridge, hZgradient,
      epsStage, hepsStage, hStage⟩ :=
    kineticCsRemainderSupportLiftingStage hd U γ hγ qa qb lam hLevel hStanding A B hA hB
      z n E P Hstar a rstar IY hSaddle rtilde hScale I Y hIY N phi₀ scMinus scPlus
      hAccessOriginal theta sMinus sPlus hEnds chi hchi
  let eps₀ := min (epsStage / 2) (min (tau / 2) (min (epsMass / 2) (1 / 2)))
  have heps₀ : 0 < eps₀ := by
    dsimp [eps₀]
    positivity
  let K₀ : Set (GKEK.Phase d) := closure N ∪ tsupport zeta
  have hNcompact : IsCompact (closure N) :=
    kineticCsRemainderBridgeCompactClosure hd U γ qa qb z n E P Hstar a rstar IY
      hSaddle rtilde hScale I Y hIY N hNdef
  have hKcompact : IsCompact K₀ := by
    dsimp [K₀]
    exact hNcompact.union (show IsCompact (tsupport zeta) from hZcompact)
  have hCoord := kineticCsRemainderSaddleCoordinate γ a z n E P hSaddle.chart.1
    hSaddle.chart.2.1 hSaddle.chart.2.2.1 hSaddle.chart.2.2.2.1
    hSaddle.chart.2.2.2.2 hγ
  have hchiC2 : ContDiff ℝ 2 chi := hchi.1.of_le (by norm_num)
  have hphiC2 : ContDiff ℝ 2 phi₀ := hphiSmooth.of_le (by norm_num)
  have hchiFunctionSupport : Function.support chi ⊆ Y :=
    (subset_tsupport _).trans hchi.2.2.1
  obtain ⟨Afix, Bfix, hAfix, hBfix, hFixed⟩ :=
    kinetic_cs_remainder_fixed_coefficients z n P I Y chi phi₀ zeta hCoord
      hchiC2 hchiFunctionSupport hphiC2 hZsmooth hZbridge
  obtain ⟨C, hC, hWeakAll⟩ :=
    exists_weak_fderiv_bound_of_fixed_coefficients K₀ hKcompact z (innerSL ℝ n)
      Afix Bfix hAfix hBfix cmass⁻¹
  refine ⟨K₀, C, 1, eps₀, hKcompact, hC, by norm_num, heps₀,
    zeta, hZcompact, hZsmooth, hZrange, hZA, hZB, hZterms, hZbridge, hZgradient, ?_⟩
  intro ε hε hεle
  have hεStage : ε < epsStage := by
    have hle : eps₀ ≤ epsStage / 2 := min_le_left _ _
    dsimp [eps₀] at hεle
    nlinarith only [hεle, hle, hepsStage]
  have hεTau : ε < tau := by
    have hle : eps₀ ≤ tau / 2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [eps₀] at hεle
    nlinarith only [hεle, hle, htau]
  have hεMass : ε < epsMass := by
    have hle : eps₀ ≤ epsMass / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp [eps₀] at hεle
    nlinarith only [hεle, hle, hepsMass]
  have hεone : ε ≤ 1 := by
    have hle : eps₀ ≤ 1 / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [eps₀] at hεle
    linarith
  have hδ : 0 < delta ε := hDeltaPos ε hε
  have hProfile := hProfileEventually ε hε hεTau
  let fLong := (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
  have hMassLower : cmass * ε ≤ (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1 :=
    hmass ε hε hεMass
  have hDerivBound := norm_deriv_kinetic_cs_profile_le theta g delta I sMinus sPlus ε
    cmass hEnds.1 hε hδ hcmass hgConv hgNonneg hMassLower hProfile.1 hProfile.2.2.2.2.2
  have hRangeNorm : ∀ s, ‖fLong s‖ ≤ 1 := by
    intro s
    have hs := hProfile.2.1 s
    rw [Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have hDerivNorm : ∀ s, ‖deriv fLong s‖ ≤ cmass⁻¹ * ε⁻¹ := by
    simpa [fLong] using hDerivBound
  have hStageData := hStage ε hε hεStage
  rcases hStageData with ⟨u, hu, huCompact, huC1, huRange, huLip, huOutside,
    huTerminals, Wglue, hWglueOpen, hWglueFrontier, hWglueEq⟩
  subst u
  let u := kineticCsLifting z P I Y chi fLong phi₀ zeta
  have hzeroCore : (0 : ℝ) ∈ Set.Ioo scMinus scPlus := by
    rw [← hCore]
    change g 0 < rtilde / 8
    rw [hgZero]
    positivity
  have hsc : scMinus < scPlus := hzeroCore.1.trans hzeroCore.2
  have hcoreSubset : Set.Ioo scMinus scPlus ⊆ I := by
    intro s hs
    rw [← hCore] at hs
    rw [hIY.1]
    have hr : rtilde / 8 < 4 * rtilde := by nlinarith [hScale.1]
    exact lt_trans hs hr
  have hfLeft : ∀ s ≤ scMinus, fLong s = 1 := by
    intro s hs
    simpa [fLong] using hProfile.2.2.1 s hs
  have hfRight : ∀ s ≥ scPlus, fLong s = 0 := by
    intro s hs
    simpa [fLong] using hProfile.2.2.2.1 s hs
  have hLongSupport := kineticCsRemainderLongitudinalModificationSupport g rtilde I
    scMinus scPlus fLong phi₀ hgContinuous hScale.1
    hsc
    hIY.1 hCore hfLeft hphiLeft hfRight hphiRight
  have hDerivFunctionSupport : Function.support (deriv fLong) ⊆ I :=
    (subset_tsupport _).trans hProfile.2.2.2.2.2
  have hEqOn : Set.EqOn fLong phi₀ Iᶜ := by
    intro s hs
    by_cases hleft : s ≤ scMinus
    · rw [hfLeft s hleft, hphiLeft s hleft]
    · by_cases hright : scPlus ≤ s
      · rw [hfRight s hright, hphiRight s hright]
      · have hsCore : s ∈ Set.Ioo scMinus scPlus :=
          ⟨lt_of_not_ge hleft, lt_of_not_ge hright⟩
        have hsI : s ∈ I := hcoreSubset hsCore
        exact (hs hsI).elim
  have hReq : (fun x => Afix x + fLong (innerSL ℝ n (x - z)) • Bfix x) =
      (fun x => gradient u x - kineticCsField z P I Y chi fLong n x) := by
    exact (hFixed fLong hProfile.1 hEqOn hDerivFunctionSupport).symm
  let correction : GKEK.Phase d → GKEK.Phase d :=
    fun x => gradient u x - kineticCsField z P I Y chi fLong n x
  have hLiftDiff := kineticCsRemainderLiftDifferenceSupport N z P I Y chi fLong phi₀
    zeta _ hNdef rfl hZbridge hLongSupport.1 hLongSupport.2 hchi.2.1 hchi.2.2.1
  have hGradientDiff := kineticCsRemainderGradientDifferenceSupport N u zeta huC1
    (hZsmooth.of_le (by norm_num)) hLiftDiff.2
  have hFieldSupport := kineticCsRemainderFieldSupportSubsetBridge z P I Y chi fLong n
    hProfile.2.2.2.2.1 hProfile.2.2.2.2.2 hchi.2.1 hchi.2.2.1
  have hFieldSupportN : tsupport (kineticCsField z P I Y chi fLong n) ⊆ N := by
    simpa [hNdef] using hFieldSupport
  have hCorrectionSupport := kineticCsRemainderCorrectionCompactSupport N z P I Y chi
    fLong phi₀ zeta _ n hNdef hNcompact hZcompact rfl
  have hCorrectionInK : tsupport correction ⊆ K₀ := by
    dsimp [correction, K₀]
    exact hCorrectionSupport.2
  have hInnerHigh := kineticCsRemainderInnerBridgeHighEnergySupportOfAccess hd U γ hγ
    qa qb A B z n E P Hstar a rstar IY hSaddle rtilde hScale I Y hIY N phi₀
    scMinus scPlus hAccessOriginal chi hchi fLong hProfile.1 hfLeft hfRight _ zeta rfl
  have hOuterHigh := kineticCsRemainderExteriorHighEnergySupport U Hstar rtilde N z P
    I Y chi fLong zeta u n hGradientDiff hFieldSupportN hZgradient
  have hCorrectionHigh : tsupport correction ⊆
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} := by
    intro x hx
    by_cases hxN : x ∈ N
    · exact hInnerHigh ⟨hx, hxN⟩
    · exact hOuterHigh ⟨hx, hxN⟩
  have hSupport : tsupport correction ⊆ K₀ ∩
      {x | Hstar + rtilde / 4 ≤ GKEK.ham U x} := by
    intro x hx
    exact ⟨hCorrectionInK hx, hCorrectionHigh hx⟩
  have hRsupport : tsupport
      (fun x => Afix x + fLong (innerSL ℝ n (x - z)) • Bfix x) ⊆ K₀ := by
    rw [hReq]
    exact hCorrectionInK
  obtain ⟨D, hWeak, hWeakBound⟩ :=
    hWeakAll fLong ε hε hεone hProfile.1 hRangeNorm hDerivNorm hRsupport
  have hWeakCorrection :
      TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ correction D := by
    simpa only [correction, hReq] using hWeak
  have hWeakBoundCorrection : ∀ᵐ x ∂volume,
      ‖correction x‖ + ‖D x‖ ≤ C * ε ^ (- (1 : ℝ)) := by
    have hReqAt (x : GKEK.Phase d) :
        (Afix x + fLong (innerSL ℝ n (x - z)) • Bfix x) = correction x := by
      simpa [correction] using congrFun hReq x
    filter_upwards [hWeakBound] with x hx
    rw [hReqAt x] at hx
    exact hx
  refine ⟨?_, huC1, huRange, huLip, huTerminals, hSupport,
    Wglue, hWglueOpen, hWglueFrontier, hWglueEq, D, hWeakCorrection, ?_⟩
  · simpa [g, delta] using huCompact
  simpa using hWeakBoundCorrection

end GKEK.Internal.Diffusive

end
