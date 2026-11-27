/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.DerivativeData

/-! # Derivative bound for the kinetic Cauchy--Schwarz profile -/

@[expose] public section

open Filter Set
open scoped Topology ContDiff

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-remainder-support). The normalized kinetic
profile derivative is bounded by the reciprocal lower bound on its normalization. -/
theorem norm_deriv_kinetic_cs_profile_le
    (theta : KineticProfileCutoff) (g delta : ℝ → ℝ) (I : Set ℝ)
    (sMinus sPlus ε c : ℝ) (hI : I = Set.Ioo sMinus sPlus) (hε : 0 < ε)
    (hδ : 0 < delta ε) (hc : 0 < c) (hg : ConvexOn ℝ Set.univ g)
    (hgNonneg : ∀ s, 0 ≤ g s)
    (hMass : c * ε ≤ (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.1)
    (hf : ContDiff ℝ 1 (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2)
    (hSupp : tsupport (deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2) ⊆ I) :
    ∀ s, ‖deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2 s‖ ≤
      c⁻¹ * ε⁻¹ := by
  let profiles := kineticCsProfileTerms theta g delta I sMinus sPlus ε
  let psi := profiles.1
  let L := profiles.2.1
  let fLong := profiles.2.2
  have hce : 0 < c * ε := mul_pos hc hε
  have hL : 0 < L := by
    dsimp [L, profiles]
    exact lt_of_lt_of_le hce hMass
  have hdata := kineticCsNormDerivativeData theta g delta I sMinus sPlus ε hI hε hδ hg
    hgNonneg (by simpa [L, profiles] using hL)
  intro s
  by_cases hs : s ∈ I
  · have hderiv := hdata.2 s hs
    have harg : g s / delta ε ∈ Ici (0 : ℝ) :=
      mem_Ici.mpr (div_nonneg (hgNonneg s) hδ.le)
    have hpsi : psi s ∈ Icc (0 : ℝ) 1 := by
      change theta.toFun (g s / delta ε) ∈ Icc (0 : ℝ) 1
      exact theta.range _ harg
    have hexpArg : -g s / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hgNonneg s]) hε.le
    have hexp : Real.exp (-g s / ε) ≤ 1 := Real.exp_le_one_iff.mpr hexpArg
    have hnum : 0 ≤ psi s * Real.exp (-g s / ε) ∧
        psi s * Real.exp (-g s / ε) ≤ 1 := by
      constructor
      · exact mul_nonneg hpsi.1 (Real.exp_nonneg _)
      · calc
          psi s * Real.exp (-g s / ε) ≤ psi s * 1 :=
            mul_le_mul_of_nonneg_left hexp hpsi.1
          _ = psi s := by simp
          _ ≤ 1 := hpsi.2
    have hnorm : ‖-(psi s * Real.exp (-g s / ε)) / L‖ =
        psi s * Real.exp (-g s / ε) / L := by
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hnum.1, abs_of_pos hL]
    have hrecip : L⁻¹ ≤ c⁻¹ * ε⁻¹ := by
      calc
        L⁻¹ = 1 / L := by simp
        _ ≤ 1 / (c * ε) := one_div_le_one_div_of_le hce hMass
        _ = c⁻¹ * ε⁻¹ := by rw [one_div, mul_inv_rev]; ring
    calc
      ‖deriv fLong s‖ = ‖-(psi s * Real.exp (-g s / ε)) / L‖ := by
        rw [(hderiv.deriv)]
      _ = psi s * Real.exp (-g s / ε) / L := hnorm
      _ ≤ 1 / L := div_le_div_of_nonneg_right hnum.2 hL.le
      _ = L⁻¹ := by simp
      _ ≤ c⁻¹ * ε⁻¹ := hrecip
  · have hzero : deriv fLong s = 0 := by
      by_contra hne
      have hOpen : IsOpen {t | deriv fLong t ≠ (0 : ℝ)} :=
        isOpen_ne_fun hf.continuous_deriv_one continuous_const
      have hNhds : {t | deriv fLong t ≠ (0 : ℝ)} ∈ 𝓝 s := hOpen.mem_nhds hne
      have hSupport : s ∈ tsupport (deriv fLong) := by
        change s ∈ closure {t | deriv fLong t ≠ (0 : ℝ)}
        rw [mem_closure_iff_nhds]
        intro V hV
        rcases Filter.nonempty_of_mem (inter_mem hV hNhds) with ⟨t, ht⟩
        exact ⟨t, ht.1, ht.2⟩
      exact hs (hI ▸ hSupp hSupport)
    change ‖deriv fLong s‖ ≤ c⁻¹ * ε⁻¹
    rw [hzero]
    simpa using mul_nonneg (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hε.le)

end GKEK.Internal.Diffusive
