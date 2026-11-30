/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Cusp.ShCorSplit
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeSeparablePackage
public import GeometricKineticEK.Helper.Examples.Cusp.ShCorCuspTimeTransverseGaussian
public import GeometricKineticEK.Helper.Examples.Cusp.EncCapCusp
public import GeometricKineticEK.Helper.Cusp.ShRigidCoordinateTransport

/-!
# Explicit capacity at a separable cusp
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Asymptotics ENNReal

namespace GKEK.Internal.Examples.Cusp

/-- The capacity step in the proof of Corollary (sh:cor:cusp-time). The exact separable split gives
the cusp split law, and the fixed transverse Gaussian factor reduces its capacity scale to the
stated explicit equivalent. -/
theorem cuspTimeCapacity {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (γ : ℝ) (hγ : 0 < γ)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Hs a₀ r₀ rs : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g ω : ℝ → ℝ)
    (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ)
    (hQp : Qp.PosDef)
    (hSep : GKEK.CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g
      (GKEK.quadForm Qp) ω)
    (hExact : ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      U (Ψ.symm (WithLp.toLp 2 (s, y))) =
        Hs - g s + GKEK.quadForm Qp y) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ⊤) ∧
      (fun ε => (GKEK.capCusp hd U A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) /
          Real.sqrt Qp.det * Real.exp (-Hs / ε)) := by
  let k : ℝ := ((d : ℝ) - 1) / 2
  let I : ℝ → ℝ := fun ε =>
    ∫ y in {y : EuclideanSpace ℝ (Fin (d - 1)) |
      GKEK.quadForm Qp y < rs},
      Real.exp (-GKEK.quadForm Qp y / ε) ∂volume
  let J : ℝ → ℝ := fun ε =>
    (2 * Real.pi * ε) ^ k / Real.sqrt Qp.det
  let pref : ℝ → ℝ := fun ε =>
    ε * (2 * Real.pi * ε) ^ k * Real.exp (-Hs / ε)
  let scale : ℝ → ℝ := fun ε =>
    GKEK.Internal.Cusp.cuspCapacityScale Hs rs ε (GKEK.quadForm Qp)
  let cap : ℝ → ℝ≥0∞ := fun ε => GKEK.capCusp hd U A B ε
  have hdpos : 1 ≤ d := by
    have hfin : d = (d - 1) + 1 := by simpa [GKEK.Pos] using hd
    omega
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hdpos]
    norm_num
  have hencoded := GKEK.Internal.Examples.Cusp.cuspSepDataEncoding hd U qa qb Ψ Hs a₀ r₀ rs
    Y₀ g (GKEK.quadForm Qp) ω
  obtain ⟨geo, hchart, hheight, hradius, hcompact, hsaddle, hdomain, hunstable,
      htransverse, hmodulus, hsharp, _hmix⟩ := hencoded.2.mp hSep
  have hExactGeo : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      U (geo.chart.symm (WithLp.toLp 2 (s, y))) =
        geo.height - geo.unstable s + GKEK.quadForm Qp y := by
    intro s hs y hy
    simpa only [hchart, hheight, hradius, hdomain, hunstable] using
      hExact s (by simpa only [hradius] using hs) y
        (by simpa only [hdomain] using hy)
  have hRzero : ∀ s ∈ Ioo (-geo.radius) geo.radius, ∀ y ∈ geo.transverseDomain,
      GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height geo.unstable
        geo.transverse s y = 0 := by
    intro s hs y hy
    have hzero : (0 : ℝ) ∈ Ioo (-geo.radius) geo.radius := by
      constructor <;> linarith [geo.radius_pos]
    simp only [GKEK.Internal.Cusp.cuspMixedRemainder,
      GKEK.Internal.Cusp.cuspRemainder]
    rw [hExactGeo s hs y hy, hExactGeo 0 hzero y hy]
    ring
  have hsplit := GKEK.Internal.Examples.Cusp.cuspSplit hd U qa qb hU geo hsharp
    lam γ hlevel hγ A B hA hB hRzero
  obtain ⟨ηA, ηB, _hsource, _hfinite, _hmass, hcap, _hbranches⟩ := hsplit
  have hscaleEq (ε : ℝ) : scale ε = pref ε * I ε := by
    simp only [scale, pref, I, GKEK.Internal.Cusp.cuspCapacityScale, k]
  have hgaussian := GKEK.Internal.Examples.Cusp.cuspTimeTransverseGaussian
    (d - 1) Qp hQp rs (by rw [← hsaddle]; exact geo.saddleRadius_pos)
  have hI : I ~[𝓝[>] (0 : ℝ)] J := by
    simpa only [I, J, k, hcast] using hgaussian.1
  have hJpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < J ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hbase : 0 < 2 * Real.pi * ε := by positivity
    exact div_pos (Real.rpow_pos_of_pos hbase k) (Real.sqrt_pos.2 hQp.det_pos)
  have hJne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), J ε ≠ 0 := hJpos.mono fun _ h => ne_of_gt h
  have hIratio : Tendsto (fun ε => I ε / J ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hJne] at hI
    exact hI
  have hIpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < I ε := by
    filter_upwards [hIratio.eventually
        (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)),
      hJpos] with ε hratio hJ
    exact (div_pos_iff_of_pos_right hJ).mp hratio.1
  have hscalePos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < scale ε := by
    filter_upwards [hIpos, self_mem_nhdsWithin] with ε hI hε
    have hεpos : 0 < ε := hε
    rw [hscaleEq ε]
    have hbase : 0 < 2 * Real.pi * ε := by positivity
    exact mul_pos
      (mul_pos (mul_pos hεpos (Real.rpow_pos_of_pos hbase k)) (Real.exp_pos _)) hI
  have hscaleNe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), scale ε ≠ 0 :=
    hscalePos.mono fun _ h => ne_of_gt h
  have hscaleGaussian : scale ~[𝓝[>] (0 : ℝ)] fun ε => pref ε * J ε := by
    have hmul : (fun ε => pref ε * I ε) ~[𝓝[>] (0 : ℝ)]
        fun ε => pref ε * J ε := (Asymptotics.IsEquivalent.refl).mul hI
    exact hmul.congr_left (Filter.Eventually.of_forall fun ε => (hscaleEq ε).symm)
  have hfinalEq : (fun ε => pref ε * J ε) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) /
        Real.sqrt Qp.det * Real.exp (-Hs / ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hbase : 0 < 2 * Real.pi * ε := by positivity
    have hexp : k + k = (d : ℝ) - 1 := by dsimp [k]; ring
    dsimp [pref, J]
    calc
      ε * (2 * Real.pi * ε) ^ k * Real.exp (-Hs / ε) *
          ((2 * Real.pi * ε) ^ k / Real.sqrt Qp.det) =
        ε * ((2 * Real.pi * ε) ^ k * (2 * Real.pi * ε) ^ k) /
          Real.sqrt Qp.det * Real.exp (-Hs / ε) := by ring
      _ = ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) /
          Real.sqrt Qp.det * Real.exp (-Hs / ε) := by
        rw [← Real.rpow_add hbase, hexp]
  have hscaleFinal : scale ~[𝓝[>] (0 : ℝ)] fun ε =>
      ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) /
        Real.sqrt Qp.det * Real.exp (-Hs / ε) :=
    hscaleGaussian.congr_right hfinalEq
  have hcapLocal : Tendsto (fun ε => cap ε / ENNReal.ofReal (scale ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [cap, scale, hheight, hsaddle, htransverse] using hcap
  have hdenRange : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (scale ε) ∈ Ioo (0 : ℝ≥0∞) ⊤ := by
    filter_upwards [hscalePos] with ε hε
    exact ⟨ENNReal.ofReal_pos.mpr hε, ENNReal.ofReal_lt_top⟩
  have hcapRange : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      cap ε / ENNReal.ofReal (scale ε) ∈ Ioo (0 : ℝ≥0∞) ⊤ := by
    filter_upwards [hcapLocal.eventually
        (Ioo_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1) ENNReal.one_lt_top)] with ε hε
    simpa only [Set.mem_Ioo] using hε
  have hguard : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < cap ε ∧ cap ε < ⊤ := by
    filter_upwards [hdenRange, hcapRange] with ε hden hratio
    have hden0 : ENNReal.ofReal (scale ε) ≠ 0 := ne_of_gt hden.1
    have hdentop : ENNReal.ofReal (scale ε) ≠ ⊤ := ENNReal.ofReal_lt_top.ne
    have hcancel : cap ε / ENNReal.ofReal (scale ε) * ENNReal.ofReal (scale ε) =
        cap ε := ENNReal.div_mul_cancel hden0 hdentop
    have hcap0 : cap ε ≠ 0 := by
      rw [← hcancel]
      exact mul_ne_zero (ne_of_gt hratio.1) hden0
    have hcapTop : cap ε ≠ ⊤ := by
      rw [← hcancel]
      exact ENNReal.mul_ne_top hratio.2.ne hdentop
    exact ⟨pos_iff_ne_zero.mpr hcap0, hcapTop.lt_top⟩
  have hratioReal : Tendsto
      (fun ε => (cap ε / ENNReal.ofReal (scale ε)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hcapLocal
  have hrealRatio : Tendsto (fun ε => (cap ε).toReal / scale ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hEq : (fun ε => (cap ε / ENNReal.ofReal (scale ε)).toReal) =ᶠ[
        𝓝[>] (0 : ℝ)] fun ε => (cap ε).toReal / scale ε := by
      filter_upwards [hscalePos] with ε hε
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hε.le]
    rw [Filter.tendsto_congr' hEq] at hratioReal
    exact hratioReal
  have hcapScale : (fun ε => (cap ε).toReal) ~[𝓝[>] (0 : ℝ)] scale := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one hscaleNe]
    exact hrealRatio
  refine ⟨?_, ?_⟩
  · simpa only [cap] using hguard
  · simpa only [cap] using hcapScale.trans hscaleFinal
end GKEK.Internal.Examples.Cusp

end
