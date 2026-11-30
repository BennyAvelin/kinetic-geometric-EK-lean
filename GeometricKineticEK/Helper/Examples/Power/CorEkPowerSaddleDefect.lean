/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleDefectBounds
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleProfilesOnR0
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChartTransport
public import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersExponentThreshold
public import GeometricKineticEK.Frozen.Thm.defect_of_powers

/-! # Defect criterion at a flat power saddle -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open Filter MeasureTheory Set Topology

/-- The defect step in the proof of Corollary (cor:ek-power-saddle): the fixed power-saddle bridge
satisfies the frozen defect condition for every admissible exponent. -/
theorem powerDefect {d : ℕ} (hd0 : 0 < d) (U : GKEK.Pos d → ℝ)
    (γ Λ m Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUconv : ConvexOn ℝ Set.univ Uperp) (hUnonneg : ∀ y, 0 ≤ Uperp y)
    (hUzero : Uperp 0 = 0)
    (hUbounded : ∃ ρ > 0, Bornology.IsBounded {y | Uperp y < ρ})
    (O : Set (GKEK.Pos d)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ q)).2) O)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hchart : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ →
      (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
      ∃ rs₀ > 0, 4 * rs₀ < r₀ ∧
        ∀ rs ∈ Set.Ioc 0 rs₀, ∀ σ, m / (2 * m - 2) < σ → σ < 1 →
          GKEK.DiffDefect U z P Hs
            ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ σ) := by
  dsimp only
  intro r₀ hr₀ hprojection
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  let Rraw : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
      Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) *
        inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
  obtain ⟨rprof, hrprof, Cprof, h4prof, hCprof, hprofiles⟩ :=
    powerProfilesOnR0 hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp hUconv hUnonneg hUzero
      hUbounded O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  obtain ⟨rdef, θ, Cdef, hrdef, hθ, hCdef, hbounds⟩ :=
    powerDefectBounds hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp hUnonneg E P O hO hcenter
      hloc hchart
  let rs₀ : ℝ := min rprof rdef
  have hrs₀ : 0 < rs₀ := lt_min hrprof hrdef
  have h4rs₀ : 4 * rs₀ < r₀ := by
    apply lt_of_le_of_lt _ h4prof
    dsimp [rs₀]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  refine ⟨rs₀, hrs₀, h4rs₀, ?_⟩
  intro rs hrs σ hσlower hσupper
  have hrsprof : rs ∈ Ioc 0 rprof :=
    ⟨hrs.1, le_trans hrs.2 (min_le_left _ _)⟩
  have hrsdef : rs ≤ rdef := le_trans hrs.2 (min_le_right _ _)
  have hprof := hprofiles rs hrsprof
  let I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    ({s | g s < 4 * rs}, {y | G y < rs})
  let κ : ℝ := 2 - 2 / m
  let c : ℝ := Λ * (GKEK.psL γ / γ) ^ m
  let h : ℝ := Real.rpow (rs / c) (1 / m)
  let r : Fin 2 → ℝ := ![m - 2, 0]
  let ν : Fin 2 → ℝ := ![(1 / 2 : ℝ), (m - 1) / 2]
  have hmpos : 0 < m := by linarith
  have hmone : 1 ≤ m := by linarith
  have hκ : 1 < κ := by
    have hfrac : 2 / m < 1 := (div_lt_iff₀ hmpos).2 (by linarith)
    dsimp [κ]
    linarith [hfrac]
  have hℓ : 1 ≤ m := hmone
  have hL : 0 < GKEK.psL γ := by
    dsimp [GKEK.psL]
    positivity
  have hc : 0 < c := by
    dsimp [c]
    exact mul_pos hΛ (Real.rpow_pos_of_pos (div_pos hL hγ) m)
  have hh : 0 < h := Real.rpow_pos_of_pos (div_pos hrs.1 hc) _
  have hpow : h ^ m = rs / c := by
    dsimp [h]
    simpa only [one_div] using
      (Real.rpow_inv_rpow (le_of_lt (div_pos hrs.1 hc)) (ne_of_gt hmpos))
  have hgform (s : ℝ) : g s = c * |s| ^ m := by
    rfl
  have hhI : Icc (-h) h ⊆ I.1 := by
    intro s hs
    have hsabs : |s| ≤ h := abs_le.mpr hs
    have hmono : |s| ^ m ≤ h ^ m :=
      Real.rpow_le_rpow (abs_nonneg s) hsabs hmpos.le
    have hgs : g s ≤ rs := by
      calc
        g s = c * |s| ^ m := hgform s
        _ ≤ c * h ^ m := mul_le_mul_of_nonneg_left hmono hc.le
        _ = rs := by rw [hpow]; field_simp [ne_of_gt hc]
    change g s < 4 * rs
    exact lt_of_le_of_lt hgs (by linarith only [hrs.1])
  have hgpow : ∀ s, |s| ≤ h → c * |s| ^ m ≤ g s := by
    intro s _
    rw [hgform]
  have hr : ∀ j, 0 ≤ r j := by
    intro j
    fin_cases j
    · change 0 ≤ m - 2
      linarith
    · simp [r]
  have hν : ∀ j, 0 ≤ ν j := by
    intro j
    fin_cases j
    · change 0 ≤ (1 / 2 : ℝ)
      norm_num
    · change 0 ≤ (m - 1) / 2
      positivity
  have hκeq : κ = (2 * m - 2) / m := by
    dsimp [κ]
    field_simp [ne_of_gt hmpos]
  have hrecip : 1 / κ = m / (2 * m - 2) := by
    rw [hκeq]
    field_simp [ne_of_gt hmpos, ne_of_gt (by linarith : 0 < 2 * m - 2)]
  have hgap : m * (1 - (m - 1) / 2) < m / (2 * m - 2) := by
    have hiden : m / (2 * m - 2) - m * (1 - (m - 1) / 2) =
        m * (m - 2) ^ 2 / (2 * (m - 1)) := by
      field_simp [ne_of_gt (by linarith : 0 < m - 1)]
      ring_nf
    have hm2 : 0 < m - 2 := by linarith
    have hpos : 0 < m * (m - 2) ^ 2 / (2 * (m - 1)) := by
      apply div_pos
      · exact mul_pos (by linarith) (sq_pos_of_pos hm2)
      · exact mul_pos (by norm_num) (by linarith)
    rw [← sub_pos, hiden]
    exact hpos
  have hσ0 : 0 < σ := by
    have hfrac : 0 < m / (2 * m - 2) := by
      exact div_pos hmpos (by linarith)
    linarith [hσlower]
  have hthreshold :=
    GKEK.Internal.Examples.Defect.exponent_threshold m κ hℓ hκ 2 r ν hr hν σ
      hσ0 hσupper
  have hσconditions : 1 / κ < σ ∧ ∀ j, m * (1 - ν j) / (r j + 1) < σ := by
    constructor
    · rw [hrecip]
      exact hσlower
    · intro j
      fin_cases j
      · change m * (1 - (1 / 2 : ℝ)) / (m - 2 + 1) < σ
        have heq : m * (1 - (1 / 2 : ℝ)) / (m - 2 + 1) =
            m / (2 * m - 2) := by
          have hm1pos : 0 < m - 1 := by linarith
          field_simp [ne_of_gt hm1pos, ne_of_gt (by linarith : 0 < 2 * m - 2)]
          ring_nf
        rw [heq]
        exact hσlower
      · change m * (1 - (m - 1) / 2) / (0 + 1) < σ
        simpa using lt_trans hgap hσlower
  obtain ⟨hσκ, hσj⟩ := hthreshold.mpr hσconditions
  have htransport :=
    powerChartTransport hd0 γ hγ Λ m hΛ hm Ψ Uperp E P hchart
  rcases htransport with
    ⟨E₀, P₀, _, _, _, Φ₀, _, F, _, _, _, _, _, _, _, _, _, _, _, hham⟩
  have hham := hham.2 U Hs O hO hcenter hloc
  have hR :
      let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
        GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      ∀ᵐ c' ∂(volume.restrict (I.1 ×ˢ I.2)),
        -θ * G c'.2 - Cdef * g c'.1 ^ κ ≤ R c'.1 c'.2 ∧
          |deriv (fun s => R s c'.2) c'.1| ≤
            Cdef * ∑ j, |c'.1| ^ r j * G c'.2 ^ ν j := by
    dsimp only
    have hgconv : ConvexOn ℝ Set.univ g := hprof.2.1
    have hGconv : ConvexOn ℝ Set.univ G := hprof.2.2.1
    have hgcont : Continuous g :=
      continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
    have hGcont : Continuous G :=
      continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
    have hI1meas : MeasurableSet I.1 := by
      change MeasurableSet (g ⁻¹' Iio (4 * rs))
      exact (hgcont.isOpen_preimage _ isOpen_Iio).measurableSet
    have hI2meas : MeasurableSet I.2 := by
      change MeasurableSet (G ⁻¹' Iio rs)
      exact (hGcont.isOpen_preimage _ isOpen_Iio).measurableSet
    rw [ae_restrict_iff' (hI1meas.prod hI2meas)]
    apply ae_of_all
    intro c' hc'
    rcases hc' with ⟨hs, hy⟩
    change g c'.1 < 4 * rs at hs
    change G c'.2 < rs at hy
    have hgs : g c'.1 < 4 * rdef := by
      exact lt_of_lt_of_le hs
        (mul_le_mul_of_nonneg_left hrsdef (by norm_num : 0 ≤ (4 : ℝ)))
    have hGy : G c'.2 < rdef := lt_of_lt_of_le hy hrsdef
    have hrs0lt : rs₀ < r₀ := by linarith only [hrs₀, h4rs₀]
    have hgsr₀ : g c'.1 < r₀ := by
      have hscale : 4 * rs ≤ 4 * rs₀ :=
        mul_le_mul_of_nonneg_left hrs.2 (by norm_num : 0 ≤ (4 : ℝ))
      exact lt_trans (lt_of_lt_of_le hs hscale) h4rs₀
    have hGyr₀ : G c'.2 < r₀ := lt_trans hy (lt_of_le_of_lt hrs.2 hrs0lt)
    have hqO : (z + P (WithLp.toLp 2 (c'.1, c'.2))).q ∈ O :=
      hprojection c'.1 c'.2 hgsr₀ hGyr₀
    have hvalue :
        GKEK.ham U (z + P (WithLp.toLp 2 (c'.1, c'.2))) -
            (Hs - g c'.1 + G c'.2) = Rraw c'.1 c'.2 := by
      rw [hham c'.1 c'.2 hqO]
      ring
    have heventual :
        (fun s => GKEK.ham U (z + P (WithLp.toLp 2 (s, c'.2))) -
            (Hs - g s + G c'.2)) =ᶠ[𝓝 c'.1]
          (fun s => Rraw s c'.2) := by
      have hphaseq : Continuous (GKEK.Phase.q (d := d)) :=
        WithLp.continuous_fst 2 _ _
      have hcurve : Continuous
          (fun s : ℝ => z + P (WithLp.toLp 2 (s, c'.2))) := by
        fun_prop
      have hcont := hphaseq.comp hcurve
      have hnear := hcont.continuousAt.tendsto.eventually (hO.mem_nhds hqO)
      filter_upwards [hnear] with s hq
      rw [hham s c'.2 hq]
      ring
    have hderivEq := heventual.deriv_eq
    have hb := hbounds c'.1 c'.2 hgs hGy
    constructor
    · rw [hvalue]
      exact hb.1
    · rw [hderivEq]
      simpa [Rraw, g, G, r, ν, Fin.sum_univ_two, Real.sqrt_eq_rpow] using hb.2
  exact GKEK.defect_of_powers U z P Hs rs r₀ I g G
    (fun u => Cprof * u ^ (3 / 2 - 1 / m)) hprof m c h hℓ hc hh hhI hgpow
    Cdef θ κ hθ.1.le hθ.2 hκ 2 r ν hr hν hR σ
    (by linarith [hσlower]) hσupper hσκ hσj

end GKEK.Internal.Examples.Power

end
