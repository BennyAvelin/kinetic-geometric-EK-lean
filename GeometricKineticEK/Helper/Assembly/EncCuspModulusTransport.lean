/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Helper.Assembly.EncCuspModulus

/-!
# Assembly cusp modulus transport

Transport the continuous modulus envelope and a smaller separator threshold through a cusp saddle.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK.Internal.Assembly

private theorem cuspModulusTransport_integrand_intervalIntegrable (ω : ℝ → ℝ)
    (hω : MonotoneOn ω (Set.Ici 0)) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => ω (t * u)) volume 1 2 := by
  have hmono : MonotoneOn (fun u : ℝ => ω (t * u)) (Set.Icc 1 2) := by
    intro u hu v hv huv
    exact hω (show t * u ∈ Set.Ici 0 from mul_nonneg ht (by linarith [hu.1]))
      (show t * v ∈ Set.Ici 0 from mul_nonneg ht (by linarith [hv.1]))
      (mul_le_mul_of_nonneg_left huv ht)
  have hint : IntegrableOn (fun u : ℝ => ω (t * u)) (Set.uIcc 1 2) volume := by
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    exact hmono.integrableOn_isCompact isCompact_Icc
  exact hint.intervalIntegrable

private theorem cuspModulusTransport_envelope_eq_uIntegral (ω : ℝ → ℝ)
    (t : ℝ) (ht : 0 < t) :
    cuspModulusEnvelope ω t = ∫ u in (1 : ℝ)..2, ω (t * u) := by
  unfold cuspModulusEnvelope
  split_ifs
  · rw [integral_Icc_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]

private theorem cuspModulusTransport_envelope_upper (ω : ℝ → ℝ)
    (hω : ∀ t ≥ 0, 0 ≤ ω t) (hmono : MonotoneOn ω (Set.Ici 0))
    (t : ℝ) (ht : 0 ≤ t) : cuspModulusEnvelope ω t ≤ ω (2 * t) := by
  by_cases ht0 : t = 0
  · simp [cuspModulusEnvelope, ht0, hω 0 le_rfl]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [cuspModulusTransport_envelope_eq_uIntegral ω t htpos]
  have hint := cuspModulusTransport_integrand_intervalIntegrable ω hmono t ht
  have hconst : IntervalIntegrable (fun _ : ℝ => ω (2 * t)) volume 1 2 := by simp
  have hle := intervalIntegral.integral_mono_on (a := (1 : ℝ)) (b := 2)
    (by norm_num) hint hconst fun u hu => by
      have hu2 : 0 ≤ 2 - u := by linarith [hu.2]
      have htu : t * u ≤ 2 * t := by nlinarith [mul_nonneg ht hu2]
      exact hmono (show t * u ∈ Set.Ici 0 from mul_nonneg ht (by linarith [hu.1]))
        (show 2 * t ∈ Set.Ici 0 from mul_nonneg (by norm_num) ht) htu
  have hle' : (∫ u in (1 : ℝ)..2, ω (t * u)) ≤ ω (2 * t) := by
    norm_num at hle
    exact hle
  exact hle'

/-- The transport of the cusp saddle data to a continuous modulus envelope: retain the cusp saddle
data and add its continuous modulus envelope with a smaller separator scale. -/
theorem cuspModulusTransport {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d)
    (hUlip : LocallyLipschitz U)
    (hSaddle : GKEK.CuspSaddle hd U qa qb)
  :
    ∃ Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1),
    ∃ Hs a₀ r₀ rs : ℝ,
    ∃ Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))),
    ∃ g : ℝ → ℝ,
    ∃ G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ,
    ∃ modulus : ℝ → ℝ, 0 < a₀
    ∧ IsOpen Y₀
    ∧ Convex ℝ Y₀
    ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ Y₀
    ∧ ConvexOn ℝ univ g
    ∧ ConvexOn ℝ univ G
    ∧ (∀ s, 0 ≤ g s)
    ∧ (∀ y, 0 ≤ G y)
    ∧ g 0 = 0
    ∧ G 0 = 0
    ∧ MonotoneOn modulus (Set.Ici 0)
    ∧ (∀ t ≥ 0, 0 ≤ modulus t)
    ∧ modulus 0 = 0
    ∧ Filter.Tendsto (fun t : ℝ => modulus t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    ∧ (∀ s ∈ Set.Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      |U (Ψ.symm (WithLp.toLp 2 (s,y))) - (Hs - g s + G y)| ≤ modulus (g s) + modulus (G y))
    ∧ 0 < r₀
    ∧ IsCompact (closure {y | G y < r₀})
    ∧ closure {y | G y < r₀} ⊆ Y₀
    ∧ 0 < rs
    ∧ rs ≤ r₀
    ∧ (∀ t ∈ Set.Icc 0 rs, modulus t ≤ t / 8)
    ∧ ∃ ηs ε₁ : ℝ,
    ∃ Os : Set (GKEK.Pos d), 0 < ηs
    ∧ 0 < ε₁
    ∧ qa ∈ Os
    ∧ qb ∉ closure Os
    ∧ GKEK.IsC1Domain Os hd
    ∧ ∫⁻ q in frontier Os, ENNReal.ofReal (Real.exp (-U q / ε₁)) ∂μHE[d - 1] < (⊤ : ℝ≥0∞)
    ∧ frontier Os ∩ Ψ.symm '' (WithLp.toLp 2 '' (Set.Ioo (-a₀) a₀ ×ˢ Y₀)) =
      Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y₀))
    ∧ Ψ.symm '' (WithLp.toLp 2 '' (Set.Ioo (-a₀) 0 ×ˢ Y₀)) ⊆ Os
    ∧ (∀ q ∈ frontier Os \ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs})), Hs + ηs ≤ U q)
    ∧ ∃ a₁ C : ℝ, 0 < a₁
    ∧ a₁ < a₀
    ∧ (∀ sg ∈ ({-1, 1} : Set ℝ), AntitoneOn (fun t => g (sg * t) / t ^ 2) (Set.Ioo 0 a₁)
    ∧ ∫⁻ t in Set.Ioc 0 a₁, (ENNReal.ofReal (Real.sqrt (g (sg * t))))⁻¹ < ⊤)
    ∧ (let R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y);
      let Rt : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => R s y - R 0 y;
      ∀ᵐ z ∂(volume.restrict (Set.Ioo (-a₁) a₁ ×ˢ Y₀)),
        |deriv (fun s => Rt s z.2) z.1| ≤ C * (|z.1| + Real.sqrt (G z.2)) ∧
          ‖gradient (fun y => Rt z.1 y) z.2‖ ≤ C * |z.1|)
    ∧ ∃ modulusbar : ℝ → ℝ,
      (∀ t ≥ 0, modulusbar t = GKEK.Internal.Assembly.cuspModulusEnvelope modulus t)
    ∧ ContinuousOn modulusbar (Set.Ici 0)
    ∧ modulusbar 0 = 0
    ∧ (∀ t ≥ 0, 0 ≤ modulusbar t)
    ∧ MonotoneOn modulusbar (Set.Ici 0)
    ∧ (∀ t ≥ 0, modulus t ≤ modulusbar t
    ∧ modulusbar t ≤ modulus (2 * t))
    ∧ Filter.Tendsto (fun t : ℝ => modulusbar t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
    ∧ ∀ r, 0 < r → ∃ r' η', 0 < r'
    ∧ r' < r
    ∧ 0 < η'
    ∧ η' ≤ ηs
    ∧ (∀ t ∈ Set.Icc 0 r', modulusbar t ≤ t / 8)
    ∧ ∀ q ∈ frontier Os \ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < r'})), Hs + η' ≤ U q := by
  have _hUcont : Continuous U := hUlip.continuous
  rcases hSaddle.data with
    ⟨Ψ, Hs, a₀, r₀, rs, Y₀, g, G, ω, hdata⟩
  rcases hdata with
    ⟨ha₀, hYopen, hYconv, h0Y, hgconv, hGconv, hgpos, hGpos, hg0, hG0,
      hωmono, hωpos, hω0, hωsmall, hsplit, hr₀, hcompact, hsubY, hrs, hrsr₀,
      hmodrs, hsep, hforce⟩
  rcases hsep with
    ⟨ηs, ε₁, Os, hηs, hε₁, hqaOs, hqbnot, hOsC1, hfinite, hfrontier, hinside, hgap⟩
  rcases hforce with ⟨a₁, C, ha₁, ha₁a₀, hforceBounds, hmixed⟩
  obtain ⟨hbarcont, hbarpos, hbarmono, hbarlower, hbarsmall⟩ :=
    cuspModulus ω hωpos hωmono hω0 hωsmall
  let modulusbar : ℝ → ℝ := cuspModulusEnvelope ω
  have hbarzero : modulusbar 0 = 0 := by
    simp [modulusbar, cuspModulusEnvelope]
  have hsmall_eventually :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), modulusbar t / t < 1 / 8 := by
    simpa [modulusbar] using hbarsmall.eventually (Iio_mem_nhds (by norm_num))
  have hsmall_nhds :
      ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Set.Ioi 0 → modulusbar t / t < 1 / 8 :=
    eventually_nhdsWithin_iff.mp hsmall_eventually
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp hsmall_nhds
  refine ⟨Ψ, Hs, a₀, r₀, rs, Y₀, g, G, ω, ?_⟩
  refine ⟨ha₀, hYopen, hYconv, h0Y, hgconv, hGconv, hgpos, hGpos, hg0, hG0,
    hωmono, hωpos, hω0, hωsmall, hsplit, hr₀, hcompact, hsubY, hrs, hrsr₀,
    hmodrs, ?_⟩
  refine ⟨ηs, ε₁, Os, hηs, hε₁, hqaOs, hqbnot, hOsC1, hfinite, hfrontier,
    hinside, hgap, a₁, C, ha₁, ha₁a₀, hforceBounds, hmixed, ?_⟩
  refine ⟨modulusbar, ?_, ?_, hbarzero, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rfl
  · simpa [modulusbar] using hbarcont
  · intro t ht
    simpa [modulusbar] using hbarpos t ht
  · simpa [modulusbar] using hbarmono
  · intro t ht
    refine ⟨?_, ?_⟩
    · simpa [modulusbar] using hbarlower t ht
    · exact cuspModulusTransport_envelope_upper ω hωpos hωmono t ht
  · simpa [modulusbar] using hbarsmall
  · intro r hr
    let r' : ℝ := min (r / 2) (min (rs / 2) (δ / 2))
    let η' : ℝ := min ηs (7 * r' / 8)
    have hr'pos : 0 < r' := by
      dsimp [r']
      positivity
    have hr'lt : r' < r := by
      dsimp [r']
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr'rs : r' ≤ rs := by
      dsimp [r']
      exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith))
    have hr'δ : r' < δ := by
      dsimp [r']
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
    have hmodsmall : ∀ t ∈ Set.Icc 0 r', modulusbar t ≤ t / 8 := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        simp [hbarzero]
      have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have htdist : dist t 0 < δ := by
        simpa [Real.dist_eq, abs_of_pos htpos] using lt_of_le_of_lt ht.2 hr'δ
      have hratio := hnear htdist htpos
      have hmul := (div_lt_iff₀ htpos).mp hratio
      exact le_of_lt (by nlinarith [hmul])
    have hη'pos : 0 < η' := by
      dsimp [η']
      positivity
    have hη'ηs : η' ≤ ηs := by
      dsimp [η']
      exact min_le_left _ _
    have hη'r : η' ≤ 7 * r' / 8 := by
      dsimp [η']
      exact min_le_right _ _
    refine ⟨r', η', hr'pos, hr'lt, hη'pos, hη'ηs, hmodsmall, ?_⟩
    intro q hq
    by_cases hqold : q ∈ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs}))
    · obtain ⟨z, hz, hqz⟩ := hqold
      obtain ⟨w, hw, rfl⟩ := hz
      rcases w with ⟨s, y⟩
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hw
      rw [hw.1] at hqz
      have hyY : y ∈ Y₀ := hsubY (subset_closure (show y ∈ {y | G y < r₀} by
        change G y < r₀
        exact lt_of_lt_of_le hw.2 hrsr₀))
      have hGy : 0 ≤ G y := hGpos y
      have hnotSmall : ¬ G y < r' := by
        intro hsmall
        apply hq.2
        refine ⟨WithLp.toLp 2 (0, y), ?_, hqz⟩
        refine ⟨(0, y), ?_, rfl⟩
        exact ⟨by simp, hsmall⟩
      have hr'Gy : r' ≤ G y := le_of_not_gt hnotSmall
      have happrox := hsplit 0 (by constructor <;> linarith) y hyY
      have happrox' : |U q - (Hs + G y)| ≤ ω (G y) := by
        simpa [hg0, hω0, hqz] using happrox
      have hωGy : ω (G y) ≤ G y / 8 := hmodrs (G y) ⟨hGy, le_of_lt hw.2⟩
      have hlocal : Hs + 7 * G y / 8 ≤ U q := by
        have hlow := (abs_le.mp happrox').1
        nlinarith
      have hbound : Hs + 7 * r' / 8 ≤ U q := by
        nlinarith [mul_le_mul_of_nonneg_left hr'Gy (by norm_num : 0 ≤ (7 : ℝ) / 8)]
      exact le_trans (by linarith [hη'r]) hbound
    · have hgapq : Hs + ηs ≤ U q := hgap q ⟨hq.1, hqold⟩
      exact le_trans (by linarith [hη'ηs]) hgapq

end GKEK.Internal.Assembly

end
