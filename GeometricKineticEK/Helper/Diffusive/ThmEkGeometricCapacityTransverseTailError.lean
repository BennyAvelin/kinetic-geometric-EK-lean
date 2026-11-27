/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsFieldTransverseCutoff
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProfileMassLowerBounds

/-!
# Error on the complementary transverse tail

The transverse tail error step in the proof of Theorem (thm:ek-geometric-capacity). On the part
`{G ≥ δ_ε/32}` of the transverse section the side-value replacement error in the first pairing `P_ε`
is dominated by `E_ε ≤ C ε^{-(2d-1)} e^{-δ_ε/(128ε)} K_ε = o(K_ε)`.

The proof follows the manuscript: `|h̃_ε - 1_{s<0}| ≤ 1` for the selected forward potential,
`|R| ≤ ω(g) + ω(G)` with `ω(g) ≤ ω(2δ_ε) ≤ δ_ε/256` on the support of `ψ_ε'` and `ω(G) ≤ G/8`,
the total unsigned variation `∫|ψ_ε'| ≤ 2` of the monotone-on-each-side cutoff, the polynomial
lower bound `Z_{G,ε} ≥ c ε^{2d-1}` of `profileMassLowerBounds`, and `L_ε/I_{g,ε} → 1` of
`kineticCsNorm`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- A nonnegative convex function vanishing at `0` is nondecreasing along rays from `0`. -/
private theorem tte_convex_scale_le {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hg0 : ∀ s, 0 ≤ g s)
    (hgz : g 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : ℝ) : g (t * x) ≤ g x := by
  have h := hg.2 (mem_univ x) (mem_univ (0 : ℝ)) ht0 (sub_nonneg.2 ht1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, hgz] at h
  nlinarith [hg0 x]

private theorem tte_convex_monotoneOn_nonneg {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hg0 : ∀ s, 0 ≤ g s) (hgz : g 0 = 0) : MonotoneOn g (Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (le_trans ha hab) with h | h
  · have : a = b := by linarith [mem_Ici.1 ha]
    rw [this]
  · have := tte_convex_scale_le hg hg0 hgz (t := a / b) (div_nonneg ha h.le)
      ((div_le_one h).2 hab) b
    rwa [div_mul_cancel₀ _ h.ne'] at this

private theorem tte_convex_antitoneOn_nonpos {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    (hg0 : ∀ s, 0 ≤ g s) (hgz : g 0 = 0) : AntitoneOn g (Iic 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le (mem_Iic.1 ha) with h | h
  · have : b = a := by linarith [mem_Iic.1 hb]
    rw [this]
  · have := tte_convex_scale_le hg hg0 hgz (t := b / a)
      (div_nonneg_of_nonpos (mem_Iic.1 hb) h.le) ((div_le_one_of_neg h).2 hab) a
    rwa [div_mul_cancel₀ _ h.ne] at this


private theorem tte_monotone_abs_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : MonotoneOn f (Icc a b)) :
    IntervalIntegrable (fun x => |deriv f x|) volume a b ∧
      ∫ x in a..b, |deriv f x| ≤ f b - f a := by
  have hf' : MonotoneOn f (uIcc a b) := by rwa [uIcc_of_le hab]
  have hnonneg : ∀ x ∈ Ioo a b, 0 ≤ deriv f x := by
    intro x hx
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    exact hf.derivWithin_nonneg
  have hint : IntervalIntegrable (deriv f) volume a b := hf'.intervalIntegrable_deriv
  refine ⟨hint.abs, ?_⟩
  have heq : ∫ x in a..b, |deriv f x| = ∫ x in a..b, deriv f x := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun x hx => abs_of_nonneg (hnonneg x hx)
  rw [heq]
  have hmem := hf'.intervalIntegral_deriv_mem_uIcc
  have hfab : f a ≤ f b := hf (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [uIcc_of_le (by linarith)] at hmem
  exact hmem.2

private theorem tte_antitone_abs_deriv {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AntitoneOn f (Icc a b)) :
    IntervalIntegrable (fun x => |deriv f x|) volume a b ∧
      ∫ x in a..b, |deriv f x| ≤ f a - f b := by
  have h := tte_monotone_abs_deriv hab (f := fun x => -f x)
    (fun x hx y hy hxy => neg_le_neg (hf hx hy hxy))
  have hd : ∀ x, deriv (fun x => -f x) x = -deriv f x := fun x => deriv.fun_neg
  simp only [hd, abs_neg] at h
  exact ⟨h.1, by linarith [h.2]⟩

/-- The scaled cutoff profile `ψ = θ(g/δ)` has total unsigned derivative mass at most two on the
bridge interval. -/
private theorem tte_cutoff_variation (θ : KineticProfileCutoff) {g : ℝ → ℝ} {δ sm sp : ℝ}
    (hg : ConvexOn ℝ univ g) (hg0 : ∀ s, 0 ≤ g s) (hgz : g 0 = 0) (hδ : 0 < δ)
    (hsm : sm < 0) (hsp : 0 < sp) (hgsm : 2 * δ ≤ g sm) (hgsp : 2 * δ ≤ g sp) :
    IntegrableOn (fun s => |deriv (fun s => θ.toFun (g s / δ)) s|) (Ioo sm sp) ∧
      ∫ s in Ioo sm sp, |deriv (fun s => θ.toFun (g s / δ)) s| ≤ 2 := by
  set ψ : ℝ → ℝ := fun s => θ.toFun (g s / δ) with hψ
  have harg : ∀ s, g s / δ ∈ Ici (0 : ℝ) := fun s => mem_Ici.2 (div_nonneg (hg0 s) hδ.le)
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ, hgz, zero_div]
    exact θ.one 0 ⟨le_rfl, zero_le_one⟩
  have hψend : ∀ s, 2 * δ ≤ g s → ψ s = 0 := by
    intro s hs
    apply θ.zero
    rw [le_div_iff₀ hδ]; linarith
  have hmono : MonotoneOn ψ (Icc sm 0) := by
    intro a ha b hb hab
    have := tte_convex_antitoneOn_nonpos hg hg0 hgz (show a ∈ Iic 0 from ha.2)
      (show b ∈ Iic 0 from hb.2) hab
    exact θ.antitone (harg b) (harg a) (div_le_div_of_nonneg_right this hδ.le)
  have hanti : AntitoneOn ψ (Icc 0 sp) := by
    intro a ha b hb hab
    have := tte_convex_monotoneOn_nonneg hg hg0 hgz (show a ∈ Ici 0 from ha.1)
      (show b ∈ Ici 0 from hb.1) hab
    exact θ.antitone (harg a) (harg b) (div_le_div_of_nonneg_right this hδ.le)
  obtain ⟨h1i, h1⟩ := tte_monotone_abs_deriv hsm.le hmono
  obtain ⟨h2i, h2⟩ := tte_antitone_abs_deriv hsp.le hanti
  rw [hψend sm hgsm, hψ0] at h1
  rw [hψend sp hgsp, hψ0] at h2
  have hi : IntervalIntegrable (fun x => |deriv ψ x|) volume sm sp :=
    h1i.trans h2i
  have hsplit : ∫ x in sm..sp, |deriv ψ x| =
      (∫ x in sm..0, |deriv ψ x|) + ∫ x in (0 : ℝ)..sp, |deriv ψ x| :=
    (intervalIntegral.integral_add_adjacent_intervals h1i h2i).symm
  have hlt : sm ≤ sp := by linarith
  refine ⟨?_, ?_⟩
  · have := (intervalIntegrable_iff_integrableOn_Ioo_of_le hlt).1 hi
    exact this
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt, hsplit]
    linarith


/-- Outside `{g ≤ 2δ}` the scaled cutoff profile vanishes identically nearby, so its derivative
is zero there. -/
private theorem tte_deriv_eq_zero (θ : KineticProfileCutoff) {g : ℝ → ℝ} {δ s : ℝ}
    (hgc : Continuous g) (hδ : 0 < δ) (hs : 2 * δ < g s) :
    deriv (fun s => θ.toFun (g s / δ)) s = 0 := by
  have hopen : IsOpen {t | 2 * δ < g t} := isOpen_lt continuous_const hgc
  have hev : (fun s => θ.toFun (g s / δ)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hs] with t ht
    apply θ.zero
    rw [le_div_iff₀ hδ]
    exact (show 2 * δ < g t from ht).le
  rw [hev.deriv_eq]
  simp

/-- The exponential factor on the transverse tail: the remainder bound
`|R| ≤ ω(g) + ω(G)`, `ω(g) ≤ δ/256`, `ω(G) ≤ G/8` and `G ≥ δ/32` give
`exp(-(G+R)/ε) ≤ exp(-δ/(128ε)) exp(-G/(2ε))`. -/
private theorem tte_exp_split {ε δ Gy Rv ωg ωG : ℝ} (hε : 0 < ε) (hR : |Rv| ≤ ωg + ωG)
    (hωg : ωg ≤ δ / 256) (hωG : ωG ≤ Gy / 8) (hG : (1 / 32 : ℝ) * δ ≤ Gy) :
    Real.exp (-(Gy + Rv) / ε) ≤ Real.exp (-δ / (128 * ε)) * Real.exp (-Gy / (2 * ε)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have hRv := (abs_le.1 hR).1
  have key : -(Gy + Rv) ≤ -δ / 128 - Gy / 2 := by linarith
  have h2 : -δ / (128 * ε) + -Gy / (2 * ε) = (-δ / 128 - Gy / 2) / ε := by
    field_simp
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right key hε.le


/-- The fixed-temperature estimate on the complementary transverse tail: the signed error is
dominated by the unsigned majorant, which is at most `2 e^{-δ/(128ε)} ∫_Y e^{-G/(2ε)}`. -/
private theorem tte_core_fixed {m : ℕ} (G : EuclideanSpace ℝ (Fin m) → ℝ) (g : ℝ → ℝ)
    (Rf : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (chi : EuclideanSpace ℝ (Fin m) → ℝ)
    (θ : KineticProfileCutoff) (Y : Set (EuclideanSpace ℝ (Fin m)))
    (hh : ℝ → EuclideanSpace ℝ (Fin m) → ℝ) (sm sp δ ε : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hgconv : ConvexOn ℝ univ g) (hgnn : ∀ s, 0 ≤ g s) (hgz : g 0 = 0)
    (hsm : sm < 0) (hsp : 0 < sp) (hgsm : 2 * δ ≤ g sm) (hgsp : 2 * δ ≤ g sp)
    (hGc : Continuous G)
    (hRc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => Rf p.1 p.2))
    (hchic : Continuous chi) (hchi : ∀ y, chi y ∈ Icc (0 : ℝ) 1)
    (hYm : MeasurableSet Y) (hYfin : volume Y ≠ ⊤)
    (hGnn : ∀ y, 0 ≤ G y)
    (hexp : ∀ s ∈ Ioo sm sp, ∀ y ∈ Y, g s ≤ 2 * δ → (1 / 32 : ℝ) * δ ≤ G y →
      Real.exp (-(G y + Rf s y) / ε) ≤ Real.exp (-δ / (128 * ε)) * Real.exp (-G y / (2 * ε)))
    (hhh : ∀ s y, 0 ≤ hh s y ∧ hh s y ≤ 1) :
    |∫ s in Ioo sm sp, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * δ ≤ G y},
        chi y * deriv (fun s => θ.toFun (g s / δ)) s * Real.exp (-(G y + Rf s y) / ε) *
          (hh s y - (if s < 0 then 1 else 0))| ≤
      ∫ s in Ioo sm sp, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * δ ≤ G y},
        chi y * |deriv (fun s => θ.toFun (g s / δ)) s| * Real.exp (-(G y + Rf s y) / ε) ∧
    ∫ s in Ioo sm sp, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * δ ≤ G y},
        chi y * |deriv (fun s => θ.toFun (g s / δ)) s| * Real.exp (-(G y + Rf s y) / ε) ≤
      2 * (Real.exp (-δ / (128 * ε)) * ∫ y in Y, Real.exp (-G y / (2 * ε))) := by
  classical
  set ψ' : ℝ → ℝ := fun s => deriv (fun s => θ.toFun (g s / δ)) s with hψ'
  set D : Set (EuclideanSpace ℝ (Fin m)) := {y | y ∈ Y ∧ (1 / 32 : ℝ) * δ ≤ G y} with hD
  have hgc : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hDm : MeasurableSet D :=
    hYm.inter (isClosed_le continuous_const hGc).measurableSet
  have hDY : D ⊆ Y := fun y hy => hy.1
  obtain ⟨hint, hvar⟩ := tte_cutoff_variation θ hgconv hgnn hgz hδ hsm hsp hgsm hgsp
  -- the weight
  set m' : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y => Real.exp (-δ / (128 * ε)) * Real.exp (-G y / (2 * ε)) with hm'
  have hmc : Continuous m' := by fun_prop
  have hmnn : ∀ y, 0 ≤ m' y := fun y => by positivity
  have hmbd : ∀ y, ‖m' y‖ ≤ Real.exp (-δ / (128 * ε)) := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hmnn y)]
    have : Real.exp (-G y / (2 * ε)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hGnn y)) (by positivity)
    calc m' y ≤ Real.exp (-δ / (128 * ε)) * 1 :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = _ := mul_one _
  have hmY : IntegrableOn m' Y :=
    Measure.integrableOn_of_bounded hYfin hmc.aestronglyMeasurable (ae_of_all _ hmbd)
  have hmD : IntegrableOn m' D := hmY.mono_set hDY
  set c0 : ℝ := ∫ y in Y, m' y with hc0
  have hc0nn : 0 ≤ c0 := setIntegral_nonneg hYm fun y _ => hmnn y
  have hc0eq : c0 = Real.exp (-δ / (128 * ε)) * ∫ y in Y, Real.exp (-G y / (2 * ε)) := by
    simp only [hc0, hm']
    rw [integral_const_mul]
  have hDc : ∫ y in D, m' y ≤ c0 :=
    setIntegral_mono_set hmY (ae_of_all _ hmnn) (ae_of_all _ hDY)
  -- the integrand
  set M : ℝ → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun s y => chi y * |ψ' s| * Real.exp (-(G y + Rf s y) / ε) with hM
  have hMnn : ∀ s y, 0 ≤ M s y := fun s y => by
    have := (hchi y).1
    positivity
  have hMle : ∀ s ∈ Ioo sm sp, ∀ y ∈ D, M s y ≤ |ψ' s| * m' y := by
    intro s hs y hy
    by_cases hgs : g s ≤ 2 * δ
    · have he := hexp s hs y hy.1 hgs hy.2
      have h1 : |ψ' s| * Real.exp (-(G y + Rf s y) / ε) ≤ |ψ' s| * m' y :=
        mul_le_mul_of_nonneg_left he (abs_nonneg _)
      have h2 : M s y = chi y * (|ψ' s| * Real.exp (-(G y + Rf s y) / ε)) := by
        simp only [hM]; ring
      rw [h2]
      exact (mul_le_of_le_one_left (by positivity) (hchi y).2).trans h1
    · have h0 : ψ' s = 0 := tte_deriv_eq_zero θ hgc hδ (not_le.1 hgs)
      simp [hM, h0]
  have hMmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin m) => M p.1 p.2) := by
    have h1 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) => chi p.2 :=
      hchic.measurable.comp measurable_snd
    have h2 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) => |ψ' p.1| :=
      continuous_abs.measurable.comp
        ((measurable_deriv (fun s => θ.toFun (g s / δ))).comp measurable_fst)
    have h3 : Measurable fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        Real.exp (-(G p.2 + Rf p.1 p.2) / ε) :=
      Real.measurable_exp.comp
        ((((hGc.measurable.comp measurable_snd).add hRc.measurable).neg).div_const ε)
    exact (h1.mul h2).mul h3
  set b : ℝ → ℝ := fun s => ∫ y in D, M s y with hb
  have hbnn : ∀ s, 0 ≤ b s := fun s => integral_nonneg fun y => hMnn s y
  have hMint : ∀ s ∈ Ioo sm sp, Integrable (M s) (volume.restrict D) := by
    intro s hs
    have hc : Continuous (M s) := by
      have : Continuous fun y => Rf s y := hRc.comp (continuous_const.prodMk continuous_id)
      simp only [hM]
      fun_prop
    refine Integrable.mono' (hmD.const_mul |ψ' s|) hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hDm] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hMnn s y)]
    exact hMle s hs y hy
  have hble : ∀ s ∈ Ioo sm sp, b s ≤ |ψ' s| * c0 := by
    intro s hs
    have h1 : b s ≤ ∫ y in D, |ψ' s| * m' y :=
      integral_mono_of_nonneg (ae_of_all _ fun y => hMnn s y) (hmD.const_mul _)
        ((ae_restrict_iff' hDm).2 (ae_of_all _ fun y hy => hMle s hs y hy))
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hDc (abs_nonneg _))
  have hbmeas : AEStronglyMeasurable b (volume.restrict (Ioo sm sp)) :=
    (StronglyMeasurable.integral_prod_right (ν := volume.restrict D)
      (f := M) hMmeas.stronglyMeasurable).aestronglyMeasurable
  have hbint : IntegrableOn b (Ioo sm sp) := by
    refine Integrable.mono' (hint.mul_const c0) hbmeas ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbnn s)]
    exact hble s hs
  refine ⟨?_, ?_⟩
  · -- signed error against the unsigned majorant
    set F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ := fun s y =>
      chi y * ψ' s * Real.exp (-(G y + Rf s y) / ε) * (hh s y - (if s < 0 then 1 else 0)) with hF
    have hFle : ∀ s y, ‖F s y‖ ≤ M s y := by
      intro s y
      have hind : |hh s y - (if s < 0 then 1 else 0)| ≤ 1 := by
        rw [abs_le]
        have := hhh s y
        split_ifs <;> constructor <;> linarith [this.1, this.2]
      have h1 : F s y = (chi y * |ψ' s| * Real.exp (-(G y + Rf s y) / ε)) *
          ((if 0 ≤ ψ' s then 1 else -1) * (hh s y - (if s < 0 then 1 else 0))) := by
        simp only [hF]
        rcases le_total 0 (ψ' s) with h | h
        · rw [abs_of_nonneg h]; simp [h]
        · rcases eq_or_lt_of_le h with h' | h'
          · simp [h']
          · rw [abs_of_neg h']; simp [not_le.2 h']; ring
      rw [Real.norm_eq_abs, h1, abs_mul, abs_of_nonneg (hMnn s y)]
      have hsg : |(if 0 ≤ ψ' s then (1 : ℝ) else -1) *
          (hh s y - (if s < 0 then 1 else 0))| ≤ 1 := by
        rw [abs_mul]
        have : |(if 0 ≤ ψ' s then (1 : ℝ) else -1)| = 1 := by split_ifs <;> simp
        rw [this, one_mul]
        exact hind
      exact mul_le_of_le_one_right (hMnn s y) hsg
    have hinner : ∀ s ∈ Ioo sm sp, ‖∫ y in D, F s y‖ ≤ b s := fun s hs =>
      norm_integral_le_of_norm_le (hMint s hs) (ae_of_all _ fun y => hFle s y)
    have := norm_integral_le_of_norm_le hbint
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hinner))
    simpa only [Real.norm_eq_abs] using this
  · calc ∫ s in Ioo sm sp, b s ≤ ∫ s in Ioo sm sp, |ψ' s| * c0 :=
          setIntegral_mono_on hbint (hint.mul_const c0) measurableSet_Ioo hble
      _ = (∫ s in Ioo sm sp, |ψ' s|) * c0 := integral_mul_const _ _
      _ ≤ 2 * c0 := mul_le_mul_of_nonneg_right hvar hc0nn
      _ = _ := by rw [hc0eq]


/-- The strict sublevel set of a convex profile is an open interval around `0` whose endpoints
sit exactly at the level. -/
private theorem tte_sublevel_endpoints {g : ℝ → ℝ} {c r₀ : ℝ} (hg : ConvexOn ℝ univ g)
    (hgz : g 0 = 0) (hc : 0 < c) (hcr : c < r₀)
    (hbd : Bornology.IsBounded {s | g s < r₀}) :
    ∃ sm sp : ℝ, sm < 0 ∧ 0 < sp ∧ {s | g s < c} = Ioo sm sp ∧ g sm = c ∧ g sp = c := by
  have hgc : Continuous g := continuousOn_univ.mp (hg.continuousOn isOpen_univ)
  set S : Set ℝ := {s | g s < c} with hS
  have hSopen : IsOpen S := isOpen_lt hgc continuous_const
  have hSconv : Convex ℝ S := by simpa [hS] using hg.convex_lt c
  have hSsub : S ⊆ {s | g s < r₀} := fun s hs => lt_trans hs hcr
  have hSb : Bornology.IsBounded S := hbd.subset hSsub
  have h0 : (0 : ℝ) ∈ S := by simp [hS, hgz, hc]
  have hne : S.Nonempty := ⟨0, h0⟩
  have hord : S.OrdConnected := convex_iff_ordConnected.1 hSconv
  have hSeq : S = Ioo (sInf S) (sSup S) := by
    ext x
    constructor
    · intro hx
      have hxl : sInf S ≤ x := csInf_le hSb.bddBelow hx
      have hxu : x ≤ sSup S := le_csSup hSb.bddAbove hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSopen x hx
      refine ⟨lt_of_le_of_ne hxl ?_, lt_of_le_of_ne hxu ?_⟩
      · intro h
        have hmem : x - ε / 2 ∈ S := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [show x - ε / 2 - x = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
          linarith)
        have := csInf_le hSb.bddBelow hmem
        linarith
      · intro h
        have hmem : x + ε / 2 ∈ S := hball (by
          rw [Metric.mem_ball, Real.dist_eq]
          rw [show x + ε / 2 - x = ε / 2 by ring, abs_of_pos (by linarith)]
          linarith)
        have := le_csSup hSb.bddAbove hmem
        linarith
    · rintro ⟨hl, hu⟩
      obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne hl
      obtain ⟨b, hb, hxb⟩ := exists_lt_of_lt_csSup hne hu
      exact hord.out ha hb ⟨hax.le, hxb.le⟩
  have hclosed : IsClosed {s | g s ≤ c} := isClosed_le hgc continuous_const
  have hcl : closure S ⊆ {s | g s ≤ c} :=
    closure_minimal (fun s hs => (show g s < c from hs).le) hclosed
  have hinf : sInf S ∈ closure S := csInf_mem_closure hne hSb.bddBelow
  have hsup : sSup S ∈ closure S := csSup_mem_closure hne hSb.bddAbove
  have hinf_nmem : sInf S ∉ S := fun h => lt_irrefl _ ((Set.ext_iff.1 hSeq _).1 h).1
  have hsup_nmem : sSup S ∉ S := fun h => lt_irrefl _ ((Set.ext_iff.1 hSeq _).1 h).2
  refine ⟨sInf S, sSup S, ?_, ?_, hSeq, ?_, ?_⟩
  · exact ((Set.ext_iff.1 hSeq _).1 h0).1
  · exact ((Set.ext_iff.1 hSeq _).1 h0).2
  · exact le_antisymm (hcl hinf) (not_lt.1 hinf_nmem)
  · exact le_antisymm (hcl hsup) (not_lt.1 hsup_nmem)

/-- The selected forward potential takes values in `[0,1]`. -/
private theorem tte_selectedForward_mem_Icc {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (A B : Set (GKEK.Phase d)) (x : GKEK.Phase d) :
    0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1 := by
  unfold GKEK.Internal.Wells.selectedForwardPotential
  rcases hc : GKEK.Internal.Wells.chosenPotentialSelectionData U γ ε A B with _ | data
  · simp
  · simp only
    obtain ⟨-, -, -, -, -, -, -, hbd, -⟩ := data.fullSpecification
    exact ⟨(hbd x).2.2.1, (hbd x).2.2.2⟩

/-- The Hamiltonian is continuous for a locally Lipschitz potential. -/
private theorem tte_ham_continuous {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
    exact continuous_fst.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
    exact continuous_snd.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hU.continuous.comp hqcont).add ((hpcont.norm.pow 2).div_const 2)


/-- The transverse tail error step in the proof of Theorem (thm:ek-geometric-capacity). Error on the
complementary transverse tail `{G ≥ δ_ε/32}`: eventually in `ε ↓ 0` the signed side-value
replacement integral `J_ε` is bounded by the unsigned majorant `E_ε`, which is at most
`C ε^{-(2d-1)} e^{-δ_ε/(128ε)} K_ε`, and `E_ε / K_ε → 0`. -/
theorem transverseTailError {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0 < γ) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (etaA etaB : ℝ → Measure (GKEK.Phase d))
    (hSource : ∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε))
    (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | (selectedSaddleLongitudinalProfile hSaddle) s < 4 * rtilde} ∧
      Y = {y | (selectedSaddleTransverseProfile hSaddle) y < rtilde})
    (theta : KineticProfileCutoff) (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi ⊆ Y ∧
      (∀ y, chi y ∈ Set.Icc (0 : ℝ) 1)) :
    let g := selectedSaddleLongitudinalProfile hSaddle
    let G := selectedSaddleTransverseProfile hSaddle
    let R := selectedSaddleRemainder hSaddle
    let delta := selectedSaddleDefectScale hSaddle
    let L := fun ε => ∫ s in I, theta.toFun (g s / delta ε) * Real.exp (-g s / ε)
    let K := fun ε => modelCapacity ε a Hstar (transverseProfileIntegral G Y ε)
      (profileIntegral g I ε)
    let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let J := fun ε => (ε * a * Real.exp (-Hstar / ε) / L ε) *
      ∫ s in I, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y},
        chi y * deriv (fun s => theta.toFun (g s / delta ε)) s * Real.exp (-(G y + R s y) / ε) *
          (h ε (z + P (WithLp.toLp 2 (s, y))) - (if s < 0 then 1 else 0)) ∂volume ∂volume
    let E := fun ε => (ε * a * Real.exp (-Hstar / ε) / L ε) *
      ∫ s in I, ∫ y in {y | y ∈ Y ∧ (1 / 32 : ℝ) * delta ε ≤ G y},
        chi y * |deriv (fun s => theta.toFun (g s / delta ε)) s| *
          Real.exp (-(G y + R s y) / ε) ∂volume ∂volume
    ∃ C : ℝ, 0 < C ∧ (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ 0 < K ε ∧ |J ε| ≤ E ε ∧
      E ε ≤ C * ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε) ∧
        Tendsto (fun ε => E ε / K ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  obtain ⟨hchart, hp1, hp2, hp3, hp4, hp5⟩ := kineticCsNormSelectedProfileSource hSaddle
  have hspec := selectedSaddleDefectScale_spec hSaddle
  intro g G R delta L K h J Etail
  have hR : ∀ s y, R s y = GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y) :=
    fun s y => rfl
  obtain ⟨hrt, hrs⟩ := hScale
  obtain ⟨hr0, hgconv, hGconv, hgnn⟩ := hp1
  obtain ⟨hGnn, hgz, hGz, hgbd⟩ := hp2
  obtain ⟨hGbd, hHs, hωmono, hωnn⟩ := hp3
  obtain ⟨hω0, hωlim, hRbd, hrs0⟩ := hp4
  obtain ⟨h4rs, hωeighth, -⟩ := hp5
  obtain ⟨-, hnp, -, hadef, -⟩ := hchart
  have ha : 0 < a := by rw [hadef]; exact mul_pos hγ (pow_pos (norm_pos_iff.2 hnp) 2)
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      exact absurd (Subsingleton.elim _ _) hnp
    · exact h0
  obtain ⟨hδpos, hδmono, hδlim, hδratio, -⟩ := hspec
  set r₀ := selectedSaddleProfileRadius hSaddle with hr₀def
  set wm := selectedSaddleProfileModulus hSaddle with hwmdef
  have hrt_rs : rtilde < rstar := by linarith
  have h4rt : 4 * rtilde < r₀ := by linarith
  have hrt_r0 : rtilde < r₀ := by linarith
  have hgc : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGc : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  -- the bridge interval
  obtain ⟨sm, sp, hsm, hsp, hIeq, hgsm, hgsp⟩ :=
    tte_sublevel_endpoints (g := g) (c := 4 * rtilde) hgconv hgz (by linarith) h4rt hgbd
  have hI : I = Ioo sm sp := hIY.1.trans hIeq
  -- a transverse cutoff with the full set of source properties, to invoke the norm result
  obtain ⟨chi', hc1, hc2, hc3, hc4, hc5, hc6⟩ :=
    transverseCutoff_exists G r₀ rtilde ⟨hrt, hrt_r0⟩ hGconv hGnn hGz hGbd
  have hchi' : ContDiff ℝ ∞ chi' ∧ HasCompactSupport chi' ∧ tsupport chi' ⊆ Y ∧
      (∀ y, chi' y ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ y, G y ≤ rtilde / 2 → chi' y = 1) ∧
      (∀ y, 3 * rtilde / 4 ≤ G y → chi' y = 0) :=
    ⟨hc1, hc2, by rw [hIY.2]; exact hc4, hc3, hc5, hc6⟩
  have hnorm := kineticCsNorm hd U γ a hγ qa qb z n E P I Y Hstar rstar IY hStanding hSaddle
    rtilde ⟨hrt, hrs⟩ hIY theta sm sp ⟨hI, hIY.1, hgsm, hgsp⟩ chi' hchi'
  obtain ⟨hpos, hratio, -⟩ := hnorm
  obtain ⟨c, ε₀, hc, hε₀, hZ⟩ := profileMassLowerBounds hd0 g G r₀ rtilde ⟨hrt, h4rt⟩ hgconv
    hGconv hgnn hGnn hgz hGz hgbd hGbd
  -- eventual facts
  have hpos' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ 0 < profileIntegral g I ε ∧
      0 < transverseProfileIntegral G Y ε ∧ 0 < K ε := hpos
  have hratio' : Tendsto (fun ε => L ε / profileIntegral g I ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := hratio
  have hev2 := hratio'.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  have hev3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ :=
    mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε => hε.2
  have hev4 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε < rtilde := hδlim.eventually (gt_mem_nhds hrt)
  have hev5 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), wm (2 * delta ε) ≤ delta ε / 256 := by
    have h2 : Tendsto (fun ε => 2 * delta ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using hδlim.const_mul 2
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos two_pos (hδpos ε hε)
    have h3 := (hωlim.comp h2).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 512 by norm_num))
    filter_upwards [h3, self_mem_nhdsWithin] with ε hε hεpos
    replace hεpos : 0 < ε := hεpos
    have hδ := hδpos ε hεpos
    have h4 : wm (2 * delta ε) / (2 * delta ε) < 1 / 512 := hε
    rw [div_lt_iff₀ (by positivity)] at h4
    linarith
  have hev7 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 * (d : ℝ) - 1 + 1) * Real.log (1 / ε) ≤ delta ε / (128 * ε) := by
    have h1 := hδratio.eventually_ge_atTop (128 * (2 * (d : ℝ) - 1 + 1))
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε => hε.2
    filter_upwards [h1, h2, self_mem_nhdsWithin] with ε h1 h2 hεpos
    replace hεpos : 0 < ε := hεpos
    have hlog : 0 < Real.log (1 / ε) :=
      Real.log_pos (by rw [lt_div_iff₀ hεpos]; linarith)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    rw [le_div_iff₀ (mul_pos hεpos hlog)] at h1
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have htail : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) ≤ ε := by
    filter_upwards [hev7, self_mem_nhdsWithin] with ε hε hεpos
    replace hεpos : 0 < ε := hεpos
    have h1 : Real.exp (-delta ε / (128 * ε)) ≤ Real.exp ((2 * (d : ℝ) - 1 + 1) * Real.log ε) := by
      apply Real.exp_le_exp.2
      have hl : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      rw [hl] at hε
      have h : -delta ε / (128 * ε) = -(delta ε / (128 * ε)) := by ring
      rw [h]
      linarith
    have h2 : ε ^ (-(2 * (d : ℝ) - 1)) = Real.exp (Real.log ε * (-(2 * (d : ℝ) - 1))) :=
      Real.rpow_def_of_pos hεpos _
    calc ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε))
        ≤ ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp ((2 * (d : ℝ) - 1 + 1) * Real.log ε) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hεpos.le _)
      _ = ε := by
          rw [h2, ← Real.exp_add]
          have : Real.log ε * (-(2 * (d : ℝ) - 1)) + (2 * (d : ℝ) - 1 + 1) * Real.log ε =
              Real.log ε := by ring
          rw [this, Real.exp_log hεpos]
  -- the transverse region
  have hYeq : Y = {y | G y < rtilde} := hIY.2
  have hYm : MeasurableSet Y := by
    rw [hYeq]; exact (isOpen_lt hGc continuous_const).measurableSet
  have hYbd : Bornology.IsBounded Y :=
    hGbd.subset (by rw [hYeq]; exact fun y hy => lt_trans hy hrt_r0)
  have hYfin : volume Y ≠ ⊤ := hYbd.measure_lt_top.ne
  have hchic : Continuous chi := hchi.1.continuous
  have hRc : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R p.1 p.2) := by
    have hham := tte_ham_continuous hStanding.lip
    have hlin : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 (p.1, p.2))) :=
      continuous_const.add (P.continuous.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.continuous)
    have : (fun p : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) => R p.1 p.2) = fun p =>
        GKEK.ham U (z + P (WithLp.toLp 2 (p.1, p.2))) - (Hstar - g p.1 + G p.2) :=
      funext fun p => hR p.1 p.2
    rw [this]
    exact (hham.comp hlin).sub
      ((continuous_const.sub (hgc.comp continuous_fst)).add (hGc.comp continuous_snd))
  set V : ℝ := volume.real Y with hVdef
  have hV : 0 ≤ V := measureReal_nonneg
  have hmain : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < L ε ∧ 0 < K ε ∧ |J ε| ≤ Etail ε ∧
      Etail ε ≤ (4 * V / c + 1) * ε ^ (-(2 * (d : ℝ) - 1)) *
        Real.exp (-delta ε / (128 * ε)) * K ε := by
    filter_upwards [hpos', hev2, hev3, hev4, hev5, self_mem_nhdsWithin] with
      ε hp hr hε₀' hδs hωs hεpos
    replace hεpos : 0 < ε := hεpos
    obtain ⟨hL, hIpos, hZpos, hK⟩ := hp
    have hδ := hδpos ε hεpos
    have hexp : ∀ s ∈ Ioo sm sp, ∀ y ∈ Y, g s ≤ 2 * delta ε → (1 / 32 : ℝ) * delta ε ≤ G y →
        Real.exp (-(G y + R s y) / ε) ≤
          Real.exp (-delta ε / (128 * ε)) * Real.exp (-G y / (2 * ε)) := by
      intro s hs y hy hgs hGy
      have hgs4 : g s < 4 * rtilde := (Set.ext_iff.1 hIeq s).2 hs
      have hy' : G y < rtilde := by
        have := hy; rw [hYeq] at this; exact this
      have hb : |R s y| ≤ wm (g s) + wm (G y) := by
        rw [hR]; exact hRbd s y (by linarith) (by linarith)
      have hwg : wm (g s) ≤ delta ε / 256 := by
        have hmono := hωmono ⟨hgnn s, by linarith⟩ ⟨by positivity, by linarith⟩ hgs
        linarith
      have hwG : wm (G y) ≤ G y / 8 := hωeighth (G y) ⟨hGnn y, by linarith⟩
      exact tte_exp_split hεpos hb hwg hwG hGy
    have hcore := tte_core_fixed G g R chi theta Y
      (fun s y => h ε (z + P (WithLp.toLp 2 (s, y)))) sm sp (delta ε) ε hεpos hδ hgconv hgnn hgz
      hsm hsp (by rw [hgsm]; linarith) (by rw [hgsp]; linarith) hGc hRc hchic hchi.2.2.2 hYm hYfin
      hGnn hexp (fun s y => tte_selectedForward_mem_Icc U γ ε A B _)
    have hL' : 0 < L ε := hL
    have hpre : 0 ≤ ε * a * Real.exp (-Hstar / ε) / L ε := by positivity
    have hJE : |J ε| ≤ Etail ε := by
      change |ε * a * Real.exp (-Hstar / ε) / L ε * _| ≤ ε * a * Real.exp (-Hstar / ε) / L ε * _
      rw [abs_mul, abs_of_nonneg hpre, hI]
      exact mul_le_mul_of_nonneg_left hcore.1 hpre
    have hEb : Etail ε ≤ ε * a * Real.exp (-Hstar / ε) / L ε *
        (2 * (Real.exp (-delta ε / (128 * ε)) * ∫ y in Y, Real.exp (-G y / (2 * ε)))) := by
      change ε * a * Real.exp (-Hstar / ε) / L ε * _ ≤ _
      rw [hI]
      exact mul_le_mul_of_nonneg_left hcore.2 hpre
    have hIpos' : 0 < profileIntegral g I ε := hIpos
    have hK' : 0 < K ε := hK
    have hr' : 1 / 2 < L ε / profileIntegral g I ε := hr
    have hIL : profileIntegral g I ε ≤ 2 * L ε := by
      have h2 : 1 / 2 * profileIntegral g I ε < L ε := (lt_div_iff₀ hIpos').1 hr'
      linarith
    have hZ' : c * ε ^ (2 * d - 1) ≤ transverseProfileIntegral G Y ε := by
      unfold transverseProfileIntegral
      rw [hYeq]
      exact (hZ ε hεpos hε₀').2
    have hKdef : K ε = ε * a * Real.exp (-Hstar / ε) * transverseProfileIntegral G Y ε /
        profileIntegral g I ε := rfl
    have hX : 0 ≤ ε * a * Real.exp (-Hstar / ε) := by positivity
    have hKI : K ε * profileIntegral g I ε =
        ε * a * Real.exp (-Hstar / ε) * transverseProfileIntegral G Y ε := by
      rw [hKdef]; field_simp
    have hcN : 0 < c * ε ^ (2 * d - 1) := by positivity
    have h1 : ε * a * Real.exp (-Hstar / ε) / L ε ≤ 2 * K ε / (c * ε ^ (2 * d - 1)) := by
      rw [div_le_div_iff₀ hL' hcN]
      calc ε * a * Real.exp (-Hstar / ε) * (c * ε ^ (2 * d - 1))
          ≤ ε * a * Real.exp (-Hstar / ε) * transverseProfileIntegral G Y ε :=
            mul_le_mul_of_nonneg_left hZ' hX
        _ = K ε * profileIntegral g I ε := hKI.symm
        _ ≤ K ε * (2 * L ε) := mul_le_mul_of_nonneg_left hIL hK'.le
        _ = 2 * K ε * L ε := by ring
    have hIntY : ∫ y in Y, Real.exp (-G y / (2 * ε)) ≤ V := by
      have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Y)
        (f := fun y => Real.exp (-G y / (2 * ε))) (C := 1) hYbd.measure_lt_top (fun y _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (hGnn y)) (by positivity))
      calc ∫ y in Y, Real.exp (-G y / (2 * ε)) ≤ ‖∫ y in Y, Real.exp (-G y / (2 * ε))‖ :=
            le_abs_self _
        _ ≤ 1 * volume.real Y := this
        _ = V := one_mul _
    have hA : ε ^ (-(2 * (d : ℝ) - 1)) = (ε ^ (2 * d - 1))⁻¹ := by
      rw [Real.rpow_neg hεpos.le, ← Real.rpow_natCast]
      congr 2
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have he : 0 < Real.exp (-delta ε / (128 * ε)) := Real.exp_pos _
    have hApos : 0 < ε ^ (-(2 * (d : ℝ) - 1)) := Real.rpow_pos_of_pos hεpos _
    refine ⟨hL', hK', hJE, ?_⟩
    calc Etail ε ≤ ε * a * Real.exp (-Hstar / ε) / L ε *
          (2 * (Real.exp (-delta ε / (128 * ε)) * ∫ y in Y, Real.exp (-G y / (2 * ε)))) := hEb
      _ ≤ ε * a * Real.exp (-Hstar / ε) / L ε *
          (2 * (Real.exp (-delta ε / (128 * ε)) * V)) :=
          mul_le_mul_of_nonneg_left (by gcongr) hpre
      _ ≤ 2 * K ε / (c * ε ^ (2 * d - 1)) * (2 * (Real.exp (-delta ε / (128 * ε)) * V)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (4 * V / c) * ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε := by
          rw [hA]; field_simp; ring
      _ ≤ (4 * V / c + 1) * ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε := by
          have hnn : 0 ≤ ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε := by
            positivity
          have : (4 * V / c + 1) * ε ^ (-(2 * (d : ℝ) - 1)) *
              Real.exp (-delta ε / (128 * ε)) * K ε =
              (4 * V / c) * ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε +
                ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε)) * K ε := by ring
          rw [this]
          linarith
  have hC : 0 < 4 * V / c + 1 := by
    have := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hV) hc.le
    linarith
  refine ⟨4 * V / c + 1, hC, hmain, ?_⟩
  have hup : Tendsto (fun ε : ℝ => (4 * V / c + 1) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ => (4 * V / c + 1) * ε) (𝓝 0) (𝓝 ((4 * V / c + 1) * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  refine squeeze_zero' ?_ ?_ hup
  · filter_upwards [hmain] with ε hm
    exact div_nonneg ((abs_nonneg _).trans hm.2.2.1) hm.2.1.le
  · filter_upwards [hmain, htail] with ε hm ht
    rw [div_le_iff₀ hm.2.1]
    have hKpos := hm.2.1
    calc Etail ε ≤ (4 * V / c + 1) * ε ^ (-(2 * (d : ℝ) - 1)) *
          Real.exp (-delta ε / (128 * ε)) * K ε := hm.2.2.2
      _ = (4 * V / c + 1) * (ε ^ (-(2 * (d : ℝ) - 1)) * Real.exp (-delta ε / (128 * ε))) * K ε := by
          ring
      _ ≤ (4 * V / c + 1) * ε * K ε := by gcongr

end GKEK.Internal.Diffusive
