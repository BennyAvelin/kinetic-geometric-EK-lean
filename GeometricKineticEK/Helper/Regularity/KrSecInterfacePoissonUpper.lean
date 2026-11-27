/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmA
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Algebra.Order.Field

/-! # The Poisson interface upper bound -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem poissonUpperCylinderRadiusMono {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrr : r ≤ R)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  have h2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have h3 : r ^ 3 ≤ R ^ 3 := by gcongr
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, hq.trans_le h3, hp.trans_le hrr⟩
  calc
    z₀.1 - R ^ 2 ≤ z₀.1 - r ^ 2 := by linarith
    _ < z.1 := ht

private theorem poissonUpperOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have htime₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htime₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hqv : Continuous fun z : ℝ × GKEK.Phase d =>
      z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p := by
    exact hq.sub continuous_const |>.sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hqnorm : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := continuous_norm.comp hqv
  have hpv : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - z₀.2.p :=
    hp.sub continuous_const
  exact htime₁.inter (htime₂.inter
    ((isOpen_lt hqnorm continuous_const).inter
      (isOpen_lt (continuous_norm.comp hpv) continuous_const)))

private theorem poissonUpperOpenCylinderSubset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder,
    Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, le_of_lt hz.2.1, hz.2.2.1, hz.2.2.2⟩

private theorem poissonUpperAeLeContinuous {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {V : Set X} {f g : X → ℝ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : ContinuousOn g V)
    (hle : ∀ᵐ x ∂μ.restrict V, f x ≤ g x) :
    ∀ x ∈ V, f x ≤ g x := by
  have hmin : ContinuousOn (fun x => min (f x) (g x)) V := hf.inf hg
  have hae : (fun x => min (f x) (g x)) =ᵐ[μ.restrict V] f := by
    filter_upwards [hle] with x hx
    exact min_eq_left hx
  have heq := Measure.eqOn_open_of_ae_eq hae hV hmin hf
  intro x hx
  rw [← heq hx]
  exact min_le_right (f x) (g x)

private theorem poissonUpperContinuousRepresentativeBound {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d)
    (f g : ℝ × GKEK.Phase d → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hg : ContinuousOn g (GKEK.kineticCylinder r hr z₀))
    (heq : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), g z = f z)
    (hnonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), 0 ≤ f z)
    (hupper : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), f z ≤ K) :
    |g z₀| ≤ K := by
  let U := GKEK.kineticOpenCylinder r hr z₀
  let c : ℝ → ℝ × GKEK.Phase d := fun s =>
    (z₀.1 - s, GKEK.Phase.mk (z₀.2.q - s • z₀.2.p) z₀.2.p)
  let s : ℕ → ℝ := fun n => r ^ 2 / ((n : ℝ) + 2)
  have hUopen : IsOpen U := poissonUpperOpenCylinderIsOpen r hr z₀
  have hUsub : U ⊆ GKEK.kineticCylinder r hr z₀ :=
    poissonUpperOpenCylinderSubset r hr z₀
  have hz₀Q : z₀ ∈ GKEK.kineticCylinder r hr z₀ := by
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq,
      GKEK.Phase.q, GKEK.Phase.p]
    refine ⟨sub_lt_self _ (sq_pos_of_pos hr), le_rfl, ?_, ?_⟩
    · simpa using pow_pos hr 3
    · simpa using hr
  have hgU : ContinuousOn g U := hg.mono hUsub
  have heqU : ∀ᵐ z ∂volume.restrict U, g z = f z :=
    ae_mono (Measure.restrict_mono_set volume hUsub) heq
  have hnonnegU : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z :=
    ae_mono (Measure.restrict_mono_set volume hUsub) hnonneg
  have hupperU : ∀ᵐ z ∂volume.restrict U, f z ≤ K :=
    ae_mono (Measure.restrict_mono_set volume hUsub) hupper
  have hgUpper : ∀ᵐ z ∂volume.restrict U, g z ≤ K := by
    filter_upwards [heqU, hupperU] with z heqz hupperz
    rw [heqz]
    exact hupperz
  have hgNonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ g z := by
    filter_upwards [heqU, hnonnegU] with z heqz hnonnegz
    rw [heqz]
    exact hnonnegz
  have hpointUpper := poissonUpperAeLeContinuous hUopen hgU continuousOn_const hgUpper
  have hpointNonneg := poissonUpperAeLeContinuous hUopen continuousOn_const hgU hgNonneg
  have hc0 : c 0 = z₀ := by
    dsimp [c]
    simp only [zero_smul, sub_zero]
    apply Prod.ext
    · simp
    · change GKEK.Phase.mk z₀.2.q z₀.2.p = z₀.2
      change WithLp.toLp 2 (WithLp.ofLp z₀.2) = z₀.2
      exact WithLp.toLp_ofLp 2 z₀.2
  have hc : Continuous c := by
    dsimp [c]
    fun_prop [GKEK.Phase.mk]
  have hspos (n : ℕ) : 0 < s n := by
    dsimp [s]
    positivity
  have hslt (n : ℕ) : s n < r ^ 2 := by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hden' : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos hr, hden']
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  have hsT : Tendsto s atTop (nhds 0) := by
    simpa [s, div_eq_mul_inv, mul_comm] using
      (tendsto_inv_atTop_zero.comp hden).const_mul (r ^ 2)
  have hseq : Tendsto (fun n => c (s n)) atTop (nhds z₀) := by
    rw [← hc0]
    change Tendsto (c ∘ s) atTop (nhds (c 0))
    exact hc.continuousAt.tendsto.comp hsT
  have hcsU : ∀ n, c (s n) ∈ U := by
    intro n
    have hpos := hspos n
    have hlt := hslt n
    simp only [U, GKEK.kineticOpenCylinder, Set.mem_ofPred_eq]
    refine ⟨by dsimp [c]; linarith, by dsimp [c]; linarith, ?_, ?_⟩
    · have hq : (c (s n)).2.q - z₀.2.q -
          ((c (s n)).1 - z₀.1) • z₀.2.p = 0 := by
        simp [c, GKEK.Phase.q, GKEK.Phase.mk]
      rw [hq]
      simpa using pow_pos hr 3
    · simp [c, GKEK.Phase.p, GKEK.Phase.mk]
      simpa using hr
  have hcsQ : ∀ n, c (s n) ∈ GKEK.kineticCylinder r hr z₀ :=
    fun n => hUsub (hcsU n)
  have hseqWithin : Tendsto (fun n => c (s n)) atTop
      (nhdsWithin z₀ (GKEK.kineticCylinder r hr z₀)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hseq, Filter.Eventually.of_forall hcsQ⟩
  have hgseq : Tendsto (fun n => g (c (s n))) atTop (nhds (g z₀)) :=
    (hg z₀ hz₀Q).tendsto.comp hseqWithin
  have hseqIcc : ∀ n, g (c (s n)) ∈ Set.Icc 0 K := by
    intro n
    exact ⟨hpointNonneg _ (hcsU n), hpointUpper _ (hcsU n)⟩
  have hlim := isClosed_Icc.mem_of_tendsto hgseq
    (Filter.Eventually.of_forall hseqIcc)
  exact abs_le.mpr ⟨by linarith [hlim.1], hlim.2⟩

private theorem poissonUpperAEMajorant {d : ℕ}
    (γ Λ r R : ℝ) (hr : 0 < r) (hR : r < R) (hRpos : 0 < R)
    (CA : ℝ) (hCA : 0 < CA)
    (hA : ∀ (zU : ℝ × GKEK.Phase d)
      (B : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
      (b : ℝ × GKEK.Phase d → GKEK.Pos d) (s f : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass γ (max Λ (R * Λ)) B b s →
      GKEK.IsKineticCylinderH 1 (by norm_num) zU f →
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder 1 (by norm_num) zU) B b s f →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder 1 (by norm_num) zU), 0 ≤ f z) →
      ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (r / R) (div_pos hr hRpos) zU),
        ENNReal.ofReal (max (f z) 0) ≤
          ENNReal.ofReal CA * eLpNorm f (ENNReal.ofReal (2 : ℝ))
            (volume.restrict (GKEK.kineticCylinder 1 (by norm_num) zU)) +
          ENNReal.ofReal CA * eLpNorm s ⊤
            (volume.restrict (GKEK.kineticCylinder 1 (by norm_num) zU)))
    (z₀ : ℝ × GKEK.Phase d) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass γ Λ
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0))
    (hH : GKEK.IsKineticCylinderH R (lt_trans hr hR) z₀ f)
    (hsub : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀)
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) f)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder R (lt_trans hr hR) z₀), 0 ≤ f z) :
    ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      f z ≤ (CA * R ^ (-(2 * (d : ℝ) + 1))) *
        (eLpNorm f 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal := by
  have hratio : 0 < r / R := div_pos hr hRpos
  have hratioR : r / R < 1 := (div_lt_one hRpos).2 hR
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R (lt_trans hr hR) z₀
  let A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)
  let S : ℝ × GKEK.Phase d → ℝ := fun _ => 0
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation R hRpos z)
  let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => R • B (Φ z)
  let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
  have hpull := kineticPullback γ Λ R hRpos z₀ A B S f hcoef hH
  have hcoefρ := hpull.2.2.1
  have hweakEq := hpull.2.2.2.1
  have hHρ := hpull.2.2.2.2.2.2.1
  have hnormEq := hpull.2.2.2.2.2.2.2.2.2.1
  have hscaleFacts := hpull.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcoefρ' : GKEK.Internal.Regularity.CoefficientClass γ (max Λ (R * Λ))
      A Bρ S := by
    simpa [A, Bρ, Φ, S] using hcoefρ
  have hweakρ : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
      A Bρ S fρ := by
    simpa [A, Bρ, fρ, Φ, S] using hweakEq.mp hsub
  have hHρ' : GKEK.IsKineticCylinderH 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) fρ := by
    simpa [fρ, Φ] using hHρ
  have hfρMem : MemLp fρ 2 (volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))) :=
    (Exists.choose_spec hHρ').1
  have hnormTop : eLpNorm fρ 2 (volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))) ≠ ∞ :=
    hfρMem.eLpNorm_lt_top.ne
  have houterLevels := hscaleFacts R hRpos le_rfl
  rcases houterLevels with ⟨_, _, _, _, _, _, _, houterBounds⟩
  have hnonnegρ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ fρ z := by
    have hnonnegR := ((houterBounds 0).2 0).mp (by simpa [QR] using hnonneg)
    simpa [fρ, Φ, div_self (ne_of_gt hRpos)] using hnonnegR
  have hweakρ' : GKEK.IsWeakSubsolution
      (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
      (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) Bρ
      (fun _ => 0) fρ := by
    simpa [A, S] using hweakρ
  have hAρ := hA (0, GKEK.Phase.mk 0 0) A Bρ (fun _ => 0) fρ
    hcoefρ' hHρ' hweakρ' hnonnegρ
  have hAreal : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (r / R) (div_pos hr hRpos) (0, GKEK.Phase.mk 0 0)),
      fρ z ≤ CA * (eLpNorm fρ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal := by
    filter_upwards [hAρ] with z hz
    have hENN : ENNReal.ofReal (fρ z) ≤ ENNReal.ofReal CA * eLpNorm fρ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0))) := by
      calc
        ENNReal.ofReal (fρ z) ≤ ENNReal.ofReal (max (fρ z) 0) :=
          ENNReal.ofReal_le_ofReal (le_max_left _ _)
        _ ≤ _ := by simpa [S] using hz
    have hreal := (ENNReal.ofReal_le_iff_le_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnormTop)).mp hENN
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCA.le] using hreal
  have hinnerLevels := hscaleFacts r hr hR.le
  rcases hinnerLevels with ⟨_, _, _, _, _, _, _, hinnerBounds⟩
  have hArealOrig : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r hr z₀),
      f z ≤ CA * (eLpNorm fρ 2
        (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)))).toReal :=
    (hinnerBounds _).1.mpr (by simpa [fρ, Φ] using hAreal)
  have hnormEq' : (eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      R ^ (-(2 * (d : ℝ) + 1)) *
        (eLpNorm f 2 (volume.restrict QR)).toReal := by
    simpa [QR, fρ, Φ] using hnormEq
  have hconst : CA * (eLpNorm fρ 2
      (volume.restrict (GKEK.kineticCylinder 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)))).toReal =
      (CA * R ^ (-(2 * (d : ℝ) + 1))) *
        (eLpNorm f 2 (volume.restrict QR)).toReal := by
    rw [hnormEq']
    ring
  simpa [QR, hconst] using hArealOrig

/-- **The local upper bound for the two thermal positive parts**. Apply Theorem A to both
nonnegative zero-source subsolutions on the same rescaled cylinder pair, then use the continuous
representatives at the center. -/
theorem poissonUpperInterface {d : ℕ} (hd : 0 < d) (γ Λ r R : ℝ)
    (hγ : 0 < γ) (hΛ : 0 < Λ) (hr : 0 < r) (hR : r < R)
    (z₀ : ℝ × GKEK.Phase d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ × GKEK.Phase d → GKEK.Pos d)
      (f₁ f₂ g₁ g₂ : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass γ Λ
        (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) →
      GKEK.IsKineticCylinderH R (lt_trans hr hR) z₀ f₁ →
      GKEK.IsKineticCylinderH R (lt_trans hr hR) z₀ f₂ →
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀)
        (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) f₁ →
      GKEK.IsWeakSubsolution
        (GKEK.kineticOpenCylinder R (lt_trans hr hR) z₀)
        (fun _ => γ • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B (fun _ => 0) f₂ →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder R (lt_trans hr hR) z₀), 0 ≤ f₁ z ∧ 0 ≤ f₂ z) →
      ContinuousOn g₁ (GKEK.kineticCylinder r hr z₀) →
      ContinuousOn g₂ (GKEK.kineticCylinder r hr z₀) →
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        g₁ z = f₁ z ∧ g₂ z = f₂ z) →
      |g₁ z₀| ≤ C * (eLpNorm f₁ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal ∧
      |g₂ z₀| ≤ C * (eLpNorm f₂ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        f₁ z ≤ C * (eLpNorm f₁ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        f₂ z ≤ C * (eLpNorm f₂ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        |f₁ z| ≤ C * (eLpNorm f₁ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) ∧
      (∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
        |f₂ z| ≤ C * (eLpNorm f₂ 2
          (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal) := by
  have _hparameterGuards : 0 < γ ∧ 0 < Λ := ⟨hγ, hΛ⟩
  have hRpos : 0 < R := lt_trans hr hR
  have hratio : 0 < r / R := div_pos hr hRpos
  have hratioR : r / R < 1 := (div_lt_one hRpos).2 hR
  let Λ' : ℝ := max Λ (R * Λ)
  obtain ⟨CA, hCA, hA⟩ :=
    localUpperBound (d := d) hd γ Λ' (r / R) 1 2 hratio hratioR le_rfl (by norm_num)
  let C : ℝ := CA * R ^ (-(2 * (d : ℝ) + 1))
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCA (Real.rpow_pos_of_pos hRpos _)
  refine ⟨C, hC, ?_⟩
  intro B f₁ f₂ g₁ g₂ hcoef hH₁ hH₂ hsub₁ hsub₂ hnonneg hg₁ hg₂ heq
  have hnonneg₁ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder R (lt_trans hr hR) z₀), 0 ≤ f₁ z := by
    filter_upwards [hnonneg] with z hz
    exact hz.1
  have hnonneg₂ : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder R (lt_trans hr hR) z₀), 0 ≤ f₂ z := by
    filter_upwards [hnonneg] with z hz
    exact hz.2
  have heq₁ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      g₁ z = f₁ z := by
    filter_upwards [heq] with z hz
    exact hz.1
  have heq₂ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      g₂ z = f₂ z := by
    filter_upwards [heq] with z hz
    exact hz.2
  have hupper₁ := poissonUpperAEMajorant γ Λ r R hr hR hRpos CA hCA hA
    z₀ B f₁ hcoef hH₁ hsub₁ hnonneg₁
  have hupper₂ := poissonUpperAEMajorant γ Λ r R hr hR hRpos CA hCA hA
    z₀ B f₂ hcoef hH₂ hsub₂ hnonneg₂
  have hupperC₁ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      f₁ z ≤ C * (eLpNorm f₁ 2
        (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal := by
    filter_upwards [hupper₁] with z hz
    simpa [C] using hz
  have hupperC₂ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      f₂ z ≤ C * (eLpNorm f₂ 2
        (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal := by
    filter_upwards [hupper₂] with z hz
    simpa [C] using hz
  have hQrQR := poissonUpperCylinderRadiusMono hr hRpos hR.le z₀
  have hnonnegInner₁ :=
    ae_mono (Measure.restrict_mono_set volume hQrQR) hnonneg₁
  have hnonnegInner₂ :=
    ae_mono (Measure.restrict_mono_set volume hQrQR) hnonneg₂
  have hK₁ : 0 ≤ C * (eLpNorm f₁ 2
      (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal :=
    mul_nonneg hC.le (ENNReal.toReal_nonneg)
  have hK₂ : 0 ≤ C * (eLpNorm f₂ 2
      (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal :=
    mul_nonneg hC.le (ENNReal.toReal_nonneg)
  have hpoint₁ := poissonUpperContinuousRepresentativeBound r hr z₀ f₁ g₁ _ hK₁
    hg₁ heq₁ hnonnegInner₁ hupperC₁
  have hpoint₂ := poissonUpperContinuousRepresentativeBound r hr z₀ f₂ g₂ _ hK₂
    hg₂ heq₂ hnonnegInner₂ hupperC₂
  have habs₁ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      |f₁ z| ≤ C * (eLpNorm f₁ 2
        (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal := by
    filter_upwards [hnonnegInner₁, hupperC₁] with z hnonnegz hupperz
    simpa [abs_of_nonneg hnonnegz] using hupperz
  have habs₂ : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀),
      |f₂ z| ≤ C * (eLpNorm f₂ 2
        (volume.restrict (GKEK.kineticCylinder R (lt_trans hr hR) z₀))).toReal := by
    filter_upwards [hnonnegInner₂, hupperC₂] with z hnonnegz hupperz
    simpa [abs_of_nonneg hnonnegz] using hupperz
  refine ⟨hpoint₁, hpoint₂, hupperC₁, hupperC₂, habs₁, habs₂⟩

end GKEK.Internal.Regularity

end
