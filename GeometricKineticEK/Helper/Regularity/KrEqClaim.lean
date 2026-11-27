/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCInitialization
public import GeometricKineticEK.Helper.Regularity.KrThmCExpansionInCover
public import GeometricKineticEK.Helper.Regularity.KrThmCParameters

/-! # Inductive weak Harnack density estimate -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem krEqClaimCoveringScale {d : ℕ} (s c : ℝ) (hs : 0 < s) (hc : 0 < c)
    (z : ℝ × GKEK.Phase d) :
    volume (coveringCylinder (c * s) (mul_pos hc hs) z) =
      ENNReal.ofReal (c ^ (4 * d + 2)) * volume (coveringCylinder s hs z) := by
  have hlarge : volume (GKEK.kineticCylinder (d := d) (2 * (c * s)) (by positivity)
      (GKEK.kolmogorovMul z (2 * (c * s) ^ 2, GKEK.Phase.mk 0 0))) =
      ENNReal.ofReal ((2 * (c * s)) ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
    simpa only [coveringCylinder] using
      (GKEK.Internal.Regularity.cylinders (d := d) (2 * (c * s))
        (by positivity) (GKEK.kolmogorovMul z (2 * (c * s) ^ 2, GKEK.Phase.mk 0 0))).2.2.2
  have hsmall : volume (GKEK.kineticCylinder (d := d) (2 * s) (by positivity)
      (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0))) =
      ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
    simpa only [coveringCylinder] using
      (GKEK.Internal.Regularity.cylinders (d := d) (2 * s)
        (by positivity) (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0))).2.2.2
  simp only [coveringCylinder]
  rw [hlarge, hsmall]
  have hrad : 2 * (c * s) = c * (2 * s) := by ring
  rw [hrad, mul_pow, ENNReal.ofReal_mul (by positivity : 0 ≤ c ^ (4 * d + 2))]
  ac_rfl

private theorem krEqClaimCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) : MeasurableSet (GKEK.kineticCylinder r hr z) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem krEqClaimNegRpow (m : ℕ) :
    Real.rpow 210 (-(m : ℝ)) = ((210 : ℝ) ^ m)⁻¹ := by
  calc
    Real.rpow 210 (-(m : ℝ)) = Real.rpow (210⁻¹) (m : ℝ) :=
      Real.rpow_neg_eq_inv_rpow 210 (m : ℝ)
    _ = (210⁻¹) ^ m := Real.rpow_natCast (210⁻¹) m
    _ = ((210 : ℝ) ^ m)⁻¹ := by rw [inv_pow]

private theorem krEqClaimCountableCoverEstimate {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ι : Type*} [Countable ι] (E F : Set α)
    (T L : ι → Set α) (c C : ℝ≥0∞)
    (hTmeas : ∀ i, MeasurableSet (T i))
    (hLmeas : ∀ i, MeasurableSet (L i))
    (hdisj : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hcover : ∀ᵐ x ∂μ.restrict E, x ∈ ⋃ i, L i)
    (hdensity : ∀ i, μ (E ∩ L i) ≤ c * μ (L i))
    (hscale : ∀ i, μ (L i) = C * μ (T i))
    (htarget : (⋃ i, T i) ≤ᵐ[μ] F) :
    μ E ≤ c * C * μ F := by
  let U : Set α := ⋃ i, L i
  let V : Set α := ⋃ i, E ∩ L i
  have hUmeas : MeasurableSet U := MeasurableSet.iUnion hLmeas
  have hbad : (μ.restrict E) Uᶜ = 0 := by
    change (μ.restrict E) {x | ¬ x ∈ ⋃ i, L i} = 0
    exact ae_iff.mp hcover
  have hEminus : μ (E \ U) = 0 := by
    have hbad' := hbad
    rw [Measure.restrict_apply hUmeas.compl] at hbad'
    simpa [Set.sdiff_eq, inter_comm] using hbad'
  have hEsubU : E ≤ᵐ[μ] U := by
    change ∀ᵐ x ∂μ, x ∈ E → x ∈ U
    rw [ae_iff]
    have hset : {x | ¬ (x ∈ E → x ∈ U)} = E \ U := by
      ext x
      simp
    rw [hset]
    exact hEminus
  have hEsubV : E ≤ᵐ[μ] V := by
    filter_upwards [hEsubU] with x hx hxE
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hx hxE)
    exact Set.mem_iUnion.mpr ⟨i, ⟨hxE, hxi⟩⟩
  calc
    μ E ≤ μ V := measure_mono_ae hEsubV
    _ ≤ ∑' i, μ (E ∩ L i) := measure_iUnion_le _
    _ ≤ ∑' i, c * μ (L i) := tsum_le_tsum hdensity
    _ = c * ∑' i, μ (L i) := by rw [ENNReal.tsum_mul_left]
    _ = c * (C * ∑' i, μ (T i)) := by
      congr 1
      calc
        ∑' i, μ (L i) = ∑' i, C * μ (T i) := tsum_congr hscale
        _ = C * ∑' i, μ (T i) := by rw [ENNReal.tsum_mul_left]
    _ = c * C * μ (⋃ i, T i) := by
      rw [measure_iUnion hdisj hTmeas]
      ac_rfl
    _ ≤ c * C * μ F := by
      exact mul_le_mul_of_nonneg_left (measure_mono_ae htarget) (by positivity)

set_option linter.unusedVariables false in
/-- The inductive geometric tail bound. The fixed threshold and countable Vitali covers yield the
tail by induction. -/
theorem weakHarnackDensityClaim {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    let hParams := GKEK.Internal.Regularity.weakHarnackParameters (d := d) hd lam Λ
    let M : ℝ := Classical.choose hParams
    let hM := Classical.choose_spec hParams
    ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
      (B : ℝ × GKEK.Phase d → GKEK.Pos d)
      (h : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass lam Λ A B (fun _ => 0) →
      GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) h →
      GKEK.IsWeakSupersolution
        (GKEK.kineticOpenCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0))
        A B (fun _ => 0) h →
      (∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)), 0 ≤ h z) →
      sSup {a : ℝ | ∀ᵐ z ∂volume.restrict
        (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, GKEK.Phase.mk 0 0)), a ≤ h z}
        < 1 →
      let n : ℕ := 4 * d + 2
      let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
      let r₀ : ℝ := 1 / 20
      let α : ℕ → ℝ := fun k => r₀ / (2 * (7 : ℝ) ^ (k - 1))
      let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
        GKEK.kineticCylinder (r₀ / 2 + α k) (by positivity)
          (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α k) ^ 2 / 2, GKEK.Phase.mk 0 0)
      let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
        {z | z ∈ Q k ∧ M ^ k ≤ h z}
      ∀ k : ℕ, 1 ≤ k →
        volume (Aₖ k) ≤ ENNReal.ofReal
          (δ₀ * Real.rpow 210 (-(((4 * d + 2) * k : ℕ) : ℝ))) * volume (Q k) := by
  dsimp only
  intro A B h hcoef hH hweak hnonneg hessinf
  let hParams := GKEK.Internal.Regularity.weakHarnackParameters (d := d) hd lam Λ
  let M : ℝ := Classical.choose hParams
  let hM := Classical.choose_spec hParams
  let n : ℕ := 4 * d + 2
  let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
  let r₀ : ℝ := 1 / 20
  let α : ℕ → ℝ := fun k => r₀ / (2 * (7 : ℝ) ^ (k - 1))
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
    GKEK.kineticCylinder (r₀ / 2 + α k) (by positivity)
      (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α k) ^ 2 / 2, GKEK.Phase.mk 0 0)
  let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun k =>
    {z | z ∈ Q k ∧ M ^ k ≤ h z}
  have hn : 0 < n := by dsimp [n]; omega
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀eq : δ₀ = 1 / ((60 * 210 : ℝ) ^ (4 * d + 2)) := by rfl
  let δ : ℝ := δ₀ / (210 : ℝ) ^ n
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < 1 := by
    have hpow1 : (1 : ℝ) < (60 * 210 : ℝ) ^ n :=
      one_lt_pow₀ (by norm_num) hn.ne'
    have hpow2 : (1 : ℝ) < (210 : ℝ) ^ n :=
      one_lt_pow₀ (by norm_num) hn.ne'
    have hδ₀lt : δ₀ < 1 := (div_lt_one (by positivity)).2 hpow1
    have hδ₀den : δ₀ < (210 : ℝ) ^ n := lt_trans hδ₀lt hpow2
    dsimp [δ]
    exact (div_lt_one (by positivity)).2 hδ₀den
  have hδEq : δ = δ₀ * Real.rpow 210 (-(n : ℝ)) := by
    calc
      δ = δ₀ * ((210 : ℝ) ^ n)⁻¹ := by
        dsimp [δ]
        rw [div_eq_mul_inv]
      _ = δ₀ * Real.rpow 210 (-(n : ℝ)) := by rw [krEqClaimNegRpow]
  rcases hM with ⟨_, _, _, _, hMlower, hMupper, _, hQdata⟩
  dsimp only at hQdata
  rcases hQdata with ⟨hQone, hQbounds⟩
  have hInit := weakHarnackInitialization (d := d) hd lam Λ δ hδ hδlt
  dsimp only at hInit
  rcases hInit with ⟨_, _, hbase⟩
  have hTail : ∀ k : ℕ, 0 < k →
      volume (Aₖ k) ≤ ENNReal.ofReal
        (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * volume (Q k) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro hk
      by_cases hkzero : k = 0
      · subst k
        have hbase' := hbase M hMlower hMupper A B h hcoef hH hweak hnonneg hessinf
        have hQone' : Q 1 = GKEK.kineticCylinder r₀ (by norm_num)
            (-2 * r₀ ^ 2, GKEK.Phase.mk 0 0) := by
          simpa [Q, α, r₀, Nat.sub_zero] using hQone
        rw [hδEq] at hbase'
        have hAone : Aₖ 1 = {z | z ∈ GKEK.kineticCylinder (d := d) r₀
            (by norm_num) (-2 * r₀ ^ 2, GKEK.Phase.mk 0 0) ∧ M ≤ h z} := by
          ext z
          simp only [Aₖ, Set.mem_ofPred_eq, pow_one]
          rw [hQone']
        rw [hAone, hQone']
        simpa only [Nat.zero_add, Nat.mul_one] using hbase'
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hkzero
        have hprev := ih hkpos
        have hStep := weakHarnackExpansionInCover (d := d) hd lam Λ δ₀ δ M hδ₀eq
          (by rfl) hδ hδlt hMlower hMupper A B h hcoef hH hweak hnonneg hessinf k hkpos hprev
        dsimp only at hStep
        rcases hStep with ⟨s, J, hsJ, hcount, hdata, hdisjointCover, hcover,
          htargetData, hdisjointTarget⟩
        let J' := {z // z ∈ J}
        set_option linter.style.haveILetI false in
          letI instRegularityKrEqClaimSelectedCountable : Countable J' := hcount.to_subtype
        let T : J' → Set (ℝ × GKEK.Phase d) := fun j =>
          GKEK.kineticCylinder (s j.1) (hsJ j.1 j.2)
            (GKEK.kolmogorovMul j.1 (10 * (s j.1) ^ 2, GKEK.Phase.mk 0 0))
        let L : J' → Set (ℝ × GKEK.Phase d) := fun j =>
          coveringCylinder (15 * s j.1)
            (mul_pos (by norm_num) (hsJ j.1 j.2)) j.1
        have hTmeas (j : J') : MeasurableSet (T j) := by
          exact krEqClaimCylinderMeasurable _ _ _
        have hLmeas (j : J') : MeasurableSet (L j) := by
          have hs : 0 < s j.1 := hsJ j.1 j.2
          have hrad : 0 < 2 * (15 * s j.1) := by positivity
          change MeasurableSet (GKEK.kineticCylinder (d := d)
            (2 * (15 * s j.1)) hrad
            (GKEK.kolmogorovMul j.1 (2 * (15 * s j.1) ^ 2, GKEK.Phase.mk 0 0)))
          exact krEqClaimCylinderMeasurable _ _ _
        have hTdisj : Pairwise (fun i j : J' => Disjoint (T i) (T j)) := by
          intro i j hij
          apply hdisjointTarget i.1 i.2 j.1 j.2
          intro heq
          exact hij (Subtype.ext heq)
        have hcover' : ∀ᵐ x ∂volume.restrict (Aₖ (k + 1)), x ∈ ⋃ j : J', L j := by
          filter_upwards [hcover] with x hx
          obtain ⟨z, hzJ, hx⟩ := hx
          exact Set.mem_iUnion.mpr ⟨⟨z, hzJ⟩, by simpa [L] using hx⟩
        have hdensity (j : J') :
            volume (Aₖ (k + 1) ∩ L j) ≤ ENNReal.ofReal δ₀ * volume (L j) := by
          have hz := hdata j.1 j.2
          exact hz.2.2.2
        have hscale (j : J') :
            volume (L j) = ENNReal.ofReal ((30 : ℝ) ^ n) * volume (T j) := by
          have hsmall := htargetData j.1 j.2
          rcases hsmall with ⟨_, _, _, hvol, _⟩
          have hlarge := krEqClaimCoveringScale (d := d) (s j.1) 15
            (hsJ j.1 j.2) (by norm_num) j.1
          calc
            volume (L j) = ENNReal.ofReal ((15 : ℝ) ^ n) *
                volume (coveringCylinder (s j.1) (hsJ j.1 j.2) j.1) := by
                  simpa [L] using hlarge
            _ = ENNReal.ofReal ((15 : ℝ) ^ n) *
                (volume (T j) * (2 : ℝ≥0∞) ^ n) := by
                  rw [← hvol]
            _ = ENNReal.ofReal ((30 : ℝ) ^ n) * volume (T j) := by
                  have htwo : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
                    simp
                  rw [htwo]
                  calc
                    ENNReal.ofReal ((15 : ℝ) ^ n) *
                        (volume (T j) * ENNReal.ofReal ((2 : ℝ) ^ n)) =
                        ENNReal.ofReal ((15 : ℝ) ^ n) *
                          ENNReal.ofReal ((2 : ℝ) ^ n) * volume (T j) := by ac_rfl
                    _ = ENNReal.ofReal ((15 : ℝ) ^ n * (2 : ℝ) ^ n) * volume (T j) := by
                          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (15 : ℝ) ^ n)]
                    _ = ENNReal.ofReal ((30 : ℝ) ^ n) * volume (T j) := by
                          congr 2
                          rw [← mul_pow]
                          norm_num
        have htargetAE (j : J') : ∀ᵐ y ∂volume, y ∈ T j → y ∈ Aₖ k := by
          have hsmall := htargetData j.1 j.2
          rcases hsmall with ⟨_, _, _, _, hmem⟩
          have hmem' : ∀ᵐ y ∂volume.restrict (T j), y ∈ Aₖ k := by
            exact hmem
          exact (ae_restrict_iff' (hTmeas j)).mp hmem'
        have htargetAll : ∀ᵐ y ∂volume, ∀ j : J', y ∈ T j → y ∈ Aₖ k :=
          ae_all_iff.mpr htargetAE
        have htargetUnion : (⋃ j : J', T j) ≤ᵐ[volume] Aₖ k := by
          filter_upwards [htargetAll] with y hy hyUnion
          obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hyUnion
          exact hy j hyj
        have hcoverBound := krEqClaimCountableCoverEstimate volume
          (Aₖ (k + 1)) (Aₖ k) T L (ENNReal.ofReal δ₀)
          (ENNReal.ofReal ((30 : ℝ) ^ n)) hTmeas hLmeas hTdisj hcover' hdensity hscale
          htargetUnion
        have hQvol : volume (Q k) ≤ (2 : ℝ≥0∞) ^ n * volume (Q (k + 1)) := by
          have hz := hQbounds k hkpos
          exact hz.2.2
        have hpow303 : (30 : ℝ) ^ n * (2 : ℝ) ^ n = (60 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num
        have hdelta : δ₀ * (60 : ℝ) ^ n = Real.rpow 210 (-(n : ℝ)) := by
          rw [krEqClaimNegRpow]
          dsimp [δ₀]
          rw [show (60 * 210 : ℝ) ^ n = (60 : ℝ) ^ n * (210 : ℝ) ^ n by
            rw [mul_pow]]
          field_simp [pow_ne_zero n (by norm_num : (60 : ℝ) ≠ 0),
            pow_ne_zero n (by norm_num : (210 : ℝ) ≠ 0)]
        have hcoeffReal :
            δ₀ * (30 : ℝ) ^ n * δ₀ *
              Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * (2 : ℝ) ^ n =
            δ₀ * Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ))) := by
          calc
            δ₀ * (30 : ℝ) ^ n * δ₀ *
                Real.rpow 210 (-(((n * k : ℕ) : ℝ))) * (2 : ℝ) ^ n =
                δ₀ * (δ₀ * (60 : ℝ) ^ n) *
                Real.rpow 210 (-(((n * k : ℕ) : ℝ))) := by
                  calc
                    _ = δ₀ * δ₀ * ((30 : ℝ) ^ n * (2 : ℝ) ^ n) *
                          Real.rpow 210 (-(((n * k : ℕ) : ℝ))) := by ring
                    _ = _ := by rw [hpow303]; ring
            _ = δ₀ * (Real.rpow 210 (-(n : ℝ)) *
                  Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) := by rw [hdelta]; ring
            _ = δ₀ * Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ))) := by
                  congr 1
                  calc
                    Real.rpow 210 (-(n : ℝ)) *
                        Real.rpow 210 (-(((n * k : ℕ) : ℝ))) =
                        Real.rpow 210 (-(n : ℝ) + -(((n * k : ℕ) : ℝ))) :=
                      (Real.rpow_add (by norm_num : (0 : ℝ) < 210)
                        (-(n : ℝ)) (-(((n * k : ℕ) : ℝ)))).symm
                    _ = Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ))) := by
                      congr 1
                      push_cast
                      ring
        have hcoeff :
            ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
              ENNReal.ofReal δ₀ * ENNReal.ofReal
                (Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * (2 : ℝ≥0∞) ^ n =
            ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ)))) := by
          rw [show (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) by simp]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ δ₀)]
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ δ₀ * (30 : ℝ) ^ n)]
          rw [← ENNReal.ofReal_mul
            (by positivity : 0 ≤ δ₀ * (30 : ℝ) ^ n * δ₀)]
          have hrpowNonneg : 0 ≤ Real.rpow 210 (-(((n * k : ℕ) : ℝ))) :=
            Real.rpow_nonneg (by norm_num) _
          have hcoefNonneg : 0 ≤ δ₀ * (30 : ℝ) ^ n * δ₀ *
              Real.rpow 210 (-(((n * k : ℕ) : ℝ))) := by positivity
          rw [← ENNReal.ofReal_mul hcoefNonneg]
          exact congrArg ENNReal.ofReal hcoeffReal
        have hcoeffQ :
            ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
              (ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
                (2 : ℝ≥0∞) ^ n) =
            ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ)))) := by
          calc
            _ = ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
                ENNReal.ofReal δ₀ * ENNReal.ofReal
                  (Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) * (2 : ℝ≥0∞) ^ n := by
                    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ δ₀)]
                    ac_rfl
            _ = _ := hcoeff
        calc
          volume (Aₖ (k + 1)) ≤
              ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) * volume (Aₖ k) :=
                hcoverBound
          _ ≤ ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
                (ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
                  volume (Q k)) := by gcongr
          _ ≤ ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
                (ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
                  ((2 : ℝ≥0∞) ^ n * volume (Q (k + 1)))) := by gcongr
          _ = ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * (k + 1) : ℕ) : ℝ)))) *
                volume (Q (k + 1)) := by
                  calc
                    _ = (ENNReal.ofReal δ₀ * ENNReal.ofReal ((30 : ℝ) ^ n) *
                          (ENNReal.ofReal (δ₀ * Real.rpow 210 (-(((n * k : ℕ) : ℝ)))) *
                            (2 : ℝ≥0∞) ^ n)) * volume (Q (k + 1)) := by ac_rfl
                    _ = _ := by rw [hcoeffQ]
  intro k hk
  exact hTail k (by omega)


end GKEK.Internal.Regularity

end
