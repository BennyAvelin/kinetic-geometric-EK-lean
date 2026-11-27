/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Telescoping unweighted estimates along finite cube chains
-/

@[expose] public noncomputable section

open MeasureTheory Set
set_option linter.style.haveILetI false

namespace GKEK.Internal.Wells

private theorem weightedControlMeanBound :
    ∀ n : ℕ, ∀ m : Fin (n + 1) → ℝ, ∀ k : Fin (n + 1),
      m k ^ 2 ≤ 3 ^ (n + 1) *
        (m (Fin.last n) ^ 2 + ∑ i : Fin n, (m i.castSucc - m i.succ) ^ 2) := by
  intro n
  induction n with
  | zero =>
      intro m k
      fin_cases k
      simp
      nlinarith [sq_nonneg (m 0)]
  | succ n ih =>
      intro m k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · have hpow : (1 : ℝ) ≤ 3 ^ (n + 2) :=
          le_trans (by norm_num) (one_le_pow₀ (by norm_num) (n := n + 2))
        have hsum : 0 ≤ ∑ i : Fin (n + 1),
            (m i.castSucc - m i.succ) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith [sq_nonneg (m (Fin.last (n + 1)))]
      · have hnext := ih (fun t => m t.succ) i
        have hdiff : ∀ t : Fin n,
            (m t.castSucc.succ - m t.succ.succ) ^ 2 =
              (m t.succ.castSucc - m t.succ.succ) ^ 2 := by
          intro t
          congr 2
        have hstep : m i.castSucc ^ 2 ≤
            2 * m i.succ ^ 2 + 2 * (m i.castSucc - m i.succ) ^ 2 := by
          nlinarith [sq_nonneg (m i.castSucc - 2 * m i.succ)]
        have hsum : ∑ t : Fin (n + 1), (m t.castSucc - m t.succ) ^ 2 =
            (m (0 : Fin (n + 1)).castSucc - m (0 : Fin (n + 1)).succ) ^ 2 +
              ∑ t : Fin n, (m t.succ.castSucc - m t.succ.succ) ^ 2 := by
          rw [Fin.sum_univ_succ]
        have hsumtail :
            (∑ t : Fin n, (m t.castSucc.succ - m t.succ.succ) ^ 2) =
              ∑ t : Fin n, (m t.succ.castSucc - m t.succ.succ) ^ 2 :=
          Finset.sum_congr rfl fun t ht => hdiff t
        rw [hsumtail] at hnext
        have htail :
            (∑ t : Fin n, (m t.succ.castSucc - m t.succ.succ) ^ 2) ≤
              ∑ t : Fin (n + 1), (m t.castSucc - m t.succ) ^ 2 := by
          rw [hsum]
          exact le_add_of_nonneg_left (sq_nonneg _)
        have hnext' : m i.succ ^ 2 ≤
            3 ^ (n + 1) * (m (Fin.last (n + 1)) ^ 2 +
              ∑ t : Fin (n + 1), (m t.castSucc - m t.succ) ^ 2) := by
          calc
            _ ≤ 3 ^ (n + 1) * (m (Fin.last (n + 1)) ^ 2 +
                ∑ t : Fin n, (m t.succ.castSucc - m t.succ.succ) ^ 2) := by
              simpa using hnext
            _ ≤ _ := by gcongr
        have hdiffle : (m i.castSucc - m i.succ) ^ 2 ≤
            ∑ t : Fin (n + 1), (m t.castSucc - m t.succ) ^ 2 :=
          Finset.single_le_sum
            (s := Finset.univ)
            (f := fun t : Fin (n + 1) => (m t.castSucc - m t.succ) ^ 2)
            (fun t ht => sq_nonneg _) (Finset.mem_univ i)
        have hA : 2 ≤ (3 : ℝ) ^ (n + 1) := by
          rw [pow_succ]
          have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := n)
          nlinarith
        have hpowmul : (3 : ℝ) ^ (n + 2) = 3 * 3 ^ (n + 1) := by
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          ring
        nlinarith [hnext', hstep, hdiffle, hpowmul, hA,
          sq_nonneg (m (Fin.last (n + 1)))]

private theorem weightedControlAnchor
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S D : Set α}
    (hDS : D ⊆ S) (hSfinite : μ S < ⊤) (hDpos : 0 < μ D) (hDfinite : μ D < ⊤)
    (u : α → ℝ) (m C E : ℝ) (_hC : 0 ≤ C) (_hE : 0 ≤ E)
    (hu : MemLp u 2 (μ.restrict S))
    (hOsc : ∫ x in S, (u x - m) ^ 2 ∂μ ≤ C * E) :
    m ^ 2 ≤ (2 * ∫ x in D, u x ^ 2 ∂μ + 2 * C * E) / (μ D).toReal := by
  letI weightedControlChainAnchorFiniteS : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr hSfinite.ne
  letI weightedControlChainAnchorFiniteD : IsFiniteMeasure (μ.restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  have huShift : MemLp (fun x => u x - m) 2 (μ.restrict S) :=
    hu.sub (memLp_const m)
  have huSqS : Integrable (fun x => u x ^ 2) (μ.restrict S) := hu.integrable_sq
  have hshiftSqS : Integrable (fun x => (u x - m) ^ 2) (μ.restrict S) :=
    huShift.integrable_sq
  have huSqD : Integrable (fun x => u x ^ 2) (μ.restrict D) :=
    huSqS.mono_measure (Measure.restrict_mono_set μ hDS)
  have hshiftSqD : Integrable (fun x => (u x - m) ^ 2) (μ.restrict D) :=
    hshiftSqS.mono_measure (Measure.restrict_mono_set μ hDS)
  have hpoint : ∀ x, m ^ 2 ≤ 2 * u x ^ 2 + 2 * (u x - m) ^ 2 := by
    intro x
    nlinarith [sq_nonneg (2 * u x - m)]
  have hmono :
      (μ D).toReal * m ^ 2 ≤
        2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * (∫ x in D, (u x - m) ^ 2 ∂μ) := by
    have h := integral_mono_ae
      (integrable_const (μ := μ.restrict D) (m ^ 2))
      ((huSqD.const_mul 2).add (hshiftSqD.const_mul 2))
      (Filter.Eventually.of_forall hpoint)
    have hconst : (∫ x, (m ^ 2 : ℝ) ∂μ.restrict D) = (μ D).toReal * m ^ 2 := by
      simp [Measure.real_def, smul_eq_mul]
    have hadd :
        (∫ x, (2 * u x ^ 2 + 2 * (u x - m) ^ 2) ∂μ.restrict D) =
          2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * (∫ x in D, (u x - m) ^ 2 ∂μ) := by
      rw [integral_add (huSqD.const_mul 2) (hshiftSqD.const_mul 2),
        integral_const_mul, integral_const_mul]
    change (∫ x, (m ^ 2 : ℝ) ∂μ.restrict D) ≤
      ∫ x, (2 * u x ^ 2 + 2 * (u x - m) ^ 2) ∂μ.restrict D at h
    rw [hconst, hadd] at h
    exact h
  have hshiftMono :
      (∫ x in D, (u x - m) ^ 2 ∂μ) ≤ ∫ x in S, (u x - m) ^ 2 ∂μ :=
    setIntegral_mono_set hshiftSqS
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hDS)
  have hmain :
      (μ D).toReal * m ^ 2 ≤ 2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * C * E := by
    calc
      _ ≤ 2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * (∫ x in D, (u x - m) ^ 2 ∂μ) := hmono
      _ ≤ 2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * (C * E) := by
        have hstep := mul_le_mul_of_nonneg_left (hshiftMono.trans hOsc)
          (show 0 ≤ (2 : ℝ) by norm_num)
        nlinarith [hstep]
      _ = 2 * (∫ x in D, u x ^ 2 ∂μ) + 2 * C * E := by ring
  have hDreal : 0 < (μ D).toReal := ENNReal.toReal_pos hDpos.ne' hDfinite.ne
  rw [le_div_iff₀ hDreal]
  nlinarith [hmain]

private theorem weightedControlCubeSquare
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hSfinite : μ S < ⊤) (u : α → ℝ) (m C E : ℝ) (_hC : 0 ≤ C) (_hE : 0 ≤ E)
    (hu : MemLp u 2 (μ.restrict S))
    (hOsc : ∫ x in S, (u x - m) ^ 2 ∂μ ≤ C * E) :
    ∫ x in S, u x ^ 2 ∂μ ≤ 2 * C * E + 2 * (μ S).toReal * m ^ 2 := by
  letI weightedControlChainCubeFinite : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr hSfinite.ne
  have huShift : MemLp (fun x => u x - m) 2 (μ.restrict S) :=
    hu.sub (memLp_const m)
  have huSq : Integrable (fun x => u x ^ 2) (μ.restrict S) := hu.integrable_sq
  have hshiftSq : Integrable (fun x => (u x - m) ^ 2) (μ.restrict S) :=
    huShift.integrable_sq
  have hpoint : ∀ x, u x ^ 2 ≤ 2 * (u x - m) ^ 2 + 2 * m ^ 2 := by
    intro x
    nlinarith [sq_nonneg (u x - 2 * m)]
  have hmono :
      (∫ x, u x ^ 2 ∂μ.restrict S) ≤
        2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * (μ S).toReal * m ^ 2 := by
    have h := integral_mono_ae huSq
      ((hshiftSq.const_mul 2).add (integrable_const (2 * m ^ 2)))
      (Filter.Eventually.of_forall hpoint)
    have hconst : (∫ x, (2 * m ^ 2 : ℝ) ∂μ.restrict S) =
        (μ S).toReal * (2 * m ^ 2) := by
      simp [Measure.real_def, smul_eq_mul]
    have hadd :
        (∫ x, (2 * (u x - m) ^ 2 + 2 * m ^ 2) ∂μ.restrict S) =
          2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * (μ S).toReal * m ^ 2 := by
      rw [integral_add (hshiftSq.const_mul 2) (integrable_const (2 * m ^ 2)),
        integral_const_mul, hconst]
      ring
    change (∫ x, u x ^ 2 ∂μ.restrict S) ≤
      ∫ x, (2 * (u x - m) ^ 2 + 2 * m ^ 2) ∂μ.restrict S at h
    rw [hadd] at h
    exact h
  have hOsc' : 2 * (∫ x in S, (u x - m) ^ 2 ∂μ) ≤ 2 * (C * E) :=
    mul_le_mul_of_nonneg_left hOsc (by norm_num)
  change (∫ x, u x ^ 2 ∂μ.restrict S) ≤ _
  calc
    _ ≤ 2 * (∫ x in S, (u x - m) ^ 2 ∂μ) + 2 * (μ S).toReal * m ^ 2 := hmono
    _ ≤ 2 * (C * E) + 2 * (μ S).toReal * m ^ 2 := by nlinarith [hOsc']
    _ = 2 * C * E + 2 * (μ S).toReal * m ^ 2 := by ring

private theorem weightedControlJump
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S T O : Set α}
    (hOS : O ⊆ S) (hOT : O ⊆ T) (hSfinite : μ S < ⊤) (hTfinite : μ T < ⊤)
    (hOpos : 0 < μ O) (hOfinite : μ O < ⊤) (u : α → ℝ) (mS mT C ES ET : ℝ)
    (huS : MemLp u 2 (μ.restrict S)) (huT : MemLp u 2 (μ.restrict T))
    (hOscS : ∫ x in S, (u x - mS) ^ 2 ∂μ ≤ C * ES)
    (hOscT : ∫ x in T, (u x - mT) ^ 2 ∂μ ≤ C * ET) :
    (mS - mT) ^ 2 ≤ (2 * C * (ES + ET)) / (μ O).toReal := by
  letI weightedControlChainJumpFiniteS : IsFiniteMeasure (μ.restrict S) :=
    isFiniteMeasure_restrict.mpr hSfinite.ne
  letI weightedControlChainJumpFiniteT : IsFiniteMeasure (μ.restrict T) :=
    isFiniteMeasure_restrict.mpr hTfinite.ne
  letI weightedControlChainJumpFiniteO : IsFiniteMeasure (μ.restrict O) :=
    isFiniteMeasure_restrict.mpr hOfinite.ne
  have huShiftS : MemLp (fun x => u x - mS) 2 (μ.restrict S) :=
    huS.sub (memLp_const mS)
  have huShiftT : MemLp (fun x => u x - mT) 2 (μ.restrict T) :=
    huT.sub (memLp_const mT)
  have hshiftSqS : Integrable (fun x => (u x - mS) ^ 2) (μ.restrict S) :=
    huShiftS.integrable_sq
  have hshiftSqT : Integrable (fun x => (u x - mT) ^ 2) (μ.restrict T) :=
    huShiftT.integrable_sq
  have hshiftSqO_S : Integrable (fun x => (u x - mS) ^ 2) (μ.restrict O) :=
    hshiftSqS.mono_measure (Measure.restrict_mono_set μ hOS)
  have hshiftSqO_T : Integrable (fun x => (u x - mT) ^ 2) (μ.restrict O) :=
    hshiftSqT.mono_measure (Measure.restrict_mono_set μ hOT)
  have hpoint : ∀ x, (mS - mT) ^ 2 ≤
      2 * (u x - mS) ^ 2 + 2 * (u x - mT) ^ 2 := by
    intro x
    nlinarith [sq_nonneg (2 * u x - mS - mT)]
  have hmono :
      (μ O).toReal * (mS - mT) ^ 2 ≤
        2 * (∫ x in O, (u x - mS) ^ 2 ∂μ) +
          2 * (∫ x in O, (u x - mT) ^ 2 ∂μ) := by
    have h := integral_mono_ae
      (integrable_const (μ := μ.restrict O) ((mS - mT) ^ 2))
      ((hshiftSqO_S.const_mul 2).add (hshiftSqO_T.const_mul 2))
      (Filter.Eventually.of_forall hpoint)
    have hconst :
        (∫ x, ((mS - mT) ^ 2 : ℝ) ∂μ.restrict O) = (μ O).toReal * (mS - mT) ^ 2 := by
      simp [Measure.real_def, smul_eq_mul]
    change (∫ x, ((mS - mT) ^ 2 : ℝ) ∂μ.restrict O) ≤
      ∫ x, (2 * (u x - mS) ^ 2 + 2 * (u x - mT) ^ 2) ∂μ.restrict O at h
    rw [hconst] at h
    have hadd :
        (∫ x, (2 * (u x - mS) ^ 2 + 2 * (u x - mT) ^ 2) ∂μ.restrict O) =
          2 * (∫ x in O, (u x - mS) ^ 2 ∂μ) +
            2 * (∫ x in O, (u x - mT) ^ 2 ∂μ) := by
      rw [integral_add (hshiftSqO_S.const_mul 2) (hshiftSqO_T.const_mul 2),
        integral_const_mul, integral_const_mul]
    rw [hadd] at h
    exact h
  have hmonoS :
      (∫ x in O, (u x - mS) ^ 2 ∂μ) ≤ ∫ x in S, (u x - mS) ^ 2 ∂μ :=
    setIntegral_mono_set hshiftSqS
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hOS)
  have hmonoT :
      (∫ x in O, (u x - mT) ^ 2 ∂μ) ≤ ∫ x in T, (u x - mT) ^ 2 ∂μ :=
    setIntegral_mono_set hshiftSqT
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hOT)
  have hmain :
      (μ O).toReal * (mS - mT) ^ 2 ≤ 2 * C * (ES + ET) := by
    calc
      _ ≤ 2 * (∫ x in O, (u x - mS) ^ 2 ∂μ) +
          2 * (∫ x in O, (u x - mT) ^ 2 ∂μ) := hmono
      _ ≤ 2 * C * ES + 2 * C * ET := by linarith [hmonoS, hmonoT, hOscS, hOscT]
      _ = 2 * C * (ES + ET) := by ring
  have hOreal : 0 < (μ O).toReal := ENNReal.toReal_pos hOpos.ne' hOfinite.ne
  rw [le_div_iff₀ hOreal]
  nlinarith [hmain]

private theorem weightedControlCoverIntegral
    {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {V : Set α} {M : ℕ} (Q : Fin M → Set α) (u : α → ℝ)
    (hcover : V ⊆ ⋃ k, Q k)
    (hInt : ∀ k, Integrable (fun x => u x ^ 2) (μ.restrict (Q k))) :
    ∫ x in V, u x ^ 2 ∂μ ≤ ∑ k : Fin M, ∫ x in Q k, u x ^ 2 ∂μ := by
  have hUnion : IntegrableOn (fun x => u x ^ 2) (⋃ k, Q k) μ :=
    (integrableOn_finite_iUnion).2 hInt
  have hUnion' : Integrable (fun x => u x ^ 2) (μ.restrict (⋃ k, Q k)) := hUnion
  have hV : Integrable (fun x => u x ^ 2) (μ.restrict V) :=
    hUnion'.mono_measure (Measure.restrict_mono_set μ hcover)
  have hLin :
      ∫⁻ x in V, ENNReal.ofReal (u x ^ 2) ∂μ ≤
        ∑' k : Fin M, ∫⁻ x in Q k, ENNReal.ofReal (u x ^ 2) ∂μ := by
    exact (lintegral_mono_set hcover).trans (lintegral_iUnion_le Q _)
  have hVnonneg : 0 ≤ᵐ[μ.restrict V] fun x => u x ^ 2 :=
    Filter.Eventually.of_forall fun x => sq_nonneg (u x)
  have hVlin :
      ENNReal.ofReal (∫ x in V, u x ^ 2 ∂μ) =
        ∫⁻ x in V, ENNReal.ofReal (u x ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hV hVnonneg
  have hQlin (k : Fin M) :
      ENNReal.ofReal (∫ x in Q k, u x ^ 2 ∂μ) =
        ∫⁻ x in Q k, ENNReal.ofReal (u x ^ 2) ∂μ := by
    exact ofReal_integral_eq_lintegral_ofReal (hInt k)
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
  have hsum :
      (∑ k : Fin M, ENNReal.ofReal (∫ x in Q k, u x ^ 2 ∂μ)) ≠ ⊤ := by
    rw [ENNReal.sum_ne_top]
    intro k hk
    exact ENNReal.ofReal_ne_top
  have hreal : ∫ x in V, u x ^ 2 ∂μ ≤
      ∑ k : Fin M, ∫ x in Q k, u x ^ 2 ∂μ := by
    have hLin' : ENNReal.ofReal (∫ x in V, u x ^ 2 ∂μ) ≤
        ∑ k : Fin M, ENNReal.ofReal (∫ x in Q k, u x ^ 2 ∂μ) := by
      simpa only [hVlin, ← hQlin, tsum_fintype] using hLin
    have hVnonnegReal : 0 ≤ ∫ x in V, u x ^ 2 ∂μ :=
      integral_nonneg_of_ae hVnonneg
    have hQnonnegReal (k : Fin M) : 0 ≤ ∫ x in Q k, u x ^ 2 ∂μ :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
    have htoReal := ENNReal.toReal_mono hsum hLin'
    simpa [ENNReal.toReal_ofReal hVnonnegReal,
      ENNReal.toReal_sum (s := Finset.univ) (fun k hk => ENNReal.ofReal_ne_top),
      Function.comp_def, ENNReal.toReal_ofReal, hQnonnegReal] using htoReal
  exact hreal

/- The public target is stated below after the finite-chain constants are assembled. -/

/-- The telescoping unweighted estimate along each fixed finite cube chain (equation
(eq:weighted-control-chain)). -/
theorem weighted_control_chain {d N : ℕ} (V : Fin N → Set (GKEK.Phase d))
    (L : Fin N → ℕ) (Q : ∀ j, Fin (L j + 1) → Set (GKEK.Phase d))
    (D : Fin N → Set (GKEK.Phase d))
    (_hVmeas : ∀ j, MeasurableSet (V j)) (_hDmeas : ∀ j, MeasurableSet (D j))
    (_hQmeas : ∀ j k, MeasurableSet (Q j k))
    (_hVvol : ∀ j, 0 < volume (V j) ∧ volume (V j) < ⊤)
    (hDvol : ∀ j, 0 < volume (D j) ∧ volume (D j) < ⊤)
    (hQvol : ∀ j k, 0 < volume (Q j k) ∧ volume (Q j k) < ⊤)
    (hcover : ∀ j, V j ⊆ ⋃ k : Fin (L j + 1), Q j k)
    (_hoverlap₀ : ∀ j, 0 < volume (V j ∩ Q j 0))
    (hoverlap : ∀ j (k : Fin (L j)),
      0 < volume (Q j k.castSucc ∩ Q j k.succ))
    (hfinal : ∀ j, D j ⊆ Q j (Fin.last (L j)))
    (_η Cosc : ℝ) (_hη : 0 < _η) (hCosc : 0 ≤ Cosc) :
    ∃ Cchain : ℝ, 0 ≤ Cchain ∧
      ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        (∀ j k, MemLp u 2 (volume.restrict (Q j k)) ∧
          MemLp G 2 (volume.restrict (Q j k)) ∧
          MemLp r 2 (volume.restrict (Q j k))) →
        (∀ j k,
          ∫ x in Q j k,
            (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
              Cosc * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume) →
        ∀ j, ∫ x in V j, u x ^ 2 ∂volume ≤
          Cchain * (∑ k : Fin (L j + 1),
            ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume +
            ∫ x in D j, u x ^ 2 ∂volume) := by
  let volumeSum : ∀ j, ℝ := fun j =>
    ∑ k : Fin (L j + 1), (volume (Q j k)).toReal
  let jumpWeight : ∀ j, ℝ := fun j =>
    ∑ k : Fin (L j),
      4 * (Cosc * (volume (Q j k.castSucc ∩ Q j k.succ)).toReal⁻¹)
  let anchorWeight : ∀ j, ℝ := fun j => 2 * (volume (D j)).toReal⁻¹
  let anchorEnergyWeight : ∀ j, ℝ := fun j =>
    2 * Cosc * (volume (D j)).toReal⁻¹
  let base : ∀ j, ℝ := fun j => anchorWeight j + anchorEnergyWeight j + jumpWeight j
  let chainConstant : ∀ j, ℝ := fun j =>
    2 * Cosc + 2 * (3 : ℝ) ^ (L j + 1) * volumeSum j * base j
  let Cchain : ℝ := ∑ j : Fin N, chainConstant j
  have hChainConstantNonneg (j : Fin N) : 0 ≤ chainConstant j := by
    have hvolSum : 0 ≤ volumeSum j := by
      apply Finset.sum_nonneg
      intro k hk
      exact ENNReal.toReal_nonneg
    have hjumpWeight : 0 ≤ jumpWeight j := by
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have hbase : 0 ≤ base j := by
      dsimp [base, anchorWeight, anchorEnergyWeight]
      positivity
    dsimp [chainConstant]
    positivity
  have hCchain : 0 ≤ Cchain := by
    dsimp [Cchain]
    apply Finset.sum_nonneg
    intro j hj
    exact hChainConstantNonneg j
  refine ⟨Cchain, hCchain, ?_⟩
  intro u r G hData hOscData j
  let energy : ∀ j, Fin (L j + 1) → ℝ := fun j k =>
    ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume
  let mean : ∀ j, Fin (L j + 1) → ℝ := fun j k =>
    (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume
  let totalEnergy : ∀ j, ℝ := fun j => ∑ k : Fin (L j + 1), energy j k
  let terminalEnergy : ∀ j, ℝ := fun j => ∫ x in D j, u x ^ 2 ∂volume
  let jump : ∀ j, Fin (L j) → ℝ := fun j k =>
    (mean j k.castSucc - mean j k.succ) ^ 2
  have hdata (j : Fin N) (k : Fin (L j + 1)) := hData j k
  have hEnergyNonneg (j : Fin N) (k : Fin (L j + 1)) : 0 ≤ energy j k := by
    apply integral_nonneg_of_ae
    exact Filter.Eventually.of_forall fun x =>
      add_nonneg (sq_nonneg ‖G x‖) (sq_nonneg (r x))
  have hEnergyInt (j : Fin N) (k : Fin (L j + 1)) :
      Integrable (fun x => u x ^ 2) (volume.restrict (Q j k)) :=
    (hData j k).1.integrable_sq
  have hTotalNonneg (j : Fin N) : 0 ≤ totalEnergy j := by
    apply Finset.sum_nonneg
    intro k hk
    exact hEnergyNonneg j k
  have hTerminalNonneg (j : Fin N) : 0 ≤ terminalEnergy j :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
  have hOsc (hOscData : ∀ j k,
      ∫ x in Q j k,
        (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
          Cosc * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume)
      (j : Fin N) (k : Fin (L j + 1)) :
      ∫ x in Q j k, (u x - mean j k) ^ 2 ∂volume ≤ Cosc * energy j k := by
    simpa [mean, energy] using hOscData j k
  have hjumpBound (hOscData : ∀ j k,
      ∫ x in Q j k,
        (u x - (volume (Q j k)).toReal⁻¹ * ∫ y in Q j k, u y ∂volume) ^ 2 ∂volume ≤
          Cosc * ∫ x in Q j k, (‖G x‖ ^ 2 + r x ^ 2) ∂volume)
      (j : Fin N) (k : Fin (L j)) :
      jump j k ≤
        4 * (Cosc * (volume (Q j k.castSucc ∩ Q j k.succ)).toReal⁻¹) * totalEnergy j := by
    let S := Q j k.castSucc
    let T := Q j k.succ
    let O := S ∩ T
    have hOpos : 0 < volume O := by simpa [O, S, T] using hoverlap j k
    have hOfinite : volume O < ⊤ := lt_of_le_of_lt
      (measure_mono inter_subset_left) (hQvol j k.castSucc).2
    have hraw := weightedControlJump
      (μ := volume) (S := S) (T := T) (O := O)
      inter_subset_left inter_subset_right
      (hQvol j k.castSucc).2 (hQvol j k.succ).2 hOpos hOfinite u
      (mean j k.castSucc) (mean j k.succ) Cosc (energy j k.castSucc) (energy j k.succ)
      (hData j k.castSucc).1 (hData j k.succ).1
      (hOsc hOscData j k.castSucc) (hOsc hOscData j k.succ)
    have hraw' : jump j k ≤
        (2 * Cosc * (volume O).toReal⁻¹) *
          (energy j k.castSucc + energy j k.succ) := by
      dsimp [jump]
      rw [div_eq_mul_inv] at hraw
      convert hraw using 1
      ring
    have hfirst : energy j k.castSucc ≤ totalEnergy j :=
      Finset.single_le_sum (fun i hi => hEnergyNonneg j i) (Finset.mem_univ k.castSucc)
    have hsecond : energy j k.succ ≤ totalEnergy j :=
      Finset.single_le_sum (fun i hi => hEnergyNonneg j i) (Finset.mem_univ k.succ)
    have hpair : energy j k.castSucc + energy j k.succ ≤ 2 * totalEnergy j := by
      linarith
    have hcoef : 0 ≤ 2 * Cosc * (volume O).toReal⁻¹ := by positivity
    calc
      _ ≤ (2 * Cosc * (volume O).toReal⁻¹) *
          (energy j k.castSucc + energy j k.succ) := hraw'
      _ ≤ (2 * Cosc * (volume O).toReal⁻¹) * (2 * totalEnergy j) :=
          mul_le_mul_of_nonneg_left hpair hcoef
      _ = 4 * (Cosc * (volume O).toReal⁻¹) * totalEnergy j := by ring
      _ = _ := by dsimp [O]
  let E := totalEnergy j
  let T := terminalEnergy j
  let J := ∑ k : Fin (L j), jump j k
  have hE : 0 ≤ E := hTotalNonneg j
  have hT : 0 ≤ T := hTerminalNonneg j
  have hVsum : 0 ≤ volumeSum j := by
    apply Finset.sum_nonneg
    intro k hk
    exact ENNReal.toReal_nonneg
  have hmeanBound (k : Fin (L j + 1)) :
      mean j k ^ 2 ≤ 3 ^ (L j + 1) *
        (mean j (Fin.last (L j)) ^ 2 + J) := by
    have h := weightedControlMeanBound (L j) (mean j) k
    dsimp [J, jump] at h ⊢
    exact h
  have hjumpSum : J ≤ jumpWeight j * E := by
    dsimp [J, jumpWeight]
    calc
      _ ≤ ∑ k : Fin (L j),
          (4 * (Cosc * (volume (Q j k.castSucc ∩ Q j k.succ)).toReal⁻¹)) * E :=
        Finset.sum_le_sum fun k hk => hjumpBound hOscData j k
      _ = _ := by
        rw [Finset.sum_mul]
  have hLastOsc := hOsc hOscData j (Fin.last (L j))
  have hAnchor := weightedControlAnchor
    (μ := volume) (S := Q j (Fin.last (L j))) (D := D j)
    (hfinal j) (hQvol j (Fin.last (L j))).2
    (hDvol j).1 (hDvol j).2 u (mean j (Fin.last (L j))) Cosc
    (energy j (Fin.last (L j))) hCosc (hEnergyNonneg j (Fin.last (L j)))
    (hData j (Fin.last (L j))).1 hLastOsc
  have hlastEnergy : energy j (Fin.last (L j)) ≤ E :=
    Finset.single_le_sum (fun k hk => hEnergyNonneg j k)
      (Finset.mem_univ (Fin.last (L j)))
  have hdReal : 0 < (volume (D j)).toReal :=
    ENNReal.toReal_pos (hDvol j).1.ne' (hDvol j).2.ne
  have hdInv : 0 < (volume (D j)).toReal⁻¹ := inv_pos.mpr hdReal
  have hAnchorDiv := hAnchor
  rw [div_eq_mul_inv] at hAnchorDiv
  have hAnchorLast :
      mean j (Fin.last (L j)) ^ 2 ≤
        anchorWeight j * T + anchorEnergyWeight j * E := by
    have hcoef : 0 ≤ anchorEnergyWeight j := by positivity
    have hlast := mul_le_mul_of_nonneg_left hlastEnergy hcoef
    dsimp [anchorWeight, anchorEnergyWeight, T, terminalEnergy] at hlast ⊢
    calc
      _ ≤ (2 * (∫ x in D j, u x ^ 2 ∂volume) +
          2 * Cosc * energy j (Fin.last (L j))) * (volume (D j)).toReal⁻¹ := hAnchorDiv
      _ = 2 * (volume (D j)).toReal⁻¹ * (∫ x in D j, u x ^ 2 ∂volume) +
          2 * Cosc * (volume (D j)).toReal⁻¹ * energy j (Fin.last (L j)) := by ring
      _ ≤ 2 * (volume (D j)).toReal⁻¹ * (∫ x in D j, u x ^ 2 ∂volume) +
          2 * Cosc * (volume (D j)).toReal⁻¹ * E := by nlinarith [hlast]
      _ = _ := by ring
  have hbaseMajor :
      mean j (Fin.last (L j)) ^ 2 + J ≤ base j * (E + T) := by
    have hcoefD : 0 ≤ anchorWeight j := by positivity
    have hcoefE : 0 ≤ anchorEnergyWeight j := by positivity
    have hcoefJ : 0 ≤ jumpWeight j := by
      dsimp [jumpWeight]
      apply Finset.sum_nonneg
      intro k hk
      positivity
    have hsmall :
        mean j (Fin.last (L j)) ^ 2 + J ≤
          anchorWeight j * T + (anchorEnergyWeight j + jumpWeight j) * E := by
      dsimp [J]
      nlinarith [hAnchorLast, hjumpSum]
    dsimp [base]
    nlinarith [mul_nonneg hcoefD hE,
      mul_nonneg (add_nonneg hcoefE hcoefJ) hT]
  have hcube (k : Fin (L j + 1)) :
      ∫ x in Q j k, u x ^ 2 ∂volume ≤
        2 * Cosc * energy j k + 2 * (volume (Q j k)).toReal * mean j k ^ 2 := by
    exact weightedControlCubeSquare (hQvol j k).2 u (mean j k) Cosc (energy j k)
      hCosc (hEnergyNonneg j k) (hData j k).1 (hOsc hOscData j k)
  have hmeanSum :
      (∑ k : Fin (L j + 1), (volume (Q j k)).toReal * mean j k ^ 2) ≤
        volumeSum j * (3 : ℝ) ^ (L j + 1) *
          (mean j (Fin.last (L j)) ^ 2 + J) := by
    calc
      _ ≤ ∑ k : Fin (L j + 1),
          (volume (Q j k)).toReal *
            (3 : ℝ) ^ (L j + 1) *
              (mean j (Fin.last (L j)) ^ 2 + J) := by
        apply Finset.sum_le_sum
        intro k hk
        have hv : 0 ≤ (volume (Q j k)).toReal := ENNReal.toReal_nonneg
        have hm := hmeanBound k
        calc
          _ ≤ (volume (Q j k)).toReal *
              ((3 : ℝ) ^ (L j + 1) *
                (mean j (Fin.last (L j)) ^ 2 + J)) :=
            mul_le_mul_of_nonneg_left hm hv
          _ = _ := by ring
      _ = _ := by
        dsimp [volumeSum]
        rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hQtotal :
      (∑ k : Fin (L j + 1), ∫ x in Q j k, u x ^ 2 ∂volume) ≤
        (2 * Cosc + 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) * base j) * (E + T) := by
    have hsumCube :
        (∑ k : Fin (L j + 1), ∫ x in Q j k, u x ^ 2 ∂volume) ≤
          2 * Cosc * E + 2 * (∑ k : Fin (L j + 1),
            (volume (Q j k)).toReal * mean j k ^ 2) := by
      calc
        _ ≤ ∑ k : Fin (L j + 1),
            (2 * Cosc * energy j k +
              2 * (volume (Q j k)).toReal * mean j k ^ 2) :=
          Finset.sum_le_sum fun k hk => hcube k
        _ = _ := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, E, totalEnergy,
            mul_assoc, mul_comm]
    have hmeanTerm :
        2 * (∑ k : Fin (L j + 1),
          (volume (Q j k)).toReal * mean j k ^ 2) ≤
            2 * volumeSum j * (3 : ℝ) ^ (L j + 1) * base j * (E + T) := by
      calc
        _ ≤ 2 * (volumeSum j * (3 : ℝ) ^ (L j + 1) *
            (mean j (Fin.last (L j)) ^ 2 + J)) :=
          mul_le_mul_of_nonneg_left hmeanSum (by norm_num : 0 ≤ (2 : ℝ))
        _ = 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) *
            (mean j (Fin.last (L j)) ^ 2 + J) := by ring
        _ ≤ 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) *
            (base j * (E + T)) := by
          have hcoef : 0 ≤ 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) := by positivity
          exact mul_le_mul_of_nonneg_left hbaseMajor hcoef
        _ = 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) * base j * (E + T) := by ring
    have hE_le : E ≤ E + T := by linarith
    have hoscTerm : 2 * Cosc * E ≤ 2 * Cosc * (E + T) :=
      mul_le_mul_of_nonneg_left hE_le (by positivity)
    calc
      _ ≤ 2 * Cosc * E +
          2 * (∑ k : Fin (L j + 1), (volume (Q j k)).toReal * mean j k ^ 2) := hsumCube
      _ ≤ 2 * Cosc * (E + T) +
          2 * volumeSum j * (3 : ℝ) ^ (L j + 1) * base j * (E + T) :=
        add_le_add hoscTerm hmeanTerm
      _ = _ := by dsimp [chainConstant, base, anchorWeight, anchorEnergyWeight, jumpWeight]; ring
  have hCover := weightedControlCoverIntegral
    (Q j) u (hcover j) (hEnergyInt j)
  have hPer : ∫ x in V j, u x ^ 2 ∂volume ≤ chainConstant j * (E + T) := by
    calc
      _ ≤ ∑ k : Fin (L j + 1), ∫ x in Q j k, u x ^ 2 ∂volume := hCover
      _ ≤ (2 * Cosc + 2 * volumeSum j * (3 : ℝ) ^ (L j + 1) * base j) * (E + T) := hQtotal
      _ = chainConstant j * (E + T) := by dsimp [chainConstant]; ring
  have hCjle : chainConstant j ≤ Cchain := by
    dsimp [Cchain]
    exact Finset.single_le_sum (fun i hi => hChainConstantNonneg i) (Finset.mem_univ j)
  have hSTnonneg : 0 ≤ E + T := add_nonneg hE hT
  have hconst : chainConstant j * (E + T) ≤ Cchain * (E + T) :=
    mul_le_mul_of_nonneg_right hCjle hSTnonneg
  exact hPer.trans (by simpa [E, T, totalEnergy, terminalEnergy] using hconst)

end GKEK.Internal.Wells

