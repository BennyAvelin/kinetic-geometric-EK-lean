/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator

/-!
# Compact-uniform stationary commutator bound
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem commutatorBound_exists_neighborhood_radius {d : ℕ}
    {K K' : Set (Phase d)} (hK : IsCompact K) (hKK' : K ⊆ interior K') :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, Metric.closedBall x r ⊆ K' := by
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open isOpen_interior hKK'
  refine ⟨r, hr, ?_⟩
  intro x hx y hy
  have hythick : y ∈ Metric.cthickening r K := by
    rw [Metric.mem_cthickening_iff]
    exact (Metric.infEDist_le_edist_of_mem hx).trans <| by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (Metric.mem_closedBall.mp hy)
  exact interior_subset (hthick hythick)

private theorem commutatorBound_map_neg (d : ℕ) :
    Measure.map Neg.neg (volume : Measure (Phase d)) = volume := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem commutatorBound_integral_translate {d : ℕ}
    (k : Phase d → ℝ) (hk : Continuous k) (x : Phase d) :
    (∫ y, |k (x-y)| ∂volume) = ∫ y, |k y| ∂volume := by
  let T : Phase d → Phase d := fun y => x-y
  have hmap : Measure.map T (volume : Measure (Phase d)) = volume := by
    calc
      Measure.map T (volume : Measure (Phase d)) =
          Measure.map (fun y => x + Neg.neg y) volume := by
        apply congrArg (fun f : Phase d → Phase d => Measure.map f volume)
        funext y
        simp [T, sub_eq_add_neg]
      _ = Measure.map (fun y => x+y) (Measure.map Neg.neg volume) := by
        symm
        exact Measure.map_map (by fun_prop) (by fun_prop)
      _ = Measure.map (fun y => x+y) volume := by rw [commutatorBound_map_neg]
      _ = volume := Measure.IsAddLeftInvariant.map_add_left_eq_self x
  have hTmeas : AEMeasurable T volume := by fun_prop
  have hkmeas : AEStronglyMeasurable (fun y => |k y|) (Measure.map T volume) := by
    rw [hmap]
    exact hk.abs.aestronglyMeasurable
  calc
    (∫ y, |k (x-y)| ∂volume) = ∫ y, |k (T y)| ∂volume := by rfl
    _ = ∫ y, |k y| ∂Measure.map T volume :=
      (MeasureTheory.integral_map hTmeas hkmeas).symm
    _ = ∫ y, |k y| ∂volume := by rw [hmap]

private theorem commutatorBound_shift_support {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    Function.support (fun y => commutatorKernel direction γ φ δ (x-y)) ⊆
      Metric.closedBall x δ.1 := by
  intro y hy
  have hne : commutatorKernel direction γ φ δ (x-y) ≠ 0 := by
    simpa [Function.support] using hy
  have hts : x-y ∈ tsupport (commutatorKernel direction γ φ δ) :=
    subset_tsupport _ (by simpa [Function.support] using hne)
  have hball := commutatorKernel_support direction γ φ hφ δ hts
  have hdist : dist y x ≤ δ.1 := by
    have hdist' := Metric.mem_closedBall.mp hball
    simpa [dist_eq_norm, norm_sub_rev] using hdist'
  exact Metric.mem_closedBall.mpr hdist

private theorem commutatorBound_le_modulusSup {α : Type*} [Nonempty α]
    (K : Set α) (g : α → α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ y ∈ K, ∀ z ∈ K, g y z ≤ B)
    (y z : α) (hy : y ∈ K) (hz : z ∈ K) :
    g y z ≤ ⨆ a ∈ K, ⨆ b ∈ K, g a b := by
  have hlastBound (a : α) (ha : a ∈ K) (b : α) :
      (⨆ hb : b ∈ K, g a b) ≤ B := by
    by_cases hb : b ∈ K
    · apply @ciSup_le ℝ (b ∈ K) inferInstance ⟨hb⟩
      intro hb'
      exact hbound a ha b hb'
    · simp [hb, hB]
  have hmidBound (a : α) (ha : a ∈ K) :
      (⨆ b : α, ⨆ hb : b ∈ K, g a b) ≤ B := by
    apply ciSup_le
    intro b
    exact hlastBound a ha b
  have hproofBound (a : α) :
      (⨆ ha : a ∈ K, ⨆ b : α, ⨆ hb : b ∈ K, g a b) ≤ B := by
    by_cases ha : a ∈ K
    · apply @ciSup_le ℝ (a ∈ K) inferInstance ⟨ha⟩
      intro ha'
      exact hmidBound a ha'
    · simp [ha, hB]
  have houterBound : BddAbove
      (Set.range fun a : α => ⨆ ha : a ∈ K, ⨆ b : α, ⨆ hb : b ∈ K, g a b) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨a, rfl⟩
    exact hproofBound a
  have hproofRange : BddAbove
      (Set.range fun ha : y ∈ K => ⨆ b : α, ⨆ hb : b ∈ K, g y b) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨ha, rfl⟩
    exact hmidBound y ha
  have hmidRange : BddAbove
      (Set.range fun b : α => ⨆ hb : b ∈ K, g y b) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact hlastBound y hy b
  have hlastRange : BddAbove (Set.range fun hb : z ∈ K => g y z) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨hz', rfl⟩
    exact hbound y hy z hz'
  calc
    g y z ≤ ⨆ hb : z ∈ K, g y z := le_ciSup hlastRange hz
    _ ≤ ⨆ b : α, ⨆ hb : b ∈ K, g y b := le_ciSup hmidRange z
    _ ≤ ⨆ ha : y ∈ K, ⨆ b : α, ⨆ hb : b ∈ K, g y b :=
      le_ciSup hproofRange hy
    _ ≤ ⨆ a : α, ⨆ ha : a ∈ K, ⨆ b : α, ⨆ hb : b ∈ K, g a b :=
      le_ciSup houterBound y

private theorem commutatorBound_linearDrift_continuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) :
    Continuous (linearDrift direction γ : Phase d → Phase d) := by
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hpγ : Continuous (fun x : Phase d => (-γ) • x.p) := hp.const_smul (-γ)
  cases direction with
  | forward =>
      change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
      exact hmk.comp (hp.prodMk hpγ)
  | adjoint =>
      change Continuous (fun x : Phase d => Phase.mk (-x.p) ((-γ) • x.p))
      exact hmk.comp (hp.neg.prodMk hpγ)

private theorem kineticCommutatorBound_pointwise {d : ℕ}
    (C₀ : ℝ) (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (w : Phase d → ℝ) (K K' : Set (Phase d)) (hK' : IsCompact K')
    (hKK' : K ⊆ interior K') (hw : ContinuousOn w K')
    (δ : {δ : ℝ // 0 < δ})
    (hball : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K')
    (hL1 : ∫ y, |commutatorKernel direction γ φ δ y| ∂volume ≤ C₀)
    (x : Phase d) (hx : x ∈ K) :
    |commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x| ≤
      C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
        if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0) := by
  let k : Phase d → ℝ := commutatorKernel direction γ φ δ
  let f : Phase d → ℝ := fun y => (w y-w x) * k (x-y)
  let M : ℝ := max 0 (⨆ y ∈ K', ⨆ z ∈ K',
    if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0)
  have hxK' : x ∈ K' := interior_subset (hKK' hx)
  have hφδ : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have hgrad : Continuous (gradient (phaseMollifier φ δ)) :=
    (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hφδ.continuous_fderiv (by simp))
  have hlin := commutatorBound_linearDrift_continuous (d := d) direction γ
  have hk : Continuous k := by
    dsimp [k]
    change Continuous (fun y => inner ℝ (linearDrift direction γ y)
      (gradient (phaseMollifier φ δ) y) - γ * (d : ℝ) * phaseMollifier φ δ y)
    exact (hlin.inner hgrad).sub (continuous_const.mul hφδ.continuous)
  have hshift : Continuous (fun y => k (x-y)) :=
    hk.comp (continuous_const.sub continuous_id)
  have hshiftHasCompactSupport : HasCompactSupport (fun y => k (x-y)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ.1)
      (commutatorBound_shift_support direction γ φ hφ δ x)
  have hshiftAbsHasCompactSupport : HasCompactSupport (fun y => |k (x-y)|) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ.1) (by
      intro y hy
      have hky : k (x-y) ≠ 0 := by simpa [Function.support] using hy
      exact commutatorBound_shift_support direction γ φ hφ δ x
        (by simpa [Function.support] using hky))
  have hshiftAbs : Integrable (fun y => |k (x-y)|) volume :=
    hshift.abs.integrable_of_hasCompactSupport hshiftAbsHasCompactSupport
  have hfcont : ContinuousOn f K' := by
    dsimp [f]
    apply (hw.sub continuousOn_const).mul
    exact hshift.continuousOn
  have hfOn : IntegrableOn f K' volume := hfcont.integrableOn_compact hK'
  have hfzero : ∀ y, y ∉ K' → f y = 0 := by
    intro y hy
    have hky : k (x-y) = 0 := by
      by_contra hky
      have hyball : y ∈ Metric.closedBall x δ.1 :=
        commutatorBound_shift_support direction γ φ hφ δ x
          (by simpa [Function.support] using hky)
      exact hy (hball x hx hyball)
    simp [f, hky]
  have hf : Integrable f volume := hfOn.integrable_of_forall_notMem_eq_zero hfzero
  have hM : 0 ≤ M := by dsimp [M]; exact le_max_left _ _
  have hdiff (y : Phase d) (hy : y ∈ K') (hyδ : ‖y-x‖ ≤ δ.1) :
      |w y-w x| ≤ M := by
    have hAbsCompact : IsCompact ((fun z : Phase d => |w z|) '' K') :=
      hK'.image_of_continuousOn hw.abs
    obtain ⟨B, hB⟩ := hAbsCompact.bddAbove
    have hBabs (z : Phase d) (hz : z ∈ K') : |w z| ≤ B :=
      hB ⟨z, hz, rfl⟩
    have hBnonneg : 0 ≤ B := (abs_nonneg (w x)).trans (hBabs x hxK')
    have hmodBound : ∀ a ∈ K', ∀ b ∈ K',
        (if ‖a-b‖ ≤ δ.1 then |w a-w b| else 0) ≤ 2 * B := by
      intro a ha b hb
      split_ifs with hab
      · calc
          |w a-w b| ≤ |w a| + |w b| := by
            simpa using abs_sub_le (w a) 0 (w b)
          _ ≤ 2 * B := by nlinarith [hBabs a ha, hBabs b hb]
      · exact mul_nonneg (by norm_num) hBnonneg
    have hmod := commutatorBound_le_modulusSup K'
      (fun a b => if ‖a-b‖ ≤ δ.1 then |w a-w b| else 0) (2 * B)
      (mul_nonneg (by norm_num) hBnonneg) hmodBound y x hy hxK'
    dsimp [M]
    exact le_max_of_le_right (by simpa [hyδ] using hmod)
  have hpoint (y : Phase d) : |f y| ≤ M * |k (x-y)| := by
    dsimp [f]
    rw [abs_mul]
    by_cases hky : k (x-y) = 0
    · simp [hky]
    · have hyball : y ∈ Metric.closedBall x δ.1 :=
        commutatorBound_shift_support direction γ φ hφ δ x
          (by simpa [Function.support] using hky)
      have hyK' : y ∈ K' := hball x hx hyball
      have hdist : ‖y-x‖ ≤ δ.1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hyball
      exact mul_le_mul_of_nonneg_right (hdiff y hyK' hdist) (abs_nonneg _)
  have hkernelShift := commutatorBound_integral_translate k hk x
  calc
    |commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x| =
        |∫ y, f y ∂volume| := by simp [commutator, f, k]
    _ ≤ ∫ y, |f y| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |k (x-y)| ∂volume :=
      integral_mono hf.abs (hshiftAbs.const_mul M) hpoint
    _ = M * ∫ y, |k (x-y)| ∂volume := by rw [integral_const_mul]
    _ = M * ∫ y, |k y| ∂volume := by rw [hkernelShift]
    _ ≤ M * C₀ := mul_le_mul_of_nonneg_left hL1 hM
    _ = C₀ * M := mul_comm _ _

/-- The stationary linear-drift commutator is bounded by the modulus of continuity on a compact
neighborhood and converges uniformly to zero there (equation (ca:eq:kinetic-commutator-bound)). -/
theorem kineticCommutatorBound {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (w : Phase d → ℝ) (K K' : Set (Phase d)),
      IsCompact K → IsCompact K' → K ⊆ interior K' → ContinuousOn w K' →
      (∀ δ : {δ : ℝ // 0 < δ},
        (∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K') → ∀ x ∈ K,
          |commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x| ≤
            C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
              if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0)) ∧
      ∀ η : ℝ, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ → ∀ x ∈ K,
          |commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x| < η := by
  obtain ⟨C₀, hC₀, hL1⟩ := kineticCommutator hd γ hγ φ hφ
  refine ⟨C₀, hC₀, ?_⟩
  intro w K K' hK hK' hKK' hw
  refine ⟨?_, ?_⟩
  · intro δ hball x hx
    obtain ⟨_, ⟨_, ⟨hδL1, _⟩⟩⟩ := hL1 direction δ
    exact kineticCommutatorBound_pointwise C₀ direction γ φ hφ w K K'
      hK' hKK' hw δ hball hδL1 x hx
  · intro η hη
    obtain ⟨δn, hδn, hball⟩ := commutatorBound_exists_neighborhood_radius hK hKK'
    have hUC : UniformContinuousOn w K' := hK'.uniformContinuousOn_of_continuous hw
    have hε : 0 < η / (C₀ + 1) := by positivity
    obtain ⟨δu, hδu, hunif⟩ := Metric.uniformContinuousOn_iff.mp hUC
      (η / (C₀ + 1)) hε
    let δ₀ : ℝ := min δn δu
    have hδ₀ : 0 < δ₀ := by
      dsimp [δ₀]
      exact lt_min hδn hδu
    have hfactor : C₀ * (η / (C₀ + 1)) < η := by
      have hden : 0 < C₀ + 1 := by linarith
      rw [← mul_div_assoc, div_lt_iff₀ hden]
      nlinarith
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ x hx
    have hδn' : δ.1 < δn := lt_of_lt_of_le hδ (min_le_left _ _)
    have hδu' : δ.1 < δu := lt_of_lt_of_le hδ (min_le_right _ _)
    have hball' : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K' := by
      intro y hy z hz
      exact hball y hy (Metric.closedBall_subset_closedBall (le_of_lt hδn') hz)
    have hpoint := kineticCommutatorBound_pointwise C₀ direction γ φ hφ w K K'
      hK' hKK' hw δ hball' (hL1 direction δ).2.2.1 x hx
    have hmod : max 0 (⨆ y ∈ K', ⨆ z ∈ K',
        if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0) ≤ η / (C₀ + 1) := by
      apply max_le hε.le
      change (⨆ y : Phase d, ⨆ hy : y ∈ K', ⨆ z : Phase d, ⨆ hz : z ∈ K',
        if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0) ≤ η / (C₀ + 1)
      apply ciSup_le
      intro y
      by_cases hy : y ∈ K'
      · apply @ciSup_le ℝ (y ∈ K') inferInstance ⟨hy⟩
        intro hy'
        apply ciSup_le
        intro z
        by_cases hz : z ∈ K'
        · apply @ciSup_le ℝ (z ∈ K') inferInstance ⟨hz⟩
          intro hz'
          split_ifs with hyz
          · have hdist : dist y z < δu := by
              rw [dist_eq_norm]
              exact lt_of_le_of_lt hyz hδu'
            have hval := hunif y hy z hz hdist
            simpa [Real.dist_eq] using hval.le
          · exact hε.le
        · simp [hz, hε.le]
      · simp [hy, hε.le]
    calc
      |commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x|
          ≤ C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
              if ‖y-z‖ ≤ δ.1 then |w y-w z| else 0) := hpoint
      _ ≤ C₀ * (η / (C₀ + 1)) := mul_le_mul_of_nonneg_left hmod hC₀
      _ < η := hfactor

end GKEK.Internal.Cauchy

end
