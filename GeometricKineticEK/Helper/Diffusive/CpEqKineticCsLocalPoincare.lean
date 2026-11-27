/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Helper.Wells.LemLocalMoment
public import TauCeti.MeasureTheory.Integral.Average

/-!
# Local kinetic Poincaré estimate with zero source
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Diffusive

private theorem kineticCsLocalPoincarePositionCubeClosureCompact {d : ℕ}
    (c : GKEK.Pos d) (r : ℝ) :
    IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) :=
    {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem kineticCsLocalPoincareFiniteCube {d : ℕ} (center : GKEK.Phase d)
    (r_q r_p : ℝ) :
    IsFiniteMeasure (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - center.p i| < r_p}
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube center r_q r_p
  let F : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y.1 y.2
  have hcompact : IsCompact (F '' (closure Qq ×ˢ closure Qp)) := by
    apply (kineticCsLocalPoincarePositionCubeClosureCompact center.q r_q).prod
      (kineticCsLocalPoincarePositionCubeClosureCompact center.p r_p) |>.image
    change Continuous (fun y : GKEK.Pos d × GKEK.Pos d => WithLp.toLp 2 y)
    exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)
  have hsubset : Q ⊆ F '' (closure Qq ×ˢ closure Qp) := by
    intro x hx
    have hx' := (GKEK.Internal.Wells.mem_phaseProductCube center x r_q r_p).mp hx
    refine ⟨(x.q, x.p), ⟨subset_closure hx'.1, subset_closure hx'.2⟩, ?_⟩
    rfl
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top

private theorem kineticCsLocalPoincareAverageMinimizes {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : MemLp f (2 : ℝ≥0∞) μ) (c : ℝ) :
    ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ ≤
      ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  let m : ℝ := ⨍ y, f y ∂μ
  let v : α → ℝ := fun x => f x - m
  have hv : MemLp v 2 μ := by
    exact hf.sub (memLp_const m)
  have hvInt : Integrable v μ := hv.integrable (by norm_num)
  have hvSq : Integrable (fun x => v x ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using hv.integrable_sq
  have hcross : Integrable (fun x => (2 * (m - c)) * v x) μ :=
    hvInt.const_mul (2 * (m - c))
  have hconst : Integrable (fun _ : α => (m - c) ^ 2) μ := integrable_const _
  have hmean : ∫ x, v x ∂μ = 0 := by
    dsimp [v, m]
    exact integral_sub_average μ f
  have hexpand :
      ∫ x, ‖f x - c‖ ^ 2 ∂μ =
        (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
    calc
      ∫ x, ‖f x - c‖ ^ 2 ∂μ =
          ∫ x, (v x ^ 2 + (2 * (m - c)) * v x + (m - c) ^ 2) ∂μ := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.norm_eq_abs, sq_abs]
            dsimp [v]
            ring
      _ = ∫ x, (v x ^ 2 + ((2 * (m - c)) * v x + (m - c) ^ 2)) ∂μ := by
            congr 1
            funext x
            ring
      _ = (∫ x, v x ^ 2 ∂μ) + ∫ x, (2 * (m - c)) * v x + (m - c) ^ 2 ∂μ :=
            integral_add hvSq (hcross.add hconst)
      _ = (∫ x, v x ^ 2 ∂μ) + (∫ x, (2 * (m - c)) * v x ∂μ) +
          ∫ x, (m - c) ^ 2 ∂μ := by
            rw [integral_add hcross hconst]
            ring
  have hcrosszero : ∫ x, (2 * (m - c)) * v x ∂μ = 0 := by
    rw [integral_const_mul, hmean, mul_zero]
  have hconstnonneg : 0 ≤ ∫ x, (m - c) ^ 2 ∂μ := by
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg (m - c))
  have hbound : ∫ x, v x ^ 2 ∂μ ≤ ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
    rw [hexpand, hcrosszero]
    linarith
  simpa [m, v, Real.norm_eq_abs, sq_abs] using hbound

private theorem kineticCsLocalPoincareLpNormToSqrt {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)
  have hform : eLpNorm f 2 μ =
      ENNReal.ofReal (Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top]
    congr 1
    norm_num [Real.sqrt_eq_rpow]
  rw [hform, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Equation (cp:eq:kinetic-cs-local-poincare); the zero-source reduction is. -/
theorem kineticCsLocalPoincare {d : ℕ} (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (center : GKEK.Phase d) (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hLip : LocallyLipschitz U)
    (hGradU : GKEK.EssentiallyBoundedVectorOn volume
      {q : GKEK.Pos d | ∀ i : Fin d, |q i - center.q i| < r_q} (gradient U)) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ f : GKEK.Phase d → ℝ,
      ∀ G : GKEK.Phase d → GKEK.Pos d,
        GKEK.WeakNegativeGeneratorEquationOn .forward
          (GKEK.Internal.Wells.phaseProductCube center r_q r_p) U γ ε f (fun _ => 0) →
        GKEK.HasWeakMomentumGradientOn
          (GKEK.Internal.Wells.phaseProductCube center r_q r_p) f G →
        MemLp f (2 : ℝ≥0∞)
          (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
        MemLp G (2 : ℝ≥0∞)
          (volume.restrict (GKEK.Internal.Wells.phaseProductCube center r_q r_p)) →
        Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
          |f x - ⨍ y in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
            f y ∂volume| ^ 2) ≤
          C_Q * Real.sqrt (∫ x in GKEK.Internal.Wells.phaseProductCube center r_q r_p,
            ‖G x‖ ^ 2) := by
  let Q : Set (GKEK.Phase d) := GKEK.Internal.Wells.phaseProductCube center r_q r_p
  let μ : Measure (GKEK.Phase d) := volume.restrict Q
  have hμfinite : IsFiniteMeasure μ := by
    dsimp [μ, Q]
    exact kineticCsLocalPoincareFiniteCube center r_q r_p
  have hQtop : volume Q ≠ ∞ := by
    simpa [μ] using hμfinite.measure_univ_lt_top.ne
  by_cases hd : d = 0
  · refine ⟨1, by norm_num, ?_⟩
    subst d
    have hQeq : Q = Set.univ := by
      ext x
      simp [Q, GKEK.Internal.Wells.phaseProductCube]
    have hQne : volume Q ≠ 0 := by
      rw [hQeq]
      exact isOpen_univ.measure_ne_zero volume univ_nonempty
    letI instCpEqKineticCsLocalPoincarePhaseZero : Subsingleton (GKEK.Phase 0) :=
      ⟨fun x y => congrArg (WithLp.toLp 2) (Subsingleton.elim x.ofLp y.ofLp)⟩
    intro ε hε hεle f G heq hweak hf hG
    have hmean : ∀ x ∈ Q,
        ‖f x - (⨍ y in Q, f y ∂volume)‖ₑ = 0 := by
      intro x _
      exact TauCeti.enorm_sub_setAverage_eq_zero_of_subsingleton x hQne
        hQtop
    have hleft :
        Real.sqrt (∫ x in Q, |f x - ⨍ y in Q, f y ∂volume| ^ 2) = 0 := by
      have hQmeas : MeasurableSet Q := by
        rw [hQeq]
        exact MeasurableSet.univ
      have hzero :
          (fun x => |f x - ⨍ y in Q, f y ∂volume| ^ 2) =ᵐ[μ] fun _ => 0 := by
        apply (ae_restrict_iff' hQmeas).2
        filter_upwards with x
        intro hx
        have hx' : f x - (⨍ y in Q, f y ∂volume) = 0 :=
          eNorm_eq_zero.mp (hmean x hx)
        simp [hx']
      calc
        Real.sqrt (∫ x in Q, |f x - ⨍ y in Q, f y ∂volume| ^ 2) =
            Real.sqrt (∫ x, |f x - ⨍ y in Q, f y ∂volume| ^ 2 ∂μ) := by rfl
        _ = 0 := by rw [integral_congr_ae hzero]; simp
    rw [hleft]
    positivity
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - center.q i| < r_q}
    let μq : Measure (GKEK.Pos d) := volume.restrict Qq
    have hGradMem : MemLp (gradient U) (⊤ : ℝ≥0∞) μq := by
      simpa [μq, Qq, GKEK.EssentiallyBoundedVectorOn] using hGradU
    let Ubound : ℝ := lpNorm (gradient U) ⊤ μq
    have hUbound : 0 ≤ Ubound := by
      dsimp [Ubound, lpNorm]
      exact ENNReal.toReal_nonneg
    have hGradBound : ∀ᵐ q ∂μq, ‖gradient U q‖ ≤ Ubound := by
      simpa [Ubound] using ae_le_lpNorm_exponent_top hGradMem
    obtain ⟨C₀, hC₀, hLocalMoment⟩ :=
      GKEK.Internal.Wells.local_moment hdpos center r_q r_p γ Ubound hrq hrp hγ hUbound
    refine ⟨C₀ + 1, by linarith, ?_⟩
    intro ε hε hεle f G heq hweak hf hG
    have hGradBound' :
        ∀ᵐ q ∂(volume.restrict Qq), ‖gradient U q‖ ≤ Ubound := by
      simpa [μq] using hGradBound
    have hzero : MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) 2 μ := by
      exact memLp_const 0
    obtain ⟨c, hc⟩ := hLocalMoment U hLip hGradBound' ε hε hεle f G
      (fun _ => 0) hf hG hweak hzero heq
    have hconst : MemLp (fun _ : GKEK.Phase d => c) 2 μ := memLp_const c
    have hfc : MemLp (fun x => f x - c) 2 μ := hf.sub hconst
    let avg : ℝ := ⨍ x in Q, f x ∂volume
    have hvar := kineticCsLocalPoincareAverageMinimizes f hf c
    have hvar' :
        ∫ x in Q, |f x - avg| ^ 2 ∂volume ≤
          ∫ x in Q, |f x - c| ^ 2 ∂volume := by
      simpa [μ, Q, avg, Real.norm_eq_abs, sq_abs] using hvar
    have hconstNorm := kineticCsLocalPoincareLpNormToSqrt hfc
    have hGnorm := kineticCsLocalPoincareLpNormToSqrt hG
    have hmoment :
        (eLpNorm (fun x => f x - c) 2 μ).toReal ≤ C₀ * (eLpNorm G 2 μ).toReal := by
      simpa using hc
    have htarget :
        Real.sqrt (∫ x in Q, |f x - avg| ^ 2 ∂volume) ≤
          (C₀ + 1) * Real.sqrt (∫ x in Q, ‖G x‖ ^ 2 ∂volume) := by
      calc
        Real.sqrt (∫ x in Q, |f x - avg| ^ 2 ∂volume) ≤
            Real.sqrt (∫ x in Q, |f x - c| ^ 2 ∂volume) := Real.sqrt_le_sqrt hvar'
        _ = (eLpNorm (fun x => f x - c) 2 μ).toReal := by
          simpa [μ, Q, Real.norm_eq_abs, sq_abs] using hconstNorm.symm
        _ ≤ C₀ * (eLpNorm G 2 μ).toReal := hmoment
        _ = C₀ * Real.sqrt (∫ x in Q, ‖G x‖ ^ 2 ∂volume) := by
          rw [← hGnorm]
        _ ≤ (C₀ + 1) * Real.sqrt (∫ x in Q, ‖G x‖ ^ 2 ∂volume) := by
          have hnonneg : 0 ≤ Real.sqrt (∫ x in Q, ‖G x‖ ^ 2 ∂volume) := Real.sqrt_nonneg _
          nlinarith
    simpa [Q, avg] using htarget

end GKEK.Internal.Diffusive

end
