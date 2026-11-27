/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.CutoffGradient

/-!
# Local product estimate for the Lions force pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingLocalProductGibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hham : Continuous (GKEK.ham U) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
  change Continuous (fun x : Phase d => Real.exp (-GKEK.ham U x / ε))
  exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)

private theorem lionsForcePairingLocalProductGibbsDensityLeOne {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    (x : Phase d) : GKEK.gibbsDensity U ε x ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have hham : 0 ≤ GKEK.ham U x := by
    rw [GKEK.ham]
    have hUq : 0 ≤ U x.q := hU0 x.q
    positivity
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le

private theorem lionsForcePairingLocalProductBetaPrimeBound
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have hdiff : Differentiable ℝ (deriv β) := hβ.differentiable_deriv_two
  have hdist : ‖deriv β x - deriv β 0‖ ≤ 1 * ‖x - 0‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hdiff y)
      (fun y _ => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(hβ₂ y).1], (hβ₂ y).2⟩)
      (mem_univ x) (mem_univ 0)
  simpa [hβ0, Real.norm_eq_abs] using hdist

private theorem lionsForcePairingLocalProductPointwiseBound {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (ρ b₂ b χ a : ℝ) (g c p : Pos d)
    (Mχ Mc Mp : ℝ) (hMχ : 0 ≤ Mχ) (hMc : 0 ≤ Mc) (hMp : 0 ≤ Mp)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hb₂₀ : 0 ≤ b₂) (hb₂₁ : b₂ ≤ 1) (hb : |b| ≤ |a|)
    (hχ : |χ| ≤ Mχ) (hc : ‖c‖ ≤ Mc) (hp : ‖p‖ ≤ Mp) :
    ‖(χ * ρ * b₂) • g + (b * ρ) • c -
        (ε⁻¹ * χ * b * ρ) • p‖ ≤
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖g‖ + |a|) := by
  have hρabs : |ρ| ≤ 1 := by rw [abs_of_nonneg hρ₀]; exact hρ₁
  have hb₂abs : |b₂| ≤ 1 := by rw [abs_of_nonneg hb₂₀]; exact hb₂₁
  have hχρb₂ : |χ * ρ * b₂| ≤ Mχ := by
    rw [abs_mul, abs_mul]
    calc
      |χ| * |ρ| * |b₂| ≤ Mχ * 1 * 1 := by
        calc
          |χ| * |ρ| * |b₂| ≤ Mχ * |ρ| * |b₂| := by gcongr
          _ ≤ Mχ * 1 * 1 := by gcongr
      _ = Mχ := by ring
  have hbrho : |b * ρ| ≤ |a| := by
    rw [abs_mul, abs_of_nonneg hρ₀]
    calc
      |b| * ρ ≤ |a| * 1 := by
        calc
          |b| * ρ ≤ |a| * ρ := by gcongr
          _ ≤ |a| * 1 := by gcongr
      _ = |a| := by ring
  have hforce : |ε⁻¹ * χ * b * ρ| * ‖p‖ ≤
      (ε⁻¹ * Mχ * Mp) * |a| := by
    have hεi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
    have hχforce : |ε⁻¹ * χ * b * ρ| ≤ ε⁻¹ * Mχ * |a| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hεi, abs_of_nonneg hρ₀]
      calc
        ε⁻¹ * |χ| * |b| * ρ ≤ ε⁻¹ * Mχ * |a| * 1 := by
          calc
            ε⁻¹ * |χ| * |b| * ρ ≤ ε⁻¹ * Mχ * |b| * ρ := by gcongr
            _ ≤ ε⁻¹ * Mχ * |a| * ρ := by gcongr
            _ ≤ ε⁻¹ * Mχ * |a| * 1 := by gcongr
        _ = ε⁻¹ * Mχ * |a| := by ring
    calc
      |ε⁻¹ * χ * b * ρ| * ‖p‖ ≤ (ε⁻¹ * Mχ * |a|) * Mp := by gcongr
      _ = (ε⁻¹ * Mχ * Mp) * |a| := by ring
  calc
    ‖(χ * ρ * b₂) • g + (b * ρ) • c -
        (ε⁻¹ * χ * b * ρ) • p‖ ≤
        ‖(χ * ρ * b₂) • g‖ + ‖(b * ρ) • c‖ +
          ‖(ε⁻¹ * χ * b * ρ) • p‖ := by
            calc
              _ = ‖((χ * ρ * b₂) • g + (b * ρ) • c) -
                  (ε⁻¹ * χ * b * ρ) • p‖ := by congr 1
              _ ≤ ‖(χ * ρ * b₂) • g + (b * ρ) • c‖ +
                  ‖(ε⁻¹ * χ * b * ρ) • p‖ := norm_sub_le _ _
              _ ≤ _ := by
                calc
                  _ = ‖(ε⁻¹ * χ * b * ρ) • p‖ +
                      ‖(χ * ρ * b₂) • g + (b * ρ) • c‖ := add_comm _ _
                  _ ≤ ‖(ε⁻¹ * χ * b * ρ) • p‖ +
                      (‖(χ * ρ * b₂) • g‖ + ‖(b * ρ) • c‖) :=
                    add_le_add_right (norm_add_le _ _) _
                  _ = _ := by ring
    _ = |χ * ρ * b₂| * ‖g‖ + |b * ρ| * ‖c‖ +
          |ε⁻¹ * χ * b * ρ| * ‖p‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ ≤ Mχ * ‖g‖ + Mc * |a| + (ε⁻¹ * Mχ * Mp) * |a| := by
      have h1 := mul_le_mul_of_nonneg_right hχρb₂ (norm_nonneg g)
      have h2 := mul_le_mul hbrho hc (norm_nonneg c) (abs_nonneg a)
      nlinarith [hforce]
    _ ≤ (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖g‖ + |a|) := by
      have hg : 0 ≤ ‖g‖ := norm_nonneg _
      have ha : 0 ≤ |a| := abs_nonneg _
      have hcoef : 0 ≤ ε⁻¹ * Mχ * Mp := by positivity
      nlinarith [mul_nonneg hMχ ha, mul_nonneg hMc hg,
        mul_nonneg hcoef hg, mul_nonneg hcoef ha]

private theorem lionsForcePairingLocalProductMemLpNormBound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} (C : ℝ) (hC : 0 ≤ C)
    (u : α → ℝ) (G Q : α → E)
    (hu : MemLp u 2 μ) (hG : MemLp G 2 μ) (hQ : MemLp Q 2 μ)
    (hdom : ∀ᵐ x ∂μ, ‖Q x‖ ≤ C * (‖G x‖ + |u x|)) :
    (eLpNorm Q 2 μ).toReal ≤ C * ((eLpNorm G 2 μ).toReal + (eLpNorm u 2 μ).toReal) := by
  have hQnormMeas : AEStronglyMeasurable (fun x => ‖Q x‖) μ :=
    hQ.aestronglyMeasurable.norm
  have hdom' : ∀ᵐ x ∂μ, ‖‖Q x‖‖ ≤ C * (‖G x‖ + |u x|) := by
    filter_upwards [hdom] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (Q x))] using hx
  have hscalar : eLpNorm (fun x => C * (‖G x‖ + |u x|)) 2 μ =
      ENNReal.ofReal C * eLpNorm (fun x => ‖G x‖ + |u x|) 2 μ := by
    have hfun : (fun x => C * (‖G x‖ + |u x|)) =
        C • (fun x => ‖G x‖ + |u x|) := by
      funext x
      simp [smul_eq_mul]
    rw [hfun, eLpNorm_const_smul]
    rw [Real.eNorm_eq_ofReal hC]
  have hnormG : eLpNorm (fun x => ‖G x‖) 2 μ = eLpNorm G 2 μ :=
    eLpNorm_norm G hG.aestronglyMeasurable
  have hnormU : eLpNorm (fun x => |u x|) 2 μ = eLpNorm u 2 μ := by
    simpa [Real.norm_eq_abs] using eLpNorm_norm u hu.aestronglyMeasurable
  have hmajor : eLpNorm Q 2 μ ≤ ENNReal.ofReal C *
      (eLpNorm G 2 μ + eLpNorm u 2 μ) := by
    calc
      eLpNorm Q 2 μ = eLpNorm (fun x => ‖Q x‖) 2 μ :=
        (eLpNorm_norm Q hQ.aestronglyMeasurable).symm
      _ ≤ eLpNorm (fun x => C * (‖G x‖ + |u x|)) 2 μ :=
        eLpNorm_mono_ae_real hQnormMeas hdom'
      _ = ENNReal.ofReal C * eLpNorm (fun x => ‖G x‖ + |u x|) 2 μ := hscalar
      _ ≤ ENNReal.ofReal C *
          (eLpNorm (fun x => ‖G x‖) 2 μ + eLpNorm (fun x => |u x|) 2 μ) := by
        gcongr
        exact eLpNorm_add_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      _ = ENNReal.ofReal C * (eLpNorm G 2 μ + eLpNorm u 2 μ) := by
        rw [hnormG, hnormU]
  have htop : ENNReal.ofReal C * (eLpNorm G 2 μ + eLpNorm u 2 μ) ≠
      (∞ : ℝ≥0∞) := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hG.eLpNorm_ne_top, hu.eLpNorm_ne_top⟩)
  have hreal := ENNReal.toReal_mono htop hmajor
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_add hG.eLpNorm_ne_top hu.eLpNorm_ne_top] at hreal
  exact hreal

private theorem lionsForcePairingLocalProductCompactCoefficients {d : ℕ}
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ Mχ Mc Mp : ℝ, 0 ≤ Mχ ∧ 0 ≤ Mc ∧ 0 ≤ Mp ∧
      (∀ x ∈ K, |χ x| ≤ Mχ) ∧
      (∀ x ∈ K,
        ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)‖ ≤ Mc) ∧
      (∀ x ∈ K, ‖x.p‖ ≤ Mp) := by
  have hgradCont :=
    (lionsForcePairingCutoffGradient χ hχ).1
  have hχc : Continuous (fun x : Phase d => |χ x|) :=
    continuous_abs.comp hχ.continuous
  have hpc : Continuous (fun x : Phase d => ‖x.p‖) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    exact continuous_norm.comp hp
  obtain ⟨Bχ, hBχ⟩ := hK.exists_bound_of_continuousOn hχc.continuousOn
  obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hgradCont).continuousOn
  obtain ⟨Bp, hBp⟩ := hK.exists_bound_of_continuousOn hpc.continuousOn
  let Mχ := max Bχ 0
  let Mc := max Bc 0
  let Mp := max Bp 0
  refine ⟨Mχ, Mc, Mp, le_max_right _ _, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
  · intro x hx
    have h : |χ x| ≤ Bχ := by
      simpa [Real.norm_eq_abs, abs_abs] using hBχ x hx
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h : ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)‖ ≤ Bc := by
      simpa using hBc x hx
    exact h.trans (le_max_left _ _)
  · intro x hx
    have h : ‖x.p‖ ≤ Bp := by simpa using hBp x hx
    exact h.trans (le_max_left _ _)

private theorem lionsForcePairingLocalProductCandidateBound {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {K : Set (Phase d)} (Mχ Mc Mp : ℝ) (hMχ : 0 ≤ Mχ) (hMc : 0 ≤ Mc)
    (hMp : 0 ≤ Mp) (hχK : ∀ x ∈ K, |χ x| ≤ Mχ)
    (hcK : ∀ x ∈ K,
      ‖GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x)‖ ≤ Mc)
    (hpK : ∀ x ∈ K, ‖x.p‖ ≤ Mp) (hK : IsCompact K)
    (v : ℝ × Phase d → ℝ) (P : ℝ × Phase d → Pos d)
    (hv : MemLp v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)))
    (hP : MemLp P 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    let Q : ℝ × Phase d → Pos d := fun z =>
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
    MemLp Q 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) ∧
      (eLpNorm Q 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal ≤
        (Mχ + Mc + ε⁻¹ * Mχ * Mp) *
          ((eLpNorm P 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal +
            (eLpNorm v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))).toReal) := by
  classical
  dsimp
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z +
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  have hρcont := lionsForcePairingLocalProductGibbsDensityContinuous U ε hLip
  have hβcont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβ₂cont : Continuous (deriv (deriv β)) := by
    have hβ' : ContDiff ℝ 1 (deriv β) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hβ |>.2.2
    exact hβ'.continuous_deriv (by norm_num)
  have hχaem : AEStronglyMeasurable (fun z : ℝ × Phase d => χ z.2) μ :=
    (hχ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hρaem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => GKEK.gibbsDensity U ε z.2) μ :=
    (hρcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hvβaem : AEStronglyMeasurable (fun z => deriv β (v z)) μ :=
    hβcont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hvβ₂aem : AEStronglyMeasurable (fun z => deriv (deriv β) (v z)) μ :=
    hβ₂cont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hgradχcont : Continuous (fun z : ℝ × Phase d =>
      GKEK.gradP (fun y => χ y.2) z) := by
    have hc := (lionsForcePairingCutoffGradient χ hχ).1
    convert hc.comp continuous_snd using 1
    funext z
    simp [GKEK.gradP]
  have hgradχaem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => GKEK.gradP (fun y => χ y.2) z) μ :=
    hgradχcont.measurable.aestronglyMeasurable
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
    exact hp.comp continuous_snd
  have hpaem : AEStronglyMeasurable (fun z : ℝ × Phase d => z.2.p) μ :=
    hpcont.aestronglyMeasurable
  have hQmeas : AEStronglyMeasurable Q μ := by
    have h₁ : AEStronglyMeasurable
        (fun z => (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z) μ :=
      ((hχaem.mul hρaem).mul hvβ₂aem).smul hP.aestronglyMeasurable
    have h₂ : AEStronglyMeasurable
        (fun z => (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z) μ :=
      (hvβaem.mul hρaem).smul hgradχaem
    have h₃ : AEStronglyMeasurable
        (fun z => (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          z.2.p) μ := by
      have hcoef : AEStronglyMeasurable
          (fun z => ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) μ := by
        simpa [mul_assoc] using (((hχaem.mul hvβaem).mul hρaem).const_mul ε⁻¹)
      convert hcoef.smul hpaem using 1
    change AEStronglyMeasurable (fun z =>
      (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z +
        (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
          GKEK.gradP (fun y => χ y.2) z -
        (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p) μ
    exact (h₁.add h₂).sub h₃
  have hmajor : MemLp (fun z : ℝ × Phase d =>
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖P z‖ + |v z|)) 2 μ := by
    have hscalar : MemLp (fun z : ℝ × Phase d => ‖P z‖ + |v z|) 2 μ :=
      hP.norm.add hv.abs
    have hfun : (fun z : ℝ × Phase d =>
        (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖P z‖ + |v z|)) =
          (Mχ + Mc + ε⁻¹ * Mχ * Mp) • (fun z => ‖P z‖ + |v z|) := by
      funext z
      simp [smul_eq_mul]
    rw [hfun]
    exact hscalar.const_smul _
  have hKae : ∀ᵐ z ∂μ, z.2 ∈ K := by
    have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
      dsimp [μ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hμeq]
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod hK.measurableSet)]
      with z hz
    exact hz.2
  have hbound : ∀ᵐ z ∂μ, ‖Q z‖ ≤
      (Mχ + Mc + ε⁻¹ * Mχ * Mp) * (‖P z‖ + |v z|) := by
    filter_upwards [hKae] with z hx
    have hρ0 : 0 ≤ GKEK.gibbsDensity U ε z.2 := le_of_lt (Real.exp_pos _)
    have hρ1 := lionsForcePairingLocalProductGibbsDensityLeOne U ε hε hU0 z.2
    have hb := lionsForcePairingLocalProductBetaPrimeBound β hβ hβ0 hβ₂ (v z)
    have hβ₂₀ := (hβ₂ (v z)).1
    have hβ₂₁ := (hβ₂ (v z)).2
    have hχz := hχK z.2 hx
    have hcz : ‖GKEK.gradP (fun y => χ y.2) z‖ ≤ Mc := by
      simpa [GKEK.gradP] using hcK z.2 hx
    have hpz := hpK z.2 hx
    have hpoint := lionsForcePairingLocalProductPointwiseBound ε hε
      (GKEK.gibbsDensity U ε z.2) (deriv (deriv β) (v z)) (deriv β (v z))
      (χ z.2) (v z) (P z) (GKEK.gradP (fun y => χ y.2) z) z.2.p
      Mχ Mc Mp hMχ hMc hMp hρ0 hρ1 hβ₂₀ hβ₂₁ hb hχz hcz hpz
    simpa [Q, GKEK.gradP, smul_eq_mul] using hpoint
  have hQ : MemLp Q 2 μ := hmajor.mono' hQmeas hbound
  have hnorm := lionsForcePairingLocalProductMemLpNormBound
    (Mχ + Mc + ε⁻¹ * Mχ * Mp) (by positivity) v P Q hv hP hQ hbound
  exact ⟨by simpa [μ, Q] using hQ, by simpa [μ, Q] using hnorm⟩

private theorem lionsForcePairingLocalProductTestMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 2 β) (hβ0 : deriv β 0 = 0)
    (hβ₂ : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {K : Set (Phase d)} (hK : IsCompact K) (Mχ : ℝ) (hMχ : 0 ≤ Mχ)
    (hχK : ∀ x ∈ K, |χ x| ≤ Mχ) (v : ℝ × Phase d → ℝ)
    (hv : MemLp v 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K))) :
    MemLp (fun z => χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) 2
      ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  have hρcont := lionsForcePairingLocalProductGibbsDensityContinuous U ε hLip
  have hβcont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hχaem : AEStronglyMeasurable (fun z : ℝ × Phase d => χ z.2) μ :=
    (hχ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
  have hρaem : AEStronglyMeasurable
      (fun z : ℝ × Phase d => GKEK.gibbsDensity U ε z.2) μ :=
    (hρcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hvβaem : AEStronglyMeasurable (fun z => deriv β (v z)) μ :=
    hβcont.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z => χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) μ :=
    (hχaem.mul hvβaem).mul hρaem
  have hmajor : MemLp (fun z : ℝ × Phase d => Mχ * |v z|) 2 μ := by
    simpa [μ, mul_comm] using hv.norm.const_mul Mχ
  have hKae : ∀ᵐ z ∂μ, z.2 ∈ K := by
    have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
      dsimp [μ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    rw [hμeq]
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod hK.measurableSet)]
      with z hz
    exact hz.2
  have hbound : ∀ᵐ z ∂μ,
      ‖χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2‖ ≤ Mχ * |v z| := by
    filter_upwards [hKae] with z hz
    have hβ' := lionsForcePairingLocalProductBetaPrimeBound β hβ hβ0 hβ₂ (v z)
    have hρ0 : 0 ≤ GKEK.gibbsDensity U ε z.2 := le_of_lt (Real.exp_pos _)
    have hρ1 := lionsForcePairingLocalProductGibbsDensityLeOne U ε hε hU0 z.2
    have hρabs : |GKEK.gibbsDensity U ε z.2| ≤ 1 := by
      rw [abs_of_nonneg hρ0]
      exact hρ1
    calc
      ‖χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2‖ =
          |χ z.2| * |deriv β (v z)| * |GKEK.gibbsDensity U ε z.2| := by
            simp only [Real.norm_eq_abs, abs_mul]
      _ ≤ Mχ * |v z| * 1 := by
            gcongr
            exact hχK z.2 hz
      _ = Mχ * |v z| := by ring
  exact hmajor.mono' hmeas hbound

/-- The cutoff weighted value and its momentum product-rule gradient are locally `L²`, with a
uniform bound independent of the nonnegative locally Lipschitz potential and time interval (the L²
force pairing step in the proof of the initial-value chain rule for the L² weak class). -/
theorem lionsForcePairingLocalProductBound {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (χ : Phase d → ℝ) (hχ : ContDiff ℝ 1 χ)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Pos d → ℝ), LocallyLipschitz U →
      (∀ q, 0 ≤ U q) → ∀ (T : ℝ) (β : ℝ → ℝ), ContDiff ℝ 2 β →
      deriv β 0 = 0 → (∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) →
      ∀ (v : ℝ × Phase d → ℝ) (P : ℝ × Phase d → Pos d),
        let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
        MemLp v 2 μ → MemLp P 2 μ →
        let Q : ℝ × Phase d → Pos d := fun z =>
          (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z +
            (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
              GKEK.gradP (fun y => χ y.2) z -
            (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
        MemLp (fun z => χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) 2 μ ∧
          MemLp Q 2 μ ∧
          (eLpNorm Q 2 μ).toReal ≤ C *
            ((eLpNorm v 2 μ).toReal + (eLpNorm P 2 μ).toReal) := by
  obtain ⟨Mχ, Mc, Mp, hMχ, hMc, hMp, hχK, hcK, hpK⟩ :=
    lionsForcePairingLocalProductCompactCoefficients χ hχ K hK
  let C := Mχ + Mc + ε⁻¹ * Mχ * Mp
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro U hLip hU0 T β hβ hβ0 hβ₂ v P μ hv hP
  let Q : ℝ × Phase d → Pos d := fun z =>
    (χ z.2 * GKEK.gibbsDensity U ε z.2 * deriv (deriv β) (v z)) • P z +
      (deriv β (v z) * GKEK.gibbsDensity U ε z.2) •
        GKEK.gradP (fun y => χ y.2) z -
      (ε⁻¹ * χ z.2 * deriv β (v z) * GKEK.gibbsDensity U ε z.2) • z.2.p
  have hw := lionsForcePairingLocalProductTestMemLp U ε T hε hLip hU0 χ hχ β hβ hβ0 hβ₂
    hK Mχ hMχ hχK v (by simpa [μ] using hv)
  have hQ := lionsForcePairingLocalProductCandidateBound U ε T hε hLip hU0 χ hχ β hβ
    hβ0 hβ₂ Mχ Mc Mp hMχ hMc hMp hχK hcK hpK hK v P
    (by simpa [μ] using hv) (by simpa [μ] using hP)
  refine ⟨by simpa [μ] using hw, hQ.1, ?_⟩
  simpa [C, μ, add_comm] using hQ.2

end GKEK.Internal.Cauchy

end
