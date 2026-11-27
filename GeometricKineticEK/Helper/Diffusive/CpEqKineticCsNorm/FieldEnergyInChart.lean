/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs
public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Kinetic trial-field energy in chart coordinates
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm): The Gibbs energy of the longitudinal
trial field is integrable and has the stated chart-coordinate expression. -/
theorem kineticCsNormFieldEnergyInChart {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU : LocallyLipschitz U) (γ ε : ℝ) (_hγ : 0 < γ) (hε : 0 < ε)
    (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hVol : MeasurePreserving
      (fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        z + P (WithLp.toLp 2 c)) volume volume)
    (a Hstar L : ℝ) (ha : a = γ * ‖n.p‖ ^ 2) (hL : 0 < L)
    (I : Set ℝ) (hIm : MeasurableSet I) (hIb : Bornology.IsBounded I)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (hYm : MeasurableSet Y)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (hchi : Continuous chi) (hchiSupp : HasCompactSupport chi)
    (g psi fLong : ℝ → ℝ) (hg : Continuous g) (hpsi : Continuous psi)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (hG : Continuous G)
    (hDeriv : ∀ s ∈ I,
      HasDerivAt fLong (-(psi s * Real.exp (-g s / ε)) / L) s) :
    let x := GKEK.Internal.Diffusive.kineticCsField z P I Y chi fLong n
    let R := fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)
    Integrable (fun v => inner ℝ (x v) (GKEK.Sγ γ (x v))) (GKEK.gibbs U ε) ∧
      (∫ v, inner ℝ (x v) (GKEK.Sγ γ (x v)) ∂GKEK.gibbs U ε) =
        (a * Real.exp (-Hstar / ε) / L ^ 2) *
          ∫ c in I ×ˢ Y,
            chi c.2 ^ 2 * psi c.1 ^ 2 * Real.exp (-R c / ε) *
              Real.exp (-(g c.1 + G c.2) / ε) := by
  classical
  let E := EuclideanSpace ℝ (Fin (2 * d - 1))
  let C : GKEK.Chart (2 * d - 1) ≃L[ℝ] ℝ × E :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let Φ : ℝ × E ≃ₜ GKEK.Phase d :=
    C.toHomeomorph.symm.trans P.toHomeomorph |>.trans (Homeomorph.addLeft z)
  have hΦ : (Φ : ℝ × E → GKEK.Phase d) =
      fun c => z + P (WithLp.toLp 2 c) := by
    funext c
    simp [Φ, C, WithLp.prodContinuousLinearEquiv_symm_apply]
  have hΦvol : MeasurePreserving (Φ : ℝ × E → GKEK.Phase d) volume volume := by
    simpa only [hΦ] using hVol
  let rect : Set (ℝ × E) := I ×ˢ Y
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' rect)
  have hN : N = (Φ : ℝ × E → GKEK.Phase d) '' rect := by
    ext v
    simp only [N, rect, Set.mem_image]
    constructor
    · rintro ⟨c, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by simp [hΦ]
        ⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨WithLp.toLp 2 c, ⟨c, hc, rfl⟩, by simp [hΦ]
        ⟩
  have hmem (c : ℝ × E) :
      (Φ c ∈ N) ↔ c ∈ rect := by
    rw [hN]
    constructor
    · rintro ⟨c', hc', heq⟩
      exact (Φ.injective heq).symm ▸ hc'
    · intro hc
      exact ⟨c, hc, rfl⟩
  let x : GKEK.Phase d → GKEK.Phase d :=
    GKEK.Internal.Diffusive.kineticCsField z P I Y chi fLong n
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let q : GKEK.Phase d → ℝ := fun v => inner ℝ (x v) (GKEK.Sγ γ (x v))
  let R : ℝ × E → ℝ := fun c =>
    GKEK.ham U (Φ c) - (Hstar - g c.1 + G c.2)
  let pref : ℝ := a * Real.exp (-Hstar / ε) / L ^ 2
  let K : ℝ × E → ℝ := fun c =>
    chi c.2 ^ 2 * psi c.1 ^ 2 * Real.exp (-R c / ε) *
      Real.exp (-(g c.1 + G c.2) / ε)
  let S : Set (ℝ × E) := I ×ˢ (Y ∩ tsupport chi)
  have hUcont : Continuous U := hU.continuous
  have hham : Continuous (GKEK.ham U) := by
    have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
      hUcont.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
    have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
      continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact hUq.add (((continuous_pow 2).comp hp).div_const 2)
  have hR : Continuous R := by
    dsimp [R]
    exact (hham.comp (by simpa only [hΦ] using Φ.continuous)).sub
      ((continuous_const.sub (hg.comp continuous_fst)).add (hG.comp continuous_snd))
  have hK : Continuous K := by
    dsimp [K, R, ρ]
    fun_prop
  have hSmeas : MeasurableSet S := hIm.prod (hYm.inter (isClosed_tsupport chi).measurableSet)
  have hrectMeas : MeasurableSet rect := hIm.prod hYm
  have hSsub : S ⊆ closure (I ×ˢ tsupport chi) := by
    exact fun c hc => subset_closure ⟨hc.1, hc.2.2⟩
  have hcomp : IsCompact (closure (I ×ˢ tsupport chi)) := by
    apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
    exact (hIb.prod hchiSupp.isBounded).closure
  have hKintOn : IntegrableOn K (closure (I ×ˢ tsupport chi)) volume :=
    hK.continuousOn.integrableOn_compact hcomp
  have hKint : Integrable (S.indicator K) volume := by
    apply (integrable_indicator_iff hSmeas).2
    exact hKintOn.mono_set hSsub
  have hchi_zero (y : E) (hy : y ∉ tsupport chi) : chi y = 0 := by
    by_contra hne
    exact hy (subset_closure (by simpa [Function.mem_support] using hne))
  have hInd : rect.indicator K = S.indicator K := by
    funext c
    by_cases hc : c ∈ rect
    · by_cases hy : c.2 ∈ tsupport chi
      · have hcS : c ∈ S := ⟨hc.1, hc.2, hy⟩
        simp [hc, hcS, S, rect]
      · have hχ := hchi_zero c.2 hy
        have hKzero : K c = 0 := by
          change chi c.2 ^ 2 * _ * _ * _ = 0
          rw [hχ]
          simp
        simpa [hc, hy, S, rect] using hKzero
    · have hcS : c ∉ S := fun h => hc ⟨h.1, h.2.1⟩
      simp [hc, hcS]
  have hprefInd :
      S.indicator (fun c : ℝ × E => pref * K c) =
        fun c => pref * S.indicator K c := by
    funext c
    by_cases hc : c ∈ S <;> simp [hc]
  have hpull :
      (fun c : ℝ × E => ρ (Φ c) * q (Φ c)) =
        S.indicator (fun c => pref * K c) := by
    funext c
    by_cases hc : c ∈ rect
    · have hfield : x (Φ c) = (chi c.2 * deriv fLong c.1) • n := by
        have hcN : Φ c ∈ N := (hmem c).mpr hc
        have hcoords : P.symm (Φ c - z) = WithLp.toLp 2 c := by
          rw [hΦ]
          simp
        change (if Φ c ∈ N then
          (chi (WithLp.ofLp (P.symm (Φ c - z))).2 *
            deriv fLong (WithLp.ofLp (P.symm (Φ c - z))).1) • n else 0) = _
        simp [hcN, hcoords]
      have hder : deriv fLong c.1 =
          -(psi c.1 * Real.exp (-g c.1 / ε)) / L :=
        (hDeriv c.1 hc.1).deriv
      have henergy : q (Φ c) = a * (chi c.2 * deriv fLong c.1) ^ 2 := by
        have hbase (w : GKEK.Phase d) :
            inner ℝ w (GKEK.Sγ γ w) = γ * ‖w.p‖ ^ 2 := by
          simp [GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.p, real_inner_smul_right]
        have hnorm : ∀ t : ℝ,
            ‖t • n.p‖ ^ 2 = t ^ 2 * ‖n.p‖ ^ 2 := by
          intro t
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        change inner ℝ (x (Φ c)) (GKEK.Sγ γ (x (Φ c))) = _
        rw [hfield, hbase]
        rw [show ((chi c.2 * deriv fLong c.1) • n).p =
            (chi c.2 * deriv fLong c.1) • n.p by simp [GKEK.Phase.p]]
        rw [hnorm, ha]
        ring
      have hhamval : GKEK.ham U (Φ c) = Hstar - g c.1 + G c.2 + R c := by
        dsimp [R]
        ring
      have hExp :
          Real.exp (-(Hstar - g c.1 + G c.2 + R c) / ε) *
              (Real.exp (-g c.1 / ε)) ^ 2 =
            Real.exp (-Hstar / ε) * Real.exp (-R c / ε) *
              Real.exp (-(g c.1 + G c.2) / ε) := by
        have hleft :
            Real.exp (-(Hstar - g c.1 + G c.2 + R c) / ε) *
                (Real.exp (-g c.1 / ε)) ^ 2 =
              Real.exp (-(Hstar - g c.1 + G c.2 + R c) / ε +
                -g c.1 / ε + -g c.1 / ε) := by
          rw [pow_two, ← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hright :
            Real.exp (-Hstar / ε) * Real.exp (-R c / ε) *
                Real.exp (-(g c.1 + G c.2) / ε) =
              Real.exp (-Hstar / ε + -R c / ε + -((g c.1 + G c.2) / ε)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        have hexp :
            -(Hstar - g c.1 + G c.2 + R c) / ε +
                -g c.1 / ε + -g c.1 / ε =
              -Hstar / ε + -R c / ε + -((g c.1 + G c.2) / ε) := by
          field_simp [ne_of_gt hε]; ring_nf
        calc
          _ = Real.exp (-(Hstar - g c.1 + G c.2 + R c) / ε +
              -g c.1 / ε + -g c.1 / ε) := hleft
          _ = Real.exp (-Hstar / ε + -R c / ε + -((g c.1 + G c.2) / ε)) :=
            congrArg Real.exp hexp
          _ = _ := hright.symm
      have hval : ρ (Φ c) * q (Φ c) = pref * K c := by
        rw [henergy, hder]
        change Real.exp (-GKEK.ham U (Φ c) / ε) *
            (a * (chi c.2 * (-(psi c.1 * Real.exp (-g c.1 / ε)) / L)) ^ 2) =
          pref * K c
        rw [hhamval]
        simp only [pref, K]
        calc
          _ = (a * chi c.2 ^ 2 * psi c.1 ^ 2 / L ^ 2) *
              (Real.exp (-(Hstar - g c.1 + G c.2 + R c) / ε) *
                (Real.exp (-g c.1 / ε)) ^ 2) := by
            field_simp [ne_of_gt hL]
          _ = (a * chi c.2 ^ 2 * psi c.1 ^ 2 / L ^ 2) *
              (Real.exp (-Hstar / ε) * Real.exp (-R c / ε) *
                Real.exp (-(g c.1 + G c.2) / ε)) := by rw [hExp]
          _ = _ := by ring
      by_cases hy : c.2 ∈ tsupport chi
      · have hcS : c ∈ S := ⟨hc.1, hc.2, hy⟩
        simp [hcS, hval]
      · have hχ := hchi_zero c.2 hy
        have hcS : c ∉ S := fun h => hy h.2.2
        simp [hcS, hval, hχ, K]
    · have hzero : x (Φ c) = 0 := by
        have hnotN : Φ c ∉ N := fun hn => hc ((hmem c).mp hn)
        change (if Φ c ∈ N then
          (chi (WithLp.ofLp (P.symm (Φ c - z))).2 *
            deriv fLong (WithLp.ofLp (P.symm (Φ c - z))).1) • n else 0) = 0
        simp [hnotN]
      have hqzero : q (Φ c) = 0 := by simp [q, hzero]
      have hcS : c ∉ S := fun h => hc ⟨h.1, h.2.1⟩
      simp [hcS, hqzero]
  have hprefKint : Integrable (S.indicator (fun c => pref * K c)) volume := by
    rw [hprefInd]
    exact hKint.const_mul pref
  have hweightedInt : Integrable (fun v => ρ v * q v) volume := by
    apply (hΦvol.integrable_comp_emb Φ.measurableEmbedding).mp
    change Integrable (fun c => ρ (Φ c) * q (Φ c)) volume
    rw [hpull]
    exact hprefKint
  have hρcont : Continuous ρ := by
    change Continuous (fun v : GKEK.Phase d => Real.exp (-GKEK.ham U v / ε))
    fun_prop
  have hρmeas : Measurable (fun v : GKEK.Phase d =>
      ENNReal.ofReal (ρ v)) := hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ v ∂volume, ENNReal.ofReal (ρ v) < (⊤ : ℝ≥0∞) := by
    filter_upwards with v
    exact ENNReal.ofReal_lt_top
  have hqint : Integrable q (GKEK.gibbs U ε) := by
    change Integrable q (volume.withDensity fun v => ENNReal.ofReal (ρ v))
    rw [integrable_withDensity_iff_integrable_smul' hρmeas hρtop]
    have heq : (fun v : GKEK.Phase d => (ENNReal.ofReal (ρ v)).toReal • q v) =
        fun v => ρ v * q v := by
      funext v
      change (ENNReal.ofReal (Real.exp (-GKEK.ham U v / ε))).toReal * q v =
        Real.exp (-GKEK.ham U v / ε) * q v
      rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
    rw [heq]
    exact hweightedInt
  have hintegral :
      (∫ v, q v ∂GKEK.gibbs U ε) = ∫ c, ρ (Φ c) * q (Φ c) ∂volume := by
    change (∫ v, q v ∂(volume.withDensity fun v => ENNReal.ofReal (ρ v))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop]
    calc
      (∫ v, (ENNReal.ofReal (ρ v)).toReal • q v ∂volume) =
          ∫ v, ρ v * q v ∂volume := by
        apply integral_congr_ae
        filter_upwards with v
        change (ENNReal.ofReal (Real.exp (-GKEK.ham U v / ε))).toReal * q v = _
        rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
        simp [ρ, GKEK.gibbsDensity]
      _ = ∫ c, ρ (Φ c) * q (Φ c) ∂volume :=
        (hΦvol.integral_comp Φ.measurableEmbedding (fun v => ρ v * q v)).symm
  constructor
  · exact hqint
  · rw [hintegral, hpull]
    calc
      (∫ c, S.indicator (fun c => pref * K c) c ∂volume) =
          pref * ∫ c, S.indicator K c ∂volume := by
        rw [hprefInd, integral_const_mul]
      _ = pref * ∫ c in S, K c ∂volume := by rw [integral_indicator hSmeas]
      _ = pref * ∫ c in rect, K c ∂volume := by
        congr 1
        calc
          (∫ c in S, K c ∂volume) = ∫ c, S.indicator K c ∂volume :=
            (integral_indicator hSmeas).symm
          _ = ∫ c, rect.indicator K c ∂volume := by rw [← hInd]
          _ = ∫ c in rect, K c ∂volume := integral_indicator hrectMeas
      _ = (a * Real.exp (-Hstar / ε) / L ^ 2) *
          ∫ c in I ×ˢ Y,
            chi c.2 ^ 2 * psi c.1 ^ 2 * Real.exp (-R c / ε) *
              Real.exp (-(g c.1 + G c.2) / ε) := by
        rfl

end GKEK.Internal.Diffusive

end
