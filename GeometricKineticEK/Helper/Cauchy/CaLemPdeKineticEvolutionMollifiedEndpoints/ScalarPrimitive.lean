/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Std.StdSobolevIntervalChainRule

/-!
# Scalar primitive for mollified endpoints
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem mollifiedEndpointsScalarPrimitive_intervalIdentity
    (T : ℝ) (hT : 0 < T) (v a b : ℝ → ℝ) (c : ℝ)
    (hv : ContinuousOn v (Icc 0 T))
    (ha : IntervalIntegrable a volume 0 T)
    (hb : IntervalIntegrable b volume 0 T)
    (htest : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      T ∉ tsupport θ →
      (∫ t in Ioo (0 : ℝ) T, (-(deriv θ t * v t) - θ t * a t) ∂volume) =
        (∫ t in Ioo (0 : ℝ) T, θ t * b t ∂volume) + θ 0 * c)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hTnot : T ∉ tsupport θ) :
    (∫ t in (0 : ℝ)..T, -(v t * deriv θ t)) =
      (∫ t in (0 : ℝ)..T, (a t + b t) * θ t) + c * θ 0 := by
  have hvI : IntervalIntegrable v volume 0 T :=
    hv.intervalIntegrable_of_Icc hT.le
  have hgI : IntervalIntegrable (fun t => a t + b t) volume 0 T := ha.add hb
  have hθIcc : ContinuousOn θ (Icc 0 T) := hθ.continuous.continuousOn
  have hθderivIcc : ContinuousOn (deriv θ) (Icc 0 T) :=
    (hθ.continuous_deriv (by norm_num : (1 : ℕ∞) ≤ ∞)).continuousOn
  have hθuI : ContinuousOn θ (uIcc (0 : ℝ) T) := by
    simpa [uIcc_of_le hT.le] using hθIcc
  have hθderivuI : ContinuousOn (deriv θ) (uIcc (0 : ℝ) T) := by
    simpa [uIcc_of_le hT.le] using hθderivIcc
  have hDerivV : IntervalIntegrable (fun t => deriv θ t * v t) volume 0 T :=
    hvI.continuousOn_mul hθderivuI
  have hThetaA : IntervalIntegrable (fun t => θ t * a t) volume 0 T :=
    ha.continuousOn_mul hθuI
  have hThetaB : IntervalIntegrable (fun t => θ t * b t) volume 0 T :=
    hb.continuousOn_mul hθuI
  have hATheta : IntervalIntegrable (fun t => a t * θ t) volume 0 T :=
    ha.mul_continuousOn hθuI
  have hBTheta : IntervalIntegrable (fun t => b t * θ t) volume 0 T :=
    hb.mul_continuousOn hθuI
  have hWhole : IntervalIntegrable
      (fun t => -(deriv θ t * v t) - θ t * a t) volume 0 T :=
    hDerivV.neg.sub hThetaA
  have hWholeConvert :
      (∫ t in Ioo (0 : ℝ) T,
        (-(deriv θ t * v t) - θ t * a t) ∂volume) =
        (∫ t in (0 : ℝ)..T, (-(deriv θ t * v t) - θ t * a t)) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hBConvert :
      (∫ t in Ioo (0 : ℝ) T, θ t * b t ∂volume) =
        (∫ t in (0 : ℝ)..T, θ t * b t) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hWeak := htest θ hθ hθc hTnot
  rw [hWholeConvert, hBConvert] at hWeak
  have hSplit :
      (∫ t in (0 : ℝ)..T, (-(deriv θ t * v t) - θ t * a t)) =
        (∫ t in (0 : ℝ)..T, -(deriv θ t * v t)) -
          (∫ t in (0 : ℝ)..T, θ t * a t) :=
    intervalIntegral.integral_sub hDerivV.neg hThetaA
  rw [hSplit] at hWeak
  have hThetaAComm :
      (∫ t in (0 : ℝ)..T, θ t * a t) = (∫ t in (0 : ℝ)..T, a t * θ t) := by
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t _ => by ring
  have hThetaBComm :
      (∫ t in (0 : ℝ)..T, θ t * b t) = (∫ t in (0 : ℝ)..T, b t * θ t) := by
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t _ => by ring
  have hAB :
      (∫ t in (0 : ℝ)..T, a t * θ t) + (∫ t in (0 : ℝ)..T, b t * θ t) =
        (∫ t in (0 : ℝ)..T, (a t + b t) * θ t) := by
    calc
      _ = (∫ t in (0 : ℝ)..T, (a t * θ t + b t * θ t)) :=
        (intervalIntegral.integral_add hATheta hBTheta).symm
      _ = _ := by
        apply intervalIntegral.integral_congr_ae
        exact ae_of_all _ fun t _ => by ring
  have hNegSwap :
      (∫ t in (0 : ℝ)..T, -(v t * deriv θ t)) =
        (∫ t in (0 : ℝ)..T, -(deriv θ t * v t)) := by
    apply intervalIntegral.integral_congr_ae
    exact ae_of_all _ fun t _ => by ring
  calc
    (∫ t in (0 : ℝ)..T, -(v t * deriv θ t)) =
        (∫ t in (0 : ℝ)..T, -(deriv θ t * v t)) := hNegSwap
    _ = (∫ t in (0 : ℝ)..T, θ t * a t) +
        (∫ t in (0 : ℝ)..T, θ t * b t) + θ 0 * c := by
      linarith
    _ = (∫ t in (0 : ℝ)..T, (a t + b t) * θ t) + c * θ 0 := by
      rw [hThetaAComm, hThetaBComm, hAB]
      ring

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution) (manuscript):
a continuous scalar function satisfying the one-sided weak time identity is the primitive of its
a.e. time derivative, including both endpoints. -/
theorem mollifiedEndpointsScalarPrimitive (T : ℝ) (hT : 0 < T)
    (v a b D : ℝ → ℝ) (c : ℝ)
    (hv : ContinuousOn v (Icc 0 T))
    (ha : IntervalIntegrable a volume 0 T)
    (hb : IntervalIntegrable b volume 0 T)
    (hD : ∀ᵐ t ∂volume.restrict (Ioo 0 T), D t = a t + b t)
    (htest : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      T ∉ tsupport θ →
      (∫ t in Ioo (0 : ℝ) T, (-(deriv θ t * v t) - θ t * a t) ∂volume) =
        (∫ t in Ioo (0 : ℝ) T, θ t * b t ∂volume) + θ 0 * c) :
    ∀ t ∈ Icc 0 T, v t = c + ∫ s in Icc (0 : ℝ) t, D s ∂volume := by
  let g : ℝ → ℝ := fun t => a t + b t
  have hg : IntervalIntegrable g volume 0 T := ha.add hb
  have hvI : IntervalIntegrable v volume 0 T :=
    hv.intervalIntegrable_of_Icc hT.le
  have hIdentity := mollifiedEndpointsScalarPrimitive_intervalIdentity
    T hT v a b c hv ha hb htest
  have hInterior : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo (0 : ℝ) T →
      (∫ t in (0 : ℝ)..T, -v t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, g t * θ t) := by
    intro θ hθ hθc hθs
    have hθ0 : θ 0 = 0 := by
      by_contra hne
      have hmem : 0 ∈ tsupport θ := subset_tsupport θ (by simpa using hne)
      exact (not_lt_of_ge le_rfl) (hθs hmem).1
    have hTnot : T ∉ tsupport θ := by
      intro hmem
      exact (lt_irrefl T) (hθs hmem).2
    have h := hIdentity θ hθ hθc hTnot
    have h' :
        (∫ t in (0 : ℝ)..T, -v t * deriv θ t) =
          (∫ t in (0 : ℝ)..T, g t * θ t) := by
      calc
        (∫ t in (0 : ℝ)..T, -v t * deriv θ t) =
            (∫ t in (0 : ℝ)..T, -(v t * deriv θ t)) := by
          apply intervalIntegral.integral_congr_ae
          exact ae_of_all _ fun t _ => by ring
        _ = (∫ t in (0 : ℝ)..T, (a t + b t) * θ t) + c * θ 0 := h
        _ = (∫ t in (0 : ℝ)..T, g t * θ t) := by simp [g, hθ0]
    exact h'
  have hOneSided : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Iio T →
      (∫ t in (0 : ℝ)..T, -v t * deriv θ t) =
        (∫ t in (0 : ℝ)..T, g t * θ t) + c * θ 0 := by
    intro θ hθ hθc hθs
    have hTnot : T ∉ tsupport θ := by
      intro hmem
      exact (lt_irrefl T) (hθs hmem)
    have h := hIdentity θ hθ hθc hTnot
    simpa [g, mul_comm] using h
  obtain ⟨w, hwAC, hweq, hwformula, _hchain, _hbound, hwtrace, _huniq⟩ :=
    GKEK.Internal.Std.sobolevIntervalChainRule hT v g hvI hg hInterior
  have hwOne := hwtrace c hOneSided
  have hweqIcc : w =ᵐ[volume.restrict (Icc 0 T)] v := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    exact hweq
  have hwCont : ContinuousOn w (Icc 0 T) := by
    simpa [uIcc_of_le hT.le] using hwAC.continuousOn
  have hEqOn : EqOn w v (Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hT) hweqIcc hwCont hv
  intro t ht
  have hDt : ∀ᵐ s ∂volume.restrict (Ioo 0 t), D s = a s + b s := by
    apply (ae_restrict_iff' measurableSet_Ioo).2
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hD] with s hs hst
    exact hs ⟨hst.1, lt_of_lt_of_le hst.2 ht.2⟩
  have hIntegralD :
      (∫ s in (0 : ℝ)..t, a s + b s) = ∫ s in Icc 0 t, D s ∂volume := by
    calc
      (∫ s in (0 : ℝ)..t, a s + b s) =
          ∫ s in Ioo (0 : ℝ) t, a s + b s ∂volume := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      _ = ∫ s in Ioo (0 : ℝ) t, D s ∂volume := by
        apply integral_congr_ae
        exact hDt.mono fun s hs => hs.symm
      _ = ∫ s in Icc (0 : ℝ) t, D s ∂volume := by
        rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  calc
    v t = w t := (hEqOn ht).symm
    _ = w 0 + (∫ s in (0 : ℝ)..t, g s) := hwformula t ht
    _ = c + (∫ s in (0 : ℝ)..t, g s) := by rw [hwOne]
    _ = c + ∫ s in Icc (0 : ℝ) t, D s ∂volume := by
      simpa [g] using congrArg (fun x : ℝ => c + x) hIntegralD

end GKEK.Internal.Cauchy
