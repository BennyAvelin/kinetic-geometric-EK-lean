/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs

/-! # Integrability for the centered Poisson normalizer -/

@[expose] public section

open MeasureTheory Set Topology

namespace GKEK.Internal.Wells

/-- **The centered subsolutions step in the proof of Theorem (thm:poisson-flatness)** The logarithm
of the continuous nonnegative representative is integrable on the source product cube, and its
integral agrees with that of the a.e.-equal Poisson representative used in the geometric mean. -/
theorem poisson_centered_normalizer_integrability {d : ℕ}
    (D : Set (GKEK.Phase d)) (T T' : GKEK.Phase d → ℝ)
    (hT'cont : ContinuousOn T' D) (hT'nonneg : ∀ x ∈ D, 0 ≤ T' x)
    (hT'ae : T' =ᵐ[volume.restrict D] T) (xQ : GKEK.Phase d)
    (r_q r_p : ℝ) (hrq : 0 < r_q) (hrp : 0 < r_p)
    (hQcompact : IsCompact (closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)))
    (hQD : closure (GKEK.Internal.Wells.phaseProductCube xQ r_q r_p) ⊆ D)
    (δ : ℝ) (hδ : 0 < δ) :
    let Q := GKEK.Internal.Wells.phaseProductCube xQ r_q r_p
    IntegrableOn (fun x => Real.log (T x + δ)) Q volume ∧
      IntegrableOn (fun x => Real.log (T' x + δ)) Q volume ∧
      0 < (volume Q).toReal ∧ volume Q < ⊤ ∧
      (∫ x in Q, Real.log (T x + δ) ∂volume) =
        ∫ x in Q, Real.log (T' x + δ) ∂volume := by
  let Q := GKEK.Internal.Wells.phaseProductCube xQ r_q r_p
  have hQopen : IsOpen Q := by
    change IsOpen
      ({x : GKEK.Phase d | ∀ i : Fin d, |x.q i - xQ.q i| < r_q} ∩
        {x : GKEK.Phase d | ∀ i : Fin d, |x.p i - xQ.p i| < r_p})
    have hq : ∀ i : Fin d,
        IsOpen {x : GKEK.Phase d | |x.q i - xQ.q i| < r_q} := by
      intro i
      apply isOpen_lt
      · fun_prop [GKEK.Phase.q]
      · exact continuous_const
    have hp : ∀ i : Fin d,
        IsOpen {x : GKEK.Phase d | |x.p i - xQ.p i| < r_p} := by
      intro i
      apply isOpen_lt
      · fun_prop [GKEK.Phase.p]
      · exact continuous_const
    have hq' : IsOpen {x : GKEK.Phase d | ∀ i : Fin d,
        |x.q i - xQ.q i| < r_q} := by
      rw [show {x : GKEK.Phase d | ∀ i : Fin d, |x.q i - xQ.q i| < r_q} =
          ⋂ i : Fin d, {x : GKEK.Phase d | |x.q i - xQ.q i| < r_q} by
        ext x
        simp]
      exact isOpen_iInter_of_finite hq
    have hp' : IsOpen {x : GKEK.Phase d | ∀ i : Fin d,
        |x.p i - xQ.p i| < r_p} := by
      rw [show {x : GKEK.Phase d | ∀ i : Fin d, |x.p i - xQ.p i| < r_p} =
          ⋂ i : Fin d, {x : GKEK.Phase d | |x.p i - xQ.p i| < r_p} by
        ext x
        simp]
      exact isOpen_iInter_of_finite hp
    exact hq'.inter hp'
  have hxQ : xQ ∈ Q := by
    simp [Q, GKEK.Internal.Wells.phaseProductCube, hrq, hrp]
  have hQpos : 0 < volume Q := hQopen.measure_pos volume ⟨xQ, hxQ⟩
  have hQfinite : volume Q < ⊤ := by
    exact (measure_mono subset_closure).trans_lt hQcompact.measure_lt_top
  have hQrealpos : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hQpos.ne' hQfinite.ne
  have hT'add_cont : ContinuousOn (fun x => T' x + δ) (closure Q) :=
    (hT'cont.mono hQD).add continuousOn_const
  have hT'add_ne : ∀ x ∈ closure Q, T' x + δ ≠ 0 := by
    intro x hx
    exact ne_of_gt (add_pos_of_nonneg_of_pos (hT'nonneg x (hQD hx)) hδ)
  have hlog_cont : ContinuousOn (fun x => Real.log (T' x + δ)) (closure Q) :=
    hT'add_cont.log hT'add_ne
  have hlogT'closure : IntegrableOn (fun x => Real.log (T' x + δ)) (closure Q) volume :=
    hlog_cont.integrableOn_compact hQcompact
  have hlogT' : IntegrableOn (fun x => Real.log (T' x + δ)) Q volume :=
    hlogT'closure.mono_set subset_closure
  have hT'aeQ : T' =ᵐ[volume.restrict Q] T := by
    exact hT'ae.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (subset_trans subset_closure hQD)))
  have hlogaeQ :
      (fun x => Real.log (T x + δ)) =ᵐ[volume.restrict Q]
        fun x => Real.log (T' x + δ) := by
    filter_upwards [hT'aeQ] with x hx
    rw [← hx]
  have hlogT : IntegrableOn (fun x => Real.log (T x + δ)) Q volume :=
    (integrableOn_congr_fun_ae hlogaeQ).2 hlogT'
  refine ⟨hlogT, hlogT', hQrealpos, hQfinite, ?_⟩
  exact integral_congr_ae hlogaeQ

end GKEK.Internal.Wells

end
