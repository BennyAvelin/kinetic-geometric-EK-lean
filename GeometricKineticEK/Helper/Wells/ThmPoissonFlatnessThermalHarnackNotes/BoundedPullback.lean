/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import Mathlib.Order.Filter.IsBounded

/-! # Boundedness of normalized thermal pullbacks -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Wells

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness). A continuous
profile pulled back by the thermal chart and divided by a positive normalization is bounded above on
a compact set, hence essentially bounded above on each subset of it. -/
theorem poisson_harnack_bounded_pullback {d : ℕ}
    (xbar : GKEK.Phase d) (ε : ℝ) (hε : 0 < ε) (hεle : ε ≤ 1)
    (D : Set (GKEK.Phase d)) (T : GKEK.Phase d → ℝ) (hT : ContinuousOn T D)
    (δ M : ℝ) (hM : 0 < M) (A K : Set (ℝ × GKEK.Phase d))
    (hK : IsCompact K) (hAK : A ⊆ K) :
    let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle
    Set.image Φ K ⊆ {z : ℝ × GKEK.Phase d | z.2 ∈ D} →
      IsBoundedUnder (· ≤ ·) (ae (volume.restrict A))
        (fun z => (T (Φ z).2 + δ) / M) := by
  dsimp only
  intro hΦK
  let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl) hε hεle
  let f : ℝ × GKEK.Phase d → ℝ := fun z => (T (Φ z).2 + δ) / M
  have hphaseD : ∀ z ∈ K, (Φ z).2 ∈ D := by
    intro z hz
    exact hΦK ⟨z, hz, rfl⟩
  have hphaseCont : Continuous (fun z : ℝ × GKEK.Phase d => (Φ z).2) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => WithLp.toLp 2
      (xbar.q + (-1 * ε * z.1) • xbar.p + (-1 * ε ^ 2) • z.2.q,
       xbar.p + ε • z.2.p))
    have hPhaseQ : Continuous (GKEK.Phase.q (d := d)) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
      exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
    have hPhaseP : Continuous (GKEK.Phase.p (d := d)) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd x)
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) :=
      hPhaseQ.comp continuous_snd
    have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
      hPhaseP.comp continuous_snd
    have hcoeff : Continuous (fun z : ℝ × GKEK.Phase d => -1 * ε * z.1) := by
      fun_prop
    have hcoeff' : Continuous (fun _ : ℝ × GKEK.Phase d => -1 * ε ^ 2) :=
      continuous_const
    have hεconst : Continuous (fun _ : ℝ × GKEK.Phase d => ε) := continuous_const
    have hqout : Continuous (fun z : ℝ × GKEK.Phase d =>
        xbar.q + (-1 * ε * z.1) • xbar.p + (-1 * ε ^ 2) • z.2.q) :=
      (continuous_const.add (hcoeff.smul continuous_const)).add (hcoeff'.smul hq)
    have hpout : Continuous (fun z : ℝ × GKEK.Phase d => xbar.p + ε • z.2.p) :=
      continuous_const.add (hεconst.smul hp)
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      (hqout.prodMk hpout)
  have hTcomp : ContinuousOn (fun z : ℝ × GKEK.Phase d => T (Φ z).2) K :=
    hT.comp hphaseCont.continuousOn hphaseD
  have hnum : ContinuousOn (fun z : ℝ × GKEK.Phase d => T (Φ z).2 + δ) K :=
    hTcomp.add continuousOn_const
  have hden : ContinuousOn (fun _ : ℝ × GKEK.Phase d => M) K := continuousOn_const
  have hfcont : ContinuousOn f K := by
    dsimp [f]
    exact hnum.div hden (by
      intro z hz
      exact ne_of_gt hM)
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := f) hfcont
  have hboundK : ∀ᵐ z ∂volume.restrict K, f z ≤ B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hB ⟨z, hz, rfl⟩
  apply isBoundedUnder_of_eventually_le
  exact ae_restrict_of_ae_restrict_of_subset hAK hboundK

end GKEK.Internal.Wells

end
