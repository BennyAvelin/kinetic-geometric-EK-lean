/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Almost-everywhere identification of the positive-time limit -/

@[expose] public section

open Filter MeasureTheory Topology

namespace GKEK.Internal.Cauchy

/-- The positive time Hölder step in the proof of Lemma (ca:lem:pde-kinetic-evolution). An
almost-everywhere pointwise limit of representatives agrees with the representative of their `L²`
limit. -/
theorem aeEqOfLpTwoAndPointwiseLimits {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (hνμ : ν ≪ μ) (f v : ℕ → X → ℝ) (g w : X → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hLp : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 ((hg).toLp g)))
    (hEq : ∀ n, v n =ᵐ[ν] f n)
    (hv : ∀ᵐ x ∂ν, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    w =ᵐ[ν] g := by
  classical
  have hlimInMeasure :
      TendstoInMeasure μ (fun n => (hf n).toLp (f n)) atTop ((hg).toLp g) :=
    tendstoInMeasure_of_tendsto_Lp hLp
  obtain ⟨ns, hns, hnsLimit⟩ := hlimInMeasure.exists_seq_tendsto_ae
  have hnsLimitν :
      ∀ᵐ x ∂ν,
        Tendsto (fun i => (hf (ns i)).toLp (f (ns i)) x) atTop
          (𝓝 ((hg).toLp g x)) :=
    hνμ.ae_le hnsLimit
  have hreprν :
      ∀ᵐ x ∂ν, ∀ i, (hf (ns i)).toLp (f (ns i)) x = f (ns i) x := by
    rw [ae_all_iff]
    intro i
    exact hνμ.ae_eq (hf (ns i)).coeFn_toLp
  have hgν : ∀ᵐ x ∂ν, (hg).toLp g x = g x :=
    hνμ.ae_eq hg.coeFn_toLp
  have hEqν : ∀ᵐ x ∂ν, ∀ i, v (ns i) x = f (ns i) x := by
    rw [ae_all_iff]
    intro i
    exact hEq (ns i)
  filter_upwards [hnsLimitν, hreprν, hgν, hEqν, hv] with x hlim hrepr hgrepr hident hvx
  have hlp :
      Tendsto (fun i => (hf (ns i)).toLp (f (ns i)) x) atTop (𝓝 (g x)) := by
    simpa only [hgrepr] using hlim
  have hseqEq :
      (fun i => v (ns i) x) =ᶠ[atTop]
        (fun i => (hf (ns i)).toLp (f (ns i)) x) := by
    filter_upwards [Filter.Eventually.of_forall hident] with i hi
    calc
      v (ns i) x = f (ns i) x := hi
      _ = (hf (ns i)).toLp (f (ns i)) x := (hrepr i).symm
  have hvLp : Tendsto (fun i => v (ns i) x) atTop (𝓝 (g x)) :=
    hlp.congr' hseqEq.symm
  have hvSub : Tendsto (fun i => v (ns i) x) atTop (𝓝 (w x)) :=
    hvx.comp hns.tendsto_atTop
  exact (tendsto_nhds_unique hvLp hvSub).symm

end GKEK.Internal.Cauchy
