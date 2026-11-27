/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyWeakMomentumLines
public import GeometricKineticEK.Helper.Cauchy.LcLemChainFullSlabConvergence
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.GibbsSlabLp
public import GeometricKineticEK.Helper.Cauchy.LcLemChainL2ForcePairing.MollifiedInputsL2

/-!
# Local `L²` bounds and convergence for the mollified Cauchy state
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffWeightedMemLpLocally {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    LocallyMemLpOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) f := by
  intro C hC hCD
  let K : Set (Phase d) := Prod.snd '' C
  have hK : IsCompact K := hC.image continuous_snd
  obtain ⟨m, _, hm, _, hρ⟩ := gibbsDensityLocalBounds U ε hε hLip K hK
  have hlocal := lionsForcePairingGibbsSlabLp U ε T m hε hLip hm K
    hK.measurableSet (fun x hx => (hρ x hx).1) f hf
  have hrestrict : (volume.restrict (Ioo 0 T)).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hsubset : C ⊆ Ioo 0 T ×ˢ K := by
    intro z hz
    exact ⟨(hCD hz).1, ⟨z, hz, rfl⟩⟩
  have hmeasure : volume.restrict C ≤
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) := by
    rw [hrestrict]
    exact Measure.restrict_mono hsubset le_rfl
  exact hlocal.1.mono_measure hmeasure

private theorem dualityCutoffGraphGradientMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : KineticCauchyGraphSpace U ε T u)
    (hG : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G) :
    MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  obtain ⟨G₀, _, hG₀, hweak₀⟩ := hgraph
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have hG₀loc := dualityCutoffWeightedMemLpLocally U ε T hε hLip G₀ hG₀
  have huLoc : LocallyMemLpOn volume D (Function.uncurry u) := by
    simpa [D] using hG.2.2.1
  have hG₀loc' : LocallyMemLpOn volume D G₀ := by
    simpa [D] using hG₀loc
  have hG₁loc : LocallyMemLpOn volume D G := by
    simpa [D] using hG.2.2.2.1
  have hweak₀' : HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G₀ := by
    simpa [D] using hweak₀
  have hweak' : HasWeakMomentumGradientSpacetimeOn D (Function.uncurry u) G := by
    simpa [D] using hG
  have hlines₀ := (forceEnergyWeakMomentumLines D hD (Function.uncurry u) G₀
    huLoc hG₀loc').1 hweak₀'
  have hlines := (forceEnergyWeakMomentumLines D hD (Function.uncurry u) G
    huLoc hG₁loc).1 hweak'
  have hae : G₀ =ᵐ[volume.restrict D] G := by
    have hcoord : ∀ i : Fin d,
        (fun z => G₀ z i) =ᵐ[volume.restrict D] (fun z => G z i) := by
      intro i
      exact (hlines₀ i).ae_eq (hlines i)
    filter_upwards [ae_all_iff.2 hcoord] with z hz
    ext i
    exact hz i
  have hgibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous _ _
  have hmeasure : (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hac := Measure.AbsolutelyContinuous.prod
    (Measure.AbsolutelyContinuous.rfl :
      volume.restrict (Ioo 0 T) ≪ volume.restrict (Ioo 0 T)) hgibbsAC
  rw [hmeasure] at hac
  have haeWeighted := hae.filter_mono hac.ae_le
  exact (memLp_congr_ae haeWeighted).1 hG₀

private theorem dualityCutoffMollifiedGradPSliceEq {d : ℕ}
    (T : ℝ) (φ : Phase d → ℝ) (δ : {r : ℝ // 0 < r})
    (u : ℝ → Phase d → ℝ) (v : ℝ × Phase d → ℝ)
    (hv : ∀ τ, τ ∈ Ioo 0 T → ∀ x, v (τ, x) = phaseMollify φ δ (u τ) x) :
    ∀ z, z.1 ∈ Ioo 0 T →
      gradP v z = gradP (fun y => phaseMollify φ δ (u y.1) y.2) z := by
  intro z hz
  rcases z with ⟨τ, x⟩
  unfold GKEK.gradP
  congr 1
  funext p
  exact hv τ hz (Phase.mk x.q p)

/-- The mollified state and its momentum gradient are locally square-integrable on a compact phase
set and converge there on the full open time slab (the reversed time cutoff step in the proof of
Lemma (ca:lem:duality)). -/
theorem dualityCutoffMollifiedStateLp {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hgraph : KineticCauchyGraphSpace U ε T u)
    (hG : HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G)
    (K : Set (Phase d)) (hK : IsCompact K)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : ℕ → {a : ℝ // 0 < a})
    (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0))
    (v : ℕ → ℝ × Phase d → ℝ)
    (hv : ∀ n τ, τ ∈ Ioo 0 T → ∀ x,
      v n (τ, x) = phaseMollify φ (δ n) (u τ) x) :
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
    ((∀ n, MemLp (v n) 2 μ) ∧ MemLp (Function.uncurry u) 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => v n z - u z.1 z.2) 2 μ) atTop (𝓝 0)) ∧
    ((∀ n, MemLp (gradP (v n)) 2 μ) ∧ MemLp G 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => gradP (v n) z - G z) 2 μ) atTop (𝓝 0)) := by
  classical
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
  let w : ℕ → ℝ × Phase d → ℝ := fun n z =>
    spacetimePhaseMollify φ (δ n) (Function.uncurry u) z.1 z.2
  change ((∀ n, MemLp (v n) 2 μ) ∧ MemLp (Function.uncurry u) 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => v n z - u z.1 z.2) 2 μ) atTop (𝓝 0)) ∧
    ((∀ n, MemLp (gradP (v n)) 2 μ) ∧ MemLp G 2 μ ∧
      Tendsto (fun n => eLpNorm (fun z => gradP (v n) z - G z) 2 μ) atTop (𝓝 0))
  by_cases hT : T ≤ 0
  · have hI : Ioo (0 : ℝ) T = ∅ := by
      ext t
      simp only [mem_Ioo, mem_empty_iff_false]
      constructor
      · rintro ⟨ht₀, htT⟩
        linarith
      · intro h
        exact False.elim h
    have htime : volume.restrict (Ioo 0 T) = 0 := by simp [hI]
    have hμ : μ = 0 := by simp [μ, htime]
    have hmemzero (f : ℝ × Phase d → ℝ) : MemLp f 2 μ := by
      have hAE : f =ᵐ[μ] (0 : ℝ × Phase d → ℝ) := by
        change ∀ᵐ z ∂μ, f z = 0
        rw [ae_iff]
        simp [hμ]
      exact (memLp_congr_ae hAE).2 MemLp.zero
    have hmemzeroG (f : ℝ × Phase d → Pos d) : MemLp f 2 μ := by
      have hAE : f =ᵐ[μ] (0 : ℝ × Phase d → Pos d) := by
        change ∀ᵐ z ∂μ, f z = 0
        rw [ae_iff]
        simp [hμ]
      exact (memLp_congr_ae hAE).2 MemLp.zero
    refine ⟨⟨fun n => hmemzero (v n), hmemzero (Function.uncurry u), ?_⟩,
      ⟨fun n => hmemzeroG (gradP (v n)), hmemzeroG G, ?_⟩⟩
    · simp [hμ]
    · simp [hμ]
  · have hTpos : 0 < T := lt_of_not_ge hT
    have hgraphForGradient := hgraph
    have hgraphForFullSlab := hgraph
    obtain ⟨G₀, huWeighted, hG₀Weighted, _⟩ := hgraph
    have hGWeighted := dualityCutoffGraphGradientMemLp U ε T hε hLip u G
      hgraphForGradient hG
    obtain ⟨m, _, hm, _, hρK⟩ := gibbsDensityLocalBounds U ε hε hLip K hK
    have hρ : ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x :=
      fun x hx => (hρK x hx).1
    have huLocal := lionsForcePairingGibbsSlabLp U ε T m hε hLip hm K
      hK.measurableSet hρ (Function.uncurry u) huWeighted
    have hGLocal := lionsForcePairingGibbsSlabLp U ε T m hε hLip hm K
      hK.measurableSet hρ G hGWeighted
    have huMem : MemLp (Function.uncurry u) 2 μ := by
      simpa [μ] using huLocal.1
    have hGMem : MemLp G 2 μ := by
      simpa [μ] using hGLocal.1
    have hμeq : μ = (volume : Measure (ℝ × Phase d)).restrict (Ioo 0 T ×ˢ K) := by
      dsimp [μ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    have hslab : MeasurableSet (Ioo 0 T ×ˢ K) :=
      measurableSet_Ioo.prod hK.measurableSet
    have hMollifiedInputs (n : ℕ) :
        MemLp (w n) 2 μ ∧ MemLp (gradP (w n)) 2 μ := by
      let K' : Set (Phase d) := Metric.cthickening (δ n).1 K
      have hK' : IsCompact K' := by
        change IsCompact (Metric.cthickening (δ n).1 K)
        exact hK.cthickening
      have hballs : ∀ x ∈ K, Metric.closedBall x (δ n).1 ⊆ K' := by
        intro x hx y hy
        exact Metric.closedBall_subset_cthickening hx (δ n).1 hy
      obtain ⟨mn, _, hmn, _, hρ'⟩ := gibbsDensityLocalBounds U ε hε hLip K' hK'
      have hρ'' : ∀ x ∈ K', mn ≤ GKEK.gibbsDensity U ε x :=
        fun x hx => (hρ' x hx).1
      have hu' := lionsForcePairingGibbsSlabLp U ε T mn hε hLip hmn K'
        hK'.measurableSet hρ'' (Function.uncurry u) huWeighted
      have hG' := lionsForcePairingGibbsSlabLp U ε T mn hε hLip hmn K'
        hK'.measurableSet hρ'' G hGWeighted
      have hinputs := lionsForcePairingMollifiedInputsL2 T K K'
        hK.measurableSet hK'.measurableSet φ hφ (δ n) hballs
        (Function.uncurry u) G hG hu'.1 hG'.1
      constructor
      · simpa [w, μ] using hinputs.1
      · simpa [w, μ] using hinputs.2.1
    have hvalueAE (n : ℕ) : v n =ᵐ[μ] w n := by
      rw [hμeq]
      filter_upwards [ae_restrict_mem hslab] with z hz
      simpa [w, spacetimePhaseMollify, Function.uncurry] using hv n z.1 hz.1 z.2
    have hgradAE (n : ℕ) : gradP (v n) =ᵐ[μ] gradP (w n) := by
      rw [hμeq]
      filter_upwards [ae_restrict_mem hslab] with z hz
      exact dualityCutoffMollifiedGradPSliceEq T φ (δ n) u (v n)
        (hv n) z hz.1
    have hvMem (n : ℕ) : MemLp (v n) 2 μ :=
      (memLp_congr_ae (hvalueAE n)).2 (hMollifiedInputs n).1
    have hgradMem (n : ℕ) : MemLp (gradP (v n)) 2 μ :=
      (memLp_congr_ae (hgradAE n)).2 (hMollifiedInputs n).2
    have hvalueLimit := lionsFullSlabMollifyConvergesLocalSequence
      U ε T hLip hK (Function.uncurry u) huWeighted φ hφ δ hδ
    have hvalueLimitActual : Tendsto
        (fun n => eLpNorm (fun z => v n z - u z.1 z.2) 2 μ) atTop (𝓝 0) := by
      apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hvalueLimit
      apply eLpNorm_congr_ae
      filter_upwards [hvalueAE n] with z hz
      simp [w, Function.uncurry, hz]
    let K₁ : Set (Phase d) := Metric.cthickening 1 K
    have hK₁ : IsCompact K₁ := by
      change IsCompact (Metric.cthickening 1 K)
      exact hK.cthickening
    have hKK₁ : K ⊆ interior K₁ := by
      intro x hx
      exact Metric.thickening_subset_interior_cthickening 1 K
        (Metric.self_subset_thickening (by norm_num) K hx)
    have hμmono : μ ≤ (volume.restrict (Ioo 0 T)).prod (volume.restrict K₁) := by
      dsimp [μ]
      exact Measure.prod_mono le_rfl
        (Measure.restrict_mono (hKK₁.trans interior_subset) le_rfl)
    have hzero : MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := MemLp.zero
    have hfull := lionsFullSlabConvergence U 1 ε T (by norm_num) hε hTpos hLip
      u (fun _ => 0) G hgraphForFullSlab hG hzero φ hφ K K₁ hK hK₁ hKK₁
    have hgradientLimit : Tendsto
        (fun n => eLpNorm (fun z => ‖gradP (w n) z - G z‖) 2 μ)
        atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro η hη
      by_cases htop : η = ⊤
      · simp [htop]
      · have hη' : 0 < η.toReal := ENNReal.toReal_pos (ne_of_gt hη) htop
        obtain ⟨δ₀, hδ₀, hsmall⟩ := hfull η.toReal hη'
        filter_upwards [hδ.eventually (Iio_mem_nhds hδ₀)] with n hn
        have hbound := (hsmall (δ n) hn).2.1
        have hlt : eLpNorm (fun z => ‖gradP (w n) z - G z‖) 2 μ < η := by
          calc
            eLpNorm (fun z => ‖gradP (w n) z - G z‖) 2 μ ≤
                eLpNorm (fun z => ‖gradP (w n) z - G z‖) 2
                  ((volume.restrict (Ioo 0 T)).prod (volume.restrict K₁)) :=
              eLpNorm_mono_measure _ hμmono
            _ < ENNReal.ofReal η.toReal := hbound
            _ = η := ENNReal.ofReal_toReal htop
        exact hlt.le
    have hgradientLimitActual : Tendsto
        (fun n => eLpNorm (fun z => gradP (v n) z - G z) 2 μ)
        atTop (𝓝 0) := by
      apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
        hgradientLimit
      calc
        eLpNorm (fun z => ‖gradP (w n) z - G z‖) 2 μ =
            eLpNorm (fun z => gradP (w n) z - G z) 2 μ :=
          eLpNorm_norm _ ((hMollifiedInputs n).2.sub hGMem).aestronglyMeasurable
        _ = eLpNorm (fun z => gradP (v n) z - G z) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards [hgradAE n] with z hz
          simp [hz]
    exact ⟨⟨fun n => hvMem n, huMem, hvalueLimitActual⟩,
      ⟨fun n => hgradMem n, hGMem, hgradientLimitActual⟩⟩

end Cauchy

end Internal

end GKEK

end

