/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProductComparisonPremise
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsNorm.CoordinateAverage

/-! # The product average for the kinetic Cauchy--Schwarz trial field -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Diffusive

private theorem kineticCsNormProductDeltaRatio {delta : ℝ → ℝ}
    (hδratio : Tendsto (fun ε => delta ε / (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    have hlog' : Tendsto (fun ε : ℝ => Real.log (ε⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have heq : (fun ε : ℝ => Real.log (1 / ε)) = fun ε => Real.log (ε⁻¹) := by
      funext ε
      congr 1
      simp [one_div]
    rw [heq]
    exact hlog'
  have hprod := hδratio.atTop_mul_atTop₀ hlog
  apply (tendsto_congr' ?_).mp hprod
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)]
    with ε hε hεlog
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlogne : Real.log (1 / ε) ≠ 0 := ne_of_gt hεlog
  field_simp [hεne, hlogne]

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm): the normalized cutoff integral under
the product profile measure tends to one. -/
theorem kineticCsNormProductAverage {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} (hU : LocallyLipschitz U) {γ : ℝ} (hγ : 0 < γ)
    {qa qb : GKEK.Pos d} {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hstar a rstar r₀ : ℝ}
    {IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    {g : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ}
    {omegaMod : ℝ → ℝ}
    (hProfiles : GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ rtilde < rstar)
    (theta : GKEK.Internal.Diffusive.KineticProfileCutoff)
    (delta : ℝ → ℝ) (hδ : ∀ ε > 0, 0 < delta ε)
    (hδzero : Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hδratio : Tendsto (fun ε => delta ε / (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atTop)
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (hchi : Continuous chi)
    (hchir : ∀ y, chi y ∈ Set.Icc (0 : ℝ) 1)
    (hchi1 : ∀ y, G y ≤ rtilde / 2 → chi y = 1) :
    let K := {s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}
    let R := fun c : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)
    let psi := fun ε s => theta.toFun (g s / delta ε)
    Tendsto (fun ε =>
      (∫ c in K, chi c.2 ^ 2 * psi ε c.1 ^ 2 * Real.exp (-R c / ε) *
        Real.exp (-(g c.1 + G c.2) / ε)) /
      (∫ c in K, Real.exp (-(g c.1 + G c.2) / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  classical
  let E₀ := EuclideanSpace ℝ (Fin (2 * d - 1))
  let C := GKEK.Chart (2 * d - 1)
  let Kpair : Set (ℝ × E₀) := {s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}
  let Kchart : Set C := WithLp.toLp 2 '' Kpair
  let RPair : ℝ × E₀ → ℝ := fun c =>
    GKEK.ham U (z + P (WithLp.toLp 2 c)) - (Hstar - g c.1 + G c.2)
  rcases hProfiles.profiles1 with ⟨_, hgconv, hGconv, hgnonneg⟩
  rcases hProfiles.profiles2 with ⟨hGnonneg, hgzero, hGzero, _⟩
  have hcmp := productComparisonPremise hd U hU γ hγ qa qb z n E P Hstar a rstar r₀
    IY g G omegaMod hProfiles rtilde hScale
  rcases hcmp with
    ⟨_, _, _, _, _, _, _, _, _, _, e, heVol, hcoord⟩
  rcases hcoord with
    ⟨hKcoordOpen, hKcoordBdd, hKcoordConv, hKcoordZero, hfcoordConv, _, _, _,
      hRcoordBound, hRcoordSmall⟩
  let Kcoord : Set (EuclideanSpace ℝ (Fin (2 * d))) := e '' Kchart
  let coord : EuclideanSpace ℝ (Fin (2 * d)) → ℝ × E₀ :=
    fun x => WithLp.ofLp (e.symm x)
  let fcoord : EuclideanSpace ℝ (Fin (2 * d)) → ℝ :=
    fun x => g (coord x).1 + G (coord x).2
  let Rcoord : EuclideanSpace ℝ (Fin (2 * d)) → ℝ := fun x => RPair (coord x)
  let F : ℝ × E₀ → EuclideanSpace ℝ (Fin (2 * d)) :=
    fun c => e (WithLp.toLp 2 c)
  have hKcoordOpen' : IsOpen Kcoord := hKcoordOpen
  have hKcoordBdd' : Bornology.IsBounded Kcoord := hKcoordBdd
  have hKcoordConv' : Convex ℝ Kcoord := hKcoordConv
  have hKcoordZero' : (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ Kcoord := hKcoordZero
  have hfcoordConv' : ConvexOn ℝ Set.univ fcoord := hfcoordConv
  have hfncoord' : ∀ x, 0 ≤ fcoord x := by
    intro x
    exact add_nonneg (hgnonneg (coord x).1) (hGnonneg (coord x).2)
  have hfcoordZero' : fcoord 0 = 0 := by
    change g (coord 0).1 + G (coord 0).2 = 0
    simp [coord, hgzero, hGzero]
  have hRcoordBound' : ∀ x ∈ Kcoord, |Rcoord x| ≤ fcoord x / 8 := by
    intro x hx
    simpa only [coord, fcoord, Rcoord, RPair, WithLp.toLp_ofLp] using
      hRcoordBound x hx
  have hRcoordSmall' : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ Kcoord, fcoord x ≤ t → |Rcoord x| ≤ η * fcoord x := by
    intro η hη
    obtain ⟨t, ht, hbound⟩ := hRcoordSmall η hη
    refine ⟨t, ht, ?_⟩
    intro x hx hfx
    simpa only [coord, fcoord, Rcoord, RPair, WithLp.toLp_ofLp] using
      hbound x hx hfx
  have hePres : MeasurePreserving (e : C → EuclideanSpace ℝ (Fin (2 * d))) volume volume :=
    ⟨e.continuous.measurable, heVol⟩
  have hToLp : MeasurePreserving (WithLp.toLp 2 : ℝ × E₀ → C) volume volume :=
    WithLp.volume_preserving_toLp ℝ E₀
  have hFPres : MeasurePreserving F volume volume := by
    exact hePres.comp hToLp
  have hFMeas : MeasurableEmbedding F := by
    have hToLpMeas : MeasurableEmbedding (WithLp.toLp 2 : ℝ × E₀ → C) :=
      Homeomorph.measurableEmbedding
        ((WithLp.linearEquiv 2 ℝ (ℝ × E₀)).symm.toContinuousLinearEquiv.toHomeomorph)
    have heMeas : MeasurableEmbedding (e : C → EuclideanSpace ℝ (Fin (2 * d))) :=
      e.toHomeomorph.measurableEmbedding
    exact heMeas.comp hToLpMeas
  have hKcoordEq : Kcoord = F '' Kpair := by
    change e '' ((WithLp.toLp 2) '' Kpair) = F '' Kpair
    rw [Set.image_image]
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G := continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hUcont : Continuous U := hU.continuous
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U (GKEK.Phase.q x) +
      ‖GKEK.Phase.p x‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
  have hpairChart : Continuous (WithLp.toLp 2 : ℝ × E₀ → C) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × E₀)).symm.toContinuousLinearEquiv.continuous
  have hRPairCont : Continuous RPair := by
    dsimp [RPair]
    have henergy : Continuous (fun c : ℝ × E₀ =>
        GKEK.ham U (z + P (WithLp.toLp 2 c))) :=
      hhamcont.comp (continuous_const.add (P.continuous.comp hpairChart))
    exact henergy.sub ((continuous_const.sub (hgcont.comp continuous_fst)).add
      (hGcont.comp continuous_snd))
  have hcoordCont : Continuous coord :=
    (WithLp.prod_continuous_ofLp 2 ℝ E₀).comp e.symm.continuous
  have hRcoordCont : Continuous Rcoord := by
    change Continuous (RPair ∘ coord)
    exact hRPairCont.comp hcoordCont
  let w : ℝ → EuclideanSpace ℝ (Fin (2 * d)) → ℝ := fun ε x =>
    chi (coord x).2 ^ 2 * (theta.toFun (g (coord x).1 / delta ε)) ^ 2
  have hδratio' : Tendsto (fun ε => delta ε / ε) (𝓝[>] (0 : ℝ)) atTop :=
    kineticCsNormProductDeltaRatio hδratio
  have hδpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < delta ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hδ ε hε
  have hδsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε ≤ rtilde / 2 := by
    filter_upwards [hδzero.eventually (Iio_mem_nhds (half_pos hScale.1))] with ε hε
    exact le_of_lt hε
  have hw : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (w ε) ∧
      (∀ x ∈ Kcoord, w ε x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Kcoord, fcoord x ≤ delta ε → w ε x = 1) := by
    filter_upwards [hδpos, hδsmall] with ε hδε hδs
    have hargCont : Continuous (fun x => g (coord x).1 / delta ε) :=
      (hgcont.comp (continuous_fst.comp hcoordCont)).div_const _
    have hargNonneg : ∀ x, g (coord x).1 / delta ε ∈ Ici (0 : ℝ) := by
      intro x
      exact mem_Ici.mpr (div_nonneg (hgnonneg _) hδε.le)
    have hthetaCont : Continuous (fun x => theta.toFun (g (coord x).1 / delta ε)) :=
      continuousOn_univ.mp (theta.smooth.continuousOn.comp hargCont.continuousOn
        (fun x _ => hargNonneg x))
    have hchiCont : Continuous (fun x => chi (coord x).2) :=
      hchi.comp (continuous_snd.comp hcoordCont)
    have hwCont : Continuous (w ε) := by
      change Continuous (fun x => chi (coord x).2 ^ 2 *
        theta.toFun (g (coord x).1 / delta ε) ^ 2)
      exact (hchiCont.pow 2).mul (hthetaCont.pow 2)
    refine ⟨hwCont, ?_, ?_⟩
    · intro x _
      have hχ := hchir (coord x).2
      have hθ := theta.range _ (hargNonneg x)
      have hχsq : (chi (coord x).2) ^ 2 ≤ 1 := by
        have h₁ : 0 ≤ 1 - chi (coord x).2 := by linarith [hχ.2]
        have h₂ : 0 ≤ 1 + chi (coord x).2 := by linarith [hχ.1]
        nlinarith [mul_nonneg h₁ h₂]
      have hθsq : (theta.toFun (g (coord x).1 / delta ε)) ^ 2 ≤ 1 := by
        have h₁ : 0 ≤ 1 - theta.toFun (g (coord x).1 / delta ε) := by linarith [hθ.2]
        have h₂ : 0 ≤ 1 + theta.toFun (g (coord x).1 / delta ε) := by linarith [hθ.1]
        nlinarith [mul_nonneg h₁ h₂]
      constructor
      · exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · calc
          chi (coord x).2 ^ 2 * theta.toFun (g (coord x).1 / delta ε) ^ 2 ≤
              chi (coord x).2 ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hθsq (sq_nonneg _)
          _ ≤ 1 := by simpa using hχsq
    · intro x _ hx
      have hgs : g (coord x).1 ≤ delta ε := by
        have hg0 := hgnonneg (coord x).1
        have hG0 := hGnonneg (coord x).2
        change g (coord x).1 + G (coord x).2 ≤ delta ε at hx
        linarith
      have hGs : G (coord x).2 ≤ rtilde / 2 := by
        have hG0 := hGnonneg (coord x).2
        have hg0 := hgnonneg (coord x).1
        change g (coord x).1 + G (coord x).2 ≤ delta ε at hx
        linarith
      have hχ : chi (coord x).2 = 1 := hchi1 _ hGs
      have hθ : theta.toFun (g (coord x).1 / delta ε) = 1 := by
        apply theta.one
        exact ⟨mem_Ici.mpr (div_nonneg (hgnonneg _) hδε.le),
          (div_le_one hδε).2 hgs⟩
      simp [w, hχ, hθ]
  have hAvg := kineticCsNormCoordinateAverage Kcoord hKcoordOpen' hKcoordBdd'
    hKcoordConv' hKcoordZero' fcoord Rcoord hfcoordConv' hfncoord' hfcoordZero'
    hRcoordCont hRcoordBound' hRcoordSmall' delta hδpos hδratio' w hw
  let psi : ℝ → ℝ → ℝ := fun ε s => theta.toFun (g s / delta ε)
  have hNumerator (ε : ℝ) :
      (∫ x in Kcoord, w ε x * Real.exp (-Rcoord x / ε) *
        Real.exp (-fcoord x / ε)) =
        (∫ c in Kpair, chi c.2 ^ 2 * psi ε c.1 ^ 2 * Real.exp (-RPair c / ε) *
          Real.exp (-(g c.1 + G c.2) / ε)) := by
    calc
      _ = ∫ x in F '' Kpair, w ε x * Real.exp (-Rcoord x / ε) *
          Real.exp (-fcoord x / ε) := by rw [hKcoordEq]
      _ = ∫ c in Kpair, w ε (F c) * Real.exp (-Rcoord (F c) / ε) *
          Real.exp (-fcoord (F c) / ε) :=
        hFPres.setIntegral_image_emb hFMeas _ _
      _ = _ := by
        congr 1
        funext c
        simp [F, coord, fcoord, Rcoord, RPair, w, psi,
          e.symm_apply_apply]
  have hDenominator (ε : ℝ) :
      (∫ x in Kcoord, Real.exp (-fcoord x / ε)) =
        (∫ c in Kpair, Real.exp (-(g c.1 + G c.2) / ε)) := by
    calc
      _ = ∫ x in F '' Kpair, Real.exp (-fcoord x / ε) := by rw [hKcoordEq]
      _ = ∫ c in Kpair, Real.exp (-fcoord (F c) / ε) :=
        hFPres.setIntegral_image_emb hFMeas _ _
      _ = _ := by
        congr 1
        funext c
        simp [F, coord, fcoord, e.symm_apply_apply]
  change Tendsto (fun ε =>
    (∫ c in Kpair, chi c.2 ^ 2 * psi ε c.1 ^ 2 * Real.exp (-RPair c / ε) *
      Real.exp (-(g c.1 + G c.2) / ε)) /
    (∫ c in Kpair, Real.exp (-(g c.1 + G c.2) / ε)))
    (𝓝[>] (0 : ℝ)) (𝓝 1)
  have hEq : (fun ε =>
      (∫ x in Kcoord, w ε x * Real.exp (-Rcoord x / ε) *
        Real.exp (-fcoord x / ε)) /
      (∫ x in Kcoord, Real.exp (-fcoord x / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε =>
        (∫ c in Kpair, chi c.2 ^ 2 * psi ε c.1 ^ 2 * Real.exp (-RPair c / ε) *
          Real.exp (-(g c.1 + G c.2) / ε)) /
        (∫ c in Kpair, Real.exp (-(g c.1 + G c.2) / ε))) := by
    filter_upwards [] with ε
    rw [hNumerator ε, hDenominator ε]
  exact hAvg.congr' hEq

end GKEK.Internal.Diffusive
