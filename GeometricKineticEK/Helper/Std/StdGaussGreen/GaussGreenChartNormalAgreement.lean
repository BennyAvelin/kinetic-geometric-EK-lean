/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# Agreement of local chart normals

The two one-sided graph descriptions of the same local boundary determine the same
outward unit normal.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped Gradient

namespace GKEK.Internal.Std

private theorem inner_toLp_pair {m : ℕ} (a c : ℝ) (b d : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (WithLp.toLp 2 (a,b)) (WithLp.toLp 2 (c,d)) = a*c + inner ℝ b d := by
  simp [mul_comm]

private def lev {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ) : GKEK.Chart m → ℝ :=
  fun z => (WithLp.ofLp z).1 - h (WithLp.ofLp z).2

private theorem level_hasGrad {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : ContDiff ℝ 1 h) (t : ℝ) (p : EuclideanSpace ℝ (Fin m)) :
    HasGradientAt (lev h) (WithLp.toLp 2 (1, -gradient h p)) (WithLp.toLp 2 (t,p)) := by
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  have hd : DifferentiableAt ℝ h p := hh.differentiable (by norm_num) p
  have hcomp : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin m) => h y.2)
      ((fderiv ℝ h p).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))) (t,p) := by
    have ht := HasFDerivAt.comp (f := Prod.snd) (x := (t,p)) hd.hasFDerivAt hasFDerivAt_snd
    convert ht using 1; rfl
  have hbase : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ (Fin m) => y.1 - h y.2)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
        (fderiv ℝ h p).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))) (t,p) := by
    exact hasFDerivAt_fst.sub hcomp
  have hq : HasFDerivAt (fun z : GKEK.Chart m => q z) q.toContinuousLinearMap
      (WithLp.toLp 2 (t,p)) := q.hasFDerivAt
  have hc : HasFDerivAt (lev h)
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
        (fderiv ℝ h p).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp
        q.toContinuousLinearMap)
      (WithLp.toLp 2 (t,p)) := by
    have ht := HasFDerivAt.comp (f := q) (x := WithLp.toLp 2 (t,p)) hbase hq
    convert ht using 1; rfl
  have heq : (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin m)) -
      (fderiv ℝ h p).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin m)))).comp
      q.toContinuousLinearMap =
      InnerProductSpace.toDual ℝ (GKEK.Chart m) (WithLp.toLp 2 (1, -gradient h p)) := by
    ext z
    change (q z).1 - (fderiv ℝ h p) (q z).2 =
      (InnerProductSpace.toDual ℝ (GKEK.Chart m) (WithLp.toLp 2 (1, -gradient h p))) z
    rw [← inner_gradient_left]
    simp [q, InnerProductSpace.toDual, inner, mul_comm]
    ring
  have hc' := hc.congr_fderiv heq
  simpa using hc'.hasGradientAt

private def graphMap {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : GKEK.Chart m := WithLp.toLp 2 (h p, p)

private theorem graphMap_hasFDerivAt {m : ℕ} (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : ContDiff ℝ 1 h) (p : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (graphMap h)
      (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
          (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap).comp
        ((fderiv ℝ h p).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))) p := by
  let q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  have hd : DifferentiableAt ℝ h p := hh.differentiable (by norm_num) p
  have hp : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m) => (h u, u))
      ((fderiv ℝ h p).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) p := by
    exact hd.hasFDerivAt.prodMk (hasFDerivAt_id p)
  have hq : HasFDerivAt (fun z : ℝ × EuclideanSpace ℝ (Fin m) => q.symm z)
      q.symm.toContinuousLinearMap (h p,p) := q.symm.hasFDerivAt
  have hc := HasFDerivAt.comp (f := fun u : EuclideanSpace ℝ (Fin m) => (h u,u)) (x := p) hq hp
  convert hc using 1; rfl

private def transLin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) :
    GKEK.Chart m ≃ₗᵢ[ℝ] GKEK.Chart m :=
  Ψ₁.linearIsometryEquiv.symm.trans Ψ₂.linearIsometryEquiv

private def transMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (q₁ q₂ : GKEK.Chart m)
    (q : GKEK.Chart m) : GKEK.Chart m :=
  transLin Ψ₁ Ψ₂ (q - q₁) + q₂

private theorem transMap_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (q₁ q₂ : GKEK.Chart m) :
    HasFDerivAt (transMap Ψ₁ Ψ₂ q₁ q₂)
      (transLin Ψ₁ Ψ₂).toContinuousLinearEquiv.toContinuousLinearMap q₁ := by
  have hsub : HasFDerivAt (fun q : GKEK.Chart m => q - q₁)
      (ContinuousLinearMap.id ℝ (GKEK.Chart m)) q₁ := (hasFDerivAt_id q₁).sub_const q₁
  have hL : HasFDerivAt (fun q : GKEK.Chart m => transLin Ψ₁ Ψ₂ q)
      (transLin Ψ₁ Ψ₂).toContinuousLinearEquiv.toContinuousLinearMap (q₁ - q₁) := by
    simpa using (transLin Ψ₁ Ψ₂).toContinuousLinearEquiv.hasFDerivAt (x := (0 : GKEK.Chart m))
  have hc := HasFDerivAt.comp (f := fun q : GKEK.Chart m => q - q₁) (x := q₁) hL hsub
  have ha := hc.add_const q₂
  convert ha using 1
  · funext q
    simp [transMap]
  · simp

private theorem transMap_eq_chart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (x : E) (q : GKEK.Chart m) :
    transMap Ψ₁ Ψ₂ (Ψ₁ x) (Ψ₂ x) q =
      Ψ₂ ((Ψ₁.linearIsometryEquiv.symm (q - Ψ₁ x)) +ᵥ x) := by
  rw [transMap, AffineIsometryEquiv.map_vadd Ψ₂ x]
  simp [transLin, LinearIsometryEquiv.trans_apply]

private def chartBack {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (x : E) (q : GKEK.Chart m) : E :=
  Ψ.linearIsometryEquiv.symm (q - Ψ x) +ᵥ x

private theorem chartBack_map {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (x : E) (q : GKEK.Chart m) :
    Ψ (chartBack Ψ x q) = q := by
  rw [chartBack, AffineIsometryEquiv.map_vadd Ψ x]
  simp

private theorem chartBack_continuousAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (x : E) (q : GKEK.Chart m) :
    ContinuousAt (chartBack Ψ x) q := by
  unfold chartBack
  fun_prop


private def chartPhi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (q₁ q₂ : GKEK.Chart m) (h₁ h₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (p : EuclideanSpace ℝ (Fin m)) : ℝ :=
  lev h₂ (transMap Ψ₁ Ψ₂ q₁ q₂ (graphMap h₁ p))

private theorem chartPhi_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (q₁ q₂ : GKEK.Chart m) (h₁ h₂ : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh₁ : ContDiff ℝ 1 h₁) (hh₂ : ContDiff ℝ 1 h₂)
    (p₁ : EuclideanSpace ℝ (Fin m)) (hq : graphMap h₁ p₁ = q₁) :
    HasFDerivAt (chartPhi Ψ₁ Ψ₂ q₁ q₂ h₁ h₂)
      (((InnerProductSpace.toDual ℝ (GKEK.Chart m)
          (WithLp.toLp 2 (1, -gradient h₂ (WithLp.ofLp q₂).2))).comp
        (transLin Ψ₁ Ψ₂).toContinuousLinearEquiv.toContinuousLinearMap).comp
        (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
            (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap).comp
          ((fderiv ℝ h₁ p₁).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))))) p₁ := by
  let v₂ : GKEK.Chart m := WithLp.toLp 2 (1, -gradient h₂ (WithLp.ofLp q₂).2)
  let L := transLin Ψ₁ Ψ₂
  let G : EuclideanSpace ℝ (Fin m) →L[ℝ] GKEK.Chart m :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap).comp
      ((fderiv ℝ h₁ p₁).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))
  have hq₂ : WithLp.toLp 2 ((WithLp.ofLp q₂).1, (WithLp.ofLp q₂).2) = q₂ := by
    convert WithLp.toLp_ofLp 2 q₂ using 1
  have hlev : HasFDerivAt (lev h₂) (InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂) q₂ := by
    have ht := (level_hasGrad h₂ hh₂ (WithLp.ofLp q₂).1 (WithLp.ofLp q₂).2).hasFDerivAt
    convert ht using 1
  have htrans : HasFDerivAt (transMap Ψ₁ Ψ₂ q₁ q₂)
      L.toContinuousLinearEquiv.toContinuousLinearMap q₁ := by
    simpa [L] using transMap_hasFDerivAt Ψ₁ Ψ₂ q₁ q₂
  have hlev' : HasFDerivAt (lev h₂) (InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂)
      (transMap Ψ₁ Ψ₂ q₁ q₂ q₁) := by
    simpa [transMap, v₂] using hlev
  have hcomp₁ : HasFDerivAt (lev h₂ ∘ transMap Ψ₁ Ψ₂ q₁ q₂)
      ((InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂).comp
        L.toContinuousLinearEquiv.toContinuousLinearMap) q₁ :=
    HasFDerivAt.comp (f := transMap Ψ₁ Ψ₂ q₁ q₂) (x := q₁) hlev' htrans
  have hgraph : HasFDerivAt (graphMap h₁) G p₁ := by
    simpa [G] using graphMap_hasFDerivAt h₁ hh₁ p₁
  have hcomp₁' : HasFDerivAt (lev h₂ ∘ transMap Ψ₁ Ψ₂ q₁ q₂)
      ((InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂).comp
        L.toContinuousLinearEquiv.toContinuousLinearMap)
      (graphMap h₁ p₁) := by
    simpa [hq] using hcomp₁
  have hcomp₂ := HasFDerivAt.comp (f := graphMap h₁) (x := p₁) hcomp₁' hgraph
  have hcomp₃ : HasFDerivAt (chartPhi Ψ₁ Ψ₂ q₁ q₂ h₁ h₂)
      (((InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂).comp
        L.toContinuousLinearEquiv.toContinuousLinearMap).comp G) p₁ := by
    convert hcomp₂ using 1
    · funext p
      rfl
  simpa [G, L, v₂] using hcomp₃

private theorem hasDerivAt_euclidean_sub_smul {m : ℕ}
    (p v : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ => p - s • v) (-v) 0 := by
  have hs : HasDerivAt (fun s : ℝ => s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  convert (hasDerivAt_const (0 : ℝ) p).sub hs using 1; simp

private theorem hasDerivAt_comp_euclidean_sub_smul {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : ContDiff ℝ 1 h)
    (p v : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ => h (p - s • v)) ((fderiv ℝ h p) (-v)) 0 := by
  have hline := hasDerivAt_euclidean_sub_smul p v
  have hdiff : HasFDerivAt h (fderiv ℝ h p) p :=
    (hh.differentiable (by norm_num) p).hasFDerivAt
  have hdiff' : HasFDerivAt h (fderiv ℝ h p) (p - (0 : ℝ) • v) := by
    simpa using hdiff
  simpa [Function.comp_def] using hdiff'.comp_hasDerivAt 0 hline

set_option maxHeartbeats 400000 in
-- Chart transitions, Riesz duals, and `WithLp` coordinate transport interact in this proof.
/-- The normalized outward normals from two one-sided graph charts agree.

A step in the proof of the divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenChartNormalAgreement {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (O : Set E) (x : E) (Ψ₁ Ψ₂ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h₁ h₂ : EuclideanSpace ℝ (Fin m) → ℝ) (V₁ V₂ : Set E)
    (hV₁ : V₁ ∈ 𝓝 x) (hV₂ : V₂ ∈ 𝓝 x)
    (hh₁ : ContDiff ℝ 1 h₁) (hh₂ : ContDiff ℝ 1 h₂)
    (hchart₁ : ∀ y ∈ V₁,
      (y ∈ O ↔ (WithLp.ofLp (Ψ₁ y)).1 < h₁ (WithLp.ofLp (Ψ₁ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ₁ y)).1 = h₁ (WithLp.ofLp (Ψ₁ y)).2))
    (hchart₂ : ∀ y ∈ V₂,
      (y ∈ O ↔ (WithLp.ofLp (Ψ₂ y)).1 < h₂ (WithLp.ofLp (Ψ₂ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ₂ y)).1 = h₂ (WithLp.ofLp (Ψ₂ y)).2))
    (hx : x ∈ frontier O) :
    ‖Ψ₁.linear.symm
      (WithLp.toLp 2 ((1 : ℝ), -gradient h₁ (WithLp.ofLp (Ψ₁ x)).2))‖⁻¹ •
      Ψ₁.linear.symm (WithLp.toLp 2 ((1 : ℝ), -gradient h₁ (WithLp.ofLp (Ψ₁ x)).2)) =
    ‖Ψ₂.linear.symm
      (WithLp.toLp 2 ((1 : ℝ), -gradient h₂ (WithLp.ofLp (Ψ₂ x)).2))‖⁻¹ •
      Ψ₂.linear.symm (WithLp.toLp 2 ((1 : ℝ), -gradient h₂ (WithLp.ofLp (Ψ₂ x)).2)) := by
  let q₁ := Ψ₁ x
  let q₂ := Ψ₂ x
  let p₁ := (WithLp.ofLp q₁).2
  let p₂ := (WithLp.ofLp q₂).2
  have hxV₁ : x ∈ V₁ := mem_of_mem_nhds hV₁
  have hxV₂ : x ∈ V₂ := mem_of_mem_nhds hV₂
  have hq₁eq : (WithLp.ofLp q₁).1 = h₁ p₁ := (hchart₁ x hxV₁).2.mp hx
  have hq₂eq : (WithLp.ofLp q₂).1 = h₂ p₂ := (hchart₂ x hxV₂).2.mp hx
  have hgraph₁ : graphMap h₁ p₁ = q₁ := by
    have hp : (h₁ p₁, p₁) = WithLp.ofLp q₁ := Prod.ext hq₁eq.symm rfl
    simpa [graphMap, p₁] using congrArg (WithLp.toLp 2) hp
  have hcurve₀ : chartBack Ψ₁ x (graphMap h₁ p₁) = x := by
    rw [hgraph₁]
    simp [chartBack, q₁]
  have hcont₁ : Continuous h₁ := hh₁.continuous
  have hgraphC : ContinuousAt (graphMap h₁) p₁ := by
    let Q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
    change ContinuousAt (fun p => Q.symm (h₁ p, p)) p₁
    exact Q.symm.continuous.continuousAt.comp (hcont₁.continuousAt.prodMk continuousAt_id)
  have hbackC : ContinuousAt (chartBack Ψ₁ x) q₁ := by
    have hsub : ContinuousAt (fun q : GKEK.Chart m => q - Ψ₁ x) q₁ :=
      continuousAt_id.sub continuousAt_const
    have hlin := (Ψ₁.linearIsometryEquiv.symm.continuous.continuousAt).comp hsub
    convert hlin.add_const x using 1; rfl
  have hbackC' : ContinuousAt (chartBack Ψ₁ x) (graphMap h₁ p₁) := by
    simpa [hgraph₁] using hbackC
  have hcurveC : ContinuousAt (fun p => chartBack Ψ₁ x (graphMap h₁ p)) p₁ := by
    have hc := ContinuousAt.comp (f := graphMap h₁) (x := p₁) hbackC' hgraphC
    convert hc using 1; rfl
  have hev₁ : ∀ᶠ p in 𝓝 p₁, chartBack Ψ₁ x (graphMap h₁ p) ∈ V₁ := by
    have hV₁' : V₁ ∈ 𝓝 (chartBack Ψ₁ x (graphMap h₁ p₁)) := by
      simpa [hcurve₀] using hV₁
    exact hcurveC.eventually hV₁'
  have hev₂ : ∀ᶠ p in 𝓝 p₁, chartBack Ψ₁ x (graphMap h₁ p) ∈ V₂ := by
    have hV₂' : V₂ ∈ 𝓝 (chartBack Ψ₁ x (graphMap h₁ p₁)) := by
      simpa [hcurve₀] using hV₂
    exact hcurveC.eventually hV₂'
  have hfront (p : EuclideanSpace ℝ (Fin m))
      (hpV₁ : chartBack Ψ₁ x (graphMap h₁ p) ∈ V₁) :
      chartBack Ψ₁ x (graphMap h₁ p) ∈ frontier O := by
    apply ((hchart₁ _ hpV₁).2).mpr
    rw [chartBack_map]
    simp [graphMap]
  have hzero (p : EuclideanSpace ℝ (Fin m))
      (hpV₁ : chartBack Ψ₁ x (graphMap h₁ p) ∈ V₁)
      (hpV₂ : chartBack Ψ₁ x (graphMap h₁ p) ∈ V₂) :
      lev h₂ (transMap Ψ₁ Ψ₂ q₁ q₂ (graphMap h₁ p)) = 0 := by
    have hfrontp := hfront p hpV₁
    have heq₂ := ((hchart₂ _ hpV₂).2).mp hfrontp
    have hcoord : transMap Ψ₁ Ψ₂ q₁ q₂ (graphMap h₁ p) =
        Ψ₂ (chartBack Ψ₁ x (graphMap h₁ p)) := by
      simpa [q₁, q₂, chartBack] using transMap_eq_chart Ψ₁ Ψ₂ x (graphMap h₁ p)
    rw [hcoord]
    change (WithLp.ofLp (Ψ₂ (chartBack Ψ₁ x (graphMap h₁ p)))).1 -
      h₂ (WithLp.ofLp (Ψ₂ (chartBack Ψ₁ x (graphMap h₁ p)))).2 = 0
    rw [heq₂]
    ring
  let φ := chartPhi Ψ₁ Ψ₂ q₁ q₂ h₁ h₂
  have hφzero : φ =ᶠ[𝓝 p₁] fun _ => 0 := by
    filter_upwards [hev₁, hev₂] with p hpV₁ hpV₂
    exact hzero p hpV₁ hpV₂
  let v₂ : GKEK.Chart m := WithLp.toLp 2 (1, -gradient h₂ p₂)
  let L := transLin Ψ₁ Ψ₂
  let G : EuclideanSpace ℝ (Fin m) →L[ℝ] GKEK.Chart m :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
        (EuclideanSpace ℝ (Fin m))).symm.toContinuousLinearMap).comp
      ((fderiv ℝ h₁ p₁).prod (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))))
  have hphiD : HasFDerivAt φ
      (((InnerProductSpace.toDual ℝ (GKEK.Chart m) v₂).comp
        L.toContinuousLinearEquiv.toContinuousLinearMap).comp G) p₁ := by
    simpa [φ, v₂, L, G, q₁, q₂, p₂] using
      chartPhi_hasFDerivAt Ψ₁ Ψ₂ q₁ q₂ h₁ h₂ hh₁ hh₂ p₁ hgraph₁
  have hzeroD := (hphiD.congr_of_eventuallyEq hφzero.symm).unique
    (hasFDerivAt_const (0 : ℝ) p₁)
  have hGz (z : EuclideanSpace ℝ (Fin m)) :
      G z = WithLp.toLp 2 (inner ℝ (gradient h₁ p₁) z, z) := by
    simp [G, WithLp.prodContinuousLinearEquiv_symm_apply, ← inner_gradient_left]
  have horth (z : EuclideanSpace ℝ (Fin m)) :
      inner ℝ (L.symm v₂) (WithLp.toLp 2 (inner ℝ (gradient h₁ p₁) z, z)) = 0 := by
    have hz := congrArg (fun f : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => f z) hzeroD
    have hzi : inner ℝ v₂ (L (G z)) = 0 := by
      simpa [InnerProductSpace.toDual, L, G] using hz
    have hpres := L.inner_map_map (L.symm v₂) (G z)
    have hzi' : inner ℝ v₂ (L (G z)) = inner ℝ (L.symm v₂) (G z) := by
      simpa using hpres
    rw [← hGz z, ← hzi']
    exact hzi
  let w := L.symm v₂
  let a : ℝ := (WithLp.ofLp w).1
  let b : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp w).2
  let g : EuclideanSpace ℝ (Fin m) := gradient h₁ p₁
  let v₁ : GKEK.Chart m := WithLp.toLp 2 (1, -g)
  have hw : w = WithLp.toLp 2 (a,b) := by
    have hp : (a,b) = WithLp.ofLp w := by rfl
    calc
      w = WithLp.toLp 2 (WithLp.ofLp w) := (WithLp.toLp_ofLp 2 w).symm
      _ = WithLp.toLp 2 (a,b) := congrArg (WithLp.toLp 2) hp.symm
  have hzeroT (z : EuclideanSpace ℝ (Fin m)) :
      a * inner ℝ g z + inner ℝ b z = 0 := by
    have hz : inner ℝ w (WithLp.toLp 2 (inner ℝ g z, z)) = 0 := by
      exact horth z
    rw [hw, inner_toLp_pair] at hz
    simpa [mul_comm] using hz
  let z₀ := b + a • g
  have hsum : a * inner ℝ g z₀ + inner ℝ b z₀ = inner ℝ z₀ z₀ := by
    simp only [z₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    simp_rw [starRingEnd_apply, star_trivial]
    rw [real_inner_comm g b]
    ring_nf
  have hz₀ : z₀ = 0 := by
    have hzz : inner ℝ z₀ z₀ = 0 := by
      rw [← hsum]
      exact hzeroT z₀
    exact (inner_self_eq_zero (𝕜 := ℝ)).mp hzz
  have hb : b = -a • g := by
    have hz := hz₀
    change b + a • g = 0 at hz
    simpa [neg_smul] using (eq_neg_iff_add_eq_zero).2 hz
  have hprop : w = a • v₁ := by
    have hp : (a,b) = a • ((1 : ℝ), -g) := by
      simp [hb, smul_eq_mul]
    calc
      w = WithLp.toLp 2 (a,b) := hw
      _ = WithLp.toLp 2 (a • ((1 : ℝ), -g)) := congrArg (WithLp.toLp 2) hp
      _ = a • v₁ := by
        rw [WithLp.toLp_smul]
  have hv₁ : v₁ ≠ 0 := by
    intro hv
    have hf := congrArg (fun z : GKEK.Chart m => (WithLp.ofLp z).1) hv
    simp [v₁] at hf
  have hv₂ : v₂ ≠ 0 := by
    intro hv
    have hf := congrArg (fun z : GKEK.Chart m => (WithLp.ofLp z).1) hv
    simp [v₂] at hf
  have hwne : w ≠ 0 := by
    intro hw0
    have hv := congrArg L hw0
    exact hv₂ (by simpa [w] using hv)
  have hane : a ≠ 0 := by
    intro ha
    have h : w = 0 := by rw [hprop, ha, zero_smul]
    exact hwne h
  let e : GKEK.Chart m := WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))
  let curve : ℝ → E := fun s => chartBack Ψ₁ x (q₁ - s • e)
  let r : GKEK.Chart m := L e
  let A : ℝ := (WithLp.ofLp r).1
  let B : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp r).2
  let f : ℝ → ℝ := fun s => lev h₂ (q₂ - s • r)
  have hcurve0 : curve 0 = x := by simp [curve, chartBack, q₁]
  have hcurveC : ContinuousAt curve 0 := by
    have hsmul : ContinuousAt (fun s : ℝ => s • e) 0 :=
      continuousAt_id.smul continuousAt_const
    have hline : ContinuousAt (fun s : ℝ => q₁ - s • e) 0 :=
      continuousAt_const.sub hsmul
    change ContinuousAt ((chartBack Ψ₁ x) ∘ fun s : ℝ => q₁ - s • e) 0
    have hback : ContinuousAt (chartBack Ψ₁ x) ((fun s : ℝ => q₁ - s • e) 0) := by
      simpa using chartBack_continuousAt Ψ₁ x q₁
    exact ContinuousAt.comp (f := fun s : ℝ => q₁ - s • e) (x := 0) hback hline
  have hev₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), curve s ∈ V₁ := by
    have hV : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ V₁ := by
      have hV' : V₁ ∈ 𝓝 (curve 0) := by simpa [hcurve0] using hV₁
      exact hcurveC.eventually hV'
    exact hV.filter_mono nhdsWithin_le_nhds
  have hev₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), curve s ∈ V₂ := by
    have hV : ∀ᶠ s in 𝓝 (0 : ℝ), curve s ∈ V₂ := by
      have hV' : V₂ ∈ 𝓝 (curve 0) := by simpa [hcurve0] using hV₂
      exact hcurveC.eventually hV'
    exact hV.filter_mono nhdsWithin_le_nhds
  have hcoords (s : ℝ) :
      WithLp.ofLp (q₁ - s • e) = ((WithLp.ofLp q₁).1 - s, p₁) := by
    ext <;> simp [e, p₁, q₁]
  have hinside (s : ℝ) (hs : 0 < s) (hsV : curve s ∈ V₁) : curve s ∈ O := by
    apply ((hchart₁ (curve s) hsV).1).mpr
    rw [chartBack_map]
    rw [hcoords s, hq₁eq]
    exact sub_lt_self _ hs
  have htranscurve (s : ℝ) :
      transMap Ψ₁ Ψ₂ q₁ q₂ (q₁ - s • e) = Ψ₂ (curve s) := by
    simpa [curve, q₁, q₂, chartBack] using transMap_eq_chart Ψ₁ Ψ₂ x (q₁ - s • e)
  have hcoordsR (s : ℝ) :
      WithLp.ofLp (q₂ - s • r) = ((WithLp.ofLp q₂).1 - s * A, p₂ - s • B) := by
    ext <;> simp [r, A, B, p₂, WithLp.ofLp_sub, WithLp.ofLp_smul]
  have hFval (s : ℝ) : f s =
      ((WithLp.ofLp q₂).1 - s * A) - h₂ (p₂ - s • B) := by
    simp [f, lev, hcoordsR, A, B, p₂]
  have htransR (s : ℝ) :
      transMap Ψ₁ Ψ₂ q₁ q₂ (q₁ - s • e) = q₂ - s • r := by
    simp [transMap, q₁, q₂, r, L, transLin, sub_eq_add_neg, map_neg, map_smul]
    abel
  have hfneg : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < 0 := by
    filter_upwards [hev₁, hev₂, self_mem_nhdsWithin] with s hsV₁ hsV₂ hs
    have hO := hinside s hs hsV₁
    have hchart₂inside := ((hchart₂ (curve s) hsV₂).1).mp hO
    have hlevel : lev h₂ (Ψ₂ (curve s)) < 0 := sub_neg.mpr hchart₂inside
    have hEq : Ψ₂ (curve s) = q₂ - s • r := by
      calc
        Ψ₂ (curve s) = transMap Ψ₁ Ψ₂ q₁ q₂ (q₁ - s • e) := (htranscurve s).symm
        _ = q₂ - s • r := htransR s
    simpa [f, hEq] using hlevel
  have hcompB : HasDerivAt (fun s : ℝ => h₂ (p₂ - s • B))
      ((fderiv ℝ h₂ p₂) (-B)) 0 := by
    exact hasDerivAt_comp_euclidean_sub_smul h₂ hh₂ p₂ B
  have hlineA : HasDerivAt (fun s : ℝ => (WithLp.ofLp q₂).1 - s * A) (-A) 0 := by
    have hs : HasDerivAt (fun s : ℝ => s * A) A 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const A
    convert (hasDerivAt_const (0 : ℝ) (WithLp.ofLp q₂).1).sub hs using 1; simp
  have hfder' : HasDerivAt
      (fun s : ℝ => ((WithLp.ofLp q₂).1 - s * A) - h₂ (p₂ - s • B))
      (-A - (fderiv ℝ h₂ p₂) (-B)) 0 := hlineA.sub hcompB
  have hmapinner : inner ℝ v₂ r = inner ℝ w e := by
    simpa [w, r] using L.inner_map_map w e
  have hwa : inner ℝ w e = a := by
    rw [hw, inner_toLp_pair]
    simp [a]
  have hvr : inner ℝ v₂ r = A - inner ℝ (gradient h₂ p₂) B := by
    have hr : r = WithLp.toLp 2 (A, B) := by
      calc
        r = WithLp.toLp 2 (WithLp.ofLp r) := (WithLp.toLp_ofLp 2 r).symm
        _ = WithLp.toLp 2 (A, B) := by congr 1
    rw [show v₂ = WithLp.toLp 2 (1, -gradient h₂ p₂) from rfl, hr, inner_toLp_pair]
    simp [A, B, inner_neg_left]
    ring
  have haeq : a = A - inner ℝ (gradient h₂ p₂) B := by
    calc
      a = inner ℝ w e := hwa.symm
      _ = inner ℝ v₂ r := hmapinner.symm
      _ = A - inner ℝ (gradient h₂ p₂) B := hvr
  have hfder : HasDerivAt f (-a) 0 := by
    have hderiv : -A - (fderiv ℝ h₂ p₂) (-B) = -a := by
      rw [← inner_gradient_left]
      rw [inner_neg_right]
      linarith
    have h := hfder'.congr_deriv hderiv
    simpa [f, hFval] using h
  have ha_nonneg : 0 ≤ a := by
    have hlim := hfder.tendsto_slope_zero_right
    have hquot : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (f s - f 0) ≤ 0 := by
      filter_upwards [hfneg, self_mem_nhdsWithin] with s hsneg hspos
      have hs : 0 < s := hspos
      have hf0 : f 0 = 0 := by
        simp only [f, zero_smul, sub_zero, lev]
        rw [hq₂eq]
        ring
      have hnum : f s - f 0 ≤ 0 := by
        rw [hf0]
        simpa using (le_of_lt hsneg)
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.le) hnum
    have hderivbound : -a ≤ 0 := le_of_tendsto hlim (by simpa [zero_add] using hquot)
    linarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm hane)
  let u₁ : E := Ψ₁.linear.symm v₁
  let u₂ : E := Ψ₂.linear.symm v₂
  have hraw : u₂ = a • u₁ := by
    calc
      u₂ = Ψ₁.linear.symm (Ψ₁.linear (Ψ₂.linear.symm v₂)) := by simp [u₂]
      _ = Ψ₁.linear.symm w := by rfl
      _ = a • u₁ := by rw [hprop]; simp [u₁]
  have hu₁ne : u₁ ≠ 0 := by
    intro hu
    have h' : Ψ₁.linear.symm v₁ = Ψ₁.linear.symm 0 := by simpa [u₁] using hu
    exact hv₁ (Ψ₁.linear.symm.injective h')
  have hu₁ : ‖u₁‖ ≠ 0 := norm_ne_zero_iff.mpr hu₁ne
  have hscale : (a * ‖u₁‖)⁻¹ * a = ‖u₁‖⁻¹ := by
    field_simp [ha_pos.ne', hu₁]
  change ‖u₁‖⁻¹ • u₁ = ‖u₂‖⁻¹ • u₂
  rw [hraw, norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos, smul_smul, hscale]

end GKEK.Internal.Std

end
