/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemSmooth

/-! # Four-segment kinetic trajectory

The trajectory step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory
open intervalIntegral
open scoped ContDiff

namespace GKEK.Internal.Regularity

private theorem hpiSegmentBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ (1 : ℕ∞ω) f U) (x a : E)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • a ∈ U) :
    |f (x + a) - f x| ≤ ‖a‖ * ∫ s in Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ f (x + s • a)‖ ∂volume := by
  let path : ℝ → E := fun s => x + s • a
  have hpathCont : Continuous path := by
    dsimp [path]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hfd : ContinuousOn (fun y => fderiv ℝ f y) U :=
    hf.continuousOn_fderiv_of_isOpen hU (by norm_num)
  have hcontOp : ContinuousOn (fun s => fderiv ℝ f (path s)) (Set.Icc (0 : ℝ) 1) :=
    hfd.comp hpathCont.continuousOn hpath
  have hcontDeriv : ContinuousOn (fun s => fderiv ℝ f (path s) a)
      (Set.Icc (0 : ℝ) 1) := hcontOp.clm_apply continuousOn_const
  have hcontNorm : ContinuousOn (fun s => ‖fderiv ℝ f (path s)‖)
      (Set.Icc (0 : ℝ) 1) := hcontOp.norm
  have hderiv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun r => f (path r)) (fderiv ℝ f (path s) a) s := by
    have hline : HasDerivAt path a s := by
      dsimp [path]
      simpa [smul_eq_mul, mul_comm] using
        (hasDerivAt_id s).smul_const a |>.const_add x
    have hAt : HasFDerivAt f (fderiv ℝ f (path s)) (path s) :=
      (hf.differentiableOn (by norm_num)).hasFDerivAt
        (hU.mem_nhds (hpath s hs))
    change HasDerivAt (f ∘ path) _ _
    exact hAt.comp_hasDerivAt s hline
  have hderivInt : IntervalIntegrable
      (fun s => fderiv ℝ f (path s) a) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (by norm_num)).2
    exact hcontDeriv.integrableOn_compact isCompact_Icc
  have hnormInt : IntervalIntegrable
      (fun s => ‖fderiv ℝ f (path s)‖) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) (by norm_num)).2
    exact hcontNorm.integrableOn_compact isCompact_Icc
  have hEq : (∫ s in (0 : ℝ)..1, fderiv ℝ f (path s) a) =
      f (x + a) - f x := by
    simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by simpa using hs)) hderivInt
  have hmono : (∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (path s) a‖) ≤
      ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (path s)‖ * ‖a‖ := by
    apply intervalIntegral.integral_mono_on
      (μ := volume) (a := (0 : ℝ)) (b := 1) (hab := by norm_num)
      (hf := hcontDeriv.norm.intervalIntegrable_of_Icc (by norm_num))
      (hg := (hcontNorm.mul (continuousOn_const :
        ContinuousOn (fun _ : ℝ => ‖a‖) (Set.Icc (0 : ℝ) 1))).intervalIntegrable_of_Icc
          (by norm_num))
    intro s hs
    exact ContinuousLinearMap.le_opNorm (fderiv ℝ f (path s)) a
  calc
    |f (x + a) - f x| = ‖∫ s in (0 : ℝ)..1, fderiv ℝ f (path s) a‖ := by
      rw [hEq, Real.norm_eq_abs]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (path s) a‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (path s)‖ * ‖a‖ := hmono
    _ = ‖a‖ * ∫ s in Set.Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + s • a)‖ ∂volume := by
      rw [intervalIntegral.integral_mul_const]
      rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc]
      simp only [path]
      ring

private theorem hpiPhaseMkContDiff {d : ℕ} :
    ContDiff ℝ (1 : ℕ∞ω) (fun p : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk p.1 p.2) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  change ContDiff ℝ (1 : ℕ∞ω) e.symm
  exact (e.symm.contDiff : ContDiff ℝ ∞ e.symm).of_le (by simp)

private def hpiPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private def hpiPhasePInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  hpiPhasePairLinear 0 (1 : GKEK.Pos d →L[ℝ] GKEK.Pos d)

private theorem hpiPhasePInjectionAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    hpiPhasePInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective 2
  simp [hpiPhasePInjection, hpiPhasePairLinear, GKEK.Phase.mk,
    WithLp.ofLp_add]

private theorem hpiFDerivAffineCompApply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v =
      fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem hpiMomentumSliceFDeriv {d : ℕ}
    (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (w : ℝ × GKEK.Phase d) (i : Fin d)
    (hF : DifferentiableAt ℝ F w) :
    fderiv ℝ (fun p : GKEK.Pos d =>
        (F (w.1, GKEK.Phase.mk w.2.q p)).ofLp i) w.2.p
        (EuclideanSpace.single i 1) =
      (fderiv ℝ F w (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
  let L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Phase d :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod hpiPhasePInjection
  let a : ℝ × GKEK.Phase d := (w.1, GKEK.Phase.mk w.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (w.1, GKEK.Phase.mk w.2.q p) := by
    ext
    · simp [L, a]
    · change hpiPhasePInjection p + GKEK.Phase.mk w.2.q 0 = _
      exact hpiPhasePInjectionAdd w.2.q p
  have hphase : GKEK.Phase.mk w.2.q w.2.p = w.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : L w.2.p + a = w := by rw [hmap, hphase]
  let g : ℝ × GKEK.Phase d → ℝ := fun x => (F x).ofLp i
  have hg : DifferentiableAt ℝ g w := by
    have hproj : DifferentiableAt ℝ
        (fun y : GKEK.Pos d => y.ofLp i) (F w) := by
      fun_prop
    exact hproj.comp w hF
  have hslice : (fun p : GKEK.Pos d =>
      (F (w.1, GKEK.Phase.mk w.2.q p)).ofLp i) =
      fun p => g (L p + a) := by
    funext p
    rw [hmap]
  rw [hslice]
  rw [hpiFDerivAffineCompApply g L a w.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hg)]
  rw [hpoint]
  have hL : L (EuclideanSpace.single i 1) =
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    simp [L, hpiPhasePInjection, hpiPhasePairLinear, GKEK.Phase.mk]
  rw [hL]
  let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomponent : fderiv ℝ g w (0, GKEK.Phase.mk 0
      (EuclideanSpace.single i 1)) =
      (fderiv ℝ F w (0, GKEK.Phase.mk 0
        (EuclideanSpace.single i 1))).ofLp i := by
    change fderiv ℝ (eval_i ∘ F) w
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = _
    rw [ContinuousLinearMap.fderiv_comp_left (g := eval_i) hF]
    simp [eval_i, EuclideanSpace.proj, PiLp.proj_apply]
  change fderiv ℝ g w (0, GKEK.Phase.mk 0
    (EuclideanSpace.single i 1)) = _
  exact hcomponent

private theorem hpiFDerivGradientNorm {d : ℕ} (g : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) : ‖fderiv ℝ g x‖ = ‖gradient g x‖ := by
  rw [← (InnerProductSpace.toDual ℝ (GKEK.Pos d)).norm_map]
  simp

private theorem hpiMomentumSegmentBound {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (U : Set (ℝ × GKEK.Phase d))
    (hU : IsOpen U) (hf : ContDiffOn ℝ (1 : ℕ∞ω) f U)
    (t : ℝ) (q p a : GKEK.Pos d)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (t, GKEK.Phase.mk q (p + s • a)) ∈ U) :
    |f (t, GKEK.Phase.mk q (p + a)) - f (t, GKEK.Phase.mk q p)| ≤
      ‖a‖ * ∫ s in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP f (t, GKEK.Phase.mk q (p + s • a))‖ ∂volume := by
  let emb : GKEK.Pos d → ℝ × GKEK.Phase d :=
    fun v => (t, GKEK.Phase.mk q v)
  let V : Set (GKEK.Pos d) := emb ⁻¹' U
  let slice : GKEK.Pos d → ℝ := fun v => f (emb v)
  have hphase : ContDiff ℝ (1 : ℕ∞ω) (fun v : GKEK.Pos d => GKEK.Phase.mk q v) := by
    exact hpiPhaseMkContDiff.comp (contDiff_const.prodMk contDiff_id)
  have hemb : ContDiff ℝ (1 : ℕ∞ω) emb := by
    exact contDiff_const.prodMk hphase
  have hV : IsOpen V := hU.preimage hemb.continuous
  have hslice : ContDiffOn ℝ (1 : ℕ∞ω) slice V := by
    apply hf.comp hemb.contDiffOn
    intro v hv
    exact hv
  have hpath' : ∀ s ∈ Set.Icc (0 : ℝ) 1, p + s • a ∈ V := by
    intro s hs
    exact hpath s hs
  have hbound := hpiSegmentBound slice V hV hslice p a hpath'
  have hgrad (v : GKEK.Pos d) :
      ‖fderiv ℝ slice v‖ = ‖GKEK.gradP f (t, GKEK.Phase.mk q v)‖ := by
    change ‖fderiv ℝ slice v‖ = ‖gradient slice v‖
    rw [hpiFDerivGradientNorm]
  have hintegrand :
      (fun s : ℝ => ‖fderiv ℝ slice (p + s • a)‖) =
        (fun s : ℝ => ‖GKEK.gradP f (t, GKEK.Phase.mk q (p + s • a))‖) := by
    funext s
    exact hgrad _
  rw [hintegrand] at hbound
  simpa [slice, emb] using hbound

private theorem hpiMomentumNormContinuousOn {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (U : Set (ℝ × GKEK.Phase d))
    (hU : IsOpen U) (hf : ContDiffOn ℝ (1 : ℕ∞ω) f U)
    (t : ℝ) (q p a : GKEK.Pos d)
    (hpath : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (t, GKEK.Phase.mk q (p + s • a)) ∈ U) :
    ContinuousOn (fun s : ℝ =>
      ‖GKEK.gradP f (t, GKEK.Phase.mk q (p + s • a))‖) (Set.Icc 0 1) := by
  let emb : GKEK.Pos d → ℝ × GKEK.Phase d := fun v => (t, GKEK.Phase.mk q v)
  let V : Set (GKEK.Pos d) := emb ⁻¹' U
  let slice : GKEK.Pos d → ℝ := fun v => f (emb v)
  have hphase : ContDiff ℝ (1 : ℕ∞ω) (fun v : GKEK.Pos d => GKEK.Phase.mk q v) :=
    hpiPhaseMkContDiff.comp (contDiff_const.prodMk contDiff_id)
  have hemb : ContDiff ℝ (1 : ℕ∞ω) emb := contDiff_const.prodMk hphase
  have hV : IsOpen V := hU.preimage hemb.continuous
  have hslice : ContDiffOn ℝ (1 : ℕ∞ω) slice V := by
    apply hf.comp hemb.contDiffOn
    intro v hv
    exact hv
  have hpath' : ∀ s ∈ Set.Icc (0 : ℝ) 1, p + s • a ∈ V := hpath
  have hfd : ContinuousOn (fun v => fderiv ℝ slice v) V :=
    hslice.continuousOn_fderiv_of_isOpen hV (by norm_num)
  have hfdPath : ContinuousOn (fun s : ℝ => fderiv ℝ slice (p + s • a))
      (Set.Icc 0 1) := by
    apply hfd.comp
    · fun_prop
    · exact hpath'
  have hnorm := hfdPath.norm
  apply hnorm.congr
  intro s hs
  change ‖GKEK.gradP f (t, GKEK.Phase.mk q (p + s • a))‖ =
    ‖fderiv ℝ slice (p + s • a)‖
  change ‖gradient slice (p + s • a)‖ =
    ‖fderiv ℝ slice (p + s • a)‖
  exact (hpiFDerivGradientNorm slice (p + s • a)).symm

private theorem hpiDerivShear {d : ℕ}
    (f : ℝ × GKEK.Pos d → ℝ) (t : ℝ) (q c : GKEK.Pos d)
    (hf : DifferentiableAt ℝ f (t, q)) :
    deriv (fun s => f (s, q + (s - t) • c)) t =
      deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by
  have hcurve : HasDerivAt (fun s : ℝ => (s, q + (s - t) • c)) (1, c) t := by
    have ht := hasDerivAt_id t
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by simpa using ht.sub_const t
    have hq : HasDerivAt (fun s : ℝ => q + (s - t) • c) c t := by
      convert (hshift.smul_const c).const_add q using 1
      simp
    exact ht.prodMk hq
  have htotal : HasDerivAt (fun s => f (s, q + (s - t) • c))
      (fderiv ℝ f (t, q) (1, c)) t := by
    have hpoint : (t, q + (t - t) • c) = (t, q) := by simp
    have hfCurve : DifferentiableAt ℝ f (t, q + (t - t) • c) := hpoint ▸ hf
    convert hfCurve.hasFDerivAt.comp_hasDerivAt t hcurve using 1 <;>
      simp [Function.comp_def]
  have htimeCurve : HasDerivAt (fun s : ℝ => (s, q)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t q)
  have htime := hf.hasFDerivAt.comp_hasDerivAt t htimeCurve
  have htime' : deriv (fun s => f (s, q)) t = fderiv ℝ f (t, q) (1, 0) := by
    simpa [Function.comp_def] using htime.deriv
  have hqCurve : HasFDerivAt (fun y : GKEK.Pos d => (t, y))
      (ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
        (ContinuousLinearMap.id ℝ (GKEK.Pos d))) q :=
    (hasFDerivAt_const t q).prodMk (hasFDerivAt_id q)
  have hq := HasFDerivAt.comp q hf.hasFDerivAt hqCurve
  have hqFD : fderiv ℝ (fun y : GKEK.Pos d => f (t, y)) q =
      fderiv ℝ f (t, q) ∘SL
        ContinuousLinearMap.prod (0 : GKEK.Pos d →L[ℝ] ℝ)
          (ContinuousLinearMap.id ℝ (GKEK.Pos d)) := by
    simpa [Function.comp_def] using hq.fderiv
  have hgrad : inner ℝ c (gradient (fun y => f (t, y)) q) =
      fderiv ℝ f (t, q) (0, c) := by
    rw [real_inner_comm, inner_gradient_left, hqFD]
    simp [ContinuousLinearMap.comp_apply]
  calc
    deriv (fun s => f (s, q + (s - t) • c)) t =
        fderiv ℝ f (t, q) (1, c) := by simpa using htotal.deriv
    _ = fderiv ℝ f (t, q) (1, 0) + fderiv ℝ f (t, q) (0, c) := by
      rw [show ((1 : ℝ), c) = (1, 0) + (0, c) by ext <;> simp, map_add]
    _ = deriv (fun s => f (s, q)) t +
        inner ℝ c (gradient (fun y => f (t, y)) q) := by rw [← htime', ← hgrad]

private theorem hpiTransportLine_hasDerivAt {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun r : ℝ => f (z.1 + r,
      GKEK.Phase.mk (z.2.q + r • z.2.p) z.2.p))
      (GKEK.kineticTransport f z) 0 := by
  let F : ℝ × GKEK.Pos d → ℝ := fun x => f (x.1, GKEK.Phase.mk x.2 z.2.p)
  have hphaseMap : ContDiff ℝ 1
      (fun x : ℝ × GKEK.Pos d => GKEK.Phase.mk x.2 z.2.p) := by
    exact hpiPhaseMkContDiff.of_le (by norm_num) |>.comp
      (contDiff_snd.prodMk contDiff_const)
  have hmap : DifferentiableAt ℝ
      (fun x : ℝ × GKEK.Pos d => (x.1, GKEK.Phase.mk x.2 z.2.p))
      (z.1, z.2.q) := by
    exact (contDiff_fst.prodMk hphaseMap).differentiable (by norm_num) _
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hf' : DifferentiableAt ℝ f (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    rw [hphase]
    exact hf
  have hF : DifferentiableAt ℝ F (z.1, z.2.q) :=
    hf'.comp (z.1, z.2.q) hmap
  have hderiv := hpiDerivShear F z.1 z.2.q z.2.p hF
  have hline : HasDerivAt
      (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p))
      (GKEK.kineticTransport f z) z.1 := by
    have htarget : deriv (fun s : ℝ => F (s, z.2.q + (s - z.1) • z.2.p)) z.1 =
        GKEK.kineticTransport f z := by
      simpa [F, GKEK.kineticTransport, GKEK.dT, GKEK.gradQ, hphase] using hderiv
    have hpoint : (z.1, z.2.q + (z.1 - z.1) • z.2.p) = (z.1, z.2.q) := by simp
    have hcurve : DifferentiableAt ℝ
        (fun s : ℝ => (s, z.2.q + (s - z.1) • z.2.p)) z.1 := by fun_prop
    have hFcurve : DifferentiableAt ℝ F
        (z.1, z.2.q + (z.1 - z.1) • z.2.p) := by simpa [hpoint] using hF
    have hdifferentiable := hFcurve.comp z.1 hcurve
    convert hdifferentiable.hasDerivAt using 1
    · funext s
      rfl
    · exact htarget.symm
  have hshift := hline.comp_of_eq 0 (hasDerivAt_id 0 |>.const_add z.1) (by simp)
  have hshift' : HasDerivAt ((fun s : ℝ =>
      F (s, z.2.q + (s - z.1) • z.2.p)) ∘ fun r => z.1 + r)
      (GKEK.kineticTransport f z) 0 := by simpa using hshift
  apply hshift'.congr_of_eventuallyEq
  filter_upwards with r
  simp [F, add_comm, sub_eq_add_neg]

private theorem hpiInteriorOpen {d : ℕ} (η : ℝ) :
    IsOpen {w : ℝ × GKEK.Phase d |
      -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4} := by
  have hq : Continuous (fun w : ℝ × GKEK.Phase d => ‖w.2.q‖) := by
    change Continuous (fun w : ℝ × GKEK.Phase d =>
      ‖WithLp.fst (p := 2) w.2‖)
    exact continuous_norm.comp
      ((WithLp.continuous_fst (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        continuous_snd)
  have hp : Continuous (fun w : ℝ × GKEK.Phase d => ‖w.2.p‖) := by
    change Continuous (fun w : ℝ × GKEK.Phase d =>
      ‖WithLp.snd (p := 2) w.2‖)
    exact continuous_norm.comp
      ((WithLp.continuous_snd (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d)).comp
        continuous_snd)
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))

/-- The trajectory step in the proof of the kinetic Poincaré inequality with error: the path and
momentum-segment estimates. -/
theorem hpiTrajectoryVelocitySegments {d : ℕ}
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hη1 : η < 1)
    (fδ : ℝ × GKEK.Phase d → ℝ) (Gδ : ℝ × GKEK.Phase d → ℝ)
    (hfδ : ContDiffOn ℝ 1 fδ
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4})
    (hGδ : ContinuousOn Gδ
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4})
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (hzη : z.1 ≤ -η)
    (z' : ℝ × GKEK.Phase d)
    (hz' : z' ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)) :
    let U' : Set (ℝ × GKEK.Phase d) :=
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4};
    let X : GKEK.Pos d := z.2.q + ε • z'.2.p;
    let W : GKEK.Pos d := (z.1 - z'.1)⁻¹ • (X - z'.2.q);
    let J₁ : ℝ := fδ (z.1, GKEK.Phase.mk z.2.q z.2.p) -
      fδ (z.1, GKEK.Phase.mk X z.2.p);
    let J₂ : ℝ := fδ (z.1, GKEK.Phase.mk X z.2.p) -
      fδ (z.1, GKEK.Phase.mk X W);
    let J₃ : ℝ := fδ (z.1, GKEK.Phase.mk X W) -
      fδ (z'.1, GKEK.Phase.mk z'.2.q W);
    let J₄ : ℝ := fδ (z'.1, GKEK.Phase.mk z'.2.q W) -
      fδ (z'.1, GKEK.Phase.mk z'.2.q z'.2.p);
    let γ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z'.1 + τ * (z.1 - z'.1),
        GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W);
    let γ₂ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W));
    let γ₄ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z'.1, GKEK.Phase.mk z'.2.q (τ • W + (1 - τ) • z'.2.p));
    (J₁ + J₂ + J₃ + J₄ = fδ z - fδ z' ∧
      ‖X‖ < 2 ∧ ‖W‖ < 3 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        γ τ ∈ U' ∧ γ₂ τ ∈ U' ∧ γ₄ τ ∈ U') ∧
      IntegrableOn (fun τ => ‖GKEK.gradP fδ (γ₂ τ)‖) (Set.Icc 0 1) volume ∧
      IntegrableOn (fun τ => ‖GKEK.gradP fδ (γ₄ τ)‖) (Set.Icc 0 1) volume ∧
      IntegrableOn (fun τ => |Gδ (γ τ)|) (Set.Icc 0 1) volume ∧
      |J₂| ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (γ₂ τ)‖ ∂volume ∧
      |J₄| ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (γ₄ τ)‖ ∂volume) := by
  classical
  dsimp only
  have hzB : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz
  have hz'B : (-2 : ℝ) - 1 < z'.1 ∧ z'.1 ≤ -2 ∧ ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hz'
  rcases hzB with ⟨htlo, hthi, hq, hp⟩
  rcases hz'B with ⟨hslo0, hshi, hy, hw⟩
  have hslo : -3 < z'.1 := by linarith
  have htime : 1 < z.1 - z'.1 := by linarith
  have htimepos : 0 < z.1 - z'.1 := by linarith
  have hεp : ε * ‖z'.2.p‖ ≤ ‖z'.2.p‖ := by
    simpa using mul_le_mul_of_nonneg_right hε1 (norm_nonneg z'.2.p)
  have hX : ‖z.2.q + ε • z'.2.p‖ < 2 := by
    calc
      ‖z.2.q + ε • z'.2.p‖ ≤ ‖z.2.q‖ + ‖ε • z'.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ε * ‖z'.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ ‖z.2.q‖ + ‖z'.2.p‖ := by
        exact add_le_add (le_refl _) hεp
      _ < 2 := by nlinarith [hq, hw]
  have hW : ‖(z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)‖ < 3 := by
    have hXy : ‖z.2.q + ε • z'.2.p - z'.2.q‖ < 3 := by
      calc
        ‖z.2.q + ε • z'.2.p - z'.2.q‖ ≤
            ‖z.2.q + ε • z'.2.p‖ + ‖z'.2.q‖ := norm_sub_le _ _
        _ < 3 := by nlinarith
    have hinv : 0 < (z.1 - z'.1)⁻¹ := inv_pos.mpr htimepos
    have hinvlt : (z.1 - z'.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ htime
    have hnorm :
        ‖(z.1 - z'.1)⁻¹ • (z.2.q + ε • z'.2.p - z'.2.q)‖ =
          (z.1 - z'.1)⁻¹ * ‖z.2.q + ε • z'.2.p - z'.2.q‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
    rw [hnorm]
    calc
      (z.1 - z'.1)⁻¹ * ‖z.2.q + ε • z'.2.p - z'.2.q‖ <
          (z.1 - z'.1)⁻¹ * 3 := mul_lt_mul_of_pos_left hXy hinv
      _ < 3 := by nlinarith [mul_lt_mul_of_pos_right hinvlt (by norm_num : (0 : ℝ) < 3)]
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hphase' : GKEK.Phase.mk z'.2.q z'.2.p = z'.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  let U' : Set (ℝ × GKEK.Phase d) :=
    {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4}
  let X : GKEK.Pos d := z.2.q + ε • z'.2.p
  let W : GKEK.Pos d := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
  let traj : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z'.1 + τ * (z.1 - z'.1), GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W)
  let traj₂ : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W))
  let traj₄ : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z'.1, GKEK.Phase.mk z'.2.q (τ • W + (1 - τ) • z'.2.p))
  have hU' : IsOpen U' := hpiInteriorOpen η
  have hXY : ‖X - z'.2.q‖ < 3 := by
    dsimp [X]
    calc
      ‖z.2.q + ε • z'.2.p - z'.2.q‖ ≤
          ‖z.2.q + ε • z'.2.p‖ + ‖z'.2.q‖ := norm_sub_le _ _
      _ < 3 := by nlinarith
  have hτabs (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : |τ| ≤ 1 := by
    rcases hτ with ⟨hτ0, hτ1⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1τabs (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : |1 - τ| ≤ 1 := by
    rcases hτ with ⟨hτ0, hτ1⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hY (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ‖z'.2.q + τ • (X - z'.2.q)‖ < 4 := by
    calc
      ‖z'.2.q + τ • (X - z'.2.q)‖ ≤
          ‖z'.2.q‖ + ‖τ • (X - z'.2.q)‖ := norm_add_le _ _
      _ = ‖z'.2.q‖ + |τ| * ‖X - z'.2.q‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z'.2.q‖ + ‖X - z'.2.q‖ := by
        calc
          ‖z'.2.q‖ + |τ| * ‖X - z'.2.q‖ ≤
              ‖z'.2.q‖ + 1 * ‖X - z'.2.q‖ :=
                add_le_add (le_refl _) 
                  (mul_le_mul_of_nonneg_right (hτabs τ hτ)
                    (norm_nonneg (X - z'.2.q)))
          _ = ‖z'.2.q‖ + ‖X - z'.2.q‖ := by ring
      _ < 4 := by nlinarith [hy, hXY]
  have hp₂ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ‖τ • z.2.p + (1 - τ) • W‖ < 4 := by
    calc
      ‖τ • z.2.p + (1 - τ) • W‖ ≤
          ‖τ • z.2.p‖ + ‖(1 - τ) • W‖ := norm_add_le _ _
      _ = |τ| * ‖z.2.p‖ + |1 - τ| * ‖W‖ := by
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z.2.p‖ + ‖W‖ := by
        calc
          |τ| * ‖z.2.p‖ + |1 - τ| * ‖W‖ ≤
              1 * ‖z.2.p‖ + 1 * ‖W‖ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right (hτabs τ hτ) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (h1τabs τ hτ) (norm_nonneg _))
          _ = ‖z.2.p‖ + ‖W‖ := by ring
      _ < 4 := by nlinarith [hp, hW]
  have hp₄ (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
      ‖τ • W + (1 - τ) • z'.2.p‖ < 4 := by
    calc
      ‖τ • W + (1 - τ) • z'.2.p‖ ≤
          ‖τ • W‖ + ‖(1 - τ) • z'.2.p‖ := norm_add_le _ _
      _ = |τ| * ‖W‖ + |1 - τ| * ‖z'.2.p‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖W‖ + ‖z'.2.p‖ := by
        calc
          |τ| * ‖W‖ + |1 - τ| * ‖z'.2.p‖ ≤
              1 * ‖W‖ + 1 * ‖z'.2.p‖ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_right (hτabs τ hτ) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right (h1τabs τ hτ) (norm_nonneg _))
          _ = ‖W‖ + ‖z'.2.p‖ := by ring
      _ < 4 := by nlinarith [hw, hW]
  have hpaths : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      traj τ ∈ U' ∧ traj₂ τ ∈ U' ∧ traj₄ τ ∈ U' := by
    intro τ hτ
    rcases hτ with ⟨hτ0, hτ1⟩
    have hσlo : -4 < z'.1 + τ * (z.1 - z'.1) := by
      have hnonneg : 0 ≤ τ * (z.1 - z'.1) := mul_nonneg hτ0 htimepos.le
      linarith [hslo]
    have hσle : z'.1 + τ * (z.1 - z'.1) ≤ z.1 := by
      have hmul := mul_le_mul_of_nonneg_right hτ1 htimepos.le
      nlinarith
    have hσhi : z'.1 + τ * (z.1 - z'.1) < -η / 2 := by
      linarith [hσle, hzη, hη]
    have htloU : -4 < z.1 := by linarith
    have hthiU : z.1 < -η / 2 := by linarith [hzη, hη]
    have hsloU : -4 < z'.1 := by linarith
    have hshiU : z'.1 < -η / 2 := by linarith [hshi, hη1]
    have htraj : traj τ ∈ U' := by
      change -4 < z'.1 + τ * (z.1 - z'.1) ∧
        z'.1 + τ * (z.1 - z'.1) < -η / 2 ∧
        ‖z'.2.q + τ • (X - z'.2.q)‖ < 12 ∧ ‖W‖ < 4
      exact ⟨hσlo, hσhi, by linarith [hY τ ⟨hτ0, hτ1⟩], by linarith [hW]⟩
    have htraj₂ : traj₂ τ ∈ U' := by
      change -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖X‖ < 12 ∧
        ‖τ • z.2.p + (1 - τ) • W‖ < 4
      exact ⟨htloU, hthiU, by linarith [hX], hp₂ τ ⟨hτ0, hτ1⟩⟩
    have htraj₄ : traj₄ τ ∈ U' := by
      change -4 < z'.1 ∧ z'.1 < -η / 2 ∧ ‖z'.2.q‖ < 12 ∧
        ‖τ • W + (1 - τ) • z'.2.p‖ < 4
      exact ⟨hsloU, hshiU, by linarith [hy], hp₄ τ ⟨hτ0, hτ1⟩⟩
    exact ⟨htraj, htraj₂, htraj₄⟩
  have hline₂ (τ : ℝ) : W + τ • (z.2.p - W) =
      τ • z.2.p + (1 - τ) • W := by
    module
  have hpath₂ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (z.1, GKEK.Phase.mk X (W + τ • (z.2.p - W))) ∈ U' := by
    intro τ hτ
    simpa [hline₂] using (hpaths τ hτ).2.1
  have hline₄ (τ : ℝ) : z'.2.p + τ • (W - z'.2.p) =
      τ • W + (1 - τ) • z'.2.p := by
    module
  have hpath₄ : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (z'.1, GKEK.Phase.mk z'.2.q (z'.2.p + τ • (W - z'.2.p))) ∈ U' := by
    intro τ hτ
    simpa [hline₄] using (hpaths τ hτ).2.2
  refine ⟨?_, hX, hW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hphase, hphase']
    ring
  · exact hpaths
  · have hcont₂ := hpiMomentumNormContinuousOn fδ U' hU' hfδ z.1 X W
      (z.2.p - W) hpath₂
    have hcont₂' : ContinuousOn (fun τ : ℝ =>
        ‖GKEK.gradP fδ (traj₂ τ)‖) (Set.Icc 0 1) := by
      apply hcont₂.congr
      intro τ hτ
      simp [traj₂, hline₂]
    exact hcont₂'.integrableOn_compact isCompact_Icc
  · have hcont₄ := hpiMomentumNormContinuousOn fδ U' hU' hfδ z'.1 z'.2.q
      z'.2.p (W - z'.2.p) hpath₄
    have hcont₄' : ContinuousOn (fun τ : ℝ =>
        ‖GKEK.gradP fδ (traj₄ τ)‖) (Set.Icc 0 1) := by
      apply hcont₄.congr
      intro τ hτ
      simp [traj₄, hline₄]
    exact hcont₄'.integrableOn_compact isCompact_Icc
  · have htrajCont : Continuous traj := by
      have hqCont : Continuous (fun τ : ℝ =>
          z'.2.q + τ • (X - z'.2.q)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hpCont : Continuous (fun _ : ℝ => W) := continuous_const
      have hphaseCont : Continuous (fun τ : ℝ =>
          GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W) :=
        hpiPhaseMkContDiff.continuous.comp (hqCont.prodMk hpCont)
      change Continuous (fun τ : ℝ =>
        (z'.1 + τ * (z.1 - z'.1),
          GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W))
      exact (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        hphaseCont
    have hGcont : ContinuousOn (fun τ : ℝ => Gδ (traj τ)) (Set.Icc 0 1) :=
      hGδ.comp htrajCont.continuousOn (fun τ hτ => (hpaths τ hτ).1)
    have hGabs := hGcont.abs
    exact hGabs.integrableOn_compact isCompact_Icc
  · have ha₂ : ‖z.2.p - W‖ < 4 := by
      calc
        ‖z.2.p - W‖ ≤ ‖z.2.p‖ + ‖W‖ := norm_sub_le _ _
        _ < 4 := by nlinarith [hp, hW]
    have hbound := hpiMomentumSegmentBound fδ U' hU' hfδ z.1 X W
      (z.2.p - W) hpath₂
    have hnormInt : 0 ≤ ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (traj₂ τ)‖ ∂volume :=
      integral_nonneg (fun τ => norm_nonneg _)
    have hbound' : |fδ (z.1, GKEK.Phase.mk X z.2.p) -
        fδ (z.1, GKEK.Phase.mk X W)| ≤
        ‖z.2.p - W‖ * ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (traj₂ τ)‖ ∂volume := by
      simpa [hline₂] using hbound
    calc
      |fδ (z.1, GKEK.Phase.mk X z.2.p) -
          fδ (z.1, GKEK.Phase.mk X W)| ≤ _ := hbound'
      _ ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (traj₂ τ)‖ ∂volume :=
        mul_le_mul_of_nonneg_right ha₂.le hnormInt
  · have ha₄ : ‖W - z'.2.p‖ < 4 := by
      calc
        ‖W - z'.2.p‖ ≤ ‖W‖ + ‖z'.2.p‖ := norm_sub_le _ _
        _ < 4 := by nlinarith [hw, hW]
    have hbound := hpiMomentumSegmentBound fδ U' hU' hfδ z'.1 z'.2.q
      z'.2.p (W - z'.2.p) hpath₄
    have hnormInt : 0 ≤ ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (traj₄ τ)‖ ∂volume :=
      integral_nonneg (fun τ => norm_nonneg _)
    have hbound' : |fδ (z'.1, GKEK.Phase.mk z'.2.q W) -
        fδ (z'.1, GKEK.Phase.mk z'.2.q z'.2.p)| ≤
        ‖W - z'.2.p‖ * ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (traj₄ τ)‖ ∂volume := by
      simpa [hline₄] using hbound
    calc
      |fδ (z'.1, GKEK.Phase.mk z'.2.q W) -
          fδ (z'.1, GKEK.Phase.mk z'.2.q z'.2.p)| ≤ _ := hbound'
      _ ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
          ‖GKEK.gradP fδ (traj₄ τ)‖ ∂volume :=
        mul_le_mul_of_nonneg_right ha₄.le hnormInt


/-- The trajectory step in the proof of the kinetic Poincaré inequality with error. -/
theorem hpiTrajectoryDecomposition {d : ℕ}
    (ε η : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (fδ : ℝ × GKEK.Phase d → ℝ)
    (Fδ : ℝ × GKEK.Phase d → GKEK.Pos d)
    (Gδ mδ : ℝ × GKEK.Phase d → ℝ)
    (hfδ : ContDiffOn ℝ 1 fδ
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4})
    (hFδ : ContDiffOn ℝ 1 Fδ
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4})
    (hGδ : ContinuousOn Gδ
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4})
    (htransport : ∀ w ∈
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4},
      GKEK.kineticTransport fδ w =
        (∑ i : Fin d,
          fderiv ℝ (fun p : GKEK.Pos d =>
            Fδ (w.1, GKEK.Phase.mk w.2.q p) i) w.2.p
              (EuclideanSpace.single i 1)) + Gδ w - mδ w)
    (hmδ : ∀ w, 0 ≤ mδ w)
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) (hzη : z.1 ≤ -η)
    (z' : ℝ × GKEK.Phase d)
    (hz' : z' ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0)) :
    let U' : Set (ℝ × GKEK.Phase d) :=
      {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4};
    let X : GKEK.Pos d := z.2.q + ε • z'.2.p;
    let W : GKEK.Pos d := (z.1 - z'.1)⁻¹ • (X - z'.2.q);
    let J₁ : ℝ := fδ (z.1, GKEK.Phase.mk z.2.q z.2.p) -
      fδ (z.1, GKEK.Phase.mk X z.2.p);
    let J₂ : ℝ := fδ (z.1, GKEK.Phase.mk X z.2.p) -
      fδ (z.1, GKEK.Phase.mk X W);
    let J₃ : ℝ := fδ (z.1, GKEK.Phase.mk X W) -
      fδ (z'.1, GKEK.Phase.mk z'.2.q W);
    let J₄ : ℝ := fδ (z'.1, GKEK.Phase.mk z'.2.q W) -
      fδ (z'.1, GKEK.Phase.mk z'.2.q z'.2.p);
    let γ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z'.1 + τ * (z.1 - z'.1),
        GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W);
    let γ₂ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W));
    let γ₄ : ℝ → ℝ × GKEK.Phase d := fun τ =>
      (z'.1, GKEK.Phase.mk z'.2.q (τ • W + (1 - τ) • z'.2.p));
    (J₁ + J₂ + J₃ + J₄ = fδ z - fδ z' ∧
      ‖X‖ < 2 ∧ ‖W‖ < 3 ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        γ τ ∈ U' ∧ γ₂ τ ∈ U' ∧ γ₄ τ ∈ U') ∧
      IntegrableOn (fun τ => ‖GKEK.gradP fδ (γ₂ τ)‖) (Set.Icc 0 1) volume ∧
      IntegrableOn (fun τ => ‖GKEK.gradP fδ (γ₄ τ)‖) (Set.Icc 0 1) volume ∧
      IntegrableOn (fun τ => |Gδ (γ τ)|) (Set.Icc 0 1) volume ∧
      |J₂| ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (γ₂ τ)‖ ∂volume ∧
      |J₄| ≤ 4 * ∫ τ in Set.Icc (0 : ℝ) 1,
        ‖GKEK.gradP fδ (γ₄ τ)‖ ∂volume ∧
      J₃ ≤ (z.1 - z'.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
        (∑ i : Fin d,
          fderiv ℝ (fun p : GKEK.Pos d =>
            Fδ ((γ τ).1, GKEK.Phase.mk (γ τ).2.q p) i) (γ τ).2.p
              (EuclideanSpace.single i 1) + Gδ (γ τ)) ∂volume) := by
  classical
  dsimp only
  let U' : Set (ℝ × GKEK.Phase d) :=
    {w | -4 < w.1 ∧ w.1 < -η / 2 ∧ ‖w.2.q‖ < 12 ∧ ‖w.2.p‖ < 4}
  let X : GKEK.Pos d := z.2.q + ε • z'.2.p
  let W : GKEK.Pos d := (z.1 - z'.1)⁻¹ • (X - z'.2.q)
  let traj : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z'.1 + τ * (z.1 - z'.1),
      GKEK.Phase.mk (z'.2.q + τ • (X - z'.2.q)) W)
  let traj₂ : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z.1, GKEK.Phase.mk X (τ • z.2.p + (1 - τ) • W))
  let traj₄ : ℝ → ℝ × GKEK.Phase d := fun τ =>
    (z'.1, GKEK.Phase.mk z'.2.q (τ • W + (1 - τ) • z'.2.p))
  have hsegments := hpiTrajectoryVelocitySegments ε η hε hε1.le hη hη1
    fδ Gδ hfδ hGδ z hz hzη z' hz'
  rcases hsegments with
    ⟨hdecomp, hX, hW, hpaths, hInt₂, hInt₄, hGint, hJ₂, hJ₄⟩
  have hzB : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hz
  have hz'B : (-2 : ℝ) - 1 < z'.1 ∧ z'.1 ≤ -2 ∧
      ‖z'.2.q‖ < 1 ∧ ‖z'.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using hz'
  rcases hzB with ⟨htlo, hthi, _, _⟩
  rcases hz'B with ⟨hslo0, hshi, _, _⟩
  have htimepos : 0 < z.1 - z'.1 := by linarith
  have hU' : IsOpen U' := hpiInteriorOpen η
  refine ⟨hdecomp, hX, hW, hpaths, hInt₂, hInt₄, hGint, hJ₂, hJ₄, ?_⟩
  · let H : ℝ → ℝ := fun τ => fδ (traj τ)
    have hDW : (z.1 - z'.1) • W = X - z'.2.q := by
      dsimp [W]
      rw [smul_smul]
      simp [mul_inv_cancel₀ htimepos.ne']
    have htrajCD : ContDiff ℝ 1 traj := by
      dsimp [traj]
      have hq : ContDiff ℝ 1
          (fun τ : ℝ => z'.2.q + τ • (X - z'.2.q)) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      have hp' : ContDiff ℝ 1 (fun _ : ℝ => W) := contDiff_const
      exact (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
        (hpiPhaseMkContDiff.comp (hq.prodMk hp'))
    have htrajCont : Continuous traj := htrajCD.continuous
    let V : Set ℝ := traj ⁻¹' U'
    have hV : IsOpen V := hU'.preimage htrajCont
    have hIccV : Set.Icc (0 : ℝ) 1 ⊆ V := by
      intro τ hτ
      exact (hpaths τ hτ).1
    have hH : ContDiffOn ℝ 1 H V := by
      apply hfδ.comp htrajCD.contDiffOn
      intro τ hτ
      exact hτ
    have hderivContV : ContinuousOn (deriv H) V :=
      hH.continuousOn_deriv_of_isOpen hV (by norm_num)
    have hderivCont : ContinuousOn (deriv H) (Set.Icc (0 : ℝ) 1) :=
      hderivContV.mono hIccV
    have hderivInt : IntervalIntegrable (deriv H) volume 0 1 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le
        (μ := volume) (by norm_num)).2
      exact hderivCont.integrableOn_compact isCompact_Icc
    have hderivAt (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
        HasDerivAt H ((z.1 - z'.1) *
          GKEK.kineticTransport fδ (traj τ)) τ := by
      let w := traj τ
      have hw : w ∈ U' := (hpaths τ hτ).1
      have hdiff : DifferentiableAt ℝ fδ w :=
        ((hfδ.differentiableOn (by norm_num)).hasFDerivAt
          (hU'.mem_nhds hw)).differentiableAt
      have hbase := hpiTransportLine_hasDerivAt fδ w hdiff
      have hparam : HasDerivAt (fun u : ℝ => (u - τ) * (z.1 - z'.1))
          (z.1 - z'.1) τ := by
        convert ((hasDerivAt_id τ).sub_const τ).mul_const (z.1 - z'.1)
          using 1 <;> simp
      have hcomp := hbase.comp_of_eq τ hparam (by simp)
      have hcurve (u : ℝ) : traj u =
          (w.1 + (u - τ) * (z.1 - z'.1),
            GKEK.Phase.mk (w.2.q + ((u - τ) * (z.1 - z'.1)) • w.2.p) w.2.p) := by
        apply Prod.ext
        · dsimp [w, traj]
          ring
        · apply WithLp.ofLp_injective 2
          change (z'.2.q + u • (X - z'.2.q), W) =
            (z'.2.q + τ • (X - z'.2.q) +
              ((u - τ) * (z.1 - z'.1)) • W, W)
          apply Prod.ext
          · calc
              z'.2.q + u • (X - z'.2.q) =
                  z'.2.q + u • ((z.1 - z'.1) • W) := by rw [hDW]
              _ = z'.2.q + τ • ((z.1 - z'.1) • W) +
                    ((u - τ) * (z.1 - z'.1)) • W := by
                  rw [show u = τ + (u - τ) by ring, add_smul, smul_smul]
                  simp only [add_assoc, smul_smul]
                  rw [show (τ + (u - τ) - τ) * (z.1 - z'.1) =
                      (u - τ) * (z.1 - z'.1) by ring]
              _ = z'.2.q + τ • (X - z'.2.q) +
                    ((u - τ) * (z.1 - z'.1)) • W := by rw [hDW]
          · rfl
      have hfun : H = fun u => fδ
          (w.1 + (u - τ) * (z.1 - z'.1),
            GKEK.Phase.mk (w.2.q + ((u - τ) * (z.1 - z'.1)) • w.2.p) w.2.p) := by
        funext u
        change fδ (traj u) = _
        rw [hcurve]
      rw [hfun]
      simpa [H, Function.comp_def, mul_comm] using hcomp
    have hderivEq (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
        deriv H τ = (z.1 - z'.1) *
          GKEK.kineticTransport fδ (traj τ) :=
      (hderivAt τ hτ).deriv
    have hFTC : (∫ τ in (0 : ℝ)..1,
        (z.1 - z'.1) * GKEK.kineticTransport fδ (traj τ)) =
        fδ (z.1, GKEK.Phase.mk X W) -
          fδ (z'.1, GKEK.Phase.mk z'.2.q W) := by
      calc
        _ = ∫ τ in (0 : ℝ)..1, deriv H τ := by
          apply intervalIntegral.integral_congr
          intro τ hτ
          symm
          exact hderivEq τ (by simpa using hτ)
        _ = H 1 - H 0 := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro τ hτ
            simpa only [(hderivAt τ (by simpa using hτ)).deriv] using
              hderivAt τ (by simpa using hτ)
          · exact hderivInt
        _ = _ := by
          simp [H, traj]
    have hFderivCont : ContinuousOn (fun w => fderiv ℝ Fδ w) U' :=
      hFδ.continuousOn_fderiv_of_isOpen hU' (by norm_num)
    have hdivTermCont (i : Fin d) :
        ContinuousOn (fun τ : ℝ =>
          fderiv ℝ (fun p : GKEK.Pos d =>
            (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
            (traj τ).2.p (EuclideanSpace.single i 1))
          (Set.Icc (0 : ℝ) 1) := by
      let direction : ℝ × GKEK.Phase d :=
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
      let eval_i : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hdir : ContinuousOn (fun w => fderiv ℝ Fδ w direction) U' :=
        hFderivCont.clm_apply continuousOn_const
      have heval : Continuous (fun v : GKEK.Pos d => eval_i v) := eval_i.continuous
      have hjoint : ContinuousOn (fun w => eval_i (fderiv ℝ Fδ w direction)) U' :=
        heval.comp_continuousOn hdir
      have hpath := hjoint.comp htrajCont.continuousOn
        (fun τ hτ => (hpaths τ hτ).1)
      apply hpath.congr
      intro τ hτ
      have hdiff : DifferentiableAt ℝ Fδ (traj τ) :=
        ((hFδ.differentiableOn (by norm_num)).hasFDerivAt
          (hU'.mem_nhds ((hpaths τ hτ).1))).differentiableAt
      simpa [direction, eval_i, EuclideanSpace.proj, PiLp.proj_apply] using
        hpiMomentumSliceFDeriv Fδ (traj τ) i hdiff
    have hdivCont : ContinuousOn (fun τ : ℝ =>
        ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
          (traj τ).2.p (EuclideanSpace.single i 1)) (Set.Icc 0 1) := by
      apply continuousOn_finsetSum
      intro i hi
      exact hdivTermCont i
    have hGcont : ContinuousOn (fun τ : ℝ => Gδ (traj τ)) (Set.Icc 0 1) :=
      hGδ.comp htrajCont.continuousOn (fun τ hτ => (hpaths τ hτ).1)
    have hrightCont : ContinuousOn (fun τ : ℝ =>
        (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
          (traj τ).2.p (EuclideanSpace.single i 1)) + Gδ (traj τ))
        (Set.Icc 0 1) := hdivCont.add hGcont
    have hleftInt : IntervalIntegrable (fun τ : ℝ =>
        (z.1 - z'.1) * GKEK.kineticTransport fδ (traj τ)) volume 0 1 := by
      apply hderivInt.congr
      intro τ hτ
      change min (0 : ℝ) 1 < τ ∧ τ ≤ max 0 1 at hτ
      rw [min_eq_left (by norm_num), max_eq_right (by norm_num)] at hτ
      exact hderivEq τ ⟨le_of_lt hτ.1, hτ.2⟩
    have hrightInt : IntervalIntegrable (fun τ : ℝ =>
        (z.1 - z'.1) * ((∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
          (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
          (traj τ).2.p (EuclideanSpace.single i 1)) + Gδ (traj τ))) volume 0 1 := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le
        (μ := volume) (by norm_num)).2
      exact (continuousOn_const.mul hrightCont).integrableOn_compact isCompact_Icc
    have hpoint (τ : ℝ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
        (z.1 - z'.1) * GKEK.kineticTransport fδ (traj τ) ≤
          (z.1 - z'.1) * ((∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
            (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
            (traj τ).2.p (EuclideanSpace.single i 1)) + Gδ (traj τ)) := by
      have htr := htransport (traj τ) ((hpaths τ hτ).1)
      have hm := hmδ (traj τ)
      rw [htr]
      have htime0 : 0 ≤ z.1 - z'.1 := htimepos.le
      gcongr
      linarith
    have hmono := intervalIntegral.integral_mono_on
      (μ := volume) (a := (0 : ℝ)) (b := 1) (hab := by norm_num)
      (hf := hleftInt) (hg := hrightInt) hpoint
    calc
      fδ (z.1, GKEK.Phase.mk X W) -
          fδ (z'.1, GKEK.Phase.mk z'.2.q W) =
          ∫ τ in (0 : ℝ)..1,
            (z.1 - z'.1) * GKEK.kineticTransport fδ (traj τ) := hFTC.symm
      _ ≤ ∫ τ in (0 : ℝ)..1,
          (z.1 - z'.1) * ((∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
            (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
            (traj τ).2.p (EuclideanSpace.single i 1)) + Gδ (traj τ)) := hmono
      _ = (z.1 - z'.1) * ∫ τ in Set.Icc (0 : ℝ) 1,
          (∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
            (Fδ ((traj τ).1, GKEK.Phase.mk (traj τ).2.q p)).ofLp i)
            (traj τ).2.p (EuclideanSpace.single i 1)) + Gδ (traj τ) ∂volume := by
          rw [intervalIntegral.integral_const_mul]
          rw [intervalIntegral.integral_of_le (by norm_num),
            ← integral_Icc_eq_integral_Ioc]
      _ = _ := rfl


end GKEK.Internal.Regularity

end
