/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrEqLoc

/-! # Whole-space terminal taper

The whole space step in the proof of the terminal taper and whole-space defect mass. -/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Topology Laplacian

namespace GKEK.Internal.Regularity

private theorem taperMomentumPartialSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
    φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.2.q) := by
    have hq' : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
      change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
      exact WithLp.contDiff_ofLp.fst
    exact hq'.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp (hq.prodMk (by fun_prop))
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (z.1.1, GKEK.Phase.mk z.1.2.q z.2)) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : _ => z.1.1)).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  simpa [GKEK.spacetimeMomentumPartial, f] using hjoint.fderiv_apply hp hk (by simp)

private theorem taperPositionPartialSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => fderiv ℝ
      (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
        (EuclideanSpace.single i 1)) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z q =>
    φ (z.1, GKEK.Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.2.p) := by
    have hp' : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.p) := by
      change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).2)
      exact WithLp.contDiff_ofLp.snd
    exact hp'.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk z.2 z.1.2.p) := by
    change ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (z.2, z.1.2.p))
    have hq : ContDiff ℝ ∞
        (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.2) := by fun_prop
    exact WithLp.contDiff_toLp.comp (hq.prodMk hp)
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (z.1.1, GKEK.Phase.mk z.2 z.1.2.p)) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun z : _ => z.1.1)).prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hq : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  simpa [f] using hjoint.fderiv_apply hq hk (by simp)

private theorem taperTimeDerivativeSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.dT φ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × GKEK.Phase d) × ℝ => (z.2, z.1.2)) := by fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := by fun_prop
  have hone : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := contDiff_const
  have hderiv := hjoint.fderiv_apply ht hone (by simp)
  have heq : GKEK.dT φ = fun z => fderiv ℝ (f z) z.1 1 := by
    funext z
    change deriv (fun t : ℝ => φ (t, z.2)) z.1 = _
    rw [fderiv_apply_one_eq_deriv]
  rw [heq]
  exact hderiv

private theorem taperMomentumPartialEqGradP {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  calc
    fderiv ℝ (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) =
        inner ℝ (gradient (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p))
          z.2.p) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = _ := by rw [EuclideanSpace.inner_single_right]; simp

private theorem taperLapPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.lapP φ) := by
  have hterm (i : Fin d) : ContDiff ℝ ∞
      (fun z => GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) :=
    taperMomentumPartialSmooth (fun y => GKEK.spacetimeMomentumPartial φ i y)
      (taperMomentumPartialSmooth φ hφ i) i
  have hsum : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d => ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) := by
    have hsum' : ContDiff ℝ ∞
        (fun z : ℝ × GKEK.Phase d => ∑ i ∈ Finset.univ,
          GKEK.spacetimeMomentumPartial
            (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) :=
      ContDiff.sum (fun i _ => hterm i)
    simpa using hsum'
  have hsumLap : ∀ z : ℝ × GKEK.Phase d,
      GKEK.lapP φ z = ∑ i : Fin d,
        GKEK.spacetimeMomentumPartial
          (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
    intro z
    let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
    have hmap' : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
      have hphase : ContDiff ℝ ∞
          (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
        change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      exact contDiff_const.prodMk hphase
    have hf : ContDiff ℝ ∞ f := hφ.comp hmap'
    have htrace : Δ f z.2.p = ∑ i : Fin d,
        fderiv ℝ (fun p : GKEK.Pos d =>
          fderiv ℝ f p (EuclideanSpace.single i 1)) z.2.p (EuclideanSpace.single i 1) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
        (EuclideanSpace.basisFun (Fin d) ℝ)]
      simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
      apply Finset.sum_congr rfl
      intro i hi
      have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
        (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
      rw [fderiv_clm_apply hfd (differentiableAt_const _)]
      simp
    have hpartial (i : Fin d) :
        GKEK.spacetimeMomentumPartial
            (fun y => GKEK.spacetimeMomentumPartial φ i y) i z =
          fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p
            (EuclideanSpace.single i 1)) z.2.p (EuclideanSpace.single i 1) := by
      unfold GKEK.spacetimeMomentumPartial
      rfl
    unfold GKEK.lapP
    change Δ f z.2.p = _
    rw [htrace]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hpartial i).symm
  have heq : GKEK.lapP φ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
    funext z
    exact hsumLap z
  rw [heq]
  exact hsum

private theorem taperQPartialSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => fderiv ℝ
      (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
        (EuclideanSpace.single i 1)) :=
  taperPositionPartialSmooth φ hφ i

private theorem taperQPartialEqGradQ {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) (z : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
        (EuclideanSpace.single i 1) = GKEK.gradQ φ z i := by
  unfold GKEK.gradQ
  calc
    fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
        (EuclideanSpace.single i 1) =
        inner ℝ (gradient (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p))
          z.2.q) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = _ := by rw [EuclideanSpace.inner_single_right]; simp

private theorem taperKineticTransportContinuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (GKEK.kineticTransport φ) := by
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp z.2).2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hinner (x y : GKEK.Pos d) :
      inner ℝ x y = ∑ i : Fin d, x i * y i := by
    simp [PiLp.inner_apply, mul_comm]
  have hsum : GKEK.kineticTransport φ = fun z =>
      GKEK.dT φ z + ∑ i : Fin d, z.2.p i * GKEK.gradQ φ z i := by
    funext z
    simp [GKEK.kineticTransport, hinner]
  rw [hsum]
  have hterm (i : Fin d) : Continuous
      (fun z : ℝ × GKEK.Phase d => z.2.p i * GKEK.gradQ φ z i) := by
    have hqi : Continuous (fun z => GKEK.gradQ φ z i) := by
      have h := (taperQPartialSmooth φ hφ i).continuous
      have heq : (fun z => GKEK.gradQ φ z i) = fun z =>
          fderiv ℝ (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
            (EuclideanSpace.single i 1) := by
        funext z
        exact (taperQPartialEqGradQ φ i z).symm
      rw [heq]
      exact h
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hp).mul hqi
  have hsum' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ∑ i ∈ Finset.univ, z.2.p i * GKEK.gradQ φ z i) :=
    continuous_finsetSum Finset.univ (fun i _ => hterm i)
  have hsum'' : Continuous (fun z : ℝ × GKEK.Phase d =>
      ∑ i : Fin d, z.2.p i * GKEK.gradQ φ z i) := by simpa using hsum'
  exact (taperTimeDerivativeSmooth φ hφ).continuous.add hsum''

private theorem taperSmoothCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K U : Set E) (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  classical
  have hbumpExists : ∀ x : K, ∃ f : E → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        Set.range f ⊆ Set.Icc (0 : ℝ) 1 ∧ f x = 1 := by
    intro x
    exact exists_contDiff_tsupport_subset (s := U) (x := x.1) (n := (⊤ : ℕ∞))
      (hU.mem_nhds (hKU x.2))
  choose b hb using hbumpExists
  let V (x : K) : Set E := {z | 3 / 4 < b x z}
  have hVopen (x : K) : IsOpen (V x) :=
    isOpen_lt continuous_const ((hb x).2.2.1.continuous)
  have hVcover : K ⊆ ⋃ x : K, V x := by
    intro z hz
    let x : K := ⟨z, hz⟩
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change 3 / 4 < b x z
    rw [(hb x).2.2.2.2]
    norm_num
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hVopen hVcover
  let ψ (x : K) : E → ℝ := fun z =>
    Real.smoothTransition (4 * (b x z - (1 / 2 : ℝ)))
  have hψsmooth (x : K) : ContDiff ℝ ∞ (ψ x) := by
    dsimp [ψ]
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.mul ((hb x).2.2.1.sub contDiff_const))
  have hψplateau (x : K) {z : E} (hz : z ∈ V x) : ψ x z = 1 := by
    apply Real.smoothTransition.one_of_one_le
    dsimp [V] at hz
    nlinarith
  have hψsupport (x : K) : Function.support (ψ x) ⊆ Function.support (b x) := by
    intro z hz
    apply Function.mem_support.mpr
    intro hbz
    apply Function.mem_support.mp hz
    dsimp [ψ]
    rw [hbz]
    apply Real.smoothTransition.zero_of_nonpos
    norm_num
  have hψtsupport (x : K) : tsupport (ψ x) ⊆ tsupport (b x) := by
    change closure (Function.support (ψ x)) ⊆ closure (Function.support (b x))
    exact closure_mono (hψsupport x)
  let T : Set E := ⋃ x ∈ S, tsupport (b x)
  have hTcompact : IsCompact T := by
    dsimp [T]
    apply Finset.isCompact_biUnion S
    intro x hx
    exact (hb x).2.1.isCompact
  have hTclosed : IsClosed T := hTcompact.isClosed
  have hTU : T ⊆ U := by
    intro z hz
    simp only [T, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxS, hxT⟩ := hz
    exact (hb x).1 hxT
  let χ : E → ℝ := fun z => 1 - S.prod (fun x => 1 - ψ x z)
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    apply contDiff_const.sub
    apply contDiff_prod
    intro x hx
    exact contDiff_const.sub (hψsmooth x)
  have hχsupport : Function.support χ ⊆ T := by
    intro z hz
    by_contra hzT
    have hzero : ∀ x ∈ S, ψ x z = 0 := by
      intro x hx
      by_contra hne
      apply hzT
      simp only [T, Set.mem_iUnion, exists_prop]
      exact ⟨x, hx, hψtsupport x (subset_tsupport (ψ x)
        (Function.mem_support.mpr hne))⟩
    have hprod : S.prod (fun x => 1 - ψ x z) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      simp [hzero x hx]
    apply Function.mem_support.mp hz
    simp [χ, hprod]
  have hχcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hTcompact hχsupport
  have hχtsupport : tsupport χ ⊆ U := by
    change closure (Function.support χ) ⊆ U
    exact (closure_minimal hχsupport hTclosed).trans hTU
  let V' : Set E := ⋃ x ∈ S, V x
  have hV'open : IsOpen V' := by
    dsimp [V']
    exact isOpen_biUnion (fun x hx => hVopen x)
  have hKV' : K ⊆ V' := by
    intro z hz
    have hz' := hS hz
    dsimp [V']
    simpa only [Set.mem_iUnion, exists_prop] using hz'
  have hχone : ∀ z ∈ V', χ z = 1 := by
    intro z hz
    dsimp [V'] at hz
    simp only [Set.mem_iUnion, exists_prop] at hz
    obtain ⟨x, hxS, hxV⟩ := hz
    have hfactor : 1 - ψ x z = 0 := by rw [hψplateau x hxV]; ring
    have hprod : S.prod (fun y => 1 - ψ y z) = 0 :=
      Finset.prod_eq_zero hxS hfactor
    simp [χ, hprod]
  exact ⟨χ, hχsmooth, hχcompact, hχtsupport, V', hV'open, hKV', hχone⟩

local instance instKrLemTaperWholeSpaceDecidableProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option linter.style.haveILetI false
set_option linter.style.longLine false
/-- Zero extension after terminal taper (the whole space step in the proof of the terminal taper and
whole-space defect mass). -/
theorem taperToWholeSpace {d : ℕ} (s σ : ℝ) (hs : 0 < s) (hσ : 0 < σ) (hσs : σ < s ^ 2 / 4) (g : ℝ × GKEK.Phase d → ℝ) (F₁ : ℝ × GKEK.Phase d → GKEK.Pos d) (F₂ : ℝ × GKEK.Phase d → ℝ) (m₀ : Measure {z : ℝ × GKEK.Phase d // z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0))}) (hgInt : IntegrableOn g (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hF₁Int : IntegrableOn F₁ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hF₂Int : IntegrableOn F₂ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) volume) (hgCompact : HasCompactSupport g) (hF₁Compact : HasCompactSupport F₁) (hF₂Compact : HasCompactSupport F₂) (hmRadon : Measure.Regular m₀) (hmLocal : IsFiniteMeasureOnCompacts m₀) (hgNonneg : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0)), 0 ≤ g z) (K : Set (ℝ × GKEK.Phase d)) (hKcompact : IsCompact K) (hKmargin : K ⊆ {z : ℝ × GKEK.Phase d | -s ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < s ^ 3 ∧ ‖z.2.p‖ < s}) (hgK : tsupport g ⊆ K) (hF₁K : tsupport F₁ ⊆ K) (hF₂K : tsupport F₂ ⊆ K) (hmK : (Measure.map Subtype.val m₀).support ⊆ K) (hEq : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) ∩ {z | z.1 < 0} → ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), g z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume = -∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), inner ℝ (F₁ z) (GKEK.gradP φ z) ∂volume + ∫ z in (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)), F₂ z * φ z ∂volume - ∫ z : {z : ℝ × GKEK.Phase d // z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0))}, φ z.1 ∂m₀) (η : ℝ → ℝ) (hηsmooth : ContDiff ℝ ∞ η) (hηrange : ∀ t, 0 ≤ η t ∧ η t ≤ 1) (hηmono : Antitone η) (hηone : ∀ t, t ≤ -2 * σ → η t = 1) (hηzero : ∀ t, -σ ≤ t → η t = 0) : let gσ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 * g z else 0; let F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 • F₁ z else 0; let F₂σ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then η z.1 * F₂ z else 0; let mAmbient : Measure (ℝ × GKEK.Phase d) := Measure.map Subtype.val m₀; let mσ : Measure (ℝ × GKEK.Phase d) := Measure.withDensity mAmbient (fun z => ENNReal.ofReal (η z.1)) + Measure.withDensity volume (fun z => ENNReal.ofReal (-deriv η z.1 * (if z ∈ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) then g z else 0))); let Kσ : Set (ℝ × GKEK.Phase d) := K ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ}; IsCompact Kσ ∧ Kσ ⊆ (GKEK.kineticOpenCylinder s hs (0, GKEK.Phase.mk 0 0)) ∧ tsupport gσ ⊆ Kσ ∧ tsupport F₁σ ⊆ Kσ ∧ tsupport F₂σ ⊆ Kσ ∧ mσ.support ⊆ Kσ ∧ HasCompactSupport gσ ∧ HasCompactSupport F₁σ ∧ HasCompactSupport F₂σ ∧ tsupport gσ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ tsupport F₁σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ tsupport F₂σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ mσ.support ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧ IsFiniteMeasure mσ ∧ IsCompact mσ.support ∧ Integrable gσ ∧ Integrable F₁σ ∧ Integrable F₂σ ∧ (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → Integrable (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z)) volume ∧ Integrable (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) volume ∧ Integrable (fun z => F₂σ z * φ z) volume ∧ Integrable (fun z => φ z) mσ ∧ ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume = -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume + ∫ z, F₂σ z * φ z ∂volume - ∫ z', φ z' ∂mσ) := by
  classical
  have _ : σ < s ^ 2 / 4 := hσs
  have _ : HasCompactSupport g := hgCompact
  have _ : HasCompactSupport F₁ := hF₁Compact
  have _ : HasCompactSupport F₂ := hF₂Compact
  have _ : Measure.Regular m₀ := hmRadon
  let U := GKEK.kineticOpenCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0)
  let gσ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then η z.1 * g z else 0
  let F₁σ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if z ∈ U then η z.1 • F₁ z else 0
  let F₂σ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then η z.1 * F₂ z else 0
  let mAmbient : Measure (ℝ × GKEK.Phase d) := Measure.map Subtype.val m₀
  let A : Set (ℝ × GKEK.Phase d) := {z | z.1 ≤ -σ}
  let m₁ : Measure (ℝ × GKEK.Phase d) :=
    Measure.withDensity mAmbient (fun z => ENNReal.ofReal (η z.1))
  let density₂ : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal
    (-deriv η z.1 * if z ∈ U then g z else 0)
  let m₂ : Measure (ℝ × GKEK.Phase d) := Measure.withDensity volume density₂
  let mσ : Measure (ℝ × GKEK.Phase d) := m₁ + m₂
  let Kσ := K ∩ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ}
  change IsCompact Kσ ∧ Kσ ⊆ U ∧ tsupport gσ ⊆ Kσ ∧
    tsupport F₁σ ⊆ Kσ ∧ tsupport F₂σ ⊆ Kσ ∧ mσ.support ⊆ Kσ ∧
    HasCompactSupport gσ ∧ HasCompactSupport F₁σ ∧ HasCompactSupport F₂σ ∧
    tsupport gσ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧
    tsupport F₁σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧
    tsupport F₂σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧
    mσ.support ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} ∧
    IsFiniteMeasure mσ ∧ IsCompact mσ.support ∧
    Integrable gσ ∧ Integrable F₁σ ∧ Integrable F₂σ ∧
    (∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ →
      Integrable (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z)) volume ∧
      Integrable (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) volume ∧
      Integrable (fun z => F₂σ z * φ z) volume ∧ Integrable φ mσ ∧
      ∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume =
        -∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume +
          ∫ z, F₂σ z * φ z ∂volume - ∫ z, φ z ∂mσ)
  have hKσcompact : IsCompact Kσ := by
    apply hKcompact.inter_right
    exact isClosed_le continuous_fst continuous_const
  have hKσclosed : IsClosed Kσ := hKσcompact.isClosed
  have hAclosed : IsClosed A := isClosed_le continuous_fst continuous_const
  have hKσU : Kσ ⊆ U := by
    rintro z ⟨hzK, hzt⟩
    have hmarg := hKmargin hzK
    simp only [U, GKEK.kineticOpenCylinder, sub_zero, zero_sub]
    refine ⟨hmarg.1, lt_of_le_of_lt hzt (neg_lt_zero.mpr hσ), ?_, ?_⟩
    · simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hmarg.2.2.1
    · simpa [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hmarg.2.2.2
  have hUopen : IsOpen U := by
    dsimp [U]
    have hcenter : (0, GKEK.Phase.mk (0 : GKEK.Pos d) 0) =
        (0 : ℝ × GKEK.Phase d) := by
      ext <;> simp [GKEK.Phase.mk]
    rw [hcenter]
    let c : ℝ × GKEK.Phase d := 0
    simp only [GKEK.kineticOpenCylinder]
    change IsOpen {z : ℝ × GKEK.Phase d | c.1 - s ^ 2 < z.1 ∧ z.1 < c.1 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < s ^ 3 ∧ ‖z.2.p - c.2.p‖ < s}
    have hq : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).1
      exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
    have hp : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
      change Continuous fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp z.2).2
      exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
    have h1 : IsOpen {z : ℝ × GKEK.Phase d | c.1 - s ^ 2 < z.1} :=
      isOpen_lt continuous_const continuous_fst
    have h2 : IsOpen {z : ℝ × GKEK.Phase d | z.1 < c.1} :=
      isOpen_lt continuous_fst continuous_const
    have hpos : Continuous fun z : ℝ × GKEK.Phase d =>
        z.2.q - c.2.q - (z.1 - c.1) • c.2.p := by
      exact (hq.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const)
    have hvel : Continuous fun z : ℝ × GKEK.Phase d => z.2.p - c.2.p :=
      hp.sub continuous_const
    have h3 : IsOpen {z : ℝ × GKEK.Phase d |
        ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < s ^ 3} :=
      isOpen_lt (continuous_norm.comp hpos) continuous_const
    have h4 : IsOpen {z : ℝ × GKEK.Phase d | ‖z.2.p - c.2.p‖ < s} :=
      isOpen_lt (continuous_norm.comp hvel) continuous_const
    simpa only [Set.ofPred_and] using h1.inter (h2.inter (h3.inter h4))
  have hηtime : ∀ t, η t ≠ 0 → t ≤ -σ := by
    intro t hηt
    by_contra ht
    exact hηt (hηzero t (le_of_not_ge ht))
  have hηderivzero : ∀ t, -σ < t → deriv η t = 0 := by
    intro t ht
    have hev : η =ᶠ[𝓝 t] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      change -σ < u at hu
      exact hηzero u (le_of_lt hu)
    have hd := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    simpa using hd.deriv
  have hm₁le : m₁ ≤ mAmbient.restrict A := by
    rw [← withDensity_indicator_one hAclosed.measurableSet]
    apply withDensity_mono
    filter_upwards with z
    by_cases hz : z ∈ A
    · simpa [A, hz] using ENNReal.ofReal_le_ofReal (hηrange z.1).2
    · have ht : -σ < z.1 := lt_of_not_ge hz
      simp [A, hz, hηzero z.1 (le_of_lt ht)]
  have hm₁support : m₁.support ⊆ Kσ := by
    intro z hz
    have hzRest : z ∈ (mAmbient.restrict A).support := Measure.support_mono hm₁le hz
    have hzParts := Measure.support_restrict_subset (μ := mAmbient) (s := A) hzRest
    exact ⟨hmK hzParts.2, hAclosed.closure_subset hzParts.1⟩
  have hdensity₂zero : ∀ z, z ∉ Kσ → density₂ z = 0 := by
    intro z hz
    by_cases hzK : z ∈ K
    · have ht : -σ < z.1 := by
        by_contra h
        exact hz ⟨hzK, le_of_not_gt h⟩
      simp [density₂, hηderivzero z.1 ht]
    · have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hzK (hgK h))
      simp [density₂, hgzero]
  have hm₂repr : m₂ = (volume.restrict Kσ).withDensity density₂ := by
    have hdeq : density₂ = Kσ.indicator density₂ := by
      funext z
      by_cases hz : z ∈ Kσ
      · simp [hz]
      · simp [hz, hdensity₂zero z hz]
    calc
      m₂ = volume.withDensity (Kσ.indicator density₂) := by
        dsimp [m₂]
        exact withDensity_congr_ae (ae_of_all volume (fun z => congrFun hdeq z))
      _ = (volume.restrict Kσ).withDensity density₂ :=
        withDensity_indicator hKσclosed.measurableSet density₂
  have hm₂support : m₂.support ⊆ Kσ := by
    intro z hz
    have hzRest : z ∈ (volume.restrict Kσ).support := by
      rw [hm₂repr] at hz
      exact (withDensity_absolutelyContinuous _ _).support_mono hz
    exact hKσclosed.closure_subset
      (Measure.support_restrict_subset (μ := volume) (s := Kσ) hzRest).1
  have hmσsupport : mσ.support ⊆ Kσ := by
    change (m₁ + m₂).support ⊆ Kσ
    rw [Measure.support_add]
    intro z hz
    rcases hz with hz | hz
    · exact hm₁support hz
    · exact hm₂support hz
  have hmσTime : mσ.support ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    obtain ⟨hzK, hzt⟩ := hmσsupport hz
    exact ⟨le_of_lt (hKmargin hzK).1, hzt⟩
  have hmσcompact : IsCompact mσ.support := by
    exact hKσcompact.of_isClosed_subset mσ.isClosed_support hmσsupport
  let liftK : Kσ → {z : ℝ × GKEK.Phase d // z ∈ U} := fun z =>
    ⟨z.1, hKσU z.2⟩
  have hliftKcontinuous : Continuous liftK := by fun_prop
  have hpreimageK :
      (Subtype.val : {z : ℝ × GKEK.Phase d // z ∈ U} → ℝ × GKEK.Phase d) ⁻¹' Kσ =
        liftK '' Set.univ := by
    ext z
    constructor
    · intro hz
      refine ⟨⟨z.1, hz⟩, Set.mem_univ _, ?_⟩
      apply Subtype.ext
      rfl
    · rintro ⟨w, _, hw⟩
      have hval := congrArg Subtype.val hw
      change (z : ℝ × GKEK.Phase d) ∈ Kσ
      rw [← hval]
      exact w.2
  have hpreimageKcompact : IsCompact
      ((Subtype.val : {z : ℝ × GKEK.Phase d // z ∈ U} → ℝ × GKEK.Phase d) ⁻¹' Kσ) := by
    rw [hpreimageK]
    have hKσsubtype : IsCompact (Set.univ : Set Kσ) := by
      rw [Subtype.isCompact_iff, Set.image_univ, Subtype.range_coe]
      exact hKσcompact
    exact hKσsubtype.image hliftKcontinuous
  have hmAmbientKσ : mAmbient Kσ < (∞ : ℝ≥0∞) := by
    change (Measure.map Subtype.val m₀) Kσ < (∞ : ℝ≥0∞)
    have hval : Measurable
        (Subtype.val : {z : ℝ × GKEK.Phase d // z ∈ U} → ℝ × GKEK.Phase d) :=
      continuous_subtype_val.measurable
    rw [Measure.map_apply hval hKσclosed.measurableSet]
    exact hmLocal.lt_top_of_isCompact hpreimageKcompact
  have hm₁Kσ : m₁ Kσ < (∞ : ℝ≥0∞) := by
    change (mAmbient.withDensity (fun z => ENNReal.ofReal (η z.1))) Kσ < (∞ : ℝ≥0∞)
    rw [withDensity_apply _ hKσclosed.measurableSet]
    calc
      ∫⁻ z in Kσ, ENNReal.ofReal (η z.1) ∂mAmbient ≤
          ∫⁻ z in Kσ, (1 : ℝ≥0∞) ∂mAmbient := by
        apply setLIntegral_mono' hKσclosed.measurableSet
        intro z hz
        calc
          ENNReal.ofReal (η z.1) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (hηrange z.1).2
          _ = 1 := by norm_num
      _ = mAmbient Kσ := by simp
      _ < (∞ : ℝ≥0∞) := hmAmbientKσ
  have hm₁Kσcompl : m₁ Kσᶜ = 0 := by
    apply le_antisymm
    · calc
        m₁ Kσᶜ ≤ m₁ m₁.supportᶜ := measure_mono (Set.compl_subset_compl.mpr hm₁support)
        _ = 0 := by simp
    · exact bot_le
  have hm₁finite : IsFiniteMeasure m₁ := by
    refine ⟨?_⟩
    calc
      m₁ Set.univ = m₁ Kσ := (measure_of_measure_compl_eq_zero hm₁Kσcompl).symm
      _ < (∞ : ℝ≥0∞) := hm₁Kσ
  have hderivcont : Continuous (deriv η) :=
    hηsmooth.continuous_deriv (n := (∞ : ℕ∞ω)) (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderivcont.continuousOn
  let Cη := max M 1
  have hCηnonneg : 0 ≤ Cη := by positivity
  have hderivbound : ∀ t, ‖deriv η t‖ ≤ Cη := by
    intro t
    by_cases hleft : t < -2 * σ
    · have hev : η =ᶠ[𝓝 t] (fun _ : ℝ => (1 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hleft] with u hu
        exact hηone u hu.le
      have hd := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
      have hz : deriv η t = 0 := by simpa using hd.deriv
      simp [Cη, hz]
    · by_cases hright : -σ < t
      · simp [hηderivzero t hright, Cη]
      · have ht : t ∈ Set.Icc (-2 * σ) (-σ) := by
          constructor
          · linarith
          · exact le_of_not_gt hright
        exact (hM t ht).trans (le_max_left _ _)
  let densityReal₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    -deriv η z.1 * if z ∈ U then g z else 0
  have hdensityReal₂_integrable : Integrable densityReal₂ volume := by
    have hprod : IntegrableOn (fun z => -deriv η z.1 * g z) U volume := by
      refine hgInt.bdd_mul (c := Cη) ?_ ?_
      · exact (hderivcont.neg.comp continuous_fst).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self
      · filter_upwards with z
        simpa using hderivbound z.1
    have hglobal := hprod.integrable_indicator hUopen.measurableSet
    have heq : densityReal₂ = U.indicator (fun z => -deriv η z.1 * g z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [densityReal₂, hz]
    rw [heq]
    exact hglobal
  have hdensity₂_integral_finite :
      ∫⁻ z, density₂ z ∂volume < (∞ : ℝ≥0∞) := by
    calc
      ∫⁻ z, density₂ z ∂volume ≤ ∫⁻ z, ‖densityReal₂ z‖ₑ ∂volume := by
        apply lintegral_mono
        intro z
        exact Real.ofReal_le_eNorm (densityReal₂ z)
      _ < (∞ : ℝ≥0∞) := hdensityReal₂_integrable.hasFiniteIntegral
  have hm₂finite : IsFiniteMeasure m₂ := by
    change IsFiniteMeasure (volume.withDensity density₂)
    exact isFiniteMeasure_withDensity (ne_of_lt hdensity₂_integral_finite)
  have hmσfinite : IsFiniteMeasure mσ := by
    letI instKrLemTaperM₁Finite : IsFiniteMeasure m₁ := hm₁finite
    letI instKrLemTaperM₂Finite : IsFiniteMeasure m₂ := hm₂finite
    change IsFiniteMeasure (m₁ + m₂)
    infer_instance
  have hηAEM : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d => η z.1)
      (volume.restrict U) :=
    (hηsmooth.continuous.comp continuous_fst).aestronglyMeasurable
  have hηbound : ∀ᵐ z ∂volume.restrict U, ‖η z.1‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hηrange z.1).1], (hηrange z.1).2⟩
  have hgσonU : IntegrableOn (fun z => η z.1 * g z) U volume :=
    hgInt.bdd_mul hηAEM hηbound
  have hF₁σonU : IntegrableOn (fun z => η z.1 • F₁ z) U volume :=
    hF₁Int.bdd_smul 1 hηAEM hηbound
  have hF₂σonU : IntegrableOn (fun z => η z.1 * F₂ z) U volume :=
    hF₂Int.bdd_mul hηAEM hηbound
  have hgσintegrable : Integrable gσ volume := by
    have hglobal := hgσonU.integrable_indicator hUopen.measurableSet
    have heq : gσ = U.indicator (fun z => η z.1 * g z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [gσ, hz]
    rw [heq]
    exact hglobal
  have hF₁σintegrable : Integrable F₁σ volume := by
    have hglobal := hF₁σonU.integrable_indicator hUopen.measurableSet
    have heq : F₁σ = U.indicator (fun z => η z.1 • F₁ z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F₁σ, hz]
    rw [heq]
    exact hglobal
  have hF₂σintegrable : Integrable F₂σ volume := by
    have hglobal := hF₂σonU.integrable_indicator hUopen.measurableSet
    have heq : F₂σ = U.indicator (fun z => η z.1 * F₂ z) := by
      funext z
      by_cases hz : z ∈ U <;> simp [F₂σ, hz]
    rw [heq]
    exact hglobal
  have support_tsupport_subset {f : ℝ × GKEK.Phase d → ℝ}
      (h : Function.support f ⊆ Kσ) : tsupport f ⊆ Kσ := by
    change closure (Function.support f) ⊆ Kσ
    exact closure_minimal h hKσclosed
  have support_tsupport_subset_vec {f : ℝ × GKEK.Phase d → GKEK.Pos d}
      (h : Function.support f ⊆ Kσ) : tsupport f ⊆ Kσ := by
    change closure (Function.support f) ⊆ Kσ
    exact closure_minimal h hKσclosed
  have hgσsupport : Function.support gσ ⊆ Kσ := by
    intro z hz
    change gσ z ≠ 0 at hz
    by_cases hzU : z ∈ U
    · have hprod : η z.1 * g z ≠ 0 := by
        simpa only [gσ, hzU, ite_true] using hz
      have hgt : z ∈ tsupport g := by
        change z ∈ closure (Function.support g)
        exact subset_closure (by simpa [Function.support] using (mul_ne_zero_iff.mp hprod).2)
      have hzK := hgK hgt
      have htime := (hKmargin hzK).1
      have hηt := hηtime z.1 (mul_ne_zero_iff.mp hprod).1
      exact ⟨hzK, hηt⟩
    · simp [gσ, hzU] at hz
  have hF₁σsupport : Function.support F₁σ ⊆ Kσ := by
    intro z hz
    change F₁σ z ≠ 0 at hz
    by_cases hzU : z ∈ U
    · have hscaled : η z.1 • F₁ z ≠ 0 := by
        simpa only [F₁σ, hzU, ite_true] using hz
      have hF₁t : z ∈ tsupport F₁ := by
        change z ∈ closure (Function.support F₁)
        exact subset_closure (by simpa [Function.support] using right_ne_zero_of_smul hscaled)
      have hzK := hF₁K hF₁t
      have htime := (hKmargin hzK).1
      have hηt := hηtime z.1 (by
        intro hηzero
        exact hscaled (by rw [hηzero, zero_smul]))
      exact ⟨hzK, hηt⟩
    · simp [F₁σ, hzU] at hz
  have hF₂σsupport : Function.support F₂σ ⊆ Kσ := by
    intro z hz
    change F₂σ z ≠ 0 at hz
    by_cases hzU : z ∈ U
    · have hprod : η z.1 * F₂ z ≠ 0 := by
        simpa only [F₂σ, hzU, ite_true] using hz
      have hF₂t : z ∈ tsupport F₂ := by
        change z ∈ closure (Function.support F₂)
        exact subset_closure (by simpa [Function.support] using (mul_ne_zero_iff.mp hprod).2)
      have hzK := hF₂K hF₂t
      have htime := (hKmargin hzK).1
      have hηt := hηtime z.1 (mul_ne_zero_iff.mp hprod).1
      exact ⟨hzK, hηt⟩
    · simp [F₂σ, hzU] at hz
  have htsg : tsupport gσ ⊆ Kσ := support_tsupport_subset hgσsupport
  have htsF₁ : tsupport F₁σ ⊆ Kσ := support_tsupport_subset_vec hF₁σsupport
  have htsF₂ : tsupport F₂σ ⊆ Kσ := support_tsupport_subset hF₂σsupport
  have hgσcompact : HasCompactSupport gσ := by
    change IsCompact (closure (Function.support gσ))
    exact hKσcompact.of_isClosed_subset isClosed_closure (by
      exact htsg)
  have hF₁σcompact : HasCompactSupport F₁σ := by
    change IsCompact (closure (Function.support F₁σ))
    exact hKσcompact.of_isClosed_subset isClosed_closure (by
      exact htsF₁)
  have hF₂σcompact : HasCompactSupport F₂σ := by
    change IsCompact (closure (Function.support F₂σ))
    exact hKσcompact.of_isClosed_subset isClosed_closure (by
      exact htsF₂)
  have htsgTime : tsupport gσ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    obtain ⟨hzK, hzt⟩ := htsg hz
    exact ⟨le_of_lt (hKmargin hzK).1, hzt⟩
  have htsF₁Time : tsupport F₁σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    obtain ⟨hzK, hzt⟩ := htsF₁ hz
    exact ⟨le_of_lt (hKmargin hzK).1, hzt⟩
  have htsF₂Time : tsupport F₂σ ⊆ {z | -s ^ 2 ≤ z.1 ∧ z.1 ≤ -σ} := by
    intro z hz
    obtain ⟨hzK, hzt⟩ := htsF₂ hz
    exact ⟨le_of_lt (hKmargin hzK).1, hzt⟩
  refine ⟨hKσcompact, hKσU, htsg, htsF₁, htsF₂, hmσsupport, hgσcompact, hF₁σcompact,
    hF₂σcompact, htsgTime, htsF₁Time, htsF₂Time, hmσTime, hmσfinite, hmσcompact,
    hgσintegrable, hF₁σintegrable, hF₂σintegrable, ?_⟩
  intro φ hφ
  have htransportCont : Continuous (GKEK.kineticTransport φ) :=
    taperKineticTransportContinuous φ hφ.1
  have hlapCont : Continuous (GKEK.lapP φ) := (taperLapPSmooth φ hφ.1).continuous
  have hleftCont : Continuous
      (fun z => -GKEK.kineticTransport φ z - GKEK.lapP φ z) :=
    htransportCont.neg.sub hlapCont
  have hφCont : Continuous φ := hφ.1.continuous
  have hφBound : ∃ C, ∀ z ∈ Kσ, ‖φ z‖ ≤ C :=
    hKσcompact.exists_bound_of_continuousOn hφCont.continuousOn
  have hgσOnK : IntegrableOn gσ Kσ volume := by
    change Integrable gσ (volume.restrict Kσ)
    exact hgσintegrable.mono_measure Measure.restrict_le_self
  have hF₂σOnK : IntegrableOn F₂σ Kσ volume := by
    change Integrable F₂σ (volume.restrict Kσ)
    exact hF₂σintegrable.mono_measure Measure.restrict_le_self
  have hleftOn : IntegrableOn
      (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z)) Kσ volume := by
    exact hgσOnK.mul_continuousOn hleftCont.continuousOn hKσcompact
  have hF₂On : IntegrableOn (fun z => F₂σ z * φ z) Kσ volume := by
    exact hF₂σOnK.mul_continuousOn hφCont.continuousOn hKσcompact
  have hzeroOutside {f : ℝ × GKEK.Phase d → ℝ}
      (hOn : IntegrableOn f Kσ volume) (hzero : ∀ z ∉ Kσ, f z = 0) :
      Integrable f volume := by
    have hglobal := hOn.integrable_indicator hKσclosed.measurableSet
    have heq : f = Kσ.indicator f := by
      funext z
      by_cases hz : z ∈ Kσ
      · simp [hz]
      · simp [hz, hzero z hz]
    rw [heq]
    exact hglobal
  have hgPairing : Integrable
      (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z)) volume :=
    hzeroOutside hleftOn (by
      intro z hz
      have hz0 : gσ z = 0 := by
        by_contra hne
        have hzsupport : z ∈ Function.support gσ := by
          simpa [Function.support] using hne
        exact hz (htsg ((subset_tsupport (f := gσ)) hzsupport))
      simp [hz0])
  have hF₂Pairing : Integrable (fun z => F₂σ z * φ z) volume :=
    hzeroOutside hF₂On (by
      intro z hz
      have hz0 : F₂σ z = 0 := by
        by_contra hne
        have hzsupport : z ∈ Function.support F₂σ := by
          simpa [Function.support] using hne
        exact hz (htsF₂ ((subset_tsupport (f := F₂σ)) hzsupport))
      simp [hz0])
  have hF₁coordPairing (i : Fin d) :
      IntegrableOn (fun z => F₁σ z i * GKEK.gradP φ z i) Kσ volume := by
    have hcoord : Integrable (fun z => F₁σ z i) volume :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hF₁σintegrable
    have hcoordOn : IntegrableOn (fun z => F₁σ z i) Kσ volume :=
      hcoord.mono_measure Measure.restrict_le_self
    have hgradCont : ContinuousOn (fun z => GKEK.gradP φ z i) Kσ :=
      (taperMomentumPartialSmooth φ hφ.1 i).continuous.continuousOn.congr
        (fun z _ => (taperMomentumPartialEqGradP φ i z).symm)
    obtain ⟨C, hC⟩ := hKσcompact.exists_bound_of_continuousOn hgradCont
    have hgradAEM : AEStronglyMeasurable
        (fun z => GKEK.gradP φ z i) (volume.restrict Kσ) :=
      hgradCont.aestronglyMeasurable hKσclosed.measurableSet
    have hgradBound : ∀ᵐ z ∂volume.restrict Kσ,
        ‖GKEK.gradP φ z i‖ ≤ C :=
      ae_restrict_of_forall_mem hKσclosed.measurableSet hC
    have hrev : Integrable (fun z => GKEK.gradP φ z i * F₁σ z i)
        (volume.restrict Kσ) := hcoordOn.bdd_mul hgradAEM hgradBound
    change Integrable (fun z => F₁σ z i * GKEK.gradP φ z i)
      (volume.restrict Kσ)
    exact hrev.congr (Filter.Eventually.of_forall fun z => by ring)
  have hF₁On : IntegrableOn
      (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) Kσ volume := by
    have hsum : IntegrableOn
        (fun z => ∑ i : Fin d, F₁σ z i * GKEK.gradP φ z i) Kσ volume := by
      change Integrable
        (fun z => ∑ i : Fin d, F₁σ z i * GKEK.gradP φ z i) (volume.restrict Kσ)
      simpa using (integrable_finsetSum Finset.univ
        (fun i hi => hF₁coordPairing i))
    have heq : (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) =
        fun z => ∑ i : Fin d, F₁σ z i * GKEK.gradP φ z i := by
      funext z
      simp [PiLp.inner_apply, mul_comm]
    rw [heq]
    exact hsum
  have hF₁Pairing : Integrable
      (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) volume :=
    hzeroOutside hF₁On (by
      intro z hz
      have hz0 : F₁σ z = 0 := by
        by_contra hne
        have hzsupport : z ∈ Function.support F₁σ := by
          simpa [Function.support] using hne
        exact hz (htsF₁ ((subset_tsupport (f := F₁σ)) hzsupport))
      simp [hz0])
  letI instKrLemTaperPairingFinite : IsFiniteMeasure mσ := hmσfinite
  have hconst : Integrable (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) mσ := integrable_const 1
  obtain ⟨Cφ₀, hCφ₀⟩ := hφBound
  let Cφ := max Cφ₀ 0
  have hCφnonneg : 0 ≤ Cφ := le_max_right _ _
  have hCφ : ∀ z ∈ Kσ, ‖φ z‖ ≤ Cφ := by
    intro z hz
    exact (hCφ₀ z hz).trans (le_max_left _ _)
  have hφClipAEM : AEStronglyMeasurable (Kσ.indicator φ) mσ :=
    (hφCont.measurable.indicator hKσclosed.measurableSet).aestronglyMeasurable
  have hφClipBound : ∀ᵐ z ∂mσ, ‖Kσ.indicator φ z‖ ≤ Cφ := by
    filter_upwards with z
    by_cases hz : z ∈ Kσ
    · simpa [hz] using hCφ z hz
    · simpa [hz] using hCφnonneg
  have hφClip : Integrable (Kσ.indicator φ) mσ := by
    simpa using hconst.bdd_mul hφClipAEM hφClipBound
  have hmσKcompl : mσ Kσᶜ = 0 := by
    apply le_antisymm
    · calc
        mσ Kσᶜ ≤ mσ mσ.supportᶜ :=
          measure_mono (Set.compl_subset_compl.mpr hmσsupport)
        _ = 0 := by simp
    · exact bot_le
  have hφClipEq : Kσ.indicator φ =ᵐ[mσ] φ := by
    apply ae_iff.mpr
    apply measure_mono_null ?_ hmσKcompl
    intro z hz
    change z ∈ {z | Kσ.indicator φ z ≠ φ z} at hz
    by_contra hzK
    apply hz
    have hzmem : z ∈ Kσ := by simpa using hzK
    simp [hzmem]
  have hφmσ : Integrable φ mσ := hφClip.congr hφClipEq
  refine ⟨hgPairing, hF₁Pairing, hF₂Pairing, hφmσ, ?_⟩
  let θ₀ : ℝ × GKEK.Phase d → ℝ := fun z => η z.1 * φ z
  obtain ⟨χ, hχsmooth, hχcompact, hχsupport, V, hVopen, hKV, hχone⟩ :=
    taperSmoothCutoff Kσ U hKσcompact hUopen hKσU
  let ψ : ℝ × GKEK.Phase d → ℝ := fun z => χ z * θ₀ z
  have hθ₀smooth : ContDiff ℝ ∞ θ₀ := by
    dsimp [θ₀]
    exact (hηsmooth.comp contDiff_fst).mul hφ.1
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    dsimp [ψ]
    exact hχsmooth.mul hθ₀smooth
  have hψcompact : HasCompactSupport ψ := by
    dsimp [ψ]
    exact hχcompact.mul_right
  have hψtimeSupport : tsupport ψ ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ} := by
    change closure (Function.support ψ) ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ -σ}
    apply closure_minimal ?_ (isClosed_le continuous_fst continuous_const)
    intro z hz
    have hηne : η z.1 ≠ 0 := by
      intro hηz
      apply Function.mem_support.mp hz
      simp [ψ, θ₀, hηz]
    exact hηtime z.1 hηne
  have hψsupportU : tsupport ψ ⊆ U := by
    change tsupport (fun z => χ z * θ₀ z) ⊆ U
    exact tsupport_mul_subset_left.trans hχsupport
  have hψsupport : tsupport ψ ⊆ U ∩ {z : ℝ × GKEK.Phase d | z.1 < 0} := by
    intro z hz
    refine ⟨hψsupportU hz, ?_⟩
    exact lt_of_le_of_lt (hψtimeSupport hz) (neg_lt_zero.mpr hσ)
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψsmooth, hψcompact⟩
  have hψlocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      ψ =ᶠ[𝓝 z] θ₀ := by
    by_cases hzt : z.1 ≤ -σ
    · have hzKσ : z ∈ Kσ := ⟨hzK, hzt⟩
      have hzV : z ∈ V := hKV hzKσ
      filter_upwards [hVopen.mem_nhds hzV] with y hy
      simp [ψ, hχone y hy]
    · have hzt : -σ < z.1 := lt_of_not_ge hzt
      have hN : {y : ℝ × GKEK.Phase d | -σ < y.1} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hzt
      filter_upwards [hN] with y hy
      have hηy : η y.1 = 0 := hηzero y.1 (le_of_lt hy)
      simp [ψ, θ₀, hηy]
  have hψpoint (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) : ψ z = θ₀ z :=
    (hψlocal z hzK).self_of_nhds
  have htimeSliceMap (z : ℝ × GKEK.Phase d) :
      Filter.Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := by
    have hmap : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
    exact hmap.continuousAt.tendsto
  have hqSliceMap (z : ℝ × GKEK.Phase d) :
      Filter.Tendsto (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
    have hmapPhase : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change Continuous (fun q => WithLp.toLp 2 (q, z.2.p))
      exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
    have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    have hcenter : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by rw [hphase]
    rw [← hcenter]
    exact (continuous_const.prodMk hmapPhase).continuousAt.tendsto
  have hpSliceMap (z : ℝ × GKEK.Phase d) :
      Filter.Tendsto (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
    have hmapPhase : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change Continuous (fun p => WithLp.toLp 2 (z.2.q, p))
      exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_id)
    have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    have hcenter : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z := by rw [hphase]
    rw [← hcenter]
    exact (continuous_const.prodMk hmapPhase).continuousAt.tendsto
  have hdTlocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      GKEK.dT ψ z = GKEK.dT θ₀ z := by
    have hslice := (hψlocal z hzK).comp_tendsto (htimeSliceMap z)
    change deriv (fun t : ℝ => ψ (t, z.2)) z.1 =
      deriv (fun t : ℝ => θ₀ (t, z.2)) z.1
    exact hslice.deriv_eq
  have hgradQlocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      GKEK.gradQ ψ z = GKEK.gradQ θ₀ z := by
    have hslice := (hψlocal z hzK).comp_tendsto (hqSliceMap z)
    change gradient (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q =
      gradient (fun q : GKEK.Pos d => θ₀ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    exact hslice.gradient_eq
  have hgradPlocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      GKEK.gradP ψ z = GKEK.gradP θ₀ z := by
    have hslice := (hψlocal z hzK).comp_tendsto (hpSliceMap z)
    change gradient (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      gradient (fun p : GKEK.Pos d => θ₀ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
    exact hslice.gradient_eq
  have hlapLocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      GKEK.lapP ψ z = GKEK.lapP θ₀ z := by
    have hslice := (hψlocal z hzK).comp_tendsto (hpSliceMap z)
    change Δ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      Δ (fun p : GKEK.Pos d => θ₀ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
    exact (InnerProductSpace.laplacian_congr_nhds hslice).eq_of_nhds
  have hkineticLocal (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      GKEK.kineticTransport ψ z = GKEK.kineticTransport θ₀ z := by
    simp [GKEK.kineticTransport, hdTlocal z hzK, hgradQlocal z hzK]
  have hdTθ₀ (z : ℝ × GKEK.Phase d) :
      GKEK.dT θ₀ z = deriv η z.1 * φ z + η z.1 * GKEK.dT φ z := by
    let f : ℝ → ℝ := fun t => φ (t, z.2)
    have hf : ContDiff ℝ ∞ f := hφ.1.comp (contDiff_id.prodMk contDiff_const)
    change deriv (η * f) z.1 = _
    rw [deriv_mul (hηsmooth.differentiable (by norm_num) z.1)
      (hf.differentiable (by norm_num) z.1)]
    simp [f, GKEK.dT]
  have hgradQθ₀ (z : ℝ × GKEK.Phase d) :
      GKEK.gradQ θ₀ z = η z.1 • GKEK.gradQ φ z := by
    ext i
    change GKEK.gradQ θ₀ z i = η z.1 * GKEK.gradQ φ z i
    rw [← taperQPartialEqGradQ θ₀ i z]
    change fderiv ℝ (fun q : GKEK.Pos d =>
      η z.1 * φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q (EuclideanSpace.single i 1) = _
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    have hmap : ContDiff ℝ ∞
        (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) :=
      contDiff_const.prodMk hphase
    have hslice : DifferentiableAt ℝ
        (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q :=
      (hφ.1.comp hmap).differentiable (by norm_num) z.2.q
    rw [fderiv_const_mul hslice (η z.1)]
    simpa only [smul_apply, smul_eq_mul] using
      congrArg (fun x : ℝ => η z.1 * x) (taperQPartialEqGradQ φ i z)
  have hgradPθ₀ (z : ℝ × GKEK.Phase d) :
      GKEK.gradP θ₀ z = η z.1 • GKEK.gradP φ z := by
    ext i
    change GKEK.gradP θ₀ z i = η z.1 * GKEK.gradP φ z i
    rw [← taperMomentumPartialEqGradP θ₀ i z]
    change fderiv ℝ (fun p : GKEK.Pos d =>
      η z.1 * φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) = _
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmap : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    have hslice : DifferentiableAt ℝ
        (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p :=
      (hφ.1.comp hmap).differentiable (by norm_num) z.2.p
    rw [fderiv_const_mul hslice (η z.1)]
    simpa only [smul_apply, smul_eq_mul, GKEK.spacetimeMomentumPartial] using
      congrArg (fun x : ℝ => η z.1 * x) (taperMomentumPartialEqGradP φ i z)
  have hlapPθ₀ (z : ℝ × GKEK.Phase d) :
      GKEK.lapP θ₀ z = η z.1 * GKEK.lapP φ z := by
    let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
    have hf : ContDiff ℝ ∞ f := by
      exact hφ.1.comp (by
        have hphase : ContDiff ℝ ∞
            (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
          change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
          exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
        exact contDiff_const.prodMk hphase)
    have hf₂ : ContDiffAt ℝ 2 f z.2.p := hf.contDiffAt.of_le (by norm_num)
    have hmul : (fun p : GKEK.Pos d => η z.1 * f p) = η z.1 • f := by
      funext p
      simp [smul_eq_mul]
    change Δ (fun p : GKEK.Pos d => η z.1 * f p) z.2.p = _
    rw [hmul, InnerProductSpace.laplacian_smul (η z.1) hf₂]
    change η z.1 * Δ f z.2.p = η z.1 * GKEK.lapP φ z
    rfl
  have hkineticθ₀ (z : ℝ × GKEK.Phase d) :
      GKEK.kineticTransport θ₀ z =
        η z.1 * GKEK.kineticTransport φ z + deriv η z.1 * φ z := by
    simp [GKEK.kineticTransport, hdTθ₀ z, hgradQθ₀ z,
      inner_smul_right]
    ring
  have hgσOnKformula (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      gσ z = η z.1 * g z := by
    by_cases hzt : z.1 ≤ -σ
    · have hzU : z ∈ U := hKσU ⟨hzK, hzt⟩
      simp [gσ, hzU]
    · simp [gσ, hηzero z.1 (le_of_lt (lt_of_not_ge hzt))]
  have hF₁σOnKformula (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      F₁σ z = η z.1 • F₁ z := by
    by_cases hzt : z.1 ≤ -σ
    · have hzU : z ∈ U := hKσU ⟨hzK, hzt⟩
      simp [F₁σ, hzU]
    · simp [F₁σ, hηzero z.1 (le_of_lt (lt_of_not_ge hzt))]
  have hF₂σOnKformula (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      F₂σ z = η z.1 * F₂ z := by
    by_cases hzt : z.1 ≤ -σ
    · have hzU : z ∈ U := hKσU ⟨hzK, hzt⟩
      simp [F₂σ, hzU]
    · simp [F₂σ, hηzero z.1 (le_of_lt (lt_of_not_ge hzt))]
  have hdensityReal₂OnK (z : ℝ × GKEK.Phase d) (hzK : z ∈ K) :
      densityReal₂ z = -deriv η z.1 * g z := by
    by_cases hzt : z.1 ≤ -σ
    · have hzU : z ∈ U := hKσU ⟨hzK, hzt⟩
      simp [densityReal₂, hzU]
    · have ht : -σ < z.1 := lt_of_not_ge hzt
      simp [densityReal₂, hηderivzero z.1 ht]
  have hzeroRealFromTsupport {f : ℝ × GKEK.Phase d → ℝ}
      (hf : tsupport f ⊆ K) (z : ℝ × GKEK.Phase d) (hzK : z ∉ K) : f z = 0 := by
    by_contra hne
    exact hzK (hf (subset_tsupport f (Function.mem_support.mpr hne)))
  have hzeroVecFromTsupport {f : ℝ × GKEK.Phase d → GKEK.Pos d}
      (hf : tsupport f ⊆ K) (z : ℝ × GKEK.Phase d) (hzK : z ∉ K) : f z = 0 := by
    by_contra hne
    exact hzK (hf (subset_tsupport f (Function.mem_support.mpr hne)))
  have hleftPoint (z : ℝ × GKEK.Phase d) (_hzU : z ∈ U) :
      g z * (-GKEK.kineticTransport ψ z - GKEK.lapP ψ z) =
        gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) +
          densityReal₂ z * φ z := by
    by_cases hzK : z ∈ K
    · rw [hkineticLocal z hzK, hkineticθ₀ z, hlapLocal z hzK,
        hlapPθ₀ z, hgσOnKformula z hzK, hdensityReal₂OnK z hzK]
      ring
    · have hg0 := hzeroRealFromTsupport hgK z hzK
      simp [hg0, gσ, densityReal₂]
  have hgradPoint (z : ℝ × GKEK.Phase d) (_hzU : z ∈ U) :
      inner ℝ (F₁ z) (GKEK.gradP ψ z) =
        inner ℝ (F₁σ z) (GKEK.gradP φ z) := by
    by_cases hzK : z ∈ K
    · rw [hgradPlocal z hzK, hgradPθ₀ z, hF₁σOnKformula z hzK]
      simp [inner_smul_left, inner_smul_right]
    · have hF₁0 := hzeroVecFromTsupport hF₁K z hzK
      simp [hF₁0, F₁σ]
  have hF₂Point (z : ℝ × GKEK.Phase d) (_hzU : z ∈ U) :
      F₂ z * ψ z = F₂σ z * φ z := by
    by_cases hzK : z ∈ K
    · rw [hψpoint z hzK, hF₂σOnKformula z hzK]
      ring
    · have hF₂0 := hzeroRealFromTsupport hF₂K z hzK
      simp [hF₂0, F₂σ]
  have hsetIntegral (f f' : ℝ × GKEK.Phase d → ℝ)
      (heq : ∀ z ∈ U, f z = f' z) (hzero : ∀ z ∉ U, f' z = 0) :
      (∫ z in U, f z ∂volume) = ∫ z, f' z ∂volume := by
    calc
      (∫ z in U, f z ∂volume) = ∫ z, U.indicator f z ∂volume :=
        (integral_indicator hUopen.measurableSet).symm
      _ = ∫ z, f' z ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        by_cases hzU : z ∈ U
        · simp [hzU, heq z hzU]
        · simp [hzU, hzero z hzU]
  have hleftSet := hsetIntegral
    (fun z => g z * (-GKEK.kineticTransport ψ z - GKEK.lapP ψ z))
    (fun z => gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) +
      densityReal₂ z * φ z) hleftPoint (by intro z hz; simp [gσ, densityReal₂, hz])
  have hgradSet := hsetIntegral
    (fun z => inner ℝ (F₁ z) (GKEK.gradP ψ z))
    (fun z => inner ℝ (F₁σ z) (GKEK.gradP φ z)) hgradPoint (by
      intro z hz
      simp [F₁σ, hz])
  have hF₂Set := hsetIntegral (fun z => F₂ z * ψ z)
    (fun z => F₂σ z * φ z) hF₂Point (by intro z hz; simp [F₂σ, hz])
  have hψmAmbient :
      (∫ z, ψ z ∂mAmbient) = ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, ψ z.1 ∂m₀ := by
    change (∫ z, ψ z ∂Measure.map Subtype.val m₀) = _
    exact (MeasurableEmbedding.subtype_coe hUopen.measurableSet).integral_map ψ
  have hEqApplied := hEq ψ hψtest hψsupport
  have hEqGlobal :
      (∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) +
        densityReal₂ z * φ z ∂volume) =
        (-∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume) +
          ∫ z, F₂σ z * φ z ∂volume - ∫ z, ψ z ∂mAmbient := by
    calc
      _ = ∫ z in U, g z * (-GKEK.kineticTransport ψ z - GKEK.lapP ψ z) ∂volume :=
        hleftSet.symm
      _ = (-(∫ z in U, inner ℝ (F₁ z) (GKEK.gradP ψ z) ∂volume) +
          ∫ z in U, F₂ z * ψ z ∂volume) -
          ∫ z : {z : ℝ × GKEK.Phase d // z ∈ U}, ψ z.1 ∂m₀ := hEqApplied
      _ = _ := by rw [hgradSet, hF₂Set, ← hψmAmbient]
  have hmAmbientKcompl : mAmbient Kᶜ = 0 := by
    apply le_antisymm
    · calc
      mAmbient Kᶜ ≤ mAmbient mAmbient.supportᶜ :=
        measure_mono (Set.compl_subset_compl.mpr hmK)
      _ = 0 := by simp
    · positivity
  have hψEqθ₀ambient : ψ =ᵐ[mAmbient] θ₀ := by
    apply ae_iff.mpr
    apply measure_mono_null ?_ hmAmbientKcompl
    intro z hz
    change ψ z ≠ θ₀ z at hz
    by_contra hzK
    apply hz
    exact hψpoint z (by simpa using hzK)
  have hψmAmbientToM₁ :
      (∫ z, ψ z ∂mAmbient) = ∫ z, φ z ∂m₁ := by
    calc
      (∫ z, ψ z ∂mAmbient) = ∫ z, θ₀ z ∂mAmbient := integral_congr_ae hψEqθ₀ambient
      _ = ∫ z, φ z ∂m₁ := by
        symm
        change (∫ z, φ z ∂mAmbient.withDensity
          (fun z => ENNReal.ofReal (η z.1))) = _
        have hηdensityMeas : Measurable
            (fun z : ℝ × GKEK.Phase d => ENNReal.ofReal (η z.1)) :=
          ENNReal.measurable_ofReal.comp ((hηsmooth.continuous.comp continuous_fst).measurable)
        have hηdensityTop : ∀ᵐ z ∂mAmbient,
            ENNReal.ofReal (η z.1) < (⊤ : ℝ≥0∞) := by
          filter_upwards with z
          exact ENNReal.ofReal_lt_top
        rw [integral_withDensity_eq_integral_toReal_smul hηdensityMeas hηdensityTop]
        apply integral_congr_ae
        filter_upwards with z
        rw [ENNReal.toReal_ofReal (hηrange z.1).1]
        simp [θ₀, smul_eq_mul]
  have hKsubCyl : K ⊆ GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0) := by
    intro z hz
    have hmarg := hKmargin hz
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
      using hmarg
  have hrestrictMono : volume.restrict K ≤
      volume.restrict (GKEK.kineticCylinder s hs (0, GKEK.Phase.mk 0 0)) :=
    Measure.restrict_mono hKsubCyl le_rfl
  have hgnonnegK : ∀ᵐ z ∂volume.restrict K, 0 ≤ g z :=
    MeasureTheory.ae_mono hrestrictMono hgNonneg
  have hdensityReal₂nonnegK : ∀ᵐ z ∂volume.restrict K, 0 ≤ densityReal₂ z := by
    filter_upwards [hgnonnegK] with z hgz
    by_cases hzU : z ∈ U
    · simp only [densityReal₂, hzU]
      exact mul_nonneg (neg_nonneg.mpr (hηmono.deriv_nonpos (x := z.1))) hgz
    · simp [densityReal₂, hzU]
  have hdensityReal₂nonneg : ∀ᵐ z ∂volume, 0 ≤ densityReal₂ z := by
    have hOnK : ∀ᵐ z ∂volume, z ∈ K → 0 ≤ densityReal₂ z :=
      (ae_restrict_iff' hKcompact.measurableSet).mp hdensityReal₂nonnegK
    filter_upwards [hOnK] with z hz
    by_cases hzK : z ∈ K
    · exact hz hzK
    · have hgz := hzeroRealFromTsupport hgK z hzK
      simp [densityReal₂, hgz]
  have hdensity₂aem : AEMeasurable density₂ volume := by
    have hdeq : density₂ = fun z => ENNReal.ofReal (densityReal₂ z) := by
      funext z
      rfl
    rw [hdeq]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      hdensityReal₂_integrable.aestronglyMeasurable.aemeasurable
  have hdensity₂toReal : ∀ᵐ z ∂volume,
      (density₂ z).toReal = densityReal₂ z := by
    filter_upwards [hdensityReal₂nonneg] with z hz
    change (ENNReal.ofReal (densityReal₂ z)).toReal = densityReal₂ z
    rw [ENNReal.toReal_ofReal hz]
  have hF₂m₂ : (∫ z, φ z ∂m₂) = ∫ z, densityReal₂ z * φ z ∂volume := by
    change (∫ z, φ z ∂volume.withDensity density₂) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀ hdensity₂aem
      (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [hdensity₂toReal] with z hz
    rw [hz]
    simp [smul_eq_mul]
  obtain ⟨Cφglobal, hCφglobal⟩ := hφCont.bounded_above_of_compact_support hφ.2
  have hD₂φInt' : Integrable (fun z => φ z * densityReal₂ z) volume :=
    hdensityReal₂_integrable.bdd_mul hφCont.aestronglyMeasurable
      (ae_of_all volume (fun z => hCφglobal z))
  have hD₂φInt : Integrable (fun z => densityReal₂ z * φ z) volume :=
    hD₂φInt'.congr (Filter.Eventually.of_forall fun z => by ring)
  have hm₁leσ : m₁ ≤ mσ := by dsimp [mσ]; exact Measure.le_add_right le_rfl
  have hm₂leσ : m₂ ≤ mσ := by dsimp [mσ]; exact Measure.le_add_left le_rfl
  have hφm₁ : Integrable φ m₁ := hφmσ.mono_measure hm₁leσ
  have hφm₂ : Integrable φ m₂ := hφmσ.mono_measure hm₂leσ
  have hφmσadd :
      (∫ z, φ z ∂mσ) = (∫ z, φ z ∂m₁) + ∫ z, φ z ∂m₂ := by
    dsimp [mσ]
    exact integral_add_measure hφm₁ hφm₂
  have hEqSplit := hEqGlobal
  rw [hψmAmbientToM₁, integral_add hgPairing hD₂φInt] at hEqSplit
  calc
    (∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume) =
        ((∫ z, gσ z * (-GKEK.kineticTransport φ z - GKEK.lapP φ z) ∂volume) +
          ∫ z, densityReal₂ z * φ z ∂volume) -
          ∫ z, densityReal₂ z * φ z ∂volume := by ring
    _ = ((-∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume) +
        ∫ z, F₂σ z * φ z ∂volume - ∫ z, φ z ∂m₁) -
          ∫ z, densityReal₂ z * φ z ∂volume := by rw [hEqSplit]
    _ = ((-∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume) +
        ∫ z, F₂σ z * φ z ∂volume) -
          ((∫ z, φ z ∂m₁) + ∫ z, φ z ∂m₂) := by rw [hF₂m₂]; ring
    _ = ((-∫ z, inner ℝ (F₁σ z) (GKEK.gradP φ z) ∂volume) +
        ∫ z, F₂σ z * φ z ∂volume) - ∫ z, φ z ∂mσ := by rw [hφmσadd]

end GKEK.Internal.Regularity

end
