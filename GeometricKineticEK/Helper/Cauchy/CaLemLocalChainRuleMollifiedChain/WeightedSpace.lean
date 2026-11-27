/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.SpatialChain
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.WeightedSpatialAdjoint
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity
import TauCeti.Analysis.Calculus.Gradient

/-!
# Spacetime weighted spatial chain rule for mollified functions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian ENNReal NNReal

namespace GKEK.Internal.Cauchy

private def localChainWeightedSpaceQDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (EuclideanSpace.single i 1) 0

private def localChainWeightedSpacePDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem localChainWeightedSpaceFDerivPhaseQSlice {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (q : Pos d) :
    fderiv ℝ g x (Phase.mk q 0) =
      fderiv ℝ (fun y : Pos d => g (Phase.mk y x.p)) x.q q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iQ : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  have hiQ (y : Pos d) : iQ y = Phase.mk y 0 := by simp [iQ, e, Phase.mk]
  let Q : Pos d → Phase d := fun y => Phase.mk y x.p
  have hQeq : Q = fun y => iQ y + Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hQ : HasFDerivAt Q iQ x.q := by
    rw [hQeq]
    exact iQ.hasFDerivAt.add_const (Phase.mk 0 x.p)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.q hQ
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [Q, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem localChainWeightedSpaceFDerivPhasePSlice {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (p : Pos d) :
    fderiv ℝ g x (Phase.mk 0 p) =
      fderiv ℝ (fun y : Pos d => g (Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iP : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hiP (y : Pos d) : iP y = Phase.mk 0 y := by simp [iP, e, Phase.mk]
  let P : Pos d → Phase d := fun y => Phase.mk x.q y
  have hPeq : P = fun y => iP y + Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (Phase.mk x.q 0)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hg' : DifferentiableAt ℝ g x :=
    (hg.differentiable (by norm_num)).differentiableAt
  have hcomp := hg'.hasFDerivAt.comp x.p hP
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem localChainWeightedSpaceGradQCoord {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (i : Fin d) :
    GKEK.gradQ (fun z => g z.2) (0,x) i =
      fderiv ℝ g x (localChainWeightedSpaceQDirection i) := by
  let qf : Pos d → ℝ := fun q => g (Phase.mk q x.p)
  have hcoord : (gradient qf x.q) i = fderiv ℝ qf x.q (EuclideanSpace.single i 1) := by
    calc
      (gradient qf x.q) i = inner ℝ (EuclideanSpace.single i 1) (gradient qf x.q) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = inner ℝ (gradient qf x.q) (EuclideanSpace.single i 1) := real_inner_comm _ _
      _ = fderiv ℝ qf x.q (EuclideanSpace.single i 1) := inner_gradient_left
  change (gradient qf x.q) i = _
  rw [hcoord, (localChainWeightedSpaceFDerivPhaseQSlice g hg x
    (EuclideanSpace.single i 1)).symm]
  rfl

private theorem localChainWeightedSpaceGradPCoord {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) (x : Phase d) (i : Fin d) :
    GKEK.gradP (fun z => g z.2) (0,x) i =
      fderiv ℝ g x (localChainWeightedSpacePDirection i) := by
  let pf : Pos d → ℝ := fun p => g (Phase.mk x.q p)
  have hcoord : (gradient pf x.p) i = fderiv ℝ pf x.p (EuclideanSpace.single i 1) := by
    calc
      (gradient pf x.p) i = inner ℝ (EuclideanSpace.single i 1) (gradient pf x.p) := by
        rw [EuclideanSpace.inner_single_left]
        simp
      _ = inner ℝ (gradient pf x.p) (EuclideanSpace.single i 1) := real_inner_comm _ _
      _ = fderiv ℝ pf x.p (EuclideanSpace.single i 1) := inner_gradient_left
  change (gradient pf x.p) i = _
  rw [hcoord, (localChainWeightedSpaceFDerivPhasePSlice g hg x
    (EuclideanSpace.single i 1)).symm]
  rfl

private def localChainWeightedSpaceMomentumInclusion {d : ℕ} :
    Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

private theorem localChainWeightedSpaceMomentumInclusionApply {d : ℕ} (p : Pos d) :
    localChainWeightedSpaceMomentumInclusion p = Phase.mk 0 p := by
  simp [localChainWeightedSpaceMomentumInclusion, Phase.mk]

private theorem localChainWeightedSpaceLapPTrace {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (x : Phase d) :
    GKEK.lapP (fun z => g z.2) (0,x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i] := by
  classical
  let s := localChainWeightedSpaceMomentumInclusion (d := d)
  let c : Phase d := Phase.mk x.q 0
  let gc : Phase d → ℝ := fun z => g (c + z)
  let slice : Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hg.comp (by fun_prop)
  have hslice : (fun p : Pos d => g (Phase.mk x.q p)) = slice := by
    funext p
    change g (Phase.mk x.q p) = g (c + s p)
    congr 1
    simp [c, s, localChainWeightedSpaceMomentumInclusionApply, Phase.mk, ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i, (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [Phase.mk, localChainWeightedSpaceMomentumInclusionApply, c, s]
  rw [← WithLp.toLp_add]
  rw [← WithLp.toLp_ofLp 2 x]
  congr 1
  apply Prod.ext <;> simp [Phase.q, Phase.p]

private theorem localChainWeightedSpaceSpatialJetsContinuous {d : ℕ}
    (v : ℝ × Phase d → ℝ) (hv : ∀ t, ContDiff ℝ 2 (fun x => v (t, x)))
    (hJets : ∀ k : ℕ, k ≤ 2 →
      Continuous (fun z : ℝ × Phase d =>
        iteratedFDeriv ℝ k (fun y : Phase d => v (z.1,y)) z.2)) :
    Continuous (GKEK.gradQ v) ∧ Continuous (GKEK.gradP v) ∧ Continuous (GKEK.lapP v) := by
  have hqCoord (i : Fin d) : Continuous (fun z => GKEK.gradQ v z i) := by
    have heq : (fun z => GKEK.gradQ v z i) =
        fun z => iteratedFDeriv ℝ 1 (fun y : Phase d => v (z.1,y)) z.2
          (fun _ : Fin 1 => localChainWeightedSpaceQDirection i) := by
      funext z
      change GKEK.gradQ (fun y => v (z.1,y.2)) (0,z.2) i = _
      rw [localChainWeightedSpaceGradQCoord (fun x => v (z.1,x))
        ((hv z.1).of_le (by norm_num)) z.2 i]
      exact (iteratedFDeriv_one_apply (fun _ : Fin 1 =>
        localChainWeightedSpaceQDirection i)).symm
    rw [heq]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Phase d) ℝ
      (fun _ : Fin 1 => localChainWeightedSpaceQDirection i)).continuous).comp
        (hJets 1 (by norm_num))
  have hpCoord (i : Fin d) : Continuous (fun z => GKEK.gradP v z i) := by
    have heq : (fun z => GKEK.gradP v z i) =
        fun z => iteratedFDeriv ℝ 1 (fun y : Phase d => v (z.1,y)) z.2
          (fun _ : Fin 1 => localChainWeightedSpacePDirection i) := by
      funext z
      change GKEK.gradP (fun y => v (z.1,y.2)) (0,z.2) i = _
      rw [localChainWeightedSpaceGradPCoord (fun x => v (z.1,x))
        ((hv z.1).of_le (by norm_num)) z.2 i]
      exact (iteratedFDeriv_one_apply (fun _ : Fin 1 =>
        localChainWeightedSpacePDirection i)).symm
    rw [heq]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Phase d) ℝ
      (fun _ : Fin 1 => localChainWeightedSpacePDirection i)).continuous).comp
        (hJets 1 (by norm_num))
  have hqPi : Continuous (fun z => fun i : Fin d => GKEK.gradQ v z i) :=
    continuous_pi hqCoord
  have hpPi : Continuous (fun z => fun i : Fin d => GKEK.gradP v z i) :=
    continuous_pi hpCoord
  have hqToLp : (fun z => GKEK.gradQ v z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradQ v z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  have hpToLp : (fun z => GKEK.gradP v z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => GKEK.gradP v z i) := by
    funext z
    apply WithLp.ofLp_injective
    rfl
  have hLapCoord (i : Fin d) : Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
        ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i]) := by
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ
      ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i]).continuous).comp
        (hJets 2 (by norm_num))
  have hLap : Continuous (fun z : ℝ × Phase d => ∑ i : Fin d,
      iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
        ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i]) := by
    classical
    have hsum (s : Finset (Fin d)) : Continuous (fun z : ℝ × Phase d =>
        ∑ i ∈ s, iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
          ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i]) := by
      induction s using Finset.induction_on with
      | empty => exact continuous_const
      | @insert a s has ih =>
          have hsumEq : (fun z : ℝ × Phase d =>
              ∑ i ∈ insert a s, iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
                ![localChainWeightedSpacePDirection i,
                  localChainWeightedSpacePDirection i]) =
              (fun z => iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
                ![localChainWeightedSpacePDirection a,
                  localChainWeightedSpacePDirection a]) +
              fun z => ∑ i ∈ s, iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
                ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i] := by
            funext z
            rw [Finset.sum_insert has]
            rfl
          rw [hsumEq]
          exact (hLapCoord a).add ih
    simpa using hsum Finset.univ
  have hLapEq : (GKEK.lapP v) = fun z => ∑ i : Fin d,
      iteratedFDeriv ℝ 2 (fun y : Phase d => v (z.1,y)) z.2
        ![localChainWeightedSpacePDirection i, localChainWeightedSpacePDirection i] := by
    funext z
    exact localChainWeightedSpaceLapPTrace (fun x => v (z.1,x))
      ((hv z.1).of_le (by norm_num)) z.2
  constructor
  · change Continuous (fun z => GKEK.gradQ v z)
    rw [hqToLp]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hqPi
  constructor
  · change Continuous (fun z => GKEK.gradP v z)
    rw [hpToLp]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpPi
  · rw [hLapEq]
    exact hLap

-- This parameter-jet continuity argument follows the standard translated-linear-map
-- calculation for parameterized derivatives (see `KernelJets.lean`, same source area).
private theorem localChainWeightedSpaceParamIteratedFDerivContinuous {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A × E → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Continuous (fun z : A × E =>
      iteratedFDeriv ℝ k (fun x : E => F (z.1, x)) z.2) := by
  let inc : E →L[ℝ] A × E := ContinuousLinearMap.inr ℝ A E
  have hder : Continuous (fun z : A × E => iteratedFDeriv ℝ k F z) :=
    hF.continuous_iteratedFDeriv (by simp)
  have hcomp : Continuous (fun z : A × E =>
      (iteratedFDeriv ℝ k F z).compContinuousLinearMap (fun _ => inc)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => inc)).continuous.comp hder
  have heq (z : A × E) :
      iteratedFDeriv ℝ k (fun x : E => F (z.1, x)) z.2 =
        (iteratedFDeriv ℝ k F (z.1, z.2)).compContinuousLinearMap (fun _ => inc) := by
    have hshift : (fun x : E => F (z.1, x)) =
        (fun w : A × E => F ((z.1, 0) + w)) ∘ inc := by
      funext x
      simp [inc, ContinuousLinearMap.inr_apply]
    rw [hshift]
    have hshiftCont : ContDiff ℝ ∞ (fun w : A × E => F ((z.1, 0) + w)) :=
      hF.comp (by fun_prop)
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right inc hshiftCont z.2
      (i := k) (by simp)]
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    simp [inc]
  exact hcomp.congr fun z => (heq z).symm

private theorem localChainWeightedSpaceProjQIsOpen {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) : IsOpen (GKEK.projQ D) := by
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  exact hqOpen D hD

private theorem localChainWeightedSpaceGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (S : Set (Pos d)) (hS : IsOpen S)
    (hU : LocallyLipschitzOn S U) (K : Set (Pos d)) (hK : IsCompact K)
    (hKS : K ⊆ S) : ∃ C : ℝ, ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → NNReal := fun x => Classical.choose (hU (hKS x.property))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (hKS x.property)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    have ht : T x ∈ 𝓝[S] (x : Pos d) :=
      (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).1
    rw [hS.nhdsWithin_eq (hKS x.property)] at ht
    exact ht
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hU (hKS x.property)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) :
      ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S₀, (L x : ℝ), fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ ∑ x ∈ S₀, (L x : ℝ) :=
      Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS₀

private theorem localChainWeightedSpaceGibbsProductFiniteOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (D : Set (Phase d)) (_hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (K : Set (ℝ × Phase d))
    (hK : IsCompact K) (hKD : Prod.snd '' K ⊆ D) :
    (volume.prod (GKEK.gibbs U ε)) K < ⊤ := by
  classical
  let Kp : Set (Phase d) := Prod.snd '' K
  have hKp : IsCompact Kp := by
    dsimp [Kp]
    exact hK.image continuous_snd
  have hKpD : Kp ⊆ D := hKD
  have hqcont : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hqproj : Phase.q '' Kp ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKpD hx, rfl⟩
  have hUqD : ContinuousOn U (Phase.q '' D) := hUloc.continuousOn.mono (by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩)
  have hUq : ContinuousOn U (Phase.q '' Kp) := hUqD.mono (by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKpD hx, rfl⟩)
  have hUcomp : ContinuousOn (fun x : Phase d => U x.q) Kp := by
    apply hUq.comp hqcont.continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) Kp :=
    ((((continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))).pow 2)
      ).div_const 2).continuousOn
  have hham : ContinuousOn (fun x : Phase d => GKEK.ham U x) Kp := by
    change ContinuousOn (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) Kp
    exact hUcomp.add hkinetic
  have hρreal : ContinuousOn (fun x : Phase d => GKEK.gibbsDensity U ε x) Kp := by
    change ContinuousOn (fun x : Phase d => Real.exp (-GKEK.ham U x / ε)) Kp
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  obtain ⟨c, hc⟩ := hKp.bddAbove_image hρreal
  let C : ℝ := max c 0
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)
  have hρbound (z : ℝ × Phase d) (hz : z ∈ K) : ρ z ≤ ENNReal.ofReal C := by
    have hzphase : z.2 ∈ Kp := ⟨z, hz, rfl⟩
    have hden : GKEK.gibbsDensity U ε z.2 ≤ c := hc ⟨z.2, hzphase, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hden.trans (le_max_left c 0))
  let μ : Measure (ℝ × Phase d) := volume.prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) := volume.prod volume
  let R : Set (ℝ × Phase d) := Set.univ ×ˢ Kp
  have hKR : K ⊆ R := by
    rintro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  have hRmeas : MeasurableSet R := MeasurableSet.univ.prod hKp.measurableSet
  have hPD := weightedTestsEquivalenceProductDensityOnCompactBase U ε hε D hUqD
    Kp hKp hKpD volume
  have hPD' : AEMeasurable ρ (ν.restrict R) ∧
      μ.restrict R = (ν.restrict R).withDensity ρ := by
    simpa [ρ, μ, ν, R] using hPD
  have hrestrict : (μ.restrict R) K = μ K := by
    rw [Measure.restrict_apply hK.measurableSet]
    simp [inter_eq_left.mpr hKR]
  have hμK : μ K = ∫⁻ z in K, ρ z ∂ν := by
    calc
      μ K = (μ.restrict R) K := hrestrict.symm
      _ = ((ν.restrict R).withDensity ρ) K := congrArg (fun m : Measure _ => m K) hPD'.2
      _ = ∫⁻ z in K, ρ z ∂(ν.restrict R) := withDensity_apply ρ hK.measurableSet
      _ = ∫⁻ z in K, ρ z ∂ν := by
        rw [Measure.restrict_restrict_of_subset hKR]
  have hvolK : ν K < ⊤ := hK.measure_lt_top
  have hρint : (∫⁻ z in K, ρ z ∂ν) < ⊤ := by
    have hAE : ∀ᵐ z ∂(ν.restrict K), ρ z ≤ ENNReal.ofReal C := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      exact hρbound z hz
    calc
      (∫⁻ z in K, ρ z ∂ν) = ∫⁻ z, ρ z ∂(ν.restrict K) := rfl
      _ ≤ ∫⁻ z, ENNReal.ofReal C ∂(ν.restrict K) := lintegral_mono_ae hAE
      _ = ENNReal.ofReal C * (ν.restrict K) Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simpa using hvolK)
  rw [hμK]
  exact hρint

private theorem localChainWeightedSpaceIntegrableOnCompact
    {α : Type*} [MeasurableSpace α] {β : Type*} [NormedAddCommGroup β]
    {μ : Measure α} {K : Set α} (hK : MeasurableSet K) (hμK : μ K < ⊤)
    (f : α → β) (hf : AEStronglyMeasurable f (μ.restrict K)) (C : ℝ)
    (hbound : ∀ x ∈ K, ‖f x‖ ≤ C) : IntegrableOn f K μ := by
  have hfinite : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hμK⟩
  have hconst : Integrable (fun _ : α => C) (μ.restrict K) :=
    (integrable_const_iff).2 (Or.inr hfinite)
  exact hconst.mono' hf (by
    filter_upwards [ae_restrict_mem hK] with x hx
    exact hbound x hx)

private theorem localChainWeightedSpaceContinuousNormBound {α β : Type*}
    [TopologicalSpace α] [SeminormedAddGroup β] {K : Set α} (hK : IsCompact K)
    (f : α → β) (hf : ContinuousOn f K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left C 0)

private def localChainWeightedSpaceTestOperatorAtForce {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (F : Pos d) (γ ε : ℝ)
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  match direction with
  | .forward => -inner ℝ z.2.p (GKEK.gradQ f z) +
      inner ℝ (F - γ • z.2.p) (GKEK.gradP f z) + γ * ε * GKEK.lapP f z
  | .adjoint => inner ℝ z.2.p (GKEK.gradQ f z) -
      inner ℝ (F + γ • z.2.p) (GKEK.gradP f z) + γ * ε * GKEK.lapP f z

private def localChainWeightedSpaceSelectedOperatorAtForce {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (F : Pos d) (γ ε : ℝ)
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  match direction with
  | .forward => inner ℝ z.2.p (GKEK.gradQ f z) -
      inner ℝ (F + γ • z.2.p) (GKEK.gradP f z) + γ * ε * GKEK.lapP f z
  | .adjoint => -inner ℝ z.2.p (GKEK.gradQ f z) +
      inner ℝ (F - γ • z.2.p) (GKEK.gradP f z) + γ * ε * GKEK.lapP f z

private theorem localChainWeightedSpaceTestOperator_eq_force {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ) (γ ε : ℝ)
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε f z =
      localChainWeightedSpaceTestOperatorAtForce direction (gradient U z.2.q) γ ε f z := by
  cases direction <;> rfl

private theorem localChainWeightedSpaceSelectedOperator_eq_force {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ) (γ ε : ℝ)
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) :
    (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε) f z =
      localChainWeightedSpaceSelectedOperatorAtForce direction (gradient U z.2.q)
        γ ε f z := by
  cases direction <;> rfl

private theorem localChainWeightedSpaceSmoothSpatialJetsContinuous {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (GKEK.gradQ f) ∧ Continuous (GKEK.gradP f) ∧ Continuous (GKEK.lapP f) := by
  have hv : ∀ t, ContDiff ℝ 2 (fun x : Phase d => f (t, x)) := by
    intro t
    have hmap : ContDiff ℝ ∞ (fun x : Phase d => (t, x)) := by fun_prop
    exact (hf.comp hmap).of_le (by norm_num)
  have hjets : ∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => f (z.1, y)) z.2) := by
    intro k hk
    exact localChainWeightedSpaceParamIteratedFDerivContinuous hf k
  exact localChainWeightedSpaceSpatialJetsContinuous f hv hjets

private theorem localChainWeightedSpaceOperatorChainRule {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (v : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hv : ContDiff ℝ 2 (fun x : Phase d => v (z.1,x)))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        (fun y => β (v y)) z =
      deriv β (v z) *
        (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε) v z +
      γ * ε * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2 := by
  have hsp := GKEK.Internal.Cauchy.localChainMollifiedSpatialChain v z hv β hβ
  cases direction with
  | forward =>
      simp [GKEK.generator, inner_smul_right,
        hsp.1, hsp.2.1, hsp.2.2]
      ring
  | adjoint =>
      simp [GKEK.adjOp, inner_smul_right,
        hsp.1, hsp.2.1, hsp.2.2]
      ring

private theorem localChainWeightedSpaceForceOperatorsContinuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ ε : ℝ)
    (f : ℝ × Phase d → ℝ)
    (hGQ : Continuous (GKEK.gradQ f)) (hGP : Continuous (GKEK.gradP f))
    (hLap : Continuous (GKEK.lapP f)) :
    Continuous (fun w : (ℝ × Phase d) × Pos d =>
      localChainWeightedSpaceTestOperatorAtForce direction w.2 γ ε f w.1) ∧
    Continuous (fun w : (ℝ × Phase d) × Pos d =>
      localChainWeightedSpaceSelectedOperatorAtForce direction w.2 γ ε f w.1) := by
  have hpPhase : Continuous (fun z : ℝ × Phase d => z.2.p) :=
    (WithLp.continuous_snd 2 (Pos d) (Pos d)).comp continuous_snd
  have hp : Continuous (fun w : (ℝ × Phase d) × Pos d => w.1.2.p) :=
    hpPhase.comp continuous_fst
  have hq : Continuous (fun w : (ℝ × Phase d) × Pos d => GKEK.gradQ f w.1) :=
    hGQ.comp continuous_fst
  have hgradp : Continuous (fun w : (ℝ × Phase d) × Pos d => GKEK.gradP f w.1) :=
    hGP.comp continuous_fst
  have hlap : Continuous (fun w : (ℝ × Phase d) × Pos d => GKEK.lapP f w.1) :=
    hLap.comp continuous_fst
  have hqterm : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      inner ℝ w.1.2.p (GKEK.gradQ f w.1)) :=
    continuous_inner.comp (hp.prodMk hq)
  have hfric : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      γ • w.1.2.p) := hp.const_smul γ
  have hforceMinus : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      w.2 - γ • w.1.2.p) := continuous_snd.sub hfric
  have hforcePlus : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      w.2 + γ • w.1.2.p) := continuous_snd.add hfric
  have hminus : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      inner ℝ (w.2 - γ • w.1.2.p) (GKEK.gradP f w.1)) :=
    continuous_inner.comp (hforceMinus.prodMk hgradp)
  have hplus : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      inner ℝ (w.2 + γ • w.1.2.p) (GKEK.gradP f w.1)) :=
    continuous_inner.comp (hforcePlus.prodMk hgradp)
  have hdiff : Continuous (fun w : (ℝ × Phase d) × Pos d =>
      γ * ε * GKEK.lapP f w.1) := (continuous_const.mul hlap)
  refine ⟨?_, ?_⟩
  · cases direction with
    | forward =>
        change Continuous (fun w : (ℝ × Phase d) × Pos d =>
          -inner ℝ w.1.2.p (GKEK.gradQ f w.1) +
            inner ℝ (w.2 - γ • w.1.2.p) (GKEK.gradP f w.1) +
            γ * ε * GKEK.lapP f w.1)
        exact (hqterm.neg.add hminus).add hdiff
    | adjoint =>
        change Continuous (fun w : (ℝ × Phase d) × Pos d =>
          inner ℝ w.1.2.p (GKEK.gradQ f w.1) -
            inner ℝ (w.2 + γ • w.1.2.p) (GKEK.gradP f w.1) +
            γ * ε * GKEK.lapP f w.1)
        exact (hqterm.sub hplus).add hdiff
  · cases direction with
    | forward =>
        change Continuous (fun w : (ℝ × Phase d) × Pos d =>
          inner ℝ w.1.2.p (GKEK.gradQ f w.1) -
            inner ℝ (w.2 + γ • w.1.2.p) (GKEK.gradP f w.1) +
            γ * ε * GKEK.lapP f w.1)
        exact (hqterm.sub hplus).add hdiff
    | adjoint =>
        change Continuous (fun w : (ℝ × Phase d) × Pos d =>
          -inner ℝ w.1.2.p (GKEK.gradQ f w.1) +
            inner ℝ (w.2 - γ • w.1.2.p) (GKEK.gradP f w.1) +
            γ * ε * GKEK.lapP f w.1)
        exact (hqterm.neg.add hminus).add hdiff

private theorem localChainWeightedSpaceIntegralEqCompact
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    (hK : MeasurableSet K) (f : α → ℝ) (hf : Integrable f μ)
    (hsupp : Function.support f ⊆ K) :
    (∫ x, f x ∂μ) = ∫ x in K, f x ∂μ := by
  calc
    (∫ x, f x ∂μ) = (∫ x in K, f x ∂μ) + ∫ x in Kᶜ, f x ∂μ :=
      (integral_add_compl hK hf).symm
    _ = ∫ x in K, f x ∂μ := by
      rw [setIntegral_eq_zero_of_forall_eq_zero (t := Kᶜ) (fun x hx => by
        by_contra hne
        exact hx (hsupp (Function.mem_support.mpr hne)))]
      simp

private theorem localChainWeightedSpaceOperatorZeroOffTestSupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    GKEK.gibbsAdjointTestOperator direction U γ ε ψ z = 0 := by
  have hGerm := (notMem_tsupport_iff_eventuallyEq.mp hz)
  let qmap : Pos d → ℝ × Phase d := fun q => (z.1, Phase.mk q z.2.p)
  let pmap : Pos d → ℝ × Phase d := fun p => (z.1, Phase.mk z.2.q p)
  have hqcont : Continuous qmap := by
    change Continuous (fun q : Pos d =>
      (z.1, WithLp.toLp 2 (q, z.2.p)))
    have htoLp : Continuous (fun x : Pos d × Pos d => WithLp.toLp 2 x) :=
      WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (α := Pos d) (β := Pos d)
    exact continuous_const.prodMk <| htoLp.comp
        (continuous_id.prodMk continuous_const)
  have hpcont : Continuous pmap := by
    change Continuous (fun p : Pos d =>
      (z.1, WithLp.toLp 2 (z.2.q, p)))
    have htoLp : Continuous (fun x : Pos d × Pos d => WithLp.toLp 2 x) :=
      WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (α := Pos d) (β := Pos d)
    exact continuous_const.prodMk <| htoLp.comp
        (continuous_const.prodMk continuous_id)
  have hqAt : qmap z.2.q = z := by
    change (z.1, WithLp.toLp 2 (WithLp.ofLp z.2)) = z
    exact congrArg (fun x : Phase d => (z.1, x)) (WithLp.toLp_ofLp 2 z.2)
  have hpAt : pmap z.2.p = z := by
    change (z.1, WithLp.toLp 2 (WithLp.ofLp z.2)) = z
    exact congrArg (fun x : Phase d => (z.1, x)) (WithLp.toLp_ofLp 2 z.2)
  have hqTendsto : Tendsto qmap (𝓝 z.2.q) (𝓝 z) := by
    rw [← hqAt]
    exact hqcont.continuousAt.tendsto
  have hpTendsto : Tendsto pmap (𝓝 z.2.p) (𝓝 z) := by
    rw [← hpAt]
    exact hpcont.continuousAt.tendsto
  let fq : Pos d → ℝ := fun q => ψ (z.1, Phase.mk q z.2.p)
  let fp : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hqGerm : fq =ᶠ[𝓝 z.2.q] 0 := by
    filter_upwards [hGerm.comp_tendsto hqTendsto] with q hq
    simpa [fq] using hq
  have hpGerm : fp =ᶠ[𝓝 z.2.p] 0 := by
    filter_upwards [hGerm.comp_tendsto hpTendsto] with p hp
    simpa [fp] using hp
  have hqD : fderiv ℝ fq z.2.q = 0 := by
    rw [hqGerm.fderiv_eq]
    simp
  have hpD : fderiv ℝ fp z.2.p = 0 := by
    rw [hpGerm.fderiv_eq]
    simp
  have hpH : iteratedFDeriv ℝ 2 fp z.2.p = 0 := by
    simpa using (hpGerm.iteratedFDeriv ℝ 2).eq_of_nhds
  have hqGrad : GKEK.gradQ ψ z = 0 := by
    change gradient fq z.2.q = 0
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ fq z.2.q) = 0
    rw [hqD]
    simp
  have hpGrad : GKEK.gradP ψ z = 0 := by
    change gradient fp z.2.p = 0
    change (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ fp z.2.p) = 0
    rw [hpD]
    simp
  have hLap : GKEK.lapP ψ z = 0 := by
    let g : Phase d → ℝ := fun x => ψ (z.1, x)
    have xmap : Continuous (fun x : Phase d => (z.1, x)) := continuous_const.prodMk continuous_id
    have hgerm : g =ᶠ[𝓝 z.2] 0 := by
      filter_upwards [hGerm.comp_tendsto xmap.continuousAt.tendsto] with x hx
      simpa [g] using hx
    have hH : iteratedFDeriv ℝ 2 g z.2 = 0 := by
      simpa using (hgerm.iteratedFDeriv ℝ 2).eq_of_nhds
    have htrace := localChainWeightedSpaceLapPTrace g
      ((hψ.of_le (by norm_num)).comp (by fun_prop)) z.2
    have htraceZero : GKEK.lapP (fun y => g y.2) (0, z.2) = 0 := by
      rw [htrace]
      apply Finset.sum_eq_zero
      intro i hi
      have hzero := congrArg (fun A : ContinuousMultilinearMap ℝ
          (fun _ : Fin 2 => Phase d) ℝ =>
          A ![localChainWeightedSpacePDirection i,
            localChainWeightedSpacePDirection i]) hH
      simpa [localChainWeightedSpacePDirection, Phase.mk] using hzero
    change GKEK.lapP (fun y => ψ (z.1, y.2)) (0, z.2) = 0
    exact htraceZero
  cases direction <;> simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp,
    GKEK.generator, hqGrad, hpGrad, hLap]

private theorem localChainWeightedSpaceTestOperatorSlice {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ) (γ ε t : ℝ)
    (f : ℝ × Phase d → ℝ) (x : Phase d) :
    GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun y => f (t, y.2)) (0, x) =
      GKEK.gibbsAdjointTestOperator direction U γ ε f (t, x) := by
  cases direction <;> simp [GKEK.gibbsAdjointTestOperator, GKEK.adjOp,
    GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem localChainWeightedSpaceSelectedOperatorSlice {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : Pos d → ℝ) (γ ε t : ℝ)
    (f : ℝ × Phase d → ℝ) (x : Phase d) :
    (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        (fun y => f (t, y.2)) (0, x) =
      (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        f (t, x) := by
  cases direction <;> simp [GKEK.adjOp, GKEK.generator,
    GKEK.gradQ, GKEK.gradP, GKEK.lapP]

set_option linter.style.haveILetI false in
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); the compact spacetime
weighted identity for the smooth mollified representative. -/
theorem localChainMollifiedWeightedSpaceIBP {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKD : Prod.snd '' K ⊆ D)
    (v : ℝ × Phase d → ℝ)
    (hv : ∀ t, ContDiff ℝ 2 (fun x : Phase d => v (t, x)))
    (hJets : ∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => v (z.1, y)) z.2))
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    IntegrableOn
      (fun z => β (v z) * GKEK.gibbsAdjointTestOperator direction U γ ε ψ z)
      K (volume.prod (GKEK.gibbs U ε)) ∧
    (∫ z in K, β (v z) * GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
      ∂(volume.prod (GKEK.gibbs U ε))) =
      (∫ z in K, ψ z * deriv β (v z) *
        (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε) v z
        ∂(volume.prod (GKEK.gibbs U ε))) +
      γ * ε * ∫ z in K, ψ z * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2
        ∂(volume.prod (GKEK.gibbs U ε)) := by
  classical
  let Kp : Set (Phase d) := Prod.snd '' K
  have hKp : IsCompact Kp := by
    dsimp [Kp]
    exact hK.image continuous_snd
  have hKpD : Kp ⊆ D := hKD
  have hqcont : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  let Q : Set (Pos d) := Phase.q '' Kp
  have hQ : IsCompact Q := by
    dsimp [Q]
    exact hKp.image hqcont
  have hQD : Q ⊆ GKEK.projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKpD hx, rfl⟩
  have hprojOpen : IsOpen (GKEK.projQ D) :=
    localChainWeightedSpaceProjQIsOpen D hD
  obtain ⟨M₀, hM₀⟩ := localChainWeightedSpaceGradientBoundOnCompact U
    (GKEK.projQ D) hprojOpen hUloc Q hQ hQD
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hgradBound (z : ℝ × Phase d) (hz : z ∈ K) :
      ‖gradient U z.2.q‖ ≤ M := by
    have hzQ : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    exact (hM₀ z.2.q hzQ).trans (le_max_left M₀ 0)
  let force : ℝ × Phase d → Pos d := fun z => gradient U z.2.q
  have hforceMeas : Measurable force := by
    exact (TauCeti.measurable_gradient U).comp
      (hqcont.measurable.comp measurable_snd)
  have hforceBall (z : ℝ × Phase d) (hz : z ∈ K) :
      force z ∈ Metric.closedBall (0 : Pos d) M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hgradBound z hz
  have hforceClosedBall : IsCompact (Metric.closedBall (0 : Pos d) M) :=
    isCompact_closedBall _ _
  let μ : Measure (ℝ × Phase d) := volume.prod (GKEK.gibbs U ε)
  letI : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hμK : μ K < ⊤ := by
    dsimp [μ]
    exact localChainWeightedSpaceGibbsProductFiniteOnCompact U ε hε D hD
      hUloc K hK hKD
  have hVjets := localChainWeightedSpaceSpatialJetsContinuous v hv hJets
  have hvcont : Continuous v := by
    have h0 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => Phase d) ℝ
      (fun _ => (0 : Phase d))).continuous.comp (hJets 0 (by norm_num))
    apply h0.congr
    intro z
    change iteratedFDeriv ℝ 0 (fun y : Phase d => v (z.1, y)) z.2
      (fun _ : Fin 0 => (0 : Phase d)) = v z
    rw [iteratedFDeriv_zero_apply]
  have hψjets := localChainWeightedSpaceSmoothSpatialJetsContinuous ψ hψ.1
  have hβcont : Continuous β := hβ.continuous
  have hβ'cont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβderiv : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ''cont : Continuous (deriv (deriv β)) := hβderiv.continuous_deriv_one
  have hβv : Continuous (fun z => deriv β (v z)) := hβ'cont.comp hvcont
  have hβ''v : Continuous (fun z => deriv (deriv β) (v z)) := hβ''cont.comp hvcont
  have hcompJets :
      Continuous (GKEK.gradQ (fun z => β (v z))) ∧
      Continuous (GKEK.gradP (fun z => β (v z))) ∧
      Continuous (GKEK.lapP (fun z => β (v z))) := by
    have hchain (z : ℝ × Phase d) :=
      GKEK.Internal.Cauchy.localChainMollifiedSpatialChain v z (hv z.1) β hβ
    have hq : GKEK.gradQ (fun z => β (v z)) =
        fun z => deriv β (v z) • GKEK.gradQ v z := by
      funext z
      exact (hchain z).1
    have hp : GKEK.gradP (fun z => β (v z)) =
        fun z => deriv β (v z) • GKEK.gradP v z := by
      funext z
      exact (hchain z).2.1
    have hlap : GKEK.lapP (fun z => β (v z)) = fun z =>
        deriv β (v z) * GKEK.lapP v z +
          deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2 := by
      funext z
      exact (hchain z).2.2
    refine ⟨?_, ?_, ?_⟩
    · rw [hq]
      exact hβv.smul hVjets.1
    · rw [hp]
      exact hβv.smul hVjets.2.1
    · rw [hlap]
      exact (hβv.mul hVjets.2.2).add
        (hβ''v.mul ((continuous_norm.comp hVjets.2.1).pow 2))
  let A : ℝ × Phase d → ℝ := fun z =>
    β (v z) * GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
  let B : ℝ × Phase d → ℝ := fun z =>
    ψ z * deriv β (v z) *
      (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        v z
  let C : ℝ × Phase d → ℝ := fun z =>
    ψ z * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2
  let Aforce : (ℝ × Phase d) × Pos d → ℝ := fun w =>
    β (v w.1) * localChainWeightedSpaceTestOperatorAtForce
      direction w.2 γ ε ψ w.1
  let Bforce : (ℝ × Phase d) × Pos d → ℝ := fun w =>
    ψ w.1 * deriv β (v w.1) * localChainWeightedSpaceSelectedOperatorAtForce
      direction w.2 γ ε v w.1
  have hAforceCont : Continuous Aforce := by
    have htest := localChainWeightedSpaceForceOperatorsContinuous direction γ ε ψ
      hψjets.1 hψjets.2.1 hψjets.2.2
    exact ((hβcont.comp hvcont).comp continuous_fst).mul htest.1
  have hBforceCont : Continuous Bforce := by
    have hselected := localChainWeightedSpaceForceOperatorsContinuous direction γ ε v
      hVjets.1 hVjets.2.1 hVjets.2.2
    exact ((hψ.1.continuous.comp continuous_fst).mul
      (hβv.comp continuous_fst)).mul hselected.2
  have hCcont : Continuous C := by
    exact ((hψ.1.continuous.mul hβ''v).mul
      ((continuous_norm.comp hVjets.2.1).pow 2))
  let J : Set ((ℝ × Phase d) × Pos d) := K ×ˢ Metric.closedBall (0 : Pos d) M
  have hJ : IsCompact J := hK.prod hforceClosedBall
  obtain ⟨CA, hCAnonneg, hCAbound⟩ :=
    localChainWeightedSpaceContinuousNormBound hJ Aforce hAforceCont.continuousOn
  obtain ⟨CB, hCBnonneg, hCBbound⟩ :=
    localChainWeightedSpaceContinuousNormBound hJ Bforce hBforceCont.continuousOn
  obtain ⟨CC, hCCnonneg, hCCbound⟩ :=
    localChainWeightedSpaceContinuousNormBound hK C hCcont.continuousOn
  have hAforceEq (z : ℝ × Phase d) : A z = Aforce (z, force z) := by
    dsimp [A, Aforce, force]
    rw [localChainWeightedSpaceTestOperator_eq_force]
  have hBforceEq (z : ℝ × Phase d) : B z = Bforce (z, force z) := by
    dsimp [B, Bforce, force]
    rw [localChainWeightedSpaceSelectedOperator_eq_force]
  have hΦmeas : Measurable (fun z : ℝ × Phase d => (z, force z)) :=
    measurable_id.prodMk hforceMeas
  have hAmeas : Measurable A := by
    have hEq : A = Aforce ∘ (fun z => (z, force z)) := by
      funext z
      exact hAforceEq z
    rw [hEq]
    exact hAforceCont.measurable.comp hΦmeas
  have hBmeas : Measurable B := by
    have hEq : B = Bforce ∘ (fun z => (z, force z)) := by
      funext z
      exact hBforceEq z
    rw [hEq]
    exact hBforceCont.measurable.comp hΦmeas
  have hCmeas : Measurable C := hCcont.measurable
  have hAbound (z : ℝ × Phase d) (hz : z ∈ K) : ‖A z‖ ≤ CA := by
    rw [hAforceEq]
    exact hCAbound (z, force z) ⟨hz, hforceBall z hz⟩
  have hBbound (z : ℝ × Phase d) (hz : z ∈ K) : ‖B z‖ ≤ CB := by
    rw [hBforceEq]
    exact hCBbound (z, force z) ⟨hz, hforceBall z hz⟩
  have hCbound (z : ℝ × Phase d) (hz : z ∈ K) : ‖C z‖ ≤ CC := hCCbound z hz
  have hAsupp : Function.support A ⊆ K := by
    intro z hz
    by_contra hzK
    have hztest : z ∉ tsupport ψ := fun hzψ => hzK (hψK hzψ)
    have hop := localChainWeightedSpaceOperatorZeroOffTestSupport U γ ε direction ψ
      (hψ.1.of_le (by norm_num)) z hztest
    exact (Function.mem_support.mp hz) (by simp [A, hop])
  have hBsupport : Function.support B ⊆ K := by
    intro z hz
    by_contra hzK
    have hztest : z ∉ tsupport ψ := fun hzψ => hzK (hψK hzψ)
    have hzero : ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hztest).self_of_nhds
    exact (Function.mem_support.mp hz) (by simp [B, hzero])
  have hCsupport : Function.support C ⊆ K := by
    intro z hz
    by_contra hzK
    have hztest : z ∉ tsupport ψ := fun hzψ => hzK (hψK hzψ)
    have hzero : ψ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hztest).self_of_nhds
    exact (Function.mem_support.mp hz) (by simp [C, hzero])
  have hAon : IntegrableOn A K μ :=
    localChainWeightedSpaceIntegrableOnCompact hK.measurableSet hμK A
      (hAmeas.aestronglyMeasurable.restrict) CA hAbound
  have hBon : IntegrableOn B K μ :=
    localChainWeightedSpaceIntegrableOnCompact hK.measurableSet hμK B
      (hBmeas.aestronglyMeasurable.restrict) CB hBbound
  have hCon : IntegrableOn C K μ :=
    localChainWeightedSpaceIntegrableOnCompact hK.measurableSet hμK C
      (hCmeas.aestronglyMeasurable.restrict) CC hCbound
  have hAint : Integrable A μ :=
    (integrableOn_iff_integrable_of_support_subset hAsupp).mp hAon
  have hBint : Integrable B μ :=
    (integrableOn_iff_integrable_of_support_subset hBsupport).mp hBon
  have hCint : Integrable C μ :=
    (integrableOn_iff_integrable_of_support_subset hCsupport).mp hCon
  have hscaledC : Integrable (fun z => γ * ε * C z) μ := hCint.const_mul (γ * ε)
  let S : ℝ × Phase d → ℝ := fun z => B z + γ * ε * C z
  have hSint : Integrable S μ := by
    change Integrable (fun z => B z + (γ * ε * C z)) μ
    exact hBint.add hscaledC
  have hslice : ∀ t : ℝ,
      (∫ x, A (t, x) ∂GKEK.gibbs U ε) =
        ∫ x, S (t, x) ∂GKEK.gibbs U ε := by
    intro t
    let a : Phase d → ℝ := fun x => ψ (t, x)
    let f : Phase d → ℝ := fun x => β (v (t, x))
    have haSmooth : ContDiff ℝ ∞ a := by
      have hmap : ContDiff ℝ ∞ (fun x : Phase d => (t, x)) := by fun_prop
      exact hψ.1.comp hmap
    have hasupp : tsupport a ⊆ Kp := by
      intro x hx
      have hpre := tsupport_comp_subset_preimage
        (f := fun x : Phase d => (t, x)) ψ (by fun_prop) hx
      exact ⟨(t, x), hψK (by simpa [a] using hpre), rfl⟩
    have haCompact : HasCompactSupport a := by
      change IsCompact (tsupport a)
      exact hKp.of_isClosed_subset (isClosed_tsupport _) hasupp
    have haTest : GKEK.IsPhaseTest a := ⟨haSmooth, haCompact⟩
    have haD : tsupport a ⊆ D := hasupp.trans hKpD
    have hfC2 : ContDiff ℝ 2 f := by
      exact (hβ.comp (hv t)).of_le (by norm_num)
    have hspIBP := localChainWeightedSpatialAdjoint U γ ε hγ hε direction D hD hUloc
      f a hfC2 haTest haD
    have hleftSlice (x : Phase d) :
        A (t, x) = f x * GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun y => a y.2) (0, x) := by
      dsimp [A, f, a]
      rw [localChainWeightedSpaceTestOperatorSlice direction U γ ε t ψ x]
    have hrightSlice (x : Phase d) :
        a x * (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
          (fun y => f y.2) (0, x) = S (t, x) := by
      have hselected := localChainWeightedSpaceSelectedOperatorSlice direction U γ ε t
        (fun z => β (v z)) x
      have hselected' :
          (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
            (fun y => f y.2) (0, x) =
          (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
            (fun z => β (v z)) (t, x) := by
        simpa [f] using hselected
      have hchain := localChainWeightedSpaceOperatorChainRule U γ ε direction v
        (t, x) (hv t) β hβ
      rw [hselected', hchain]
      simp [S, B, C, a]
      ring
    calc
      (∫ x, A (t, x) ∂GKEK.gibbs U ε) =
          ∫ x, f x * GKEK.gibbsAdjointTestOperator direction U γ ε
            (fun y => a y.2) (0, x) ∂GKEK.gibbs U ε :=
        integral_congr_ae (ae_of_all _ hleftSlice)
      _ = ∫ x, a x *
          (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
            (fun y => f y.2) (0, x) ∂GKEK.gibbs U ε := by
        simpa using hspIBP
      _ = ∫ x, S (t, x) ∂GKEK.gibbs U ε :=
        integral_congr_ae (ae_of_all _ hrightSlice)
  have hglobal :
      (∫ z, A z ∂μ) = (∫ z, B z ∂μ) + γ * ε * ∫ z, C z ∂μ := by
    calc
      (∫ z, A z ∂μ) = ∫ t, ∫ x, A (t, x) ∂GKEK.gibbs U ε ∂volume :=
        MeasureTheory.integral_prod A hAint
      _ = ∫ t, ∫ x, S (t, x) ∂GKEK.gibbs U ε ∂volume := by
        exact integral_congr_ae (ae_of_all _ hslice)
      _ = ∫ z, S z ∂μ := (MeasureTheory.integral_prod S hSint).symm
      _ = (∫ z, B z ∂μ) + ∫ z, γ * ε * C z ∂μ := by
        rw [show S = fun z => B z + γ * ε * C z from rfl, integral_add hBint hscaledC]
      _ = (∫ z, B z ∂μ) + γ * ε * ∫ z, C z ∂μ := by rw [integral_const_mul]
  have hAset := localChainWeightedSpaceIntegralEqCompact hK.measurableSet A hAint hAsupp
  have hBset := localChainWeightedSpaceIntegralEqCompact hK.measurableSet B hBint hBsupport
  have hCset := localChainWeightedSpaceIntegralEqCompact hK.measurableSet C hCint hCsupport
  refine ⟨?_, ?_⟩
  · simpa [A, μ] using hAon
  · change (∫ z in K, A z ∂μ) =
      (∫ z in K, B z ∂μ) + γ * ε * ∫ z in K, C z ∂μ
    calc
      (∫ z in K, A z ∂μ) = ∫ z, A z ∂μ := hAset.symm
      _ = (∫ z, B z ∂μ) + γ * ε * ∫ z, C z ∂μ := hglobal
      _ = (∫ z in K, B z ∂μ) + γ * ε * ∫ z in K, C z ∂μ := by rw [hBset, hCset]

end GKEK.Internal.Cauchy

end
