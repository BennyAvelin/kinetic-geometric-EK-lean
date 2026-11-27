/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Regularity and invariance of the local Poisson cutoff
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory Set Topology
open scoped ContDiff

private instance instEqPoissonCutoffPropertiesPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem poissonCutoff_ham_locallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) :
    LocallyLipschitz (GKEK.ham U) := by
  have hq : LocallyLipschitz (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    have hq' : ContDiff ℝ 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change ContDiff ℝ 1 (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
      let E := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      exact ((ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
        E.toContinuousLinearMap).contDiff
    exact hq'.locallyLipschitz
  have hpotential : LocallyLipschitz (fun x : GKEK.Phase d => U x.q) := by
    simpa only [Function.comp_def] using hU_lip.comp hq
  have hkinetic : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have hp : ContDiff ℝ 1 (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ 1 (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
      let E := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      exact ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
        E.toContinuousLinearMap).contDiff
    have hinner : ContDiff ℝ 1 (fun x : GKEK.Phase d => inner ℝ x.p x.p) :=
      contDiff_inner.comp (hp.prodMk hp)
    have hsmooth : ContDiff ℝ 1 (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      simpa [real_inner_self_eq_norm_sq] using hinner.div_const (2 : ℝ)
    exact hsmooth.locallyLipschitz
  change LocallyLipschitz (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact hpotential.add hkinetic

private theorem poissonCutoff_locallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0) :
    LocallyLipschitz (GKEK.Internal.Wells.poissonCutoff U W θ) := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  have hham_lip := poissonCutoff_ham_locallyLipschitz U hU_lip
  have hθ_lip : LocallyLipschitz θ := (hθ_smooth.of_le (by simp)).locallyLipschitz
  have hcomp : LocallyLipschitz (θ ∘ GKEK.ham U) := hθ_lip.comp hham_lip
  have hsupport := GKEK.Internal.Wells.poissonCutoff_compactSupportIn U W θ b₂ b₃
    hθ_zero hW_open hWcompact hham_lip.continuous hfrontier hb₂b₃
  change LocallyLipschitz χ
  intro x
  by_cases hxW : x ∈ W
  · obtain ⟨K, V, hV, hKV⟩ := hcomp x
    refine ⟨K, V ∩ W, Filter.inter_mem hV (hW_open.mem_nhds hxW), ?_⟩
    intro y hy z hz
    simpa [χ, Function.comp_def, GKEK.Internal.Wells.poissonCutoff_of_mem,
      hy.2, hz.2] using hKV hy.1 hz.1
  · have hxS : x ∉ closure (Function.support χ) := by
      intro hx
      exact hxW (hsupport.2 hx)
    let V := (closure (Function.support χ))ᶜ
    have hV : V ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hxS
    refine ⟨0, V, hV, ?_⟩
    intro y hy z hz
    have hy0 : χ y = 0 := by
      by_contra hy0
      exact hy (subset_closure (Function.mem_support.mpr hy0))
    have hz0 : χ z = 0 := by
      by_contra hz0
      exact hz (subset_closure (Function.mem_support.mpr hz0))
    simp [χ, hy0, hz0]

private theorem poissonCutoff_bounds {d : ℕ}
    (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d)) (θ : ℝ → ℝ)
    (hθ_bounds : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    ∀ x, 0 ≤ GKEK.Internal.Wells.poissonCutoff U W θ x ∧
      GKEK.Internal.Wells.poissonCutoff U W θ x ≤ 1 := by
  intro x
  by_cases hx : x ∈ W
  · simpa [GKEK.Internal.Wells.poissonCutoff_of_mem, hx] using hθ_bounds (GKEK.ham U x)
  · simp [GKEK.Internal.Wells.poissonCutoff_of_not_mem, hx]

private theorem poissonCutoff_lipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0)
    (hθ_bounds : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y,
      |GKEK.Internal.Wells.poissonCutoff U W θ x -
        GKEK.Internal.Wells.poissonCutoff U W θ y| ≤ C * dist x y := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  obtain ⟨hScompact, _hSW⟩ := GKEK.Internal.Wells.poissonCutoff_compactSupportIn U W θ b₂ b₃
    hθ_zero hW_open hWcompact (poissonCutoff_ham_locallyLipschitz U hU_lip).continuous
    hfrontier hb₂b₃
  obtain ⟨r₀, hr₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Phase d)).mp hScompact.isBounded
  let r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hSball : closure (Function.support χ) ⊆ Metric.closedBall (0 : GKEK.Phase d) r :=
    hr₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let K := Metric.closedBall (0 : GKEK.Phase d) (r + 1)
  have hKcompact : IsCompact K := by
    simpa [K] using ProperSpace.isCompact_closedBall (0 : GKEK.Phase d) (r + 1)
  have hχloc := poissonCutoff_locallyLipschitz U hU_lip W hW_open hWcompact b₂ b₃ hb₂b₃
    hfrontier θ hθ_smooth hθ_zero
  have hχlocK : LocallyLipschitzOn K χ := by
    exact hχloc.locallyLipschitzOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKcompact hχlocK
  have hval := poissonCutoff_bounds U W θ hθ_bounds
  refine ⟨(L : ℝ) + 1, by positivity, ?_⟩
  intro x y
  change |χ x - χ y| ≤ ((L : ℝ) + 1) * dist x y
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have hxy := hL.dist_le_mul x hx y hy
      calc
        |χ x - χ y| = dist (χ x) (χ y) := by simp [Real.dist_eq]
        _ ≤ (L : ℝ) * dist x y := hxy
        _ ≤ ((L : ℝ) + 1) * dist x y := by
          exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · have hy0 : χ y = 0 := by
        by_contra hy0
        have hyS : y ∈ Function.support χ := Function.mem_support.mpr hy0
        have hyS' : y ∈ closure (Function.support χ) := subset_closure hyS
        have hyball := hSball hyS'
        have hyK : y ∈ K := Metric.closedBall_subset_closedBall (by linarith) hyball
        exact hy hyK
      by_cases hx0 : χ x = 0
      · simp only [hx0, hy0, sub_self, abs_zero]
        positivity
      · have hxS : x ∈ closure (Function.support χ) := subset_closure (Function.mem_support.mpr hx0)
        have hxball := hSball hxS
        have hxnorm : dist x 0 ≤ r := by simpa using hxball
        have hyout : r + 1 < dist y 0 := by
          have hyK : ¬ dist y 0 ≤ r + 1 := by
            have hyK' : ¬ dist 0 y ≤ r + 1 := by simpa [K, Metric.mem_closedBall] using hy
            simpa [dist_comm] using hyK'
          exact lt_of_not_ge hyK
        have hdist : 1 < dist x y := by
          have htriangle : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          rw [dist_comm y x] at htriangle
          linarith
        have hxval := hval x
        calc
          |χ x - χ y| = |χ x| := by simp [hy0]
          _ ≤ 1 := by rw [abs_of_nonneg hxval.1]; exact hxval.2
          _ ≤ dist x y := le_of_lt hdist
          _ ≤ ((L : ℝ) + 1) * dist x y := by
            have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
            have hcoef : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
            calc
              dist x y = 1 * dist x y := by ring
              _ ≤ ((L : ℝ) + 1) * dist x y :=
                mul_le_mul_of_nonneg_right hcoef dist_nonneg
  · have hx0 : χ x = 0 := by
      by_contra hx0
      have hxS : x ∈ closure (Function.support χ) := subset_closure (Function.mem_support.mpr hx0)
      have hxball := hSball hxS
      have hxK : x ∈ K := Metric.closedBall_subset_closedBall (by linarith) hxball
      exact hx hxK
    by_cases hy : y ∈ K
    · by_cases hy0 : χ y = 0
      · simp only [hx0, hy0, sub_self, abs_zero]
        positivity
      · have hyS : y ∈ closure (Function.support χ) := subset_closure (Function.mem_support.mpr hy0)
        have hyball := hSball hyS
        have hynorm : dist y 0 ≤ r := by simpa using hyball
        have hxK : ¬ dist 0 x ≤ r + 1 := by simpa [K, Metric.mem_closedBall] using hx
        have hxK' : ¬ dist x 0 ≤ r + 1 := by simpa [dist_comm] using hxK
        have hxout : r + 1 < dist x 0 := lt_of_not_ge hxK'
        have hdist : 1 < dist x y := by
          have htriangle : dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
          linarith
        have hyval := hval y
        calc
          |χ x - χ y| = |χ y| := by simp [hx0, abs_neg]
          _ ≤ 1 := by rw [abs_of_nonneg hyval.1]; exact hyval.2
          _ ≤ dist x y := le_of_lt hdist
          _ ≤ ((L : ℝ) + 1) * dist x y := by
            have hLnonneg : (0 : ℝ) ≤ (L : ℝ) := NNReal.coe_nonneg L
            have hcoef : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
            calc
              dist x y = 1 * dist x y := by ring
              _ ≤ ((L : ℝ) + 1) * dist x y :=
                mul_le_mul_of_nonneg_right hcoef dist_nonneg
    · have hy0 : χ y = 0 := by
        by_contra hy0
        have hyS : y ∈ closure (Function.support χ) :=
          subset_closure (Function.mem_support.mpr hy0)
        have hyball := hSball hyS
        have hyK : y ∈ K := Metric.closedBall_subset_closedBall (by linarith) hyball
        exact hy hyK
      simp only [hx0, hy0, sub_self, abs_zero]
      positivity

private theorem poissonCutoff_fiber_smooth {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0) :
    ∀ q, ContDiff ℝ ∞ (fun p =>
      GKEK.Internal.Wells.poissonCutoff U W θ (GKEK.Phase.mk q p)) := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  have hham_lip := poissonCutoff_ham_locallyLipschitz U hU_lip
  have hsupport := GKEK.Internal.Wells.poissonCutoff_compactSupportIn U W θ b₂ b₃
    hθ_zero hW_open hWcompact hham_lip.continuous hfrontier hb₂b₃
  have hphase : ∀ q : GKEK.Pos d, ContDiff ℝ ∞
      (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
    intro q
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have henergy : ∀ q : GKEK.Pos d, ContDiff ℝ ∞
      (fun p : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q p)) := by
    intro q
    have hnorm : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
    have hkinetic : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2 / 2) :=
      hnorm.div_const (2 : ℝ)
    change ContDiff ℝ ∞ (fun p : GKEK.Pos d => U q + ‖p‖ ^ 2 / 2)
    exact contDiff_const.add hkinetic
  intro q
  apply contDiff_iff_contDiffAt.mpr
  intro p
  let x := GKEK.Phase.mk q p
  by_cases hx : x ∈ closure (Function.support χ)
  · have hxW : x ∈ W := hsupport.2 hx
    have hnear : (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') ⁻¹' W ∈ 𝓝 p :=
      (hphase q).continuous.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hxW)
    have heq : (fun p' : GKEK.Pos d => χ (GKEK.Phase.mk q p')) =ᶠ[𝓝 p]
        (fun p' => θ (GKEK.ham U (GKEK.Phase.mk q p'))) := by
      filter_upwards [hnear] with p' hp'
      change GKEK.Phase.mk q p' ∈ W at hp'
      exact GKEK.Internal.Wells.poissonCutoff_of_mem U W θ _ hp'
    have hsmooth : ContDiff ℝ ∞
        (fun p' : GKEK.Pos d => θ (GKEK.ham U (GKEK.Phase.mk q p'))) :=
      hθ_smooth.comp (henergy q)
    exact hsmooth.contDiffAt.congr_of_eventuallyEq heq
  · have hnear : (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') ⁻¹'
        (closure (Function.support χ))ᶜ ∈ 𝓝 p :=
      (hphase q).continuous.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hx)
    have heq : (fun p' : GKEK.Pos d => χ (GKEK.Phase.mk q p')) =ᶠ[𝓝 p]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hnear] with p' hp'
      have hnot : GKEK.Phase.mk q p' ∉ Function.support χ := fun hs =>
        hp' (subset_closure hs)
      change ¬ χ (GKEK.Phase.mk q p') ≠ 0 at hnot
      by_contra hne
      exact hnot hne
    exact contDiff_const.contDiffAt.congr_of_eventuallyEq heq

private theorem poissonCutoff_profile_deriv_bound {d : ℕ}
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ) (k : ℕ)
    (K : Set (ℝ × GKEK.Pos d)) (B : ℝ)
    (hB : ∀ z ∈ K, ‖iteratedFDeriv ℝ k
      (fun z : ℝ × GKEK.Pos d => θ (z.1 + ‖z.2‖ ^ 2 / 2)) z‖ ≤ B)
    (c : ℝ) (p : GKEK.Pos d) (hcp : (c, p) ∈ K) :
    ‖iteratedFDeriv ℝ k (fun y : GKEK.Pos d => θ (c + ‖y‖ ^ 2 / 2)) p‖ ≤ B := by
  let F : ℝ × GKEK.Pos d → ℝ := fun z => θ (z.1 + ‖z.2‖ ^ 2 / 2)
  let L : GKEK.Pos d →L[ℝ] ℝ × GKEK.Pos d := ContinuousLinearMap.inr ℝ ℝ (GKEK.Pos d)
  let a : ℝ × GKEK.Pos d := (c, 0)
  let Fshift : ℝ × GKEK.Pos d → ℝ := fun z => F (a + z)
  have hFenergy : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Pos d => z.1 + ‖z.2‖ ^ 2 / 2) := by
    have hnorm : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Pos d => ‖z.2‖ ^ 2) :=
      contDiff_snd.norm_sq ℝ
    exact contDiff_fst.add (hnorm.div_const (2 : ℝ))
  have hF : ContDiff ℝ ∞ F := by
    exact hθ_smooth.comp hFenergy
  have hFshift : ContDiff ℝ ∞ Fshift := by
    change ContDiff ℝ ∞ (F ∘ fun z : ℝ × GKEK.Pos d => a + z)
    exact hF.comp (contDiff_const.add contDiff_id)
  have hcomp := L.iteratedFDeriv_comp_right (f := Fshift) hFshift p (i := k) (by simp)
  have hprofile : (fun y : GKEK.Pos d => Fshift (L y)) =
      (fun y => θ (c + ‖y‖ ^ 2 / 2)) := by
    funext y
    simp [Fshift, F, a, L, ContinuousLinearMap.inr_apply]
  have hcomp' : iteratedFDeriv ℝ k (fun y : GKEK.Pos d => θ (c + ‖y‖ ^ 2 / 2)) p =
      (iteratedFDeriv ℝ k Fshift (L p)).compContinuousLinearMap (fun _ : Fin k => L) := by
    simpa only [Function.comp_def, hprofile] using hcomp
  have hshift : iteratedFDeriv ℝ k Fshift (L p) = iteratedFDeriv ℝ k F (a + L p) :=
    iteratedFDeriv_comp_add_left (f := F) k a (L p)
  have hL : ‖L‖ ≤ 1 := by
    exact ContinuousLinearMap.norm_inr_le_one ℝ ℝ (GKEK.Pos d)
  have hprod : ∏ _i : Fin k, ‖L‖ ≤ 1 := by
    simp only [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) hL
  have hFbound := hB (c, p) hcp
  have hnorm : 0 ≤ ‖iteratedFDeriv ℝ k F (c, p)‖ := norm_nonneg _
  calc
    ‖iteratedFDeriv ℝ k (fun y : GKEK.Pos d => θ (c + ‖y‖ ^ 2 / 2)) p‖ =
        ‖(iteratedFDeriv ℝ k Fshift (L p)).compContinuousLinearMap
          (fun _ : Fin k => L)‖ := by rw [hcomp']
    _ ≤ ‖iteratedFDeriv ℝ k Fshift (L p)‖ * ∏ _i : Fin k, ‖L‖ :=
      ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ k F (c, p)‖ * ∏ _i : Fin k, ‖L‖ := by
      rw [hshift]
      congr 1
      congr 1
      simp [a, L, ContinuousLinearMap.inr_apply]
    _ ≤ ‖iteratedFDeriv ℝ k F (c, p)‖ := by
      simpa using mul_le_mul_of_nonneg_left hprod hnorm
    _ ≤ B := hFbound

private theorem poissonCutoff_fiber_deriv_bounds {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0) :
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q p,
      ‖iteratedFDeriv ℝ (n + 1)
        (fun p : GKEK.Pos d =>
          GKEK.Internal.Wells.poissonCutoff U W θ (GKEK.Phase.mk q p)) p‖ ≤ M := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  obtain ⟨hKcompact, hKW⟩ := GKEK.Internal.Wells.poissonCutoff_compactSupportIn
    U W θ b₂ b₃ hθ_zero hW_open hWcompact
    (poissonCutoff_ham_locallyLipschitz U hU_lip).continuous hfrontier hb₂b₃
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap)
    exact (ContinuousLinearMap.continuous _).comp
      (ContinuousLinearEquiv.continuous _)
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap)
    exact (ContinuousLinearMap.continuous _).comp
      (ContinuousLinearEquiv.continuous _)
  let c : GKEK.Phase d → ℝ × GKEK.Pos d := fun x => (U x.q, x.p)
  have hc : Continuous c := (hU_lip.continuous.comp hq).prodMk hp
  let K : Set (ℝ × GKEK.Pos d) := c '' closure (Function.support χ)
  have hK : IsCompact K := hKcompact.image hc
  intro n
  let k := n + 1
  let F : ℝ × GKEK.Pos d → ℝ := fun z => θ (z.1 + ‖z.2‖ ^ 2 / 2)
  have henergy : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Pos d => z.1 + ‖z.2‖ ^ 2 / 2) := by
    have hnorm : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Pos d => ‖z.2‖ ^ 2) :=
      contDiff_snd.norm_sq ℝ
    exact contDiff_fst.add (hnorm.div_const (2 : ℝ))
  have hF : ContDiff ℝ ∞ F := by
    exact hθ_smooth.comp henergy
  have hFderiv_cont : Continuous (fun z => iteratedFDeriv ℝ k F z) :=
    hF.continuous_iteratedFDeriv (by simp [k])
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hFderiv_cont.continuousOn
  let M : ℝ := max B 0 + 1
  have hM : 0 ≤ M := by
    dsimp [M]
    linarith [le_max_right B (0 : ℝ)]
  refine ⟨M, hM, ?_⟩
  intro q p
  let x := GKEK.Phase.mk q p
  by_cases hx : x ∈ closure (Function.support χ)
  · have hxW := hKW hx
    have hphase : ContDiff ℝ ∞ (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') := by
      change ContDiff ℝ ∞ (fun p' : GKEK.Pos d => WithLp.toLp 2 (q, p'))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hnear : (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') ⁻¹' W ∈ 𝓝 p :=
      hphase.continuous.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hxW)
    have heq : (fun p' : GKEK.Pos d => χ (GKEK.Phase.mk q p')) =ᶠ[𝓝 p]
        (fun p' => θ (U q + ‖p'‖ ^ 2 / 2)) := by
      filter_upwards [hnear] with p' hp'
      have hpW : GKEK.Phase.mk q p' ∈ W := hp'
      simpa [χ, GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using
        (GKEK.Internal.Wells.poissonCutoff_of_mem U W θ (GKEK.Phase.mk q p') hpW)
    have heqderiv := heq.iteratedFDeriv ℝ k
    have hderiv := heqderiv.self_of_nhds
    have hcz : (U q, p) ∈ K := by
      exact ⟨x, hx, by simp [c, x, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]⟩
    have hprof := poissonCutoff_profile_deriv_bound θ hθ_smooth k K B hB (U q) p hcz
    calc
      ‖iteratedFDeriv ℝ (n + 1)
          (fun p' : GKEK.Pos d => χ (GKEK.Phase.mk q p')) p‖ =
          ‖iteratedFDeriv ℝ k (fun p' : GKEK.Pos d => θ (U q + ‖p'‖ ^ 2 / 2)) p‖ := by
        simpa [k] using congrArg (fun T => ‖T‖) hderiv
      _ ≤ B := hprof
      _ ≤ M := by
        dsimp [M]
        linarith [le_max_left B (0 : ℝ)]
  · have hnear : (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') ⁻¹'
        (closure (Function.support χ))ᶜ ∈ 𝓝 p := by
      have hphase : Continuous (fun p' : GKEK.Pos d => GKEK.Phase.mk q p') := by
        change Continuous (fun p' : GKEK.Pos d => WithLp.toLp 2 (q, p'))
        exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
          (continuous_const.prodMk continuous_id)
      exact hphase.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hx)
    have heq : (fun p' : GKEK.Pos d => χ (GKEK.Phase.mk q p')) =ᶠ[𝓝 p]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hnear] with p' hp'
      have hnot : GKEK.Phase.mk q p' ∉ Function.support χ := fun hs => hp' (subset_closure hs)
      change χ (GKEK.Phase.mk q p') = 0
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    have heqderiv := heq.iteratedFDeriv ℝ k
    have hderiv := heqderiv.self_of_nhds
    have : iteratedFDeriv ℝ k (fun _ : GKEK.Pos d => (0 : ℝ)) p = 0 := by simp
    rw [hderiv]
    rw [this]
    simpa using hM

private noncomputable def poissonCutoff_momentumEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ENNReal) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonCutoff_momentumEmbedding_apply {d : ℕ} (p : GKEK.Pos d) :
    poissonCutoff_momentumEmbedding p = GKEK.Phase.mk 0 p := by
  simp [poissonCutoff_momentumEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem poissonCutoff_momentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      poissonCutoff_momentumEmbedding p := by
  have h := poissonCutoff_momentumEmbedding.hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [poissonCutoff_momentumEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem poissonCutoff_phaseMomentumPartial_eq_fderiv {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hχ : DifferentiableAt ℝ χ x) :
    GKEK.phaseMomentumPartial χ i x =
      fderiv ℝ χ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let E : GKEK.Pos d →L[ℝ] GKEK.Phase d := poissonCutoff_momentumEmbedding
  have hE := poissonCutoff_momentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ENNReal) x
  have hχx : DifferentiableAt ℝ χ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hχ
  have hcomp := hχx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  calc
    GKEK.phaseMomentumPartial χ i x =
        fderiv ℝ (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ χ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      change (fderiv ℝ (χ ∘ fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p)
        (EuclideanSpace.single i 1) = _
      rw [hderiv]
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
    _ = fderiv ℝ χ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hpoint]

private noncomputable def poissonCutoff_weakMomentumGradientMap {d : ℕ} :
    (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] GKEK.Pos d :=
  (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (Fₗ' := GKEK.Pos d →L[ℝ] ℝ)
      poissonCutoff_momentumEmbedding).comp
      (ContinuousLinearMap.compL ℝ (GKEK.Pos d) (GKEK.Phase d) ℝ))

private theorem poissonCutoff_weakMomentumGradientMap_apply {d : ℕ}
    (L : GKEK.Phase d →L[ℝ] ℝ) :
    poissonCutoff_weakMomentumGradientMap L =
      (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        (L.comp poissonCutoff_momentumEmbedding) := by
  simp [poissonCutoff_weakMomentumGradientMap, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.apply_apply]

private noncomputable def poissonCutoff_weakMomentumGradient {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (x : GKEK.Phase d) : GKEK.Pos d :=
  poissonCutoff_weakMomentumGradientMap (fderiv ℝ χ x)

private theorem poissonCutoff_weakMomentumGradient_eq_gradPχ {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hχ : DifferentiableAt ℝ χ x) :
    poissonCutoff_weakMomentumGradient χ x =
      gradient (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p := by
  apply (InnerProductSpace.toDual ℝ (GKEK.Pos d)).injective
  have hslice := poissonCutoff_momentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ENNReal) x
  have hχx : DifferentiableAt ℝ χ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hχ
  have hchain := (hχx.hasFDerivAt.comp x.p hslice).fderiv
  ext v
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_gradient_left]
  simp only [poissonCutoff_weakMomentumGradient,
    poissonCutoff_weakMomentumGradientMap_apply, InnerProductSpace.toDual_symm_apply]
  have hchain' :
      fderiv ℝ (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p =
        (fderiv ℝ χ (GKEK.Phase.mk x.q x.p)).comp poissonCutoff_momentumEmbedding := by
    simpa only [Function.comp_def] using hchain
  have hbase : fderiv ℝ χ x = fderiv ℝ χ (GKEK.Phase.mk x.q x.p) :=
    congrArg (fun y => fderiv ℝ χ y) hpoint.symm
  calc
    ((fderiv ℝ χ x).comp poissonCutoff_momentumEmbedding) v =
        ((fderiv ℝ χ (GKEK.Phase.mk x.q x.p)).comp poissonCutoff_momentumEmbedding) v := by
          rw [hbase]
    _ = fderiv ℝ (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p v := by
          rw [← hchain']

set_option linter.style.haveILetI false in
private theorem poissonCutoff_hasWeakMomentumGradient {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (L : NNReal) (hLip : LipschitzWith L χ)
    (hχbound : ∀ x, ‖χ x‖ ≤ 1) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ χ G ∧
      G =ᵐ[volume] (fun x => gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p) := by
  let G : GKEK.Phase d → GKEK.Pos d := fun x => poissonCutoff_weakMomentumGradient χ x
  let T : (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] GKEK.Pos d :=
    poissonCutoff_weakMomentumGradientMap
  have hGmeas : Measurable G := by
    change Measurable (fun x => T (fderiv ℝ χ x))
    exact T.measurable_comp (measurable_fderiv ℝ χ)
  have hGbound : ∀ x, ‖G x‖ ≤ ‖T‖ * (L : ℝ) := by
    intro x
    change ‖T (fderiv ℝ χ x)‖ ≤ ‖T‖ * (L : ℝ)
    calc
      ‖T (fderiv ℝ χ x)‖ ≤ ‖T‖ * ‖fderiv ℝ χ x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (L : ℝ) := by
        exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg T)
  have hdiff : ∀ᵐ x : GKEK.Phase d ∂volume, DifferentiableAt ℝ χ x := by
    filter_upwards [hLip.locallyLipschitz.locallyLipschitzOn.ae_differentiableAt_of_mem
        (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  have hGae : G =ᵐ[volume]
      (fun x => gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p) := by
    filter_upwards [hdiff] with x hx
    exact poissonCutoff_weakMomentumGradient_eq_gradPχ χ x hx
  have hweak : TauCeti.HasWeakFDerivOn volume
      (⟨Set.univ, isOpen_univ⟩ : TopologicalSpace.Opens (GKEK.Phase d)) χ (fderiv ℝ χ) := by
    simpa using hLip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  refine ⟨G, ?_, hGae⟩
  refine ⟨isOpen_univ, hGmeas.aestronglyMeasurable, ?_, ?_, ?_⟩
  · intro K hK hKD
    letI instEqPoissonCutoffWeakMomentumGradientFiniteMeasure :
        IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact MemLp.of_bound (hLip.continuous.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) 1 <| Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs] using hχbound x
  · intro K hK hKD
    letI instEqPoissonCutoffWeakMomentumGradientFiniteMeasure :
        IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact MemLp.of_bound (hGmeas.aestronglyMeasurable.mono_measure
      Measure.restrict_le_self) (‖T‖ * (L : ℝ)) <| Filter.Eventually.of_forall hGbound
  · intro φ hφ hφsupport i
    let Ω : TopologicalSpace.Opens (GKEK.Phase d) := ⟨Set.univ, isOpen_univ⟩
    let ψ : TestFunction Ω ℝ ⊤ := ⟨φ, hφ.1, hφ.2, Set.subset_univ _⟩
    let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hline := hweak.hasWeakLineDerivOn v
    have hraw := hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hpartial (x : GKEK.Phase d) :
        lineDeriv ℝ φ x v = GKEK.phaseMomentumPartial φ i x := by
      have hline' : lineDeriv ℝ φ x v = fderiv ℝ φ x v :=
        (hφ.1.differentiable (by simp) x).lineDeriv_eq_fderiv
      rw [hline']
      exact (poissonCutoff_phaseMomentumPartial_eq_fderiv φ i x
        (hφ.1.differentiable (by simp) x)).symm
    have hcoord : ∀ᵐ x : GKEK.Phase d ∂volume,
        G x i = fderiv ℝ χ x v := by
      filter_upwards [hGae, hdiff] with x hx hχx
      rw [hx]
      calc
        gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p i =
            inner ℝ (gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p)
              (EuclideanSpace.single i 1) := by
                symm
                rw [EuclideanSpace.inner_single_right]
                simp
        _ = fderiv ℝ (fun p => χ (GKEK.Phase.mk x.q p)) x.p
              (EuclideanSpace.single i 1) := inner_gradient_left
        _ = fderiv ℝ χ x v :=
          poissonCutoff_phaseMomentumPartial_eq_fderiv χ i x hχx
    have hleft : (∫ x, χ x * GKEK.phaseMomentumPartial φ i x ∂volume) =
        ∫ x, lineDeriv ℝ φ x v * χ x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hpartial x]
      ring
    have hright : (∫ x, φ x * fderiv ℝ χ x v ∂volume) =
        ∫ x, G x i * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards [hcoord] with x hx
      rw [hx]
      ring
    have hraw' : (∫ x, lineDeriv ℝ φ x v * χ x ∂volume) =
        -∫ x, φ x * fderiv ℝ χ x v ∂volume := by
      simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using hraw
    simp only [MeasureTheory.setIntegral_univ]
    calc
      ∫ x, χ x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x, lineDeriv ℝ φ x v * χ x ∂volume := hleft
      _ = -∫ x, φ x * fderiv ℝ χ x v ∂volume := hraw'
      _ = -∫ x, G x i * φ x ∂volume := by rw [hright]

private theorem poissonCutoff_gradPχ_zero_of_outside_supportclosure {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (q p : GKEK.Pos d)
    (hx : GKEK.Phase.mk q p ∉ closure (Function.support χ)) :
    gradient (fun p' => χ (GKEK.Phase.mk q p')) p = 0 := by
  let fiber : GKEK.Pos d → GKEK.Phase d := fun p' => GKEK.Phase.mk q p'
  have hfiber : Continuous fiber := by
    change Continuous (fun p' : GKEK.Pos d => WithLp.toLp 2 (q, p'))
    exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hnear : fiber ⁻¹' (closure (Function.support χ))ᶜ ∈ 𝓝 p :=
    hfiber.continuousAt.preimage_mem_nhds
      (isClosed_closure.isOpen_compl.mem_nhds hx)
  have heq : (fun p' => χ (fiber p')) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
    filter_upwards [hnear] with p' hp'
    have hnot : fiber p' ∉ Function.support χ := fun hs => hp' (subset_closure hs)
    change χ (fiber p') = 0
    by_contra hne
    exact hnot (Function.mem_support.mpr hne)
  have hgrad := heq.gradient_eq
  simpa [fiber] using hgrad

private theorem poissonCutoff_gradPχ_support {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₁ b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ)
    (hθ_one : ∀ t, t ≤ b₁ → θ t = 1)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0) :
    tsupport (fun x : GKEK.Phase d =>
      gradient (fun p => GKEK.Internal.Wells.poissonCutoff U W θ (GKEK.Phase.mk x.q p)) x.p) ⊆
        W ∩ {x | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  let gradPχ : GKEK.Phase d → GKEK.Pos d := fun x =>
    gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p
  have hham_lip := poissonCutoff_ham_locallyLipschitz U hU_lip
  obtain ⟨hKcompact, hKW⟩ := GKEK.Internal.Wells.poissonCutoff_compactSupportIn
    U W θ b₂ b₃ hθ_zero hW_open hWcompact hham_lip.continuous hfrontier hb₂b₃
  have henergy : ∀ q : GKEK.Pos d, Continuous
      (fun p : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q p)) := by
    intro q
    have hphase : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
      change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (q, p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact hham_lip.continuous.comp hphase
  have hgrad_zero_low (q p : GKEK.Pos d)
      (hE : GKEK.ham U (GKEK.Phase.mk q p) < b₁)
      (hxW : GKEK.Phase.mk q p ∈ W) :
      gradient (fun p' => χ (GKEK.Phase.mk q p')) p = 0 := by
    let fiber : GKEK.Pos d → GKEK.Phase d := fun p' => GKEK.Phase.mk q p'
    have hfiber : Continuous fiber := by
      change Continuous (fun p' : GKEK.Pos d => WithLp.toLp 2 (q, p'))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hnearW : fiber ⁻¹' W ∈ 𝓝 p :=
      hfiber.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hxW)
    have hnearE : (fun p' => GKEK.ham U (fiber p')) ⁻¹' Set.Iio b₁ ∈ 𝓝 p :=
      (henergy q).continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hE)
    have heq : (fun p' => χ (fiber p')) =ᶠ[𝓝 p] fun _ => (1 : ℝ) := by
      filter_upwards [hnearW, hnearE] with p' hp' hE'
      change GKEK.Internal.Wells.poissonCutoff U W θ (fiber p') = 1
      rw [GKEK.Internal.Wells.poissonCutoff_of_mem U W θ (fiber p') hp']
      exact hθ_one _ hE'.le
    simpa using heq.gradient_eq
  have hgrad_zero_high (q p : GKEK.Pos d)
      (hE : b₂ < GKEK.ham U (GKEK.Phase.mk q p))
      (hxW : GKEK.Phase.mk q p ∈ W) :
      gradient (fun p' => χ (GKEK.Phase.mk q p')) p = 0 := by
    let fiber : GKEK.Pos d → GKEK.Phase d := fun p' => GKEK.Phase.mk q p'
    have hfiber : Continuous fiber := by
      change Continuous (fun p' : GKEK.Pos d => WithLp.toLp 2 (q, p'))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).continuous.comp
        (continuous_const.prodMk continuous_id)
    have hnearW : fiber ⁻¹' W ∈ 𝓝 p :=
      hfiber.continuousAt.preimage_mem_nhds (hW_open.mem_nhds hxW)
    have hnearE : (fun p' => GKEK.ham U (fiber p')) ⁻¹' Set.Ioi b₂ ∈ 𝓝 p :=
      (henergy q).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hE)
    have heq : (fun p' => χ (fiber p')) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [hnearW, hnearE] with p' hp' hE'
      change GKEK.Internal.Wells.poissonCutoff U W θ (fiber p') = 0
      rw [GKEK.Internal.Wells.poissonCutoff_of_mem U W θ (fiber p') hp']
      exact hθ_zero _ hE'.le
    simpa using heq.gradient_eq
  have hsuppK : Function.support gradPχ ⊆ closure (Function.support χ) := by
    intro x hx
    by_contra hxK
    have hzero := poissonCutoff_gradPχ_zero_of_outside_supportclosure χ x.q x.p hxK
    exact (Function.mem_support.mp hx) (by simpa [gradPχ] using hzero)
  have hsuppBand : Function.support gradPχ ⊆
      {x | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
    intro x hx
    have hxW := hKW (hsuppK hx)
    constructor
    · by_contra hnot
      have hzero := hgrad_zero_low x.q x.p (lt_of_not_ge hnot) hxW
      exact (Function.mem_support.mp hx) (by simpa [gradPχ, χ] using hzero)
    · by_contra hnot
      have hzero := hgrad_zero_high x.q x.p (lt_of_not_ge hnot) hxW
      exact (Function.mem_support.mp hx) (by simpa [gradPχ, χ] using hzero)
  have hbandClosed : IsClosed
      {x : GKEK.Phase d | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
    change IsClosed (GKEK.ham U ⁻¹' Set.Icc b₁ b₂)
    exact isClosed_Icc.preimage hham_lip.continuous
  have hclosed : IsClosed (closure (Function.support χ) ∩
      {x : GKEK.Phase d | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂}) :=
    isClosed_closure.inter hbandClosed
  have htsupport : tsupport gradPχ ⊆ closure (Function.support χ) ∩
      {x : GKEK.Phase d | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
    exact closure_minimal (Set.subset_inter hsuppK hsuppBand) hclosed
  intro x hx
  rcases htsupport hx with ⟨hxK, hxBand⟩
  exact ⟨hKW hxK, hxBand⟩

private theorem poissonCutoff_ham_derivative_along_hamiltonian {d : ℕ}
    (U : GKEK.Pos d → ℝ) (x : GKEK.Phase d)
    (hU : DifferentiableAt ℝ U x.q) :
    DifferentiableAt ℝ (GKEK.ham U) x ∧
      fderiv ℝ (GKEK.ham U) x (GKEK.Phase.mk x.p (-gradient U x.q)) = 0 := by
  let qCLM : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap
  let pCLM : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap
  have hqCLM (y : GKEK.Phase d) : qCLM y = y.q := rfl
  have hpCLM (y : GKEK.Phase d) : pCLM y = y.p := rfl
  let v : GKEK.Phase d := GKEK.Phase.mk x.p (-gradient U x.q)
  let kinetic : GKEK.Pos d → ℝ := fun p => ‖p‖ ^ 2 / 2
  have hkinetic_smooth : ContDiff ℝ 1 kinetic := by
    have hnorm : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
    exact (hnorm.of_le (by simp)).div_const (2 : ℝ)
  have hkineticDiff : DifferentiableAt ℝ kinetic x.p :=
    (hkinetic_smooth.differentiable (by norm_num)) x.p
  have hkineticDeriv : fderiv ℝ kinetic x.p = innerSL ℝ x.p := by
    have hnorm : ContDiff ℝ ∞ (fun p : GKEK.Pos d => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
    have hnormDiff : DifferentiableAt ℝ (fun p : GKEK.Pos d => ‖p‖ ^ 2) x.p :=
      (hnorm.differentiable (by simp)) x.p
    have hkineticEq : kinetic = fun p : GKEK.Pos d => ‖p‖ ^ 2 * (2 : ℝ)⁻¹ := by
      funext p
      ring
    rw [hkineticEq, fderiv_mul_const hnormDiff (2 : ℝ)⁻¹, fderiv_norm_sq_apply]
    ext w
    simp [innerSL_apply_apply]
  have hkineticFDeriv : HasFDerivAt kinetic (innerSL ℝ x.p) x.p := by
    convert hkineticDiff.hasFDerivAt using 1
    exact hkineticDeriv.symm
  have hcancel : fderiv ℝ U x.q x.p + inner ℝ x.p (-gradient U x.q) = 0 := by
    rw [← toDual_gradient]
    simp [inner_neg_right]
  have hpotential : HasFDerivAt (fun y : GKEK.Phase d => U (qCLM y))
      ((fderiv ℝ U x.q).comp qCLM) x := by
    simpa only [Function.comp_def, hqCLM] using
      hU.hasFDerivAt.comp x (qCLM.hasFDerivAt (x := x))
  have hkinetic : HasFDerivAt (fun y : GKEK.Phase d => kinetic (pCLM y))
      ((innerSL ℝ x.p).comp pCLM) x := by
    simpa only [Function.comp_def, hpCLM] using
      hkineticFDeriv.comp x (pCLM.hasFDerivAt (x := x))
  have hhamEq : GKEK.ham U =
      fun y : GKEK.Phase d => U (qCLM y) + kinetic (pCLM y) := by
    funext y
    simp only [GKEK.ham, kinetic, hqCLM y, hpCLM y]
  have hhamF : HasFDerivAt (GKEK.ham U)
      (((fderiv ℝ U x.q).comp qCLM) + ((innerSL ℝ x.p).comp pCLM)) x := by
    rw [hhamEq]
    exact hpotential.add hkinetic
  refine ⟨hhamF.differentiableAt, ?_⟩
  rw [hhamF.fderiv]
  change (((fderiv ℝ U x.q).comp qCLM) v + ((innerSL ℝ x.p).comp pCLM) v) = 0
  simp [hqCLM, hpCLM, v, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem poissonCutoff_potential_differentiable_ae {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) :
    ∀ᵐ x : GKEK.Phase d ∂volume, DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : GKEK.Pos d ∂(volume : Measure (GKEK.Pos d)),
      DifferentiableAt ℝ U q :=
    (hU_lip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ).mono (fun q hq => hq (Set.mem_univ q))
  let P : GKEK.Pos d × GKEK.Pos d → Prop := fun z => DifferentiableAt ℝ U z.1
  have hPmeas : MeasurableSet {z : GKEK.Pos d × GKEK.Pos d | P z} := by
    exact (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hprod : ∀ᵐ z : GKEK.Pos d × GKEK.Pos d ∂(volume.prod volume), P z := by
    rw [Measure.ae_prod_iff_ae_ae hPmeas]
    filter_upwards [hq] with q hq
    exact Filter.Eventually.of_forall fun p => hq
  have hmp : MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
      volume (volume.prod volume) := by
    have h := WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
    refine ⟨h.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) = volume := h.map_eq
      _ = volume.prod volume := MeasureTheory.Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d)
  have hprodMap : ∀ᵐ z : GKEK.Pos d × GKEK.Pos d ∂(volume.map
      (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)), P z := by
    rw [hmp.map_eq]
    exact hprod
  have hphase := (ae_map_iff hmp.measurable.aemeasurable hPmeas).mp hprodMap
  simpa [P, GKEK.Phase.q] using hphase

private theorem poissonCutoff_transport_derivative_zero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (b₂ b₃ : ℝ) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0) :
    ∀ᵐ x : GKEK.Phase d ∂volume,
      (fderiv ℝ (GKEK.Internal.Wells.poissonCutoff U W θ) x)
        (GKEK.Phase.mk x.p (-gradient U x.q)) = 0 := by
  let χ := GKEK.Internal.Wells.poissonCutoff U W θ
  have hham_lip := poissonCutoff_ham_locallyLipschitz U hU_lip
  obtain ⟨_hKcompact, hKW⟩ := GKEK.Internal.Wells.poissonCutoff_compactSupportIn
    U W θ b₂ b₃ hθ_zero hW_open hWcompact hham_lip.continuous hfrontier hb₂b₃
  filter_upwards [poissonCutoff_potential_differentiable_ae U hU_lip] with x hUdiff
  by_cases hx : x ∈ closure (Function.support χ)
  · have hxW := hKW hx
    have hnear : W ∈ 𝓝 x := hW_open.mem_nhds hxW
    have heq : χ =ᶠ[𝓝 x] (fun y => θ (GKEK.ham U y)) := by
      filter_upwards [hnear] with y hy
      exact GKEK.Internal.Wells.poissonCutoff_of_mem U W θ y hy
    have hhamInfo := poissonCutoff_ham_derivative_along_hamiltonian U x hUdiff
    have hθdiff : DifferentiableAt ℝ θ (GKEK.ham U x) :=
      (hθ_smooth.differentiable (by simp)) (GKEK.ham U x)
    have hchain := fderiv_comp (𝕜 := ℝ) x hθdiff hhamInfo.1
    have hchain' : fderiv ℝ (fun y => θ (GKEK.ham U y)) x =
        (fderiv ℝ θ (GKEK.ham U x)).comp (fderiv ℝ (GKEK.ham U) x) := by
      simpa only [Function.comp_def] using hchain
    calc
      fderiv ℝ χ x (GKEK.Phase.mk x.p (-gradient U x.q)) =
          fderiv ℝ (fun y => θ (GKEK.ham U y)) x
            (GKEK.Phase.mk x.p (-gradient U x.q)) := by
              rw [heq.fderiv_eq]
      _ = 0 := by
          rw [hchain']
          simp [hhamInfo.2]
  · have hnear : (closure (Function.support χ))ᶜ ∈ 𝓝 x :=
      isClosed_closure.isOpen_compl.mem_nhds hx
    have heq : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hnear] with y hy
      have hnot : y ∉ Function.support χ := fun hs => hy (subset_closure hs)
      change χ y = 0
      by_contra hne
      exact hnot (Function.mem_support.mpr hne)
    rw [heq.fderiv_eq]
    simp

private theorem poissonCutoff_one_on_Q {d : ℕ}
    (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d)) (θ : ℝ → ℝ)
    (b₁ : ℝ) (hθ_one : ∀ t, t ≤ b₁ → θ t = 1)
    (Q : Set (GKEK.Phase d))
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hQinW : closure Q ⊆ W) :
    ∀ x ∈ Q, GKEK.Internal.Wells.poissonCutoff U W θ x = 1 := by
  intro x hx
  have hxclosure : x ∈ closure Q := subset_closure hx
  have hxW : x ∈ W := hQinW hxclosure
  have henergy : GKEK.ham U x < b₁ := hQsub hxclosure
  rw [GKEK.Internal.Wells.poissonCutoff_of_mem U W θ x hxW]
  exact hθ_one _ henergy.le

/-- All regularity, support, weak-gradient, transport, and plateau properties of the local Poisson
cutoff (equation (eq:poisson-cutoff-properties)). -/
theorem poisson_cutoff_properties {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W : Set (GKEK.Phase d)) (hW_open : IsOpen W)
    (hWcompact : IsCompact (closure W))
    (b₁ b₂ b₃ : ℝ) (hb₁b₂ : b₁ < b₂) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (θ : ℝ → ℝ) (hθ_smooth : ContDiff ℝ ∞ θ)
    (hθ_bounds : ∀ t, 0 ≤ θ t ∧ θ t ≤ 1)
    (hθ_one : ∀ t, t ≤ b₁ → θ t = 1)
    (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0)
    (Q : Set (GKEK.Phase d))
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hQinW : closure Q ⊆ W) :
    let χ := GKEK.Internal.Wells.poissonCutoff U W θ
    let gradPχ : GKEK.Phase d → GKEK.Pos d :=
      fun x => gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |χ x - χ y| ≤ C * dist x y) ∧
    (∀ q, ContDiff ℝ ∞ (fun p => χ (GKEK.Phase.mk q p))) ∧
    (∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q p,
      ‖iteratedFDeriv ℝ (n + 1) (fun p => χ (GKEK.Phase.mk q p)) p‖ ≤ M) ∧
    (∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ χ G ∧
      G =ᵐ[volume] gradPχ ∧
      tsupport gradPχ ⊆ W ∩ {x | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂}) ∧
    (∀ᵐ x ∂volume,
      (fderiv ℝ χ x) (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) ∧
    ∀ x ∈ Q, χ x = 1 := by
  let χ : GKEK.Phase d → ℝ := GKEK.Internal.Wells.poissonCutoff U W θ
  let gradPχ : GKEK.Phase d → GKEK.Pos d := fun x =>
    gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p
  have _hlevelOrder : b₁ < b₂ := hb₁b₂
  have hLipExists := poissonCutoff_lipschitz U hU_lip W hW_open hWcompact
    b₂ b₃ hb₂b₃ hfrontier θ hθ_smooth hθ_zero hθ_bounds
  have hχbounds := poissonCutoff_bounds U W θ hθ_bounds
  have hχnorm : ∀ x, ‖χ x‖ ≤ 1 := by
    intro x
    have hx := hχbounds x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  rcases hLipExists with ⟨C, hC, hLipBound⟩
  refine ⟨⟨C, hC, hLipBound⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact poissonCutoff_fiber_smooth U hU_lip W hW_open hWcompact
      b₂ b₃ hb₂b₃ hfrontier θ hθ_smooth hθ_zero
  · exact poissonCutoff_fiber_deriv_bounds U hU_lip W hW_open hWcompact
      b₂ b₃ hb₂b₃ hfrontier θ hθ_smooth hθ_zero
  · let L : NNReal := ⟨C, hC⟩
    have hLip : LipschitzWith L χ := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq]
      exact hLipBound x y
    obtain ⟨G, hweak, hGae⟩ := poissonCutoff_hasWeakMomentumGradient χ L hLip hχnorm
    refine ⟨G, hweak, ?_, ?_⟩
    · simpa [gradPχ] using hGae
    · simpa [χ, gradPχ] using poissonCutoff_gradPχ_support U hU_lip W hW_open
        hWcompact b₁ b₂ b₃ hb₂b₃ hfrontier θ hθ_one hθ_zero
  · simpa [χ] using poissonCutoff_transport_derivative_zero U hU_lip W hW_open
      hWcompact b₂ b₃ hb₂b₃ hfrontier θ hθ_smooth hθ_zero
  · simpa [χ] using poissonCutoff_one_on_Q U W θ b₁ hθ_one Q hQsub hQinW

end GKEK.Internal.Wells

end
