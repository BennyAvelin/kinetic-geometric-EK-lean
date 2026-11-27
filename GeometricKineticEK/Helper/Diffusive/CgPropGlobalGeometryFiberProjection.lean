/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities

/-! # Global access tube fiber projection -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology Set
open scoped Topology Module.Oriented.Arbitrary

private theorem fiberProjection_chartMetricGram {d m : ℕ}
    (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (D : EuclideanSpace ℝ (Fin m) →L[ℝ] GKEK.Phase d) :
    Real.sqrt (Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1)))) =
      ((P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m).comp D).normDet := by
  let Dchart := (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart m).comp D
  have hdet := LinearMap.normDet_sq_eq_det_gram Dchart.toLinearMap
    (EuclideanSpace.basisFun (Fin m) ℝ)
  have hdet' : Dchart.normDet ^ 2 =
      (Matrix.gram ℝ (fun i : Fin m => Dchart ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    simpa using hdet
  have hmatrix : Matrix.det (fun i j : Fin m =>
      GKEK.Internal.Assembly.ekChartMetric P
        (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))) =
      (Matrix.gram ℝ (fun i : Fin m => Dchart ((EuclideanSpace.basisFun (Fin m) ℝ) i))).det := by
    congr 1
    ext i j
    simp [Dchart, GKEK.Internal.Assembly.ekChartMetric, Matrix.gram_apply,
      EuclideanSpace.basisFun_apply]
  rw [hmatrix, ← hdet']
  simp [Dchart, Real.sqrt_sq_eq_abs, abs_of_nonneg (LinearMap.normDet_nonneg _)]


set_option linter.style.haveILetI false in
private theorem fiberProjection_normDet_le_of_bound
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C * ‖x‖)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    f.normDet ≤ C ^ Module.finrank ℝ E := by
  classical
  let n := Module.finrank ℝ E
  have hDim' : n = Module.finrank ℝ F := hDim
  letI fiberProjectionFactDim : Fact (Module.finrank ℝ F = n) := ⟨hDim'.symm⟩
  letI fiberProjectionOriented : Module.Oriented ℝ F (Fin n) := inferInstance
  let bE : OrthonormalBasis (Fin n) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr rfl)
  let bF : OrthonormalBasis (Fin n) ℝ F :=
    (stdOrthonormalBasis ℝ F).reindex (finCongr hDim'.symm)
  let o : Orientation ℝ F (Fin n) := Module.Oriented.positiveOrientation
  have hdet : f.normDet = |o.volumeForm (fun i => f (bE i))| := by
    rw [f.normDet_eq_norm_det_toMatrix bE bF]
    have hmatrix : (f.toMatrix bE.toBasis bF.toBasis).det =
        bF.toBasis.det (fun i => f (bE i)) := by
        rw [Module.Basis.det_apply]
        congr 1
        ext i j
        simp [LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
    rw [hmatrix, Real.norm_eq_abs, ← o.volumeForm_robust' bF (fun i => f (bE i))]
  calc
    f.normDet = |o.volumeForm (fun i => f (bE i))| := hdet
    _ ≤ ∏ i : Fin n, ‖f (bE i)‖ := o.abs_volumeForm_apply_le _
    _ ≤ ∏ _i : Fin n, C := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact norm_nonneg _
      · intro i hi
        simpa [bE, OrthonormalBasis.norm_eq_one] using hbound (bE i)
    _ = C ^ Module.finrank ℝ E := by simp [n]

private theorem fiberProjection_normDet_comp_le_of_bound
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    (f : E →ₗ[ℝ] G) (g : G →ₗ[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, ‖g x‖ ≤ C * ‖x‖)
    (hDim : Module.finrank ℝ E = Module.finrank ℝ F) :
    (g.comp f).normDet ≤ C ^ Module.finrank ℝ E * f.normDet := by
  classical
  by_cases hf : f.ker = ⊥
  · have hRank : Module.finrank ℝ f.range = Module.finrank ℝ E := by
      rw [← f.finrank_range_add_finrank_ker, hf, finrank_bot, add_zero]
    have hResBound : ∀ x : f.range, ‖g.domRestrict f.range x‖ ≤ C * ‖x‖ := by
      intro x
      simpa using hbound x.1
    have hResDim : Module.finrank ℝ f.range = Module.finrank ℝ F := hRank.trans hDim
    rw [LinearMap.normDet_comp]
    have hFactor := fiberProjection_normDet_le_of_bound
      (g.domRestrict f.range) C hC hResBound hResDim
    rw [hRank] at hFactor
    exact mul_le_mul_of_nonneg_right hFactor (LinearMap.normDet_nonneg f)
  · have hCompKer : (g.comp f).ker ≠ ⊥ := by
      intro heq
      apply hf
      apply le_antisymm
      · simpa [heq] using (LinearMap.ker_le_ker_comp f g)
      · exact bot_le
    rw [LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hCompKer,
      LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hf]
    positivity

private theorem fiberProjection_continuous_clm_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (x : E) :
    Continuous (fun L : E →L[ℝ] F => L x) := by
  have hlip : LipschitzWith ‖x‖₊ (fun L : E →L[ℝ] F => L x) := by
    refine LipschitzWith.of_dist_le_mul fun L₁ L₂ => ?_
    rw [dist_eq_norm]
    calc
      ‖L₁ x - L₂ x‖ = ‖(L₁ - L₂) x‖ := by rfl
      _ ≤ ‖L₁ - L₂‖ * ‖x‖ := (L₁ - L₂).le_opNorm x
      _ = ↑‖x‖₊ * dist L₁ L₂ := by simp [dist_eq_norm, mul_comm]
  exact hlip.continuous

private theorem fiberProjection_bridgeEnergyBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar rstar rtilde r0 : ℝ) (hScale : 0 < rtilde ∧ 100 * rtilde < rstar)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hIset : I = {s | g s < 4 * rtilde})
    (hYset : Y = {y | G y < rtilde})
    (hgConvex : ConvexOn ℝ Set.univ g) (hGConvex : ConvexOn ℝ Set.univ G)
    (hgNonneg : ∀ s, 0 ≤ g s) (hGNonneg : ∀ y, 0 ≤ G y)
    (hgZero : g 0 = 0) (hGZero : G 0 = 0)
    (hωMono : MonotoneOn omegaMod (Set.Icc 0 r0))
    (hωsmall : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar),
      0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8)
    (hRstarSmall : 4 * rstar < r0)
    (hSplit : ∀ s y, s ∈ I → y ∈ Y →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hstar - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y))
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hgs : g s ≤ 4 * rtilde) (hGy : G y ≤ rtilde) :
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) ≤
      Hstar + G y + omegaMod (G y) := by
  have hUcont : Continuous U := hUlip.continuous
  have hhamCont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d =>
      U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
    fun_prop
  have hr0 : rtilde < r0 := by nlinarith [hScale.2, hRstarSmall]
  have h4rt : 4 * rtilde < 4 * rstar := by nlinarith [hScale.2]
  let γ : ℝ → GKEK.Phase d := fun α =>
    z + P (WithLp.toLp 2 (α * s, α • y))
  have hγcont : Continuous γ := by fun_prop
  have hαBound : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      GKEK.ham U (γ α) ≤ Hstar + G y + omegaMod (G y) := by
    intro α hα
    have hαnonneg : 0 ≤ α := le_of_lt hα.1
    have hαle : α ≤ 1 := le_of_lt hα.2
    have hgContract : g (α * s) ≤ α * g s := by
      have hcv := hgConvex.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ s)
        (by linarith [hα.2]) (le_of_lt hα.1) (by ring : (1 - α) + α = 1)
      simpa [hgZero] using hcv
    have hGContract : G (α • y) ≤ α * G y := by
      have hcv := hGConvex.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
        (Set.mem_univ y) (by linarith [hα.2]) (le_of_lt hα.1)
        (by ring : (1 - α) + α = 1)
      simpa [hGZero] using hcv
    have hgsα : g (α * s) < 4 * rtilde := by
      calc
        g (α * s) ≤ α * g s := hgContract
        _ ≤ α * (4 * rtilde) := mul_le_mul_of_nonneg_left hgs hαnonneg
        _ < 4 * rtilde := by nlinarith [hScale.1, hα.2]
    have hGyα : G (α • y) < rtilde := by
      calc
        G (α • y) ≤ α * G y := hGContract
        _ ≤ α * rtilde := mul_le_mul_of_nonneg_left hGy hαnonneg
        _ < rtilde := by nlinarith [hScale.1, hα.2]
    have hsα : α * s ∈ I := by rw [hIset]; exact hgsα
    have hyα : α • y ∈ Y := by rw [hYset]; exact hGyα
    have hωgα : omegaMod (g (α * s)) ≤ g (α * s) / 8 :=
      (hωsmall _ ⟨hgNonneg _, le_trans hgsα.le h4rt.le⟩).2
    have hGαle : G (α • y) ≤ G y := by
      calc
        G (α • y) ≤ α * G y := hGContract
        _ ≤ G y := by nlinarith [hGNonneg y, hα.2]
    have hωGα : omegaMod (G (α • y)) ≤ omegaMod (G y) :=
      hωMono ⟨hGNonneg _, le_trans hGαle (le_trans hGy hr0.le)⟩
        ⟨hGNonneg _, le_trans hGy hr0.le⟩ hGαle
    have hsplitα := hSplit (α * s) (α • y) hsα hyα
    have herror := (abs_le.mp hsplitα).2
    have hhamUpper : GKEK.ham U (γ α) ≤
        Hstar - g (α * s) + G (α • y) +
          omegaMod (g (α * s)) + omegaMod (G (α • y)) := by
      dsimp [γ]
      linarith
    have hnonpos : -g (α * s) + omegaMod (g (α * s)) ≤ 0 := by
      linarith [hωgα, hgNonneg (α * s)]
    calc
      GKEK.ham U (γ α) ≤
          Hstar - g (α * s) + G (α • y) +
            omegaMod (g (α * s)) + omegaMod (G (α • y)) := hhamUpper
      _ ≤ Hstar + G y + omegaMod (G y) := by
        linarith [hnonpos, hGαle, hωGα]
  have hOneClosure : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (ne_of_lt (by norm_num : (0 : ℝ) < 1))]
    exact ⟨by norm_num, le_rfl⟩
  have hγone : γ 1 = z + P (WithLp.toLp 2 (s, y)) := by
    dsimp [γ]
    rw [one_mul, one_smul]
  have himageBound : γ '' Set.Ioo (0 : ℝ) 1 ⊆
      {x | GKEK.ham U x ≤ Hstar + G y + omegaMod (G y)} := by
    rintro x ⟨α, hα, rfl⟩
    exact hαBound α hα
  have hclosedBound : IsClosed {x | GKEK.ham U x ≤ Hstar + G y + omegaMod (G y)} :=
    isClosed_le hhamCont continuous_const
  have hγlimit : γ 1 ∈ closure (γ '' Set.Ioo (0 : ℝ) 1) :=
    image_closure_subset_closure_image hγcont ⟨1, hOneClosure, rfl⟩
  have hlimitBound := closure_minimal himageBound hclosedBound hγlimit
  simpa [hγone] using hlimitBound

end GKEK.Internal.Diffusive

open MeasureTheory Filter Topology Set
open scoped Topology

set_option maxHeartbeats 400000 in
-- The exact target contains nested cut, hypersurface, and chart Jacobians; the inverse-chart
-- derivative and determinant composition need this limit for the fixed global target.
set_option linter.style.longLine false in
/-- The fiber projection step in the proof of Proposition (cg:prop:global-geometry): the fixed
 access tube covers every admissible cut and has uniform tangential projection Jacobian bounds. -/
theorem GKEK.Internal.Diffusive.globalFiberProjection {d : ℕ} (hd : Module.finrank ℝ
  (GKEK.Phase d) = (2 * d - 1) + 1) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (z :
  GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar rtilde : ℝ)
  (hScale : 0 < rtilde ∧ 100 * rtilde < rstar) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2
  * d - 1)))) (N A B : Set (GKEK.Phase d)) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1))
  → ℝ) (omegaMod : ℝ → ℝ) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (hAccess :
  GKEK.Internal.Diffusive.AccessGeometry U z P g G rtilde Hstar I Y N A B phi₀ scMinus scPlus)
  (hProfiles : ∃ r0 : ℝ, 0 < r0 ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧ (∀ s, 0 ≤ g
  s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s : ℝ | g s < r0} ∧
  Bornology.IsBounded {y | G y < r0} ∧ 4 * rstar < r0 ∧ MonotoneOn omegaMod (Set.Icc 0 r0) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), 0 ≤ omegaMod t ∧ omegaMod t ≤ t / 8) ∧ Tendsto (fun t :
  ℝ => omegaMod t / t) (𝓝[>] (0 : ℝ)) (𝓝 0)) (hSplit : ∀ s y, s ∈ I → y ∈ Y → |GKEK.ham U (z +
  P (WithLp.toLp 2 (s,y))) - (Hstar - g s + G y)| ≤ omegaMod (g s) + omegaMod (G y)) : ∃
  tMinus sMinus sPlus tPlus : ℝ, tMinus < sMinus ∧ sMinus < sPlus ∧ sPlus < tPlus ∧ I =
  Set.Ioo sMinus sPlus ∧ ∃ Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d, ∃ Ψinv : GKEK.Phase d →
  GKEK.Chart (2 * d - 1), ∃ O : Set (GKEK.Chart (2 * d - 1)), ∃ V : Set (GKEK.Phase d), IsOpen
  O ∧ IsOpen V ∧ MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧ (∀ c ∈ O, Ψinv (Ψ c) = c) ∧ (∀ x ∈ V, Ψ
  (Ψinv x) = x) ∧ ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧ (WithLp.toLp 2 '' (Set.Icc
  tMinus tPlus ×ˢ closure Y)) ⊆ O ∧ (∀ c ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y), Ψ c = z
  + P c) ∧ Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y)) ⊆ interior A ∧ Ψ '' (WithLp.toLp 2
  '' ({tPlus} ×ˢ closure Y)) ⊆ interior B ∧ (∀ s ∈ Set.Icc tMinus sMinus, ∀ y ∈ closure Y,
  GKEK.ham U (Ψ (WithLp.toLp 2 (s,y))) ≤ Hstar - rtilde) ∧ (∀ s ∈ Set.Icc sPlus tPlus, ∀ y ∈
  closure Y, GKEK.ham U (Ψ (WithLp.toLp 2 (s,y))) ≤ Hstar - rtilde) ∧ ∃ CΨ ε₀ : ℝ, 0 < CΨ ∧ 0
  < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ S : Set (GKEK.Phase d), S ∈ GKEK.phaseCuts hd A B → (∀ y ∈ Y,
  ∃ t ∈ Set.Ioo tMinus tPlus, Ψ (WithLp.toLp 2 (t,y)) ∈ S) ∧ ∀ φ : EuclideanSpace ℝ (Fin (2 *
  d - 1)) → GKEK.Phase d, ∀ Vφ : Set (EuclideanSpace ℝ (Fin (2 * d - 1))), IsOpen Vφ →
  ContDiffOn ℝ 1 φ Vφ → Set.InjOn φ Vφ → (∀ u ∈ Vφ, DifferentiableAt ℝ φ u ∧
  Function.Injective (fderiv ℝ φ u)) → φ '' Vφ ⊆ S → ∀ u ∈ Vφ, φ u ∈ V → φ u ∈ Ψ ''
  (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y)) → let Pi := fun v : GKEK.Phase d => (WithLp.ofLp (Ψinv v)).2; let y := (WithLp.ofLp (Ψinv (φ u))).2; let Jproj := (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) => Pi (φ v)) u).normDet; let Jmetric := Real.sqrt (Matrix.det (fun i j : Fin (2 * d - 1) => GKEK.Internal.Assembly.ekChartMetric P (fderiv ℝ φ u (EuclideanSpace.single i 1)) (fderiv ℝ φ u (EuclideanSpace.single j 1)))); 0 ≤ Jproj ∧ 0 ≤ Jmetric ∧ (φ u ∈ Ψ '' (WithLp.toLp 2 '' (Set.Icc sMinus sPlus ×ˢ closure Y)) → Jproj ≤ Jmetric) ∧ Jproj ≤ CΨ * Jmetric ∧ Real.exp ( - (Hstar + G y + omegaMod (G y)) / ε) * Jproj ≤ Real.exp ( - GKEK.ham U (φ u) / ε) * Jmetric := by
  classical
  rcases hAccess with ⟨tMinus, sMinus, sPlus, tPlus, hr, hH, ht1, ht2, ht3,
    hI, hIset, hYset, hsc, hN, hphi, hphiRange, hphiLeft, hphiRight, hphiStrict,
    hphiZero, hphiDeriv, hDisjoint, hTerminalHeight, hTube⟩
  rcases hTube with ⟨Ψ, Ψinv, O, V, ζ, hζBounds, hO, hV, hTubeSubset,
    hMaps, hMapsInv, hInvLeft, hInvRight, hΨCont, hΨinvCont, hChart, hFaceA,
    hFaceB, hLowLeft, hLowRight, hζCompact, hζCont, hζRange, hζBridge,
    hζSupport, hζRegular⟩
  rcases hProfiles with ⟨r0, hr0, hgConvex, hGConvex, hgNonneg, hGNonneg,
    hgZero, hGZero, hgSublevelBounded, hGSublevelBounded, hRstarSmall,
    hωMono, hωsmall, hωlimit⟩
  have hUcont : Continuous U := hUlip.continuous
  have hhamCont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d =>
      U ((WithLp.ofLp x).1) + ‖(WithLp.ofLp x).2‖ ^ 2 / 2)
    fun_prop
  have hYbounded : Bornology.IsBounded (closure Y) := by
    have hYsub : Y ⊆ {y | G y < r0} := by
      intro y hy
      rw [hYset] at hy
      change G y < rtilde at hy
      change G y < r0
      linarith [hScale.2, hRstarSmall]
    exact (hGSublevelBounded.subset hYsub).closure
  have hYcompact : IsCompact (closure Y) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hYbounded
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGConvex.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    rw [hI]
    exact isOpen_Ioo
  have hYopen : IsOpen Y := by
    rw [hYset]
    exact isOpen_lt hGcont continuous_const
  let core : Set (GKEK.Chart (2 * d - 1)) :=
    WithLp.toLp 2 '' (I ×ˢ Y)
  have hcoreOpen : IsOpen core := by
    change IsOpen ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm '' (I ×ˢ Y))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm.isOpenMap _ (hIopen.prod hYopen)
  let toChart : (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) ≃L[ℝ]
      GKEK.Chart (2 * d - 1) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin (2 * d - 1)))).symm
  have hcoreClosureExact : closure core = toChart '' closure (I ×ˢ Y) := by
    change closure (toChart '' (I ×ˢ Y)) = toChart '' closure (I ×ˢ Y)
    exact (toChart.toHomeomorph.image_closure _).symm
  have hchartCompact : IsCompact
      (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y)) := by
    apply (isCompact_Icc.prod hYcompact).image_of_continuousOn
    exact (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).continuousOn
  let tubePhase : Set (GKEK.Phase d) :=
    Ψ '' (WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y))
  have htubePhaseCompact : IsCompact tubePhase := by
    apply hchartCompact.image_of_continuousOn
    exact hΨCont.continuousOn.mono hTubeSubset
  have htubePhaseV : tubePhase ⊆ V := by
    intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    exact hMaps (hTubeSubset hc)
  have hΨinvFderivCont :
      ContinuousOn (fun x : GKEK.Phase d => ‖fderiv ℝ Ψinv x‖) tubePhase := by
    apply (continuous_norm.comp_continuousOn
      (hΨinvCont.continuousOn_fderiv_of_isOpen hV (by norm_num))).mono htubePhaseV
  obtain ⟨M, hM⟩ := htubePhaseCompact.exists_bound_of_continuousOn hΨinvFderivCont
  have hTubeNonempty : tubePhase.Nonempty := by
    have hzeroY : (0 : EuclideanSpace ℝ (Fin (2 * d - 1))) ∈ closure Y := by
      apply subset_closure
      rw [hYset]
      simpa [hGZero] using (show 0 < rtilde from hr)
    have hpair : (tMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈
        Set.Icc tMinus tPlus ×ˢ closure Y := by
      exact ⟨⟨le_rfl, le_of_lt (by linarith [ht1, ht2, ht3])⟩, hzeroY⟩
    have hchart : WithLp.toLp 2 (tMinus, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))) ∈
        WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y) :=
      ⟨(tMinus, 0), hpair, rfl⟩
    refine ⟨Ψ (WithLp.toLp 2 (tMinus, 0)), ?_⟩
    exact ⟨WithLp.toLp 2 (tMinus, 0), hchart, rfl⟩
  have hMnonneg : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hTubeNonempty
    have := hM x hx
    linarith [norm_nonneg (‖fderiv ℝ Ψinv x‖)]
  let C0 : ℝ := M * ‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖
  let CΨ : ℝ := max 1 (C0 ^ (2 * d - 1))
  let ε₀ : ℝ := rtilde / CΨ
  have hC0 : 0 ≤ C0 := mul_nonneg hMnonneg (norm_nonneg _)
  have hCΨpos : 0 < CΨ := by positivity
  have hCΨpow : C0 ^ (2 * d - 1) ≤ CΨ := le_max_right _ _
  have hε₀pos : 0 < ε₀ := div_pos hr hCΨpos
  have hIclosure : closure I = Set.Icc sMinus sPlus := by
    rw [hI, closure_Ioo (ne_of_lt ht2)]
  have hgcont : Continuous g := continuousOn_univ.mp
    (hgConvex.continuousOn isOpen_univ)
  have hgsClosureBound : closure I ⊆ {s | g s ≤ 4 * rtilde} := by
    apply closure_minimal ?_ (isClosed_le hgcont continuous_const)
    rw [hIset]
    intro s hs
    exact le_of_lt hs
  have hGyClosureBound : closure Y ⊆ {y | G y ≤ rtilde} := by
    apply closure_minimal ?_ (isClosed_le hGcont continuous_const)
    rw [hYset]
    intro y hy
    exact le_of_lt hy
  have hclosureIaccess : closure I ⊆ Set.Icc tMinus tPlus := by
    rw [hIclosure]
    intro s hs
    exact ⟨le_trans (le_of_lt ht1) hs.1, le_trans hs.2 (le_of_lt ht3)⟩
  have hcoreClosedTube :
      core ⊆ WithLp.toLp 2 '' (closure I ×ˢ closure Y) := by
    rintro c ⟨p, ⟨hs, hy⟩, rfl⟩
    exact ⟨p, ⟨subset_closure hs, subset_closure hy⟩, rfl⟩
  have hclosedTube : IsClosed (WithLp.toLp 2 '' (closure I ×ˢ closure Y)) := by
    have hcompact : IsCompact (WithLp.toLp 2 '' (closure I ×ˢ closure Y)) := by
      rw [hIclosure]
      exact (isCompact_Icc.prod hYcompact).image_of_continuousOn
        (WithLp.prod_continuous_toLp 2 ℝ
          (EuclideanSpace ℝ (Fin (2 * d - 1)))).continuousOn
    exact hcompact.isClosed
  have hclosureCoreTube :
      closure core ⊆ WithLp.toLp 2 '' (closure I ×ˢ closure Y) :=
    closure_minimal hcoreClosedTube hclosedTube
  have hcoreAccessTube :
      WithLp.toLp 2 '' (closure I ×ˢ closure Y) ⊆
        WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y) := by
    rintro c ⟨p, ⟨hs, hy⟩, rfl⟩
    exact ⟨p, ⟨hclosureIaccess hs, hy⟩, rfl⟩
  have hCoreInvEq : ∀ c ∈ core, Ψinv (z + P c) = c := by
    intro c hc
    have hcClosedTube := hcoreClosedTube hc
    have hcO := hTubeSubset (hcoreAccessTube hcClosedTube)
    have hchart := hChart c hcClosedTube
    rw [← hchart]
    exact hInvLeft c hcO
  have hCoreInvDerivative : ∀ c ∈ core,
      fderiv ℝ Ψinv (z + P c) =
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) := by
    intro c hc
    have hcClosedTube := hcoreClosedTube hc
    have hcO := hTubeSubset (hcoreAccessTube hcClosedTube)
    have hchart := hChart c hcClosedTube
    have hΨcV : Ψ c ∈ V := hMaps hcO
    have hΨdiff : DifferentiableAt ℝ Ψinv (Ψ c) :=
      (hΨinvCont.differentiableOn_one (Ψ c) hΨcV).differentiableAt
        (hV.mem_nhds hΨcV)
    let Achart : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun x => z + P x
    have hΨdiff' : DifferentiableAt ℝ Ψinv (Achart c) := by
      change DifferentiableAt ℝ Ψinv (z + P c)
      rw [← hchart]
      exact hΨdiff
    have hAdiff : DifferentiableAt ℝ Achart c := by fun_prop
    have hFdiff : DifferentiableAt ℝ (fun x => Ψinv (Achart x)) c :=
      hΨdiff'.comp c hAdiff
    have hAhas : HasFDerivAt Achart
        (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d) c := by
      dsimp [Achart]
      exact P.hasFDerivAt.const_add z
    have hFhas : HasFDerivAt (fun x => Ψinv (Achart x))
        ((fderiv ℝ Ψinv (Achart c)).comp
          (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)) c :=
      hΨdiff'.hasFDerivAt.comp c hAhas
    have hFderiv : fderiv ℝ (fun x => Ψinv (Achart x)) c =
        (fderiv ℝ Ψinv (Achart c)).comp
          (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d) := by
      exact hFhas.fderiv
    have hEq : (fun x : GKEK.Chart (2 * d - 1) => x) =ᶠ[𝓝 c]
        (fun x => Ψinv (Achart x)) := by
      filter_upwards [hcoreOpen.mem_nhds hc] with x hx
      exact (hCoreInvEq x hx).symm
    have hFid := hFdiff.hasFDerivAt.congr_of_eventuallyEq hEq |>.unique
      (hasFDerivAt_id c)
    have hDP : (fderiv ℝ Ψinv (z + P c)).comp
        (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d) =
          ContinuousLinearMap.id ℝ (GKEK.Chart (2 * d - 1)) := by
      simpa [Achart] using hFderiv.symm.trans hFid
    have hPcomp :
        (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d).comp
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) =
            ContinuousLinearMap.id ℝ (GKEK.Phase d) := by
      ext x
      exact P.apply_symm_apply x
    calc
      fderiv ℝ Ψinv (z + P c) =
          (fderiv ℝ Ψinv (z + P c)).comp
            ((P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d).comp
              (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1))) := by
          rw [hPcomp]
          simp
      _ = ((fderiv ℝ Ψinv (z + P c)).comp
            (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)).comp
              (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) := by
          simp [ContinuousLinearMap.comp_assoc]
      _ = (ContinuousLinearMap.id ℝ (GKEK.Chart (2 * d - 1))).comp
            (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) := by rw [hDP]
      _ = P.symm := by ext x; rfl
  have hcoreClosureMapV : MapsTo (fun c : GKEK.Chart (2 * d - 1) => z + P c)
      (closure core) V := by
    intro c hc
    have hcClosedTube := hclosureCoreTube hc
    have hcO := hTubeSubset (hcoreAccessTube hcClosedTube)
    change z + P c ∈ V
    rw [← hChart c hcClosedTube]
    exact hMaps hcO
  have hCoreInvDerivativeClosure : ∀ c ∈ closure core,
      fderiv ℝ Ψinv (z + P c) =
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) := by
    intro c hc
    apply ContinuousLinearMap.ext
    intro x
    have hDf : ContinuousOn (fun x : GKEK.Phase d => fderiv ℝ Ψinv x) V :=
      hΨinvCont.continuousOn_fderiv_of_isOpen hV (by norm_num)
    have hAcont : ContinuousOn (fun c : GKEK.Chart (2 * d - 1) => z + P c)
        (closure core) := by fun_prop
    have hDerivativeCont : ContinuousOn
        (fun c : GKEK.Chart (2 * d - 1) => fderiv ℝ Ψinv (z + P c))
        (closure core) := by
      exact hDf.comp hAcont hcoreClosureMapV
    have hEvalCont := fiberProjection_continuous_clm_apply
      (E := GKEK.Phase d) (F := GKEK.Chart (2 * d - 1)) x
    have hEqOnClosure : Set.EqOn
        (fun c => (fderiv ℝ Ψinv (z + P c)) x)
        (fun _ => (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) x)
        (closure core) :=
      Set.EqOn.of_subset_closure
        (fun c hc => congrArg
          (fun L : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1) => L x)
          (hCoreInvDerivative c hc))
        (hEvalCont.comp_continuousOn hDerivativeCont)
        continuousOn_const subset_closure Subset.rfl
    exact hEqOnClosure hc
  refine ⟨tMinus, sMinus, sPlus, tPlus, ht1, ht2, ht3, hI,
    Ψ, Ψinv, O, V, hO, hV, hMaps, hMapsInv, hInvLeft, hInvRight,
    hΨCont, hΨinvCont, hTubeSubset, hChart, hFaceA, hFaceB, hLowLeft,
    hLowRight, ?_⟩
  refine ⟨CΨ, ε₀, hCΨpos, hε₀pos, ?_⟩
  intro ε hε hεsmall S hS
  constructor
  · intro y hy
    let σ : ℝ → GKEK.Phase d := fun τ =>
      Ψ (WithLp.toLp 2 (tMinus + (tPlus - tMinus) * τ, y))
    have hlineC1 : ContDiff ℝ 1 (fun τ : ℝ =>
        WithLp.toLp 2 (tMinus + (tPlus - tMinus) * τ, y)) := by
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 1)).comp (by fun_prop)
    have hlineMaps : MapsTo (fun τ : ℝ =>
        WithLp.toLp 2 (tMinus + (tPlus - tMinus) * τ, y)) (Set.Icc 0 1) O := by
      intro τ hτ
      apply hTubeSubset
      refine ⟨(tMinus + (tPlus - tMinus) * τ, y), ?_, rfl⟩
      change tMinus + (tPlus - tMinus) * τ ∈ Set.Icc tMinus tPlus ∧ y ∈ closure Y
      constructor
      · constructor
        · have hΔ : 0 < tPlus - tMinus := by linarith [ht1, ht2, ht3]
          nlinarith [mul_nonneg (le_of_lt hΔ) hτ.1]
        · have hΔ : 0 < tPlus - tMinus := by linarith [ht1, ht2, ht3]
          nlinarith [mul_nonneg (le_of_lt hΔ) (by linarith [hτ.2] : 0 ≤ 1 - τ)]
      · exact subset_closure hy
    have hσCont : ContDiffOn ℝ 1 σ (Set.Icc 0 1) := by
      dsimp [σ]
      exact hΨCont.comp hlineC1.contDiffOn hlineMaps
    have hσAC : AbsolutelyContinuousOnInterval σ 0 1 := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hσCont
    have hσ0 : σ 0 ∈ A := by
      have hmem : WithLp.toLp 2 (tMinus, y) ∈
          (WithLp.toLp 2) '' ({tMinus} ×ˢ closure Y) := by
        exact ⟨(tMinus, y), ⟨⟨rfl, subset_closure hy⟩, rfl⟩⟩
      have hfaceMem : Ψ (WithLp.toLp 2 (tMinus, y)) ∈
          Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y)) :=
        ⟨WithLp.toLp 2 (tMinus, y), hmem, rfl⟩
      have hInterior : Ψ (WithLp.toLp 2 (tMinus, y)) ∈ interior A := hFaceA hfaceMem
      simpa [σ] using interior_subset hInterior
    have hσ1 : σ 1 ∈ B := by
      have hmem : WithLp.toLp 2 (tPlus, y) ∈
          (WithLp.toLp 2) '' ({tPlus} ×ˢ closure Y) := by
        exact ⟨(tPlus, y), ⟨⟨rfl, subset_closure hy⟩, rfl⟩⟩
      have hfaceMem : Ψ (WithLp.toLp 2 (tPlus, y)) ∈
          Ψ '' (WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y)) :=
        ⟨WithLp.toLp 2 (tPlus, y), hmem, rfl⟩
      have hInterior : Ψ (WithLp.toLp 2 (tPlus, y)) ∈ interior B := hFaceB hfaceMem
      simpa [σ] using interior_subset hInterior
    obtain ⟨τ, hτ, hτS⟩ := hS.2.2 σ hσAC hσ0 hσ1
    have hDisjS : ∀ x, x ∈ S → x ∉ A ∪ B := Set.disjoint_left.mp hS.2.1
    have hτ0 : τ ≠ 0 := by
      intro hzero
      apply hDisjS (σ τ) hτS
      rw [hzero]
      exact Or.inl hσ0
    have hτ1 : τ ≠ 1 := by
      intro hone
      apply hDisjS (σ τ) hτS
      rw [hone]
      exact Or.inr hσ1
    have hτopen : τ ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · exact lt_of_le_of_ne hτ.1 hτ0.symm
      · exact lt_of_le_of_ne hτ.2 hτ1
    refine ⟨tMinus + (tPlus - tMinus) * τ, ?_, ?_⟩
    · constructor
      · have : 0 < tPlus - tMinus := by linarith [ht1, ht2, ht3]
        nlinarith [hτopen.1]
      · have : 0 < tPlus - tMinus := by linarith [ht1, ht2, ht3]
        nlinarith [hτopen.2]
    · simpa [σ] using hτS
  · intro φ Vφ hVφ hφC hφInj hφDeriv hφIntoS u huV huVtarget
      huTube
    rcases huTube with ⟨c, hc, huc⟩
    have hcO : c ∈ O := hTubeSubset hc
    have hinv : Ψinv (φ u) = c := by
      rw [← huc]
      exact hInvLeft c hcO
    rcases hc with ⟨p, hp, hpc⟩
    rcases p with ⟨s, y₀⟩
    have hsy : (s, y₀) ∈ Set.Icc tMinus tPlus ×ˢ closure Y := hp
    have hcoordY : (WithLp.ofLp (Ψinv (φ u))).2 = y₀ := by
      rw [hinv, ← hpc]
    have hchartMem : c ∈ WithLp.toLp 2 '' (Set.Icc tMinus tPlus ×ˢ closure Y) :=
      ⟨(s, y₀), hsy, hpc⟩
    have huPhase : φ u ∈ tubePhase := ⟨c, hchartMem, huc⟩
    dsimp only
    let π : GKEK.Chart (2 * d - 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 * d - 1)) :=
      WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
    let D : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Phase d :=
      fderiv ℝ φ u
    let Dchart : EuclideanSpace ℝ (Fin (2 * d - 1)) →L[ℝ] GKEK.Chart (2 * d - 1) :=
      (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)).comp D
    let Q : GKEK.Chart (2 * d - 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (2 * d - 1)) :=
      π.comp ((fderiv ℝ Ψinv (φ u)).comp
        (P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d))
    let Jproj := (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
      (WithLp.ofLp (Ψinv (φ v))).2) u).normDet
    let Jmetric := Real.sqrt (Matrix.det (fun i j : Fin (2 * d - 1) =>
      GKEK.Internal.Assembly.ekChartMetric P
        (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))))
    have hΨinvDiff : DifferentiableAt ℝ Ψinv (φ u) :=
      (hΨinvCont.differentiableOn_one (φ u) huVtarget).differentiableAt
        (hV.mem_nhds huVtarget)
    have hφdiff : DifferentiableAt ℝ φ u := (hφDeriv u huV).1
    have hPiDiff : DifferentiableAt ℝ (fun v : GKEK.Phase d =>
        (WithLp.ofLp (Ψinv v)).2) (φ u) := by
      exact π.differentiableAt.comp (φ u) hΨinvDiff
    have hPiDeriv : fderiv ℝ (fun v : GKEK.Phase d =>
        (WithLp.ofLp (Ψinv v)).2) (φ u) =
        π.comp (fderiv ℝ Ψinv (φ u)) := by
      have hfun : (fun v : GKEK.Phase d => (WithLp.ofLp (Ψinv v)).2) =
          π ∘ Ψinv := by
        funext v
        rfl
      rw [hfun, ContinuousLinearMap.fderiv_comp_left (g := π) hΨinvDiff]
    have hProjDeriv : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        (WithLp.ofLp (Ψinv (φ v))).2) u = Q.comp Dchart := by
      change fderiv ℝ ((fun v : GKEK.Phase d => (WithLp.ofLp (Ψinv v)).2) ∘ φ) u = _
      rw [fderiv_comp u hPiDiff hφdiff, hPiDeriv]
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply, Q, Dchart]
      exact congrArg (fun v => π ((fderiv ℝ Ψinv (φ u)) v))
        (P.apply_symm_apply (D x)).symm
    have hJmetric : Jmetric = Dchart.normDet := by
      exact fiberProjection_chartMetricGram P D
    have hQbound : ∀ x, ‖Q x‖ ≤ C0 * ‖x‖ := by
      intro x
      have hderiv : ‖fderiv ℝ Ψinv (φ u)‖ ≤ M := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM (φ u) huPhase
      dsimp [Q, C0, π]
      calc
        ‖WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
            ((fderiv ℝ Ψinv (φ u)) (P x))‖ ≤
            ‖(fderiv ℝ Ψinv (φ u)) (P x)‖ := by
          simpa [π] using WithLp.norm_snd_le (p := 2) ℝ
            ((fderiv ℝ Ψinv (φ u)) (P x))
        _ ≤ ‖fderiv ℝ Ψinv (φ u)‖ * ‖P x‖ := (fderiv ℝ Ψinv (φ u)).le_opNorm _
        _ ≤ M * ‖P x‖ := mul_le_mul_of_nonneg_right hderiv (norm_nonneg _)
        _ ≤ M * (‖(P : GKEK.Chart (2 * d - 1) →L[ℝ] GKEK.Phase d)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (P.toContinuousLinearMap.le_opNorm x) hMnonneg
        _ = C0 * ‖x‖ := by ring
    have hcompJac := fiberProjection_normDet_comp_le_of_bound
      Dchart.toLinearMap Q.toLinearMap C0 hC0 hQbound (by simp)
    have hProjLinear : (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        (WithLp.ofLp (Ψinv (φ v))).2) u).toLinearMap =
        Q.toLinearMap.comp Dchart.toLinearMap := by
      rw [hProjDeriv]
      rfl
    have hJacUpper : Jproj ≤ CΨ * Jmetric := by
      change (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        (WithLp.ofLp (Ψinv (φ v))).2) u).normDet ≤ CΨ * Jmetric
      rw [hProjLinear]
      calc
        _ ≤ C0 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))) *
            Dchart.toLinearMap.normDet := hcompJac
        _ ≤ CΨ * Dchart.normDet := by
          have hpow : C0 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))) ≤ CΨ := by
            simpa using hCΨpow
          exact mul_le_mul_of_nonneg_right hpow (LinearMap.normDet_nonneg Dchart.toLinearMap)
        _ = CΨ * Jmetric := by rw [hJmetric]
    have hbridgeOfS : s ∈ Set.Icc sMinus sPlus →
        φ u ∈ Ψ '' (WithLp.toLp 2 ''
          (Set.Icc sMinus sPlus ×ˢ closure Y)) := by
      intro hs
      refine ⟨c, ?_, huc⟩
      exact ⟨(s, y₀), ⟨hs, hsy.2⟩, hpc⟩
    have hJbridge :
        (φ u ∈ Ψ '' (WithLp.toLp 2 ''
          (Set.Icc sMinus sPlus ×ˢ closure Y))) → Jproj ≤ Jmetric := by
      intro hbridge
      rcases hbridge with ⟨cB, hcB, hΨB⟩
      rcases hcB with ⟨pB, hpB, hpToB⟩
      rcases pB with ⟨sB, yB⟩
      have hsBclosure : sB ∈ closure I := by
        rw [hIclosure]
        exact hpB.1
      have hpBclosure : (sB, yB) ∈ closure (I ×ˢ Y) := by
        rw [closure_prod_eq]
        exact ⟨hsBclosure, hpB.2⟩
      have hcBclosure : cB ∈ closure core := by
        rw [hcoreClosureExact, ← hpToB]
        exact ⟨(sB, yB), hpBclosure, rfl⟩
      have hchartBmem : cB ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y) :=
        ⟨(sB, yB), ⟨hsBclosure, hpB.2⟩, hpToB⟩
      have hchartB := hChart cB hchartBmem
      have hBaccess : (sB, yB) ∈ Set.Icc tMinus tPlus ×ˢ closure Y :=
        ⟨hclosureIaccess hsBclosure, hpB.2⟩
      have hBO : cB ∈ O := hTubeSubset ⟨(sB, yB), hBaccess, hpToB⟩
      have hDinv : fderiv ℝ Ψinv (φ u) =
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) := by
        have h := hCoreInvDerivativeClosure cB hcBclosure
        rw [← hchartB, hΨB] at h
        exact h
      have hQeq : Q = π := by
        apply ContinuousLinearMap.ext
        intro x
        simp [Q, hDinv]
      have hProjBridgeDeriv :
          fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            (WithLp.ofLp (Ψinv (φ v))).2) u = π.comp Dchart := by
        rw [hProjDeriv, hQeq]
      have hProjBridgeLinear :
          (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
            (WithLp.ofLp (Ψinv (φ v))).2) u).toLinearMap =
            π.toLinearMap.comp Dchart.toLinearMap := by
        rw [hProjBridgeDeriv]
        rfl
      have hπbound : ∀ x : GKEK.Chart (2 * d - 1),
          ‖π x‖ ≤ (1 : ℝ) * ‖x‖ := by
        intro x
        calc
          ‖π x‖ ≤ ‖x‖ := by
            simpa [π] using WithLp.norm_snd_le (p := 2) ℝ x
          _ = 1 * ‖x‖ := by ring
      have hπcomp := fiberProjection_normDet_comp_le_of_bound
        Dchart.toLinearMap π.toLinearMap 1 (by norm_num) hπbound (by simp)
      change (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin (2 * d - 1)) =>
        (WithLp.ofLp (Ψinv (φ v))).2) u).normDet ≤ Jmetric
      rw [hProjBridgeLinear]
      calc
        _ ≤ 1 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))) *
            Dchart.toLinearMap.normDet := hπcomp
        _ = Jmetric := by simp [hJmetric]
    have hbridgeS :
        (φ u ∈ Ψ '' (WithLp.toLp 2 ''
          (Set.Icc sMinus sPlus ×ˢ closure Y))) → s ∈ Set.Icc sMinus sPlus := by
      intro hbridge
      rcases hbridge with ⟨cB, hcB, hΨB⟩
      rcases hcB with ⟨pB, hpB, hpToB⟩
      rcases pB with ⟨sB, yB⟩
      have hsBclosure : sB ∈ closure I := by
        rw [hIclosure]
        exact hpB.1
      have hBaccess : (sB, yB) ∈ Set.Icc tMinus tPlus ×ˢ closure Y :=
        ⟨hclosureIaccess hsBclosure, hpB.2⟩
      have hBO : cB ∈ O := hTubeSubset ⟨(sB, yB), hBaccess, hpToB⟩
      have hinvB : Ψinv (φ u) = cB := by
        rw [← hΨB]
        exact hInvLeft cB hBO
      have hcEq : c = cB := hinv.symm.trans hinvB
      have hpEq : (s, y₀) = (sB, yB) := by
        have hLpEq : WithLp.toLp 2 (s, y₀) = WithLp.toLp 2 (sB, yB) := by
          calc
            _ = c := hpc
            _ = cB := hcEq
            _ = _ := hpToB.symm
        have hpair := congrArg (WithLp.ofLp (p := 2)) hLpEq
        simpa using hpair
      have hsEq : s = sB := congrArg Prod.fst hpEq
      rw [hsEq]
      exact hpB.1
    have hEnergyBridge :
        (φ u ∈ Ψ '' (WithLp.toLp 2 ''
          (Set.Icc sMinus sPlus ×ˢ closure Y))) →
          GKEK.ham U (φ u) ≤ Hstar + G y₀ + omegaMod (G y₀) := by
      intro hbridge
      have hsBridge := hbridgeS hbridge
      have hsclosure : s ∈ closure I := by
        rw [hIclosure]
        exact hsBridge
      have hcClosure : c ∈ WithLp.toLp 2 '' (closure I ×ˢ closure Y) :=
        ⟨(s, y₀), ⟨hsclosure, hsy.2⟩, hpc⟩
      have hφuEq : φ u = z + P (WithLp.toLp 2 (s, y₀)) := by
        calc
          φ u = Ψ c := huc.symm
          _ = z + P c := hChart c hcClosure
          _ = z + P (WithLp.toLp 2 (s, y₀)) := by rw [← hpc]
      rw [hφuEq]
      exact fiberProjection_bridgeEnergyBound U hUlip z P Hstar rstar rtilde r0
        hScale I Y g G omegaMod hIset hYset hgConvex hGConvex hgNonneg hGNonneg
        hgZero hGZero hωMono hωsmall hRstarSmall hSplit s y₀
        (hgsClosureBound hsclosure) (hGyClosureBound hsy.2)
    constructor
    · exact LinearMap.normDet_nonneg _
    constructor
    · exact Real.sqrt_nonneg _
    constructor
    · exact hJbridge
    constructor
    · exact hJacUpper
    · rw [hcoordY]
      by_cases hleft : s ≤ sMinus
      · have hsLow : s ∈ Set.Icc tMinus sMinus := ⟨hsy.1.1, hleft⟩
        have hhamLow : GKEK.ham U (φ u) ≤ Hstar - rtilde := by
          calc
            GKEK.ham U (φ u) = GKEK.ham U (Ψ (WithLp.toLp 2 (s, y₀))) := by
              rw [← huc, ← hpc]
            _ ≤ Hstar - rtilde := hLowLeft s hsLow y₀ hsy.2
        have hGy := hGyClosureBound hsy.2
        have hωGy := hωsmall (G y₀) ⟨hGNonneg _,
          le_trans hGy (by nlinarith [hScale.2])⟩
        have hThresholdLow : Hstar ≤ Hstar + G y₀ + omegaMod (G y₀) := by
          linarith [hωGy.1, hGNonneg y₀]
        have hhamGap : GKEK.ham U (φ u) ≤
            (Hstar + G y₀ + omegaMod (G y₀)) - rtilde := by linarith
        have hεC : ε * CΨ < rtilde := by
          have hεsmall' : ε < rtilde / CΨ := by simpa [ε₀] using hεsmall
          exact (lt_div_iff₀ hCΨpos).mp hεsmall'
        have hratio : CΨ < rtilde / ε := by
          apply (lt_div_iff₀ hε).2
          nlinarith [hεC]
        have hexpGap : CΨ ≤ Real.exp (rtilde / ε) := by
          have hle := Real.add_one_le_exp (rtilde / ε)
          have hpositive : 0 ≤ rtilde / ε := div_nonneg (le_of_lt hr) (le_of_lt hε)
          linarith
        have hExpWeight :
            Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * CΨ ≤
              Real.exp (-GKEK.ham U (φ u) / ε) := by
          calc
            _ ≤ Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) *
                  Real.exp (rtilde / ε) :=
                mul_le_mul_of_nonneg_left hexpGap (le_of_lt (Real.exp_pos _))
            _ = Real.exp ((rtilde - (Hstar + G y₀ + omegaMod (G y₀))) / ε) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
            _ ≤ Real.exp (-GKEK.ham U (φ u) / ε) := by
                  apply Real.exp_le_exp.mpr
                  apply div_le_div_of_nonneg_right _ (le_of_lt hε)
                  linarith [hhamGap]
        calc
          Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * Jproj ≤
              Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * (CΨ * Jmetric) :=
            mul_le_mul_of_nonneg_left hJacUpper (le_of_lt (Real.exp_pos _))
          _ = (Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * CΨ) * Jmetric := by
            ring
          _ ≤ Real.exp (-GKEK.ham U (φ u) / ε) * Jmetric :=
            mul_le_mul_of_nonneg_right hExpWeight (Real.sqrt_nonneg _)
      · by_cases hright : sPlus ≤ s
        · have hsHigh : s ∈ Set.Icc sPlus tPlus := ⟨hright, hsy.1.2⟩
          have hhamLow : GKEK.ham U (φ u) ≤ Hstar - rtilde := by
            calc
              GKEK.ham U (φ u) = GKEK.ham U (Ψ (WithLp.toLp 2 (s, y₀))) := by
                rw [← huc, ← hpc]
              _ ≤ Hstar - rtilde := hLowRight s hsHigh y₀ hsy.2
          have hGy := hGyClosureBound hsy.2
          have hωGy := hωsmall (G y₀) ⟨hGNonneg _,
            le_trans hGy (by nlinarith [hScale.2])⟩
          have hThresholdLow : Hstar ≤ Hstar + G y₀ + omegaMod (G y₀) := by
            linarith [hωGy.1, hGNonneg y₀]
          have hhamGap : GKEK.ham U (φ u) ≤
              (Hstar + G y₀ + omegaMod (G y₀)) - rtilde := by linarith
          have hεC : ε * CΨ < rtilde := by
            have hεsmall' : ε < rtilde / CΨ := by simpa [ε₀] using hεsmall
            exact (lt_div_iff₀ hCΨpos).mp hεsmall'
          have hratio : CΨ < rtilde / ε := by
            apply (lt_div_iff₀ hε).2
            nlinarith [hεC]
          have hexpGap : CΨ ≤ Real.exp (rtilde / ε) := by
            have hle := Real.add_one_le_exp (rtilde / ε)
            have hpositive : 0 ≤ rtilde / ε := div_nonneg (le_of_lt hr) (le_of_lt hε)
            linarith
          have hExpWeight :
              Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * CΨ ≤
                Real.exp (-GKEK.ham U (φ u) / ε) := by
            calc
              _ ≤ Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) *
                    Real.exp (rtilde / ε) :=
                  mul_le_mul_of_nonneg_left hexpGap (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((rtilde - (Hstar + G y₀ + omegaMod (G y₀))) / ε) := by
                    rw [← Real.exp_add]
                    congr 1
                    ring
              _ ≤ Real.exp (-GKEK.ham U (φ u) / ε) := by
                    apply Real.exp_le_exp.mpr
                    apply div_le_div_of_nonneg_right _ (le_of_lt hε)
                    linarith [hhamGap]
          calc
            Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * Jproj ≤
                Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * (CΨ * Jmetric) :=
              mul_le_mul_of_nonneg_left hJacUpper (le_of_lt (Real.exp_pos _))
            _ = (Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * CΨ) * Jmetric := by
              ring
            _ ≤ Real.exp (-GKEK.ham U (φ u) / ε) * Jmetric :=
              mul_le_mul_of_nonneg_right hExpWeight (Real.sqrt_nonneg _)
        · have hsMiddle : s ∈ Set.Icc sMinus sPlus :=
            ⟨le_of_not_ge hleft, le_of_not_ge hright⟩
          have hbridge := hbridgeOfS hsMiddle
          have hJ := hJbridge hbridge
          have hE := hEnergyBridge hbridge
          have hExp :
              Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) ≤
                Real.exp (-GKEK.ham U (φ u) / ε) := by
            apply Real.exp_le_exp.mpr
            exact div_le_div_of_nonneg_right (neg_le_neg hE) (le_of_lt hε)
          calc
            Real.exp (-(Hstar + G y₀ + omegaMod (G y₀)) / ε) * Jproj ≤
                Real.exp (-GKEK.ham U (φ u) / ε) * Jproj :=
              mul_le_mul_of_nonneg_right hExp (LinearMap.normDet_nonneg _)
            _ ≤ Real.exp (-GKEK.ham U (φ u) / ε) * Jmetric :=
              mul_le_mul_of_nonneg_left hJ (le_of_lt (Real.exp_pos _))
