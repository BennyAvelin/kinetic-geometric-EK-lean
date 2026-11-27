/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.IsC1Hypersurface
public import GeometricKineticEK.Frozen.Defs.IsC1Domain
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic

/-!
# Standard local graph characterizations

The local graph characterization of embedded C¹ hypersurfaces: record the definitional hypersurface
characterization and the one-sided orientation bridge for the frozen C¹-domain predicate. The local
graph condition also constructs the subtype manifold structure and embedded inclusion. -/

@[expose] public noncomputable section

open Set Topology
open scoped Manifold
open scoped ContDiff

namespace GKEK.Internal.Std

/- The following local slice-chart argument is adapted from Tau Ceti's
  `Geometry/Manifold/LocallyFlat/Smooth.lean`, theorem
  `exists_isSliceChart_of_isEmbedding_of_isImmersionAtOfComplement`. It is
  copied here because that source module is not part of the built dependency. -/
private theorem c1ExistsSliceChartOfEmbeddingOfImmersion
    {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {n : ℕ∞ω} {f : M → N} [J.Boundaryless]
    (hf : IsEmbedding f) {x : M}
    (h : Manifold.IsImmersionAtOfComplement F I J n f x) :
    ∃ Φ : OpenPartialHomeomorph N (E × F), f x ∈ Φ.source ∧
      TauCeti.IsSliceChart Φ (Set.range I ×ˢ ({0} : Set F)) (Set.range f) ∧
      ∀ p : N, Φ p = h.equiv.symm ((h.codChart.extend J) p) := by
  set Ψ : OpenPartialHomeomorph N (E × F) :=
    h.codChart.transHomeomorph (J.toHomeomorph.trans h.equiv.toHomeomorph.symm) with hΨ
  have hΨ_apply : ∀ p : N, Ψ p = h.equiv.symm ((h.codChart.extend J) p) := fun p => by
    rw [hΨ, OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.trans_apply, ContinuousLinearEquiv.coe_symm_toHomeomorph,
      ModelWithCorners.toHomeomorph_apply, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  have hextend : ∀ y : M, (h.domChart.extend I) y = I (h.domChart y) := fun y => by
    rw [OpenPartialHomeomorph.extend_coe, Function.comp_apply]
  have key : ∀ y ∈ h.domChart.source, Ψ (f y) = ((h.domChart.extend I) y, 0) := by
    intro y hy
    have hy' : y ∈ (h.domChart.extend I).source := by rwa [h.domChart.extend_source]
    have hwritten := h.writtenInCharts ((h.domChart.extend I).map_source hy')
    simp only [Function.comp_apply, (h.domChart.extend I).left_inv hy'] at hwritten
    rw [hΨ_apply, hwritten, ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨W, hW, hWf⟩ := hf.isInducing.isOpen_iff.1 h.domChart.open_source
  have hmemW : ∀ y : M, f y ∈ W ↔ y ∈ h.domChart.source := fun y => by
    rw [← hWf]
    simp only [Set.mem_preimage]
  have hU : IsOpen (I.symm ⁻¹' h.domChart.target) :=
    h.domChart.open_target.preimage I.continuous_symm
  set V : Set N :=
    (Ψ.source ∩ Ψ ⁻¹' ((I.symm ⁻¹' h.domChart.target) ×ˢ (univ : Set F))) ∩ W
  have hVopen : IsOpen V := (Ψ.isOpen_inter_preimage (hU.prod isOpen_univ)).inter hW
  have hx : x ∈ h.domChart.source := h.mem_domChart_source
  have hfx : f x ∈ Ψ.source := h.mem_codChart_source
  have hfxV : f x ∈ V := by
    refine ⟨⟨hfx, ?_⟩, (hmemW x).2 hx⟩
    rw [mem_preimage, key x hx]
    exact ⟨by rw [mem_preimage, hextend, I.left_inv]; exact h.domChart.map_source hx,
      mem_univ _⟩
  refine ⟨Ψ.restrOpen V hVopen, ⟨⟨hfx, hfxV⟩, ?_⟩⟩
  refine ⟨TauCeti.isSliceChart_iff.2 fun p hp => ?_, ?_⟩
  rw [OpenPartialHomeomorph.restrOpen_source] at hp
  simp only [OpenPartialHomeomorph.coe_restrOpen]
  constructor
  · rintro ⟨y, rfl⟩
    have hy : y ∈ h.domChart.source := (hmemW y).1 hp.2.2
    rw [key y hy, hextend]
    exact ⟨Set.mem_range_self _, rfl⟩
  · intro hps
    have hmem : (Ψ p).1 ∈ (h.domChart.extend I).target := by
      rw [h.domChart.extend_target]
      exact ⟨hp.2.1.2.1, hps.1⟩
    have hys : (h.domChart.extend I).symm (Ψ p).1 ∈ h.domChart.source := by
      rw [← h.domChart.extend_source (I := I)]
      exact (h.domChart.extend I).map_target hmem
    have hfy : Ψ (f ((h.domChart.extend I).symm (Ψ p).1)) = Ψ p := by
      rw [key _ hys, (h.domChart.extend I).right_inv hmem, ← (hps.2 : (Ψ p).2 = 0)]
    exact ⟨_, Ψ.injOn (h.source_subset_preimage_source hys) hp.1 hfy⟩
  · intro p
    simp only [OpenPartialHomeomorph.coe_restrOpen]
    exact hΨ_apply p

set_option linter.style.haveILetI false in
private theorem c1ComplementFinrankOne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    {S : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}]
    {x : {x : E // x ∈ S}}
    (h : Manifold.IsImmersionAtOfComplement F
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun x : {x : E // x ∈ S} ↦ x.1) x) :
    Module.finrank ℝ F = 1 := by
  let fComp : F →ₗ[ℝ] E :=
    (h.equiv.toLinearEquiv.toLinearMap).comp (LinearMap.inr ℝ _ _)
  letI instStdC1HypersurfaceLocalGraphComplementFinite : FiniteDimensional ℝ F :=
    FiniteDimensional.of_injective fComp (by
      intro a b hab
      change h.equiv (0, a) = h.equiv (0, b) at hab
      exact congrArg Prod.snd (h.equiv.injective hab))
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) + Module.finrank ℝ F =
      Module.finrank ℝ E := by
    simpa only [Module.finrank_prod] using h.equiv.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, hm] at hrank
  omega

private theorem c1ComplementFiniteDimensional
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {S : Set E}
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : {x : E // x ∈ S}}
    (h : Manifold.IsImmersionAtOfComplement F
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun x : {x : E // x ∈ S} ↦ x.1) x) :
    FiniteDimensional ℝ F := by
  let fComp : F →ₗ[ℝ] E :=
    (h.equiv.toLinearEquiv.toLinearMap).comp (LinearMap.inr ℝ _ _)
  exact FiniteDimensional.of_injective fComp (by
    intro a b hab
    change h.equiv (0, a) = h.equiv (0, b) at hab
    exact congrArg Prod.snd (h.equiv.injective hab))

private theorem c1EmbeddedManifold_hasLocalSlice
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {S : Set E}
    [instStdC1HypersurfaceLocalGraphModelBoundaryless :
      ModelWithCorners.Boundaryless (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}]
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
      (𝓘(ℝ, E)) 1 (fun x : {x : E // x ∈ S} ↦ x.1))
    (x : {x : E // x ∈ S}) :
    ∃ Φ : OpenPartialHomeomorph E
        (EuclideanSpace ℝ (Fin m) × hEmb.isImmersion.complement),
      (x : E) ∈ Φ.source ∧
      TauCeti.IsSliceChart Φ (Set.univ ×ˢ ({0} : Set hEmb.isImmersion.complement)) S ∧
      ∀ y : E, Φ y = (hEmb.isImmersion.isImmersionOfComplement_complement x).equiv.symm
        (((hEmb.isImmersion.isImmersionOfComplement_complement x).codChart.extend
          (𝓘(ℝ, E))) y) := by
  let hComp := hEmb.isImmersion.isImmersionOfComplement_complement
  obtain ⟨Φ, hxΦ, hslice, hformula⟩ := c1ExistsSliceChartOfEmbeddingOfImmersion
    hEmb.isEmbedding (hComp x)
  refine ⟨Φ, hxΦ, ?_, ?_⟩
  have hI : Set.range (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) = Set.univ := by
    exact ModelWithCorners.range_eq_univ _
  rw [hI, Subtype.range_val] at hslice
  · exact hslice
  · simpa only [hComp] using hformula

/-- The closed-set clause of the local graph characterization of embedded C¹ hypersurfaces is
exactly the frozen `GKEK.IsC1Hypersurface` definition (manuscript definition `ek-geometry`). -/
theorem c1HypersurfaceClosedGraphCharacterization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (S : Set E) :
    (GKEK.IsC1Hypersurface S hm ↔ IsClosed S ∧ ∀ z ∈ S,
      ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) := Iff.rfl

private def c1GraphReflectNormal (m : ℕ) :
    GKEK.Chart m ≃ᵃⁱ[ℝ] GKEK.Chart m :=
  ((LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m)))).toAffineIsometryEquiv)

@[simp] private theorem c1GraphReflectNormal_ofLp (m : ℕ) (x : GKEK.Chart m) :
    WithLp.ofLp (c1GraphReflectNormal m x) = (- (WithLp.ofLp x).1, (WithLp.ofLp x).2) := rfl

private def c1ChartToTangentNormal (m : ℕ) :
    GKEK.Chart m ≃L[ℝ] EuclideanSpace ℝ (Fin m) × ℝ :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ (EuclideanSpace ℝ (Fin m)))

private def c1FinOneSumEquiv (m : ℕ) : Fin (m + 1) ≃ Fin 1 ⊕ Fin m :=
  (finCongr (by omega : m + 1 = 1 + m)).trans finSumFinEquiv.symm

private def c1FinOneToReal : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
  { (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv with
    norm_map' := by
      intro x
      rw [EuclideanSpace.norm_eq]
      simp [PiLp.equivOfUnique, Real.sqrt_sq_eq_abs] }

private noncomputable def c1OrthonormalBasisToChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) : E ≃ₗᵢ[ℝ] GKEK.Chart m := by
  exact b.repr.trans
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (c1FinOneSumEquiv m)).trans
      ((PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin 1 ⊕ Fin m => ℝ)).trans
        (LinearIsometryEquiv.withLpProdCongr 2 c1FinOneToReal
          (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin m))))))

private theorem c1OrthonormalBasisToChart_normal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (b : OrthonormalBasis (Fin (m + 1)) ℝ E) :
    (WithLp.ofLp (c1OrthonormalBasisToChart b (b 0))).1 = 1 ∧
      (WithLp.ofLp (c1OrthonormalBasisToChart b (b 0))).2 = 0 := by
  have hzero : finSumFinEquiv.symm (0 : Fin (1 + m)) = Sum.inl (0 : Fin 1) := by
    rw [show (0 : Fin (1 + m)) = Fin.castAdd m (0 : Fin 1) by
      apply Fin.ext
      rfl]
    exact finSumFinEquiv_symm_apply_castAdd 0
  simp [c1OrthonormalBasisToChart, c1FinOneSumEquiv, c1FinOneToReal,
    PiLp.sumPiLpEquivProdLpPiLp, LinearEquiv.sumPiEquivProdPi, hzero]
  funext i
  simp

private theorem c1ExistsOrthonormalBasisWithUnitVector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (v : E) (hv : ‖v‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ E, b 0 = v := by
  have hOrtho : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [hv]
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq
      (by rw [hm]; simp) (v := fun _ => v) (s := {0}) hOrtho
  exact ⟨b, hb 0 (by simp)⟩

private theorem c1ExtendContDiffAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (g : H → ℝ) (x : H)
    (hg : ContDiffAt ℝ 1 g x) :
    ∃ f : H → ℝ, ContDiff ℝ 1 f ∧
      ∃ r > 0, ∀ y ∈ Metric.ball x r, f y = g y := by
  obtain ⟨U, hU, hUC⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let W : Set H := Metric.ball x ε
  have hWC : ContDiffOn ℝ 1 g W := hUC.mono hball
  have hWopen : IsOpen W := Metric.isOpen_ball
  let β : ContDiffBump x := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let f : H → ℝ := fun y => β y * g y
  have hβ : ContDiff ℝ 1 (β : H → ℝ) := β.contDiff
  have hf : ContDiff ℝ 1 f := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : dist y x ≤ ε / 2
    · have hyU : y ∈ W := Metric.mem_ball.mpr (by linarith)
      exact (hβ.contDiffAt.mul
        ((hWC y hyU).contDiffAt (hWopen.mem_nhds hyU)))
    · have hdist : ε / 2 < dist y x := lt_of_not_ge hy
      have hev : (fun w : H => f w) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        (Metric.eventually_nhds_iff).2
          ⟨(dist y x - ε / 2) / 2, half_pos (sub_pos.mpr hdist), by
            intro w hwy
            have hstrict : ε / 2 < dist w x := by
              calc
                ε / 2 < dist y x - (dist y x - ε / 2) / 2 := by linarith
                _ ≤ dist w x := by
                  have htriangle := dist_triangle y w x
                  rw [dist_comm y w] at htriangle
                  linarith
            have hzero : β w = 0 := β.zero_of_le_dist (le_of_lt hstrict)
            simp [f, hzero]⟩
      exact (contDiffAt_const).congr_of_eventuallyEq hev
  refine ⟨f, hf, ε / 4, by linarith, ?_⟩
  intro y hy
  have hyβ : y ∈ Metric.closedBall x β.rIn := by
    rw [Metric.mem_closedBall]
    exact le_of_lt (by simpa [dist_comm] using (Metric.mem_ball.mp hy))
  simp [f, β.one_of_mem_closedBall hyβ]

private theorem c1LocalRegularLevelGraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (S : Set E) (z : E) (g : E → ℝ)
    (hg : ContDiffAt ℝ 1 g z) (hD : fderiv ℝ g z ≠ 0) (hgz : g z = 0)
    (hS : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ g y = 0)) :
    ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ f : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 f ∧
        ∃ V ∈ 𝓝 z, ∀ y ∈ V,
          (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = f (WithLp.ofLp (Ψ y)).2) := by
  classical
  let D : E →L[ℝ] ℝ := fderiv ℝ g z
  have hD' : D ≠ 0 := hD
  obtain ⟨v, hvD⟩ : ∃ v : E, D v ≠ 0 := by
    by_contra h
    apply hD'
    ext w
    exact not_ne_iff.mp (not_exists.mp h w)
  have hv : v ≠ 0 := by
    intro hv0
    subst v
    simp at hvD
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvnorm)]
    exact inv_mul_cancel₀ hvnorm.ne'
  have huD : D u ≠ 0 := by
    dsimp [u]
    rw [map_smul]
    exact mul_ne_zero (inv_ne_zero hvnorm.ne') hvD
  obtain ⟨b, hb⟩ := c1ExistsOrthonormalBasisWithUnitVector hm u hu
  let ψ₀ : E ≃ᵃⁱ[ℝ] GKEK.Chart m :=
    (c1OrthonormalBasisToChart b).toAffineIsometryEquiv
  let Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m :=
    ψ₀.trans (AffineIsometryEquiv.constVAdd ℝ (V := GKEK.Chart m)
      (GKEK.Chart m) (-(ψ₀ z)))
  have hΨz : Ψ z = 0 := by
    simp [Ψ, ψ₀]
  let q : EuclideanSpace ℝ (Fin m) × ℝ → E := fun p =>
    Ψ.symm ((c1ChartToTangentNormal m).symm p)
  let coord : E → EuclideanSpace ℝ (Fin m) × ℝ := fun y =>
    c1ChartToTangentNormal m (Ψ y)
  let qLin : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] E :=
    (c1ChartToTangentNormal m).symm.trans
      (Ψ.linearIsometryEquiv.symm.toContinuousLinearEquiv)
  have hΨsymm0 : Ψ.symm 0 = z := by
    rw [← hΨz, Ψ.symm_apply_apply]
  have hq0 : q (0, 0) = z := by
    have hzero : (0 : EuclideanSpace ℝ (Fin m) × ℝ) =
        c1ChartToTangentNormal m (Ψ z) := by simp [hΨz, c1ChartToTangentNormal]
    have hpairzero : (0 : EuclideanSpace ℝ (Fin m) × ℝ) = (0, 0) := by
      ext <;> simp
    change Ψ.symm ((c1ChartToTangentNormal m).symm (0, 0)) = z
    rw [← hpairzero, hzero]
    simp
  have hψsymm (w : GKEK.Chart m) : Ψ.symm w =
      Ψ.symm.linearIsometryEquiv w + z := by
    have h := Ψ.symm.map_vadd (0 : GKEK.Chart m) w
    simpa [hΨsymm0] using h
  have hqEq : q = fun p => qLin p + z := by
    funext p
    simp [q, qLin, hψsymm, show Ψ.symm.linearIsometryEquiv =
      Ψ.linearIsometryEquiv.symm by rfl]
  have hqder : HasFDerivAt q (qLin : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E)
      (0, 0) := by
    simpa [hqEq] using (qLin : (EuclideanSpace ℝ (Fin m) × ℝ) →L[ℝ] E).hasFDerivAt.add_const z
  have hverticalCoord :
      c1ChartToTangentNormal m (c1OrthonormalBasisToChart b (b 0)) = (0, 1) := by
    rcases c1OrthonormalBasisToChart_normal b with ⟨hfirst, hsecond⟩
    change ((WithLp.ofLp (c1OrthonormalBasisToChart b (b 0))).2,
      (WithLp.ofLp (c1OrthonormalBasisToChart b (b 0))).1) = (0, 1)
    exact Prod.ext hsecond hfirst
  have hqv : qLin (0, 1) = b 0 := by
    have hpre : (c1ChartToTangentNormal m).symm (0, 1) =
        c1OrthonormalBasisToChart b (b 0) := by
      apply (c1ChartToTangentNormal m).injective
      simpa using hverticalCoord.symm
    calc
      qLin (0, 1) = Ψ.linearIsometryEquiv.symm
          ((c1ChartToTangentNormal m).symm (0, 1)) := by simp [qLin]
      _ = Ψ.linearIsometryEquiv.symm (c1OrthonormalBasisToChart b (b 0)) := by rw [hpre]
      _ = b 0 := by
        have hlin : Ψ.linearIsometryEquiv = c1OrthonormalBasisToChart b := by
          rfl
        rw [hlin]
        exact (c1OrthonormalBasisToChart b).symm_apply_apply (b 0)
  have hqv' (r : ℝ) : qLin (0, r) = r • b 0 := by
    have h := qLin.map_smul r (0, 1)
    simpa [hqv] using h
  have hDz : D (b 0) ≠ 0 := by simpa [hb] using huD
  let G : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun p => g (q p)
  have hG : ContDiffAt ℝ 1 G (0, 0) := by
    have hqcd : ContDiff ℝ 1 q := by
      rw [hqEq]
      exact qLin.contDiff.add contDiff_const
    have hg' : ContDiffAt ℝ 1 g (q (0, 0)) := by simpa [hq0] using hg
    exact hg'.comp (0, 0) hqcd.contDiffAt
  have hG0 : G (0, 0) = 0 := by simp [G, hq0, hgz]
  have hGder : HasFDerivAt G (D.comp qLin.toContinuousLinearMap) (0, 0) := by
    have hgder : HasFDerivAt g D z := by
      exact (hg.differentiableAt (by norm_num)).hasFDerivAt
    have hgder' : HasFDerivAt g D (q (0, 0)) := by simpa [hq0] using hgder
    have h := hgder'.comp (0, 0) hqder
    change HasFDerivAt (g ∘ q) (D.comp qLin.toContinuousLinearMap) (0, 0) at h
    simpa [Function.comp_def] using h
  have hGder' : fderiv ℝ G (0, 0) = D.comp qLin.toContinuousLinearMap := hGder.fderiv
  let A : ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (D (b 0))
  have hvertical :
      (fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin m)) ℝ) = A := by
    rw [hGder']
    apply ContinuousLinearMap.ext
    intro r
    change D (qLin (0, r)) = r * D (b 0)
    rw [hqv' r]
    simp [map_smul, smul_eq_mul]
  have hA : A.IsInvertible := by
    let Ainv : ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (D (b 0))⁻¹
    refine ContinuousLinearMap.IsInvertible.of_inverse (f := A) (g := Ainv) ?_ ?_
    · ext; simp [A, Ainv, hDz]
    · ext; simp [A, Ainv, hDz]
  have hvertInv :
      ((fderiv ℝ G (0, 0)).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin m)) ℝ)).IsInvertible := by
    rw [hvertical]
    exact hA
  have hIfunc : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let F : EuclideanSpace ℝ (Fin m) → ℝ := hG.implicitFunction hIfunc hvertInv
  have hF : ContDiffAt ℝ 1 F 0 := hG.contDiffAt_implicitFunction hIfunc hvertInv
  obtain ⟨f, hf, r, hr, hfr⟩ := c1ExtendContDiffAt F 0 hF
  have hIFT : ∀ᶠ p in 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)),
      (G p = 0 ↔ F p.1 = p.2) := by
    filter_upwards [hG.eventually_apply_eq_iff_implicitFunction hIfunc hvertInv] with p hp
    simpa [hG0, F] using hp
  have hTang : {p : EuclideanSpace ℝ (Fin m) × ℝ | p.1 ∈ Metric.ball 0 r} ∈
      𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) := by
    exact (continuous_fst.continuousAt).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  let U : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    {p | (G p = 0 ↔ F p.1 = p.2)} ∩ {p | p.1 ∈ Metric.ball 0 r}
  have hU : U ∈ 𝓝 ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) := by
    exact Filter.inter_mem hIFT hTang
  have hcoordCont : Continuous coord := by
    exact (c1ChartToTangentNormal m).continuous.comp Ψ.continuous
  have hcoord0 : coord z = (0, 0) := by
    change c1ChartToTangentNormal m (Ψ z) = (0, 0)
    rw [hΨz]
    simp [c1ChartToTangentNormal]
    rfl
  let V : Set E := coord ⁻¹' U ∩ {y | y ∈ S ↔ g y = 0}
  have hV : V ∈ 𝓝 z := by
    have hp : coord ⁻¹' U ∈ 𝓝 z := by
      have hU' : U ∈ 𝓝 (coord z) := by simpa [hcoord0] using hU
      exact hcoordCont.continuousAt.preimage_mem_nhds hU'
    exact Filter.inter_mem hp hS
  refine ⟨Ψ, f, hf, V, hV, ?_⟩
  intro y hy
  have hyU : coord y ∈ U := hy.1
  have hyS : y ∈ S ↔ g y = 0 := hy.2
  have hGp : G (coord y) = g y := by
    simp [G, q, coord]
  have hIFTy := hyU.1
  have hball : (coord y).1 ∈ Metric.ball 0 r := hyU.2
  have hgraph : G (coord y) = 0 ↔ F (coord y).1 = (coord y).2 := hIFTy
  have hextend : f (coord y).1 = F (coord y).1 := hfr (coord y).1 hball
  have hpair : coord y = ((WithLp.ofLp (Ψ y)).2, (WithLp.ofLp (Ψ y)).1) := by
    rfl
  constructor
  · intro hyS'
    have hGzero : G (coord y) = 0 := by rw [hGp, hyS.mp hyS']
    have hFnormal : F (coord y).1 = (coord y).2 := hgraph.mp hGzero
    have hfnormal : f (coord y).1 = (coord y).2 := by rw [hextend]; exact hFnormal
    simpa [hpair] using hfnormal.symm
  · intro hyGraph
    have hFnormal : F (coord y).1 = (coord y).2 := by
      rw [← hextend]
      simpa [hpair] using hyGraph.symm
    have hGzero : G (coord y) = 0 := hgraph.mpr hFnormal
    apply hyS.mpr
    rw [← hGp]
    exact hGzero

set_option linter.style.haveILetI false in
private theorem c1EmbeddedManifold_implies_localGraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (S : Set E)
    (h : ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
      letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
      IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
        (fun x : {x : E // x ∈ S} ↦ x.1)) :
    ∀ z ∈ S, ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ f : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 f ∧
        ∃ V ∈ 𝓝 z, ∀ y ∈ V,
          (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = f (WithLp.ofLp (Ψ y)).2) := by
  classical
  obtain ⟨cs, hcs⟩ := h
  letI instStdC1HypersurfaceLocalGraphReverseChartedSpace :
      ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
  letI instStdC1HypersurfaceLocalGraphReverseBoundaryless :
      ModelWithCorners.Boundaryless (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) := inferInstance
  rcases hcs with ⟨hmanifold, hEmb⟩
  intro z hz
  let x : {x : E // x ∈ S} := ⟨z, hz⟩
  let F := hEmb.isImmersion.complement
  let hAt : Manifold.IsImmersionAtOfComplement F
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun y : {x : E // x ∈ S} ↦ y.1) x :=
    hEmb.isImmersion.isImmersionOfComplement_complement x
  letI instStdC1HypersurfaceLocalGraphReverseComplementFinite :
      FiniteDimensional ℝ F := c1ComplementFiniteDimensional hAt
  have hFdim : Module.finrank ℝ F = 1 := c1ComplementFinrankOne hm hAt
  have hdim : Module.finrank ℝ F = Module.finrank ℝ ℝ := by simp [hFdim]
  let L : F ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hdim
  obtain ⟨Φ, hxΦ, hslice, hformula⟩ := c1EmbeddedManifold_hasLocalSlice hEmb x
  have hcod : hAt.codChart ∈ IsManifold.maximalAtlas (𝓘(ℝ, E)) 1 E :=
    hAt.codChart_mem_maximalAtlas
  let extended : E → E := hAt.codChart.extend (𝓘(ℝ, E))
  have hextOn : ContDiffOn ℝ 1 extended hAt.codChart.source := by
    have hext := hAt.codChart.contMDiffOn_extend hcod
    rw [contMDiffOn_iff_contDiffOn] at hext
    exact hext
  have hzsource : z ∈ hAt.codChart.source := by
    exact hAt.mem_codChart_source
  have hsourceNhd : hAt.codChart.source ∈ 𝓝 z :=
    hAt.codChart.open_source.mem_nhds hzsource
  let A : E →L[ℝ] ℝ := L.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) F).comp
      hAt.equiv.symm.toContinuousLinearMap)
  let g : E → ℝ := fun y => A (extended y)
  have hgOn : ContDiffOn ℝ 1 g hAt.codChart.source := by
    change ContDiffOn ℝ 1 (A ∘ extended) hAt.codChart.source
    exact A.contDiff.comp_contDiffOn hextOn
  have hg : ContDiffAt ℝ 1 g z := hgOn.contDiffAt hsourceNhd
  have hAne : A ≠ 0 := by
    let v : E := hAt.equiv (0, L.symm 1)
    have hvA : A v = 1 := by simp [A, v]
    intro hA0
    have hzero : (1 : ℝ) = 0 := by
      simpa [hvA] using congrArg (fun T : E →L[ℝ] ℝ => T v) hA0
    norm_num at hzero
  have hExtInv : (fderiv ℝ extended z).IsInvertible := by
    have hi := isInvertible_mfderiv_extend hcod hzsource
    rw [mfderiv_eq_fderiv] at hi
    simpa only [ContinuousLinearMap.isInvertible_equiv_comp,
      ContinuousLinearMap.isInvertible_comp_equiv] using hi
  have hDformula : fderiv ℝ g z = A.comp (fderiv ℝ extended z) := by
    calc
      fderiv ℝ g z = fderiv ℝ (A ∘ extended) z := rfl
      _ = (fderiv ℝ A (extended z)).comp (fderiv ℝ extended z) :=
        fderiv_comp z A.differentiableAt
          ((hextOn.contDiffAt hsourceNhd).differentiableAt (by norm_num))
      _ = A.comp (fderiv ℝ extended z) := by rw [A.hasFDerivAt.fderiv]
  have hD : fderiv ℝ g z ≠ 0 := by
    rw [hDformula]
    intro hzero
    apply hAne
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v, hv⟩ := hExtInv.surjective w
    calc
      A w = A (fderiv ℝ extended z v) := congrArg A hv.symm
      _ = (A.comp (fderiv ℝ extended z)) v := rfl
      _ = 0 := by rw [hzero]; simp
  have hslAt (y : E) (hy : y ∈ Φ.source) :
      (y ∈ S ↔ (Φ y).2 = 0) := by
    have hs := (TauCeti.isSliceChart_iff.mp hslice) y hy
    simpa using hs
  have hΦz : (Φ z).2 = 0 := (hslAt z hxΦ).mp hz
  have hformAt (y : E) : Φ y = hAt.equiv.symm (extended y) := by
    simpa [hAt, extended] using hformula y
  have hgz : g z = 0 := by
    have hgformula : g z = L ((Φ z).2) := by simp [g, A, hformAt z]
    rw [hgformula, hΦz]
    simp
  have hS : ∀ᶠ y in 𝓝 z, (y ∈ S ↔ g y = 0) := by
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
    have hsl := hslAt y hy
    have hgformula : g y = L ((Φ y).2) := by simp [g, A, hformAt y]
    rw [hgformula]
    constructor
    · intro hyS
      rw [(hsl.mp hyS)]
      simp
    · intro hgzero
      apply hsl.mpr
      exact L.injective (by simpa using hgzero)
  exact c1LocalRegularLevelGraph hm S z g hg hD hgz hS

private def c1GraphShear (m : ℕ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) :
    EuclideanSpace ℝ (Fin m) × ℝ ≃ₜ EuclideanSpace ℝ (Fin m) × ℝ where
  toEquiv :=
    { toFun := fun p ↦ (p.1, p.2 - h p.1)
      invFun := fun p ↦ (p.1, p.2 + h p.1)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp }
  continuous_toFun := Continuous.prodMk continuous_fst
    (continuous_snd.sub (hh.comp continuous_fst))
  continuous_invFun := Continuous.prodMk continuous_fst
    (continuous_snd.add (hh.comp continuous_fst))

private theorem c1GraphShear_contDiff {m : ℕ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ (p.1, p.2 - h p.1)) := by
  exact contDiff_fst.prodMk (contDiff_snd.sub (hh.comp contDiff_fst))

private theorem c1GraphShear_symm_contDiff {m : ℕ} {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ (p.1, p.2 + h p.1)) := by
  exact contDiff_fst.prodMk (contDiff_snd.add (hh.comp contDiff_fst))

private def c1GraphStraightening {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (hh : Continuous h) :
    E ≃ₜ EuclideanSpace ℝ (Fin m) × ℝ :=
  (Ψ.toHomeomorph.trans (c1ChartToTangentNormal m).toHomeomorph).trans
    (c1GraphShear m h hh)

@[simp] private theorem c1GraphStraightening_apply
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : Continuous h) (y : E) :
    c1GraphStraightening Ψ h hh y =
      ((WithLp.ofLp (Ψ y)).2, (WithLp.ofLp (Ψ y)).1 - h (WithLp.ofLp (Ψ y)).2) := by
  simp [c1GraphStraightening, c1ChartToTangentNormal, c1GraphShear]

private theorem c1GraphStraightening_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (c1GraphStraightening Ψ h hh.continuous) := by
  have hΨ : ContDiff ℝ 1 Ψ := by
    have hEq : Ψ = fun x ↦ Ψ.linearIsometryEquiv x + Ψ 0 := by
      ext x
      simpa using Ψ.map_vadd (0 : E) x
    rw [hEq]
    exact Ψ.linearIsometryEquiv.contDiff.add contDiff_const
  change ContDiff ℝ 1 ((c1GraphShear m h hh.continuous) ∘
    (fun x ↦ c1ChartToTangentNormal m (Ψ x)))
  exact (c1GraphShear_contDiff hh).comp
    ((c1ChartToTangentNormal m).contDiff.comp hΨ)

private theorem c1GraphStraightening_symm_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m) {h : EuclideanSpace ℝ (Fin m) → ℝ}
    (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (c1GraphStraightening Ψ h hh.continuous).symm := by
  have hΨ : ContDiff ℝ 1 Ψ.symm := by
    have hEq : Ψ.symm = fun x ↦ Ψ.symm.linearIsometryEquiv x + Ψ.symm 0 := by
      ext x
      simpa using Ψ.symm.map_vadd (0 : GKEK.Chart m) x
    rw [hEq]
    exact Ψ.symm.linearIsometryEquiv.contDiff.add contDiff_const
  change ContDiff ℝ 1 (Ψ.symm ∘ (fun x ↦ (c1ChartToTangentNormal m).symm
    ((c1GraphShear m h hh.continuous).symm x)))
  exact hΨ.comp ((c1ChartToTangentNormal m).symm.contDiff.comp
    (c1GraphShear_symm_contDiff hh))

private theorem c1GraphCondition_hasSliceAtlas
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (S : Set E)
    (hGraphs : ∀ z ∈ S, ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    ∃ e : {x : E // x ∈ S} → OpenPartialHomeomorph E
        (EuclideanSpace ℝ (Fin m) × ℝ),
      (∀ x, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set ℝ)) S) ∧
      (∀ x, (x : E) ∈ (e x).source) ∧
      (∀ x, ContDiffOn ℝ 1 (e x) (e x).source) ∧
      (∀ x, ContDiffOn ℝ 1 (e x).symm (e x).target) := by
  classical
  choose Ψ h hC V hV hgraph using fun x : {x : E // x ∈ S} => hGraphs x.1 x.2
  let F (x : {x : E // x ∈ S}) : E ≃ₜ EuclideanSpace ℝ (Fin m) × ℝ :=
    c1GraphStraightening (Ψ x) (h x) (hC x).continuous
  let e (x : {x : E // x ∈ S}) : OpenPartialHomeomorph E
      (EuclideanSpace ℝ (Fin m) × ℝ) :=
    (F x).toOpenPartialHomeomorph.restrOpen (interior (V x)) isOpen_interior
  have he : ∀ x, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set ℝ)) S := by
    intro x
    apply TauCeti.isSliceChart_iff.2
    intro y hy
    have hyU : y ∈ interior (V x) := by
      simpa [e, F, OpenPartialHomeomorph.restrOpen_source] using hy
    have hF : e x y = F x y := by simp [e]
    rw [hF, c1GraphStraightening_apply]
    have hxy := hgraph x y (interior_subset hyU)
    simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff]
    constructor
    · intro hyS
      rw [hxy.mp hyS]
      simp
    · intro hz
      apply hxy.mpr
      exact sub_eq_zero.mp hz
  have hcover : ∀ x : {x : E // x ∈ S}, (x : E) ∈ (e x).source := by
    intro x
    simpa [e, F, OpenPartialHomeomorph.restrOpen_source] using
      (mem_interior_iff_mem_nhds.mpr (hV x))
  have hsmooth : ∀ x, ContDiffOn ℝ 1 (e x) (e x).source := by
    intro x
    simpa [e] using (c1GraphStraightening_contDiff (Ψ x) (hC x)).contDiffOn
  have hinv : ∀ x, ContDiffOn ℝ 1 (e x).symm (e x).target := by
    intro x
    simpa [e] using (c1GraphStraightening_symm_contDiff (Ψ x) (hC x)).contDiffOn
  exact ⟨e, he, hcover, hsmooth, hinv⟩

private theorem c1GraphSliceAtlas_isManifold
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ} (S : Set E)
    (e : {x : E // x ∈ S} → OpenPartialHomeomorph E
      (EuclideanSpace ℝ (Fin m) × ℝ))
    (he : ∀ x, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set ℝ)) S)
    (hsmooth : ∀ x, ContDiffOn ℝ 1 (e x) (e x).source)
    (hinv : ∀ x, ContDiffOn ℝ 1 (e x).symm (e x).target)
    [instChartedSpaceStdC1HypersurfaceLocalGraph :
      ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}]
    (hatlas : @atlas (EuclideanSpace ℝ (Fin m)) _ {x : E // x ∈ S} _
      instChartedSpaceStdC1HypersurfaceLocalGraph =
      Set.range (TauCeti.linearSliceChart e he)) :
    IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} := by
  have htransition (x y : {x : E // x ∈ S}) :
      ContDiffOn ℝ 1
        ((TauCeti.linearSliceChart e he x).symm.trans (TauCeti.linearSliceChart e he y))
        ((TauCeti.linearSliceChart e he x).symm.trans (TauCeti.linearSliceChart e he y)).source := by
    let cx := TauCeti.linearSliceChart e he x
    let cy := TauCeti.linearSliceChart e he y
    let τ := cx.symm.trans cy
    let insert : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) × ℝ :=
      fun w ↦ (w, 0)
    let g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun w ↦ ((e y) ((e x).symm (insert w))).1
    have hinsert : ContDiff ℝ 1 insert := contDiff_id.prodMk contDiff_const
    have hsource₁ : ∀ w ∈ τ.source, insert w ∈ (e x).target := by
      intro w hw
      rw [OpenPartialHomeomorph.trans_source] at hw
      have hwx : w ∈ cx.target := hw.1
      change w ∈ (TauCeti.linearSliceChart e he x).target at hwx
      rw [TauCeti.linearSliceChart_target e he x] at hwx
      simpa [insert] using hwx
    have hfirst : ContDiffOn ℝ 1 ((e x).symm ∘ insert) τ.source :=
      (hinv x).comp hinsert.contDiffOn hsource₁
    have hsource₂ : ∀ w ∈ τ.source, (e x).symm (insert w) ∈ (e y).source := by
      intro w hw
      rw [OpenPartialHomeomorph.trans_source] at hw
      have hwy : (cx.symm w : {x : E // x ∈ S}) ∈ cy.source := hw.2
      rw [TauCeti.linearSliceChart_source e he y] at hwy
      have hval : (cx.symm w : E) = (e x).symm (insert w) := by
        exact TauCeti.coe_linearSliceChart_symm_apply e he x (hsource₁ w ⟨hw.1, hw.2⟩)
      rw [← hval]
      exact hwy
    have hsecond : ContDiffOn ℝ 1 (e y ∘ ((e x).symm ∘ insert)) τ.source :=
      (hsmooth y).comp hfirst hsource₂
    have hglobal : ContDiffOn ℝ 1 g τ.source := by
      change ContDiffOn ℝ 1 (fun w ↦ (e y ((e x).symm (insert w))).1) τ.source
      have hmap : Set.MapsTo (e y ∘ ((e x).symm ∘ insert)) τ.source Set.univ := by
        intro w hw
        exact Set.mem_univ _
      exact contDiff_fst.contDiffOn.comp hsecond hmap
    have hEq : Set.EqOn τ g τ.source := by
      intro w hw
      rw [OpenPartialHomeomorph.trans_source] at hw
      have hval : (cx.symm w : E) = (e x).symm (insert w) := by
        exact TauCeti.coe_linearSliceChart_symm_apply e he x (hsource₁ w ⟨hw.1, hw.2⟩)
      change cy (cx.symm w) = (e y ((e x).symm (insert w))).1
      rw [TauCeti.linearSliceChart_apply, hval]
    exact hglobal.congr hEq
  have hmanifold : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
      {x : E // x ∈ S} := by
    refine isManifold_of_contDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
      {x : E // x ∈ S} ?_
    intro c c' hc hc'
    rw [hatlas] at hc hc'
    obtain ⟨x, rfl⟩ := hc
    obtain ⟨y, rfl⟩ := hc'
    simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
      inter_univ, preimage_id, Function.comp_id, Function.id_comp] using htransition x y
  exact hmanifold

private theorem c1GraphCondition_implies_chartedManifold
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (S : Set E)
    (hGraphs : ∀ z ∈ S, ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
      letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
      IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} := by
  classical
  obtain ⟨e, he, hcover, hsmooth, hinv⟩ := c1GraphCondition_hasSliceAtlas S hGraphs
  let cs := TauCeti.linearSliceChartedSpace e he hcover
  have hatlas : @atlas (EuclideanSpace ℝ (Fin m)) _ {x : E // x ∈ S} _ cs =
      Set.range (TauCeti.linearSliceChart e he) := by
    simpa only [cs] using TauCeti.linearSliceChartedSpace_atlas e he hcover
  refine ⟨cs, ?_⟩
  exact @c1GraphSliceAtlas_isManifold E _ _ m S e he hsmooth hinv cs hatlas

private theorem c1GraphCondition_implies_isSmoothEmbedding
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (S : Set E)
    [instChartedSpaceStdC1HypersurfaceLocalGraph :
      ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}]
    (e : {x : E // x ∈ S} → OpenPartialHomeomorph E
      (EuclideanSpace ℝ (Fin m) × ℝ))
    (he : ∀ x, TauCeti.IsSliceChart (e x) (Set.univ ×ˢ ({0} : Set ℝ)) S)
    (hcover : ∀ x, (x : E) ∈ (e x).source)
    (hsmooth : ∀ x, ContDiffOn ℝ 1 (e x) (e x).source)
    (hinv : ∀ x, ContDiffOn ℝ 1 (e x).symm (e x).target)
    (hatlas : @atlas (EuclideanSpace ℝ (Fin m)) _ {x : E // x ∈ S} _
      instChartedSpaceStdC1HypersurfaceLocalGraph =
      Set.range (TauCeti.linearSliceChart e he))
    (hmanifold : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
      {x : E // x ∈ S}) :
    Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun x : {x : E // x ∈ S} ↦ x.1) := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) =
      Module.finrank ℝ E := by
    simp [Module.finrank_prod, hm]
  let A : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq hdim
  let dom (x : {x : E // x ∈ S}) : OpenPartialHomeomorph
      {x : E // x ∈ S} (EuclideanSpace ℝ (Fin m)) := TauCeti.linearSliceChart e he x
  let cod (x : {x : E // x ∈ S}) : OpenPartialHomeomorph E E :=
    (e x).transHomeomorph A.toHomeomorph
  have hdomAtlas (x : {x : E // x ∈ S}) : dom x ∈
      IsManifold.maximalAtlas (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
        {x : E // x ∈ S} := by
    apply (@IsManifold.subset_maximalAtlas ℝ _ (EuclideanSpace ℝ (Fin m)) _ _
      (EuclideanSpace ℝ (Fin m)) _ (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
      {x : E // x ∈ S} _ instChartedSpaceStdC1HypersurfaceLocalGraph hmanifold)
    rw [hatlas]
    change TauCeti.linearSliceChart e he x ∈ Set.range (TauCeti.linearSliceChart e he)
    exact Set.mem_range_self x
  have hcodAtlas (x : {x : E // x ∈ S}) : cod x ∈
      IsManifold.maximalAtlas (𝓘(ℝ, E)) 1 E := by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      change ContDiffOn ℝ 1 (fun y ↦ A (e x y)) (e x).source
      exact A.contDiff.comp_contDiffOn (hsmooth x)
    · rw [contMDiffOn_iff_contDiffOn]
      change ContDiffOn ℝ 1 ((e x).symm ∘ A.symm) (A.symm ⁻¹' (e x).target)
      exact (hinv x).comp A.symm.contDiff.contDiffOn (by intro y hy; exact hy)
  have himmersionAt (x : {x : E // x ∈ S}) :
      Manifold.IsImmersionAtOfComplement ℝ (𝓘(ℝ, EuclideanSpace ℝ (Fin m)))
        (𝓘(ℝ, E)) 1 (fun y : {x : E // x ∈ S} ↦ y.1) x := by
    apply Manifold.IsImmersionAtOfComplement.mk_of_charts
      (E := EuclideanSpace ℝ (Fin m)) (F := ℝ) (E'' := E)
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (J := 𝓘(ℝ, E))
      (n := 1) (f := fun y : {x : E // x ∈ S} ↦ y.1) (x := x)
      A (dom x) (cod x)
    · simpa [dom] using hcover x
    · simpa [cod] using hcover x
    · exact hdomAtlas x
    · exact hcodAtlas x
    · intro y hy
      simpa [dom, cod] using hy
    · intro u hu
      rw [OpenPartialHomeomorph.extend_target_eq_image_source] at hu
      rcases hu with ⟨y, hy, rfl⟩
      simp only [Function.comp_apply]
      rw [OpenPartialHomeomorph.extend_left_inv (dom x)
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) hy]
      change A (e x y) = A ((dom x) y, 0)
      exact congrArg A (TauCeti.linearSliceChart_mk_zero_eq e he x hy).symm
  have hImmersionComplement : Manifold.IsImmersionOfComplement ℝ
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun y : {x : E // x ∈ S} ↦ y.1) := himmersionAt
  exact ⟨hImmersionComplement.isImmersion, Topology.IsEmbedding.subtypeVal⟩

/-- The local graph condition in the local graph characterization of embedded C¹ hypersurfaces
constructs a `C¹` manifold structure on the subtype for which the inclusion is a smooth embedding
(manuscript definition `ek-geometry`). -/
theorem c1GraphCondition_implies_embeddedManifold
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (S : Set E)
    (hGraphs : ∀ z ∈ S, ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
      letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
      IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
        (fun x : {x : E // x ∈ S} ↦ x.1) := by
  classical
  obtain ⟨e, he, hcover, hsmooth, hinv⟩ := c1GraphCondition_hasSliceAtlas S hGraphs
  let cs := TauCeti.linearSliceChartedSpace e he hcover
  have hatlas : @atlas (EuclideanSpace ℝ (Fin m)) _ {x : E // x ∈ S} _ cs =
      Set.range (TauCeti.linearSliceChart e he) := by
    simpa only [cs] using TauCeti.linearSliceChartedSpace_atlas e he hcover
  have hmanifold : IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1
      {x : E // x ∈ S} :=
    @c1GraphSliceAtlas_isManifold E _ _ m S e he hsmooth hinv cs hatlas
  have hembedding : Manifold.IsSmoothEmbedding
      (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun x : {x : E // x ∈ S} ↦ x.1) :=
    @c1GraphCondition_implies_isSmoothEmbedding E _ _ _ m hm S cs e he hcover
      hsmooth hinv hatlas hmanifold
  exact ⟨cs, ⟨hmanifold, hembedding⟩⟩

/-- The one-sided graph form of the local graph characterization of embedded C¹ hypersurfaces is
equivalent to the frozen `GKEK.IsC1Domain` definition (Definition (sh:def:cuts)). The above-graph
case is oriented by reflecting the chart's first coordinate. -/
theorem c1DomainOneSidedGraphCharacterization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (hm : Module.finrank ℝ E = m + 1) (O : Set E) :
    (GKEK.IsC1Domain O hm ↔ IsOpen O ∧ ∀ z ∈ frontier O,
      ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z,
        ((∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) ∨
         (∀ y ∈ V,
          (y ∈ O ↔ h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)))) := by
  constructor
  · intro hO
    change IsOpen O ∧ ∀ z ∈ frontier O, _ at hO
    refine ⟨hO.1, ?_⟩
    intro z hz
    obtain ⟨Ψ, h, hC, V, hV, hgraph⟩ := hO.2 z hz
    exact ⟨Ψ, h, hC, V, hV, Or.inl hgraph⟩
  · rintro ⟨hopen, hgraph⟩
    change IsOpen O ∧ ∀ z ∈ frontier O, _
    refine ⟨hopen, ?_⟩
    intro z hz
    obtain ⟨Ψ, h, hC, V, hV, hside⟩ := hgraph z hz
    rcases hside with hbelow | habove
    · exact ⟨Ψ, h, hC, V, hV, hbelow⟩
    · let Ψ' : E ≃ᵃⁱ[ℝ] GKEK.Chart m := Ψ.trans (c1GraphReflectNormal m)
      let h' : EuclideanSpace ℝ (Fin m) → ℝ := fun w => -h w
      refine ⟨Ψ', h', hC.neg, V, hV, ?_⟩
      intro y hy
      have hy' := habove y hy
      constructor
      · constructor
        · intro hyo
          have hs : h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1 := hy'.1.mp hyo
          simpa [Ψ', h', c1GraphReflectNormal] using neg_lt_neg hs
        · intro hyo
          apply hy'.1.mpr
          have hs : h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1 := by
            simpa [Ψ', h', c1GraphReflectNormal] using hyo
          exact hs
      · constructor
        · intro hys
          have hs : (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2 := hy'.2.mp hys
          simpa [Ψ', h', c1GraphReflectNormal] using congrArg Neg.neg hs
        · intro hys
          apply hy'.2.mpr
          have hs : -(WithLp.ofLp (Ψ y)).1 = -h (WithLp.ofLp (Ψ y)).2 := by
            simpa [Ψ', h', c1GraphReflectNormal] using hys
          exact neg_injective hs

/-- The complete local graph characterization for the local graph characterization of embedded C¹
hypersurfaces: embedded boundaryless C¹ hypersurfaces are exactly the subsets with orthonormal local
graph charts, and the frozen hypersurface and domain predicates have their stated graph forms
(manuscript `ek-geometry`, and Definition (sh:def:cuts)). -/
theorem c1HypersurfaceLocalGraph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (S : Set E) :
    ((∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S},
      letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
      IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} ∧
      Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
        (fun x : {x : E // x ∈ S} ↦ x.1)) ↔
      (∀ z ∈ S, ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
        ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
          ∃ V ∈ 𝓝 z, ∀ y ∈ V,
            (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2))) ∧
    (GKEK.IsC1Hypersurface S hm ↔ IsClosed S ∧ ∀ z ∈ S,
      ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
      ∃ V ∈ 𝓝 z, ∀ y ∈ V,
        (y ∈ S ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) ∧
    ∀ O : Set E,
      (GKEK.IsC1Domain O hm ↔ IsOpen O ∧ ∀ z ∈ frontier O,
        ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
        ∃ h : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 1 h ∧
        ∃ V ∈ 𝓝 z,
          ((∀ y ∈ V,
            (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
            (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) ∨
           (∀ y ∈ V,
            (y ∈ O ↔ h (WithLp.ofLp (Ψ y)).2 < (WithLp.ofLp (Ψ y)).1) ∧
            (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)))) := by
  refine ⟨?_, c1HypersurfaceClosedGraphCharacterization hm S, ?_⟩
  · constructor
    · exact c1EmbeddedManifold_implies_localGraph hm S
    · exact c1GraphCondition_implies_embeddedManifold hm S
  · intro O
    exact c1DomainOneSidedGraphCharacterization hm O

end GKEK.Internal.Std

end
