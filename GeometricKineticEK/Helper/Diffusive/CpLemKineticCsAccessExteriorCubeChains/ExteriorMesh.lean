/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpLemKineticCsAccessExteriorCubeChains.CubeMetricBounds

/-! # Uniform mesh bounds for exterior cube chains -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology Metric
open scoped ENNReal NNReal

/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): choose one
compact set of cube centers and a uniform mesh constant that keeps doubled cubes exterior and
controls their height. -/
theorem kineticCsExteriorMesh {d : ℕ} (height : GKEK.Phase d → ℝ)
    (hHeight : LocallyLipschitz height) (D T Ominus Oplus : Set (GKEK.Phase d))
    (hD : IsCompact D) (hT : IsClosed T) (hDT : Disjoint D T)
    (hOminus : IsOpen Ominus) (hOplus : IsOpen Oplus)
    (xMinus xPlus : GKEK.Phase d) (hxMinus : xMinus ∈ Ominus)
    (hxPlus : xPlus ∈ Oplus) (b₀ : ℝ) (hb₀ : 0 < b₀) :
    ∃ (Kcenters : Set (GKEK.Phase d)) (R c : ℝ), IsCompact Kcenters ∧ 0 ≤ R ∧
      0 < c ∧ (∀ x ∈ D, (∀ i : Fin d, |x.q i| ≤ R) ∧
        (∀ i : Fin d, |x.p i| ≤ R)) ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → let ρ := c * δ;
        (GKEK.Internal.Wells.phaseProductCube xMinus (2 * (2 * ρ))
            (2 * (2 * ρ)) ⊆ Ominus) ∧
        (GKEK.Internal.Wells.phaseProductCube xPlus (2 * (2 * ρ))
            (2 * (2 * ρ)) ⊆ Oplus) ∧
        ∀ a y : GKEK.Phase d, y ∈ D →
          y ∈ GKEK.Internal.Wells.phaseProductCube a ρ ρ →
          a ∈ Kcenters ∧
            IsCompact (closure (GKEK.Internal.Wells.phaseProductCube a
              (2 * (2 * ρ)) (2 * (2 * ρ)))) ∧
            closure (GKEK.Internal.Wells.phaseProductCube a
              (2 * (2 * ρ)) (2 * (2 * ρ))) ⊆ Tᶜ ∧
            ∀ x ∈ GKEK.Internal.Wells.phaseProductCube a
                (2 * (2 * ρ)) (2 * (2 * ρ)),
              height x ≤ height y + (b₀ / 2) * δ := by
  let Kcenters : Set (GKEK.Phase d) := Metric.cthickening 1 D
  have hKcenters : IsCompact Kcenters := hD.cthickening
  have hDcenters : D ⊆ Kcenters := by
    intro x hx
    exact Metric.self_subset_cthickening D hx
  obtain ⟨rD, hDball⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : GKEK.Phase d)).mp hD.isBounded
  let R : ℝ := max 0 rD
  have hR : 0 ≤ R := le_max_left _ _
  have hCoordinates : ∀ x ∈ D,
      (∀ i : Fin d, |x.q i| ≤ R) ∧ (∀ i : Fin d, |x.p i| ≤ R) := by
    intro x hx
    have hxnorm : ‖x‖ ≤ R := by
      have hxball := Metric.mem_closedBall.mp (hDball hx)
      have hxnorm' : ‖x‖ ≤ rD := by simpa [dist_eq_norm] using hxball
      exact hxnorm'.trans (le_max_right _ _)
    refine ⟨?_, ?_⟩
    · intro i
      calc
        |x.q i| = ‖x.q i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x.q‖ := PiLp.norm_apply_le x.q i
        _ ≤ ‖x‖ := by
          simpa [GKEK.Phase.q] using
            (WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
              (α := GKEK.Pos d) (β := GKEK.Pos d) x)
        _ ≤ R := hxnorm
    · intro i
      calc
        |x.p i| = ‖x.p i‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖x.p‖ := PiLp.norm_apply_le x.p i
        _ ≤ ‖x‖ := by
          simpa [GKEK.Phase.p] using
            (WithLp.norm_snd_le (p := (2 : ℝ≥0∞))
              (α := GKEK.Pos d) (β := GKEK.Pos d) x)
        _ ≤ R := hxnorm
  obtain ⟨εnn, hεnn, hsep⟩ := exists_pos_forall_lt_edist hD hT hDT
  let ε : ℝ := εnn
  have hε : 0 < ε := by exact_mod_cast hεnn
  have hsepReal : ∀ y ∈ D, ∀ z ∈ T, ε ≤ dist y z := by
    intro y hy z hz
    have h' : (εnn : ℝ≥0∞) < ENNReal.ofReal (dist y z) := by
      simpa [edist_dist] using hsep y hy z hz
    have hreal : (εnn : ℝ) < dist y z := ENNReal.coe_lt_ofReal.mp h'
    change (εnn : ℝ) ≤ dist y z
    exact hreal.le
  obtain ⟨rMinus, hrMinus, hballMinus⟩ :=
    Metric.mem_nhds_iff.mp (hOminus.mem_nhds hxMinus)
  obtain ⟨rPlus, hrPlus, hballPlus⟩ :=
    Metric.mem_nhds_iff.mp (hOplus.mem_nhds hxPlus)
  obtain ⟨Lnn, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hKcenters hHeight.locallyLipschitzOn
  let L : ℝ := Lnn
  have hLnonneg : 0 ≤ L := Lnn.2
  have hHeightLip (x y : GKEK.Phase d) (hx : x ∈ Kcenters)
      (hy : y ∈ Kcenters) : |height x - height y| ≤ L * dist x y := by
    have h := hL.dist_le_mul x hx y hy
    simpa only [Real.dist_eq, Real.norm_eq_abs] using h
  let M : ℝ := 25 * ((d : ℝ) + 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hLp : 0 < L + 1 := by linarith [hLnonneg]
  let c : ℝ := min (1 / (2 * M))
    (min (ε / (2 * M))
      (min (rMinus / (2 * M))
        (min (rPlus / (2 * M)) (b₀ / (2 * M * (L + 1))))))
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₁ : c ≤ 1 / (2 * M) := min_le_left _ _
  have hcRest₁ : c ≤ min (ε / (2 * M))
      (min (rMinus / (2 * M))
        (min (rPlus / (2 * M)) (b₀ / (2 * M * (L + 1))))) := min_le_right _ _
  have hc₂ : c ≤ ε / (2 * M) := hcRest₁.trans (min_le_left _ _)
  have hcRest₂ : c ≤ min (rMinus / (2 * M))
      (min (rPlus / (2 * M)) (b₀ / (2 * M * (L + 1)))) :=
    hcRest₁.trans (min_le_right _ _)
  have hc₃ : c ≤ rMinus / (2 * M) := hcRest₂.trans (min_le_left _ _)
  have hcRest₃ : c ≤ min (rPlus / (2 * M)) (b₀ / (2 * M * (L + 1))) :=
    hcRest₂.trans (min_le_right _ _)
  have hc₄ : c ≤ rPlus / (2 * M) := hcRest₃.trans (min_le_left _ _)
  have hc₅ : c ≤ b₀ / (2 * M * (L + 1)) :=
    hcRest₃.trans (min_le_right _ _)
  have hMc₁ : M * c ≤ 1 / 2 := by
    calc
      M * c ≤ M * (1 / (2 * M)) := mul_le_mul_of_nonneg_left hc₁ hM.le
      _ = 1 / 2 := by field_simp [ne_of_gt hM]
  have hMcε : M * c ≤ ε / 2 := by
    calc
      M * c ≤ M * (ε / (2 * M)) := mul_le_mul_of_nonneg_left hc₂ hM.le
      _ = ε / 2 := by field_simp [ne_of_gt hM]
  have hMcMinus : M * c ≤ rMinus / 2 := by
    calc
      M * c ≤ M * (rMinus / (2 * M)) := mul_le_mul_of_nonneg_left hc₃ hM.le
      _ = rMinus / 2 := by field_simp [ne_of_gt hM]
  have hMcPlus : M * c ≤ rPlus / 2 := by
    calc
      M * c ≤ M * (rPlus / (2 * M)) := mul_le_mul_of_nonneg_left hc₄ hM.le
      _ = rPlus / 2 := by field_simp [ne_of_gt hM]
  have hMcLip : M * c ≤ b₀ / (2 * (L + 1)) := by
    calc
      M * c ≤ M * (b₀ / (2 * M * (L + 1))) := mul_le_mul_of_nonneg_left hc₅ hM.le
      _ = b₀ / (2 * (L + 1)) := by field_simp [ne_of_gt hM]
  have hMcεlt : M * c < ε := by linarith [hε]
  have hMcMinuslt : M * c < rMinus := by linarith [hrMinus]
  have hMcPluslt : M * c < rPlus := by linarith [hrPlus]
  have hratio : L / (L + 1) ≤ 1 := (div_le_iff₀ hLp).2 (by linarith)
  have hMeshLip : L * (M * c) ≤ b₀ / 2 := by
    calc
      L * (M * c) ≤ L * (b₀ / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hMcLip hLnonneg
      _ = (b₀ / 2) * (L / (L + 1)) := by field_simp [ne_of_gt hLp]
      _ ≤ b₀ / 2 := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ b₀ / 2)
  refine ⟨Kcenters, R, c, hKcenters, hR, hc, hCoordinates, ?_⟩
  intro δ hδ hδone
  let ρ : ℝ := c * δ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hMeshRadius : M * ρ ≤ 1 := by
    calc
      M * ρ = (M * c) * δ := by dsimp [ρ]; ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith [hMc₁]) hδ.le
      _ ≤ 1 := by nlinarith
  have hMeshClear : M * ρ < ε := by
    calc
      M * ρ = (M * c) * δ := by dsimp [ρ]; ring
      _ ≤ (M * c) * 1 := mul_le_mul_of_nonneg_left hδone (by positivity)
      _ < ε := by simpa using hMcεlt
  have hMeshMinus : M * ρ < rMinus := by
    calc
      M * ρ = (M * c) * δ := by dsimp [ρ]; ring
      _ ≤ (M * c) * 1 := mul_le_mul_of_nonneg_left hδone (by positivity)
      _ < rMinus := by simpa using hMcMinuslt
  have hMeshPlus : M * ρ < rPlus := by
    calc
      M * ρ = (M * c) * δ := by dsimp [ρ]; ring
      _ ≤ (M * c) * 1 := mul_le_mul_of_nonneg_left hδone (by positivity)
      _ < rPlus := by simpa using hMcPluslt
  have hMeshLipδ : L * (M * ρ) ≤ (b₀ / 2) * δ := by
    calc
      L * (M * ρ) = (L * (M * c)) * δ := by dsimp [ρ]; ring
      _ ≤ (b₀ / 2) * δ := mul_le_mul_of_nonneg_right hMeshLip hδ.le
  have hselfMinus : xMinus ∈
      GKEK.Internal.Wells.phaseProductCube xMinus ρ ρ := by
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor <;> intro i <;> simp [hρ]
  have hmetricMinus := kineticCsExteriorCubeMetricBounds xMinus xMinus ρ hρ hselfMinus
  have hballMinusSubset : Metric.closedBall xMinus (M * ρ) ⊆ Metric.ball xMinus rMinus := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hx).trans_lt hMeshMinus
  have hselfPlus : xPlus ∈ GKEK.Internal.Wells.phaseProductCube xPlus ρ ρ := by
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor <;> intro i <;> simp [hρ]
  have hmetricPlus := kineticCsExteriorCubeMetricBounds xPlus xPlus ρ hρ hselfPlus
  have hballPlusSubset : Metric.closedBall xPlus (M * ρ) ⊆ Metric.ball xPlus rPlus := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hx).trans_lt hMeshPlus
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply hballMinus
    apply hballMinusSubset
    exact hmetricMinus.2 (subset_closure hx)
  · intro x hx
    apply hballPlus
    apply hballPlusSubset
    exact hmetricPlus.2 (subset_closure hx)
  · intro a y hyD hyCube
    have hmetric := kineticCsExteriorCubeMetricBounds a y ρ hρ hyCube
    have hballK : Metric.closedBall y (M * ρ) ⊆ Kcenters := by
      intro z hz
      change z ∈ Metric.cthickening 1 D
      apply Metric.cthickening_mono hMeshRadius D
      exact Metric.closedBall_subset_cthickening hyD (M * ρ) hz
    have haK : a ∈ Kcenters := hballK hmetric.1
    have hclosureK : closure (GKEK.Internal.Wells.phaseProductCube a
        (2 * (2 * ρ)) (2 * (2 * ρ))) ⊆ Kcenters := hmetric.2.trans hballK
    have hclosureCompact : IsCompact (closure
        (GKEK.Internal.Wells.phaseProductCube a (2 * (2 * ρ)) (2 * (2 * ρ)))) :=
      (isCompact_closedBall y (M * ρ)).of_isClosed_subset isClosed_closure hmetric.2
    have hclosureClear : closure (GKEK.Internal.Wells.phaseProductCube a
        (2 * (2 * ρ)) (2 * (2 * ρ))) ⊆ Tᶜ := by
      intro x hx hxT
      have hsep' := hsepReal y hyD x hxT
      have hxball := Metric.mem_closedBall.mp (hmetric.2 hx)
      have hdist : dist y x ≤ M * ρ := by simpa [dist_comm] using hxball
      linarith [hMeshClear]
    refine ⟨haK, hclosureCompact, hclosureClear, ?_⟩
    intro x hx
    have hxK : x ∈ Kcenters := hclosureK (subset_closure hx)
    have hyK : y ∈ Kcenters := hDcenters hyD
    have hdist := Metric.mem_closedBall.mp (hmetric.2 (subset_closure hx))
    have hheight := hHeightLip x y hxK hyK
    have hheightdiff : height x - height y ≤ L * (M * ρ) := by
      calc
        height x - height y ≤ |height x - height y| := le_abs_self _
        _ ≤ L * dist x y := hheight
        _ ≤ L * (M * ρ) := by
          apply mul_le_mul_of_nonneg_left _ hLnonneg
          simpa [dist_comm] using hdist
    calc
      height x = height y + (height x - height y) := by ring
      _ ≤ height y + L * (M * ρ) := by linarith
      _ ≤ height y + (b₀ / 2) * δ := by linarith [hMeshLipδ]
end GKEK.Internal.Diffusive
