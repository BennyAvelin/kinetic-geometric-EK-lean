/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonCutoffProperties

/-! # Cutoff data for the thermal Harnack notes -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private theorem poissonHarnackCutoffProfile (b₁ b₂ : ℝ) (hb : b₁ < b₂) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ t, 0 ≤ θ t ∧ θ t ≤ 1) ∧
      (∀ t, t ≤ b₁ → θ t = 1) ∧
      (∀ t, b₂ ≤ t → θ t = 0) := by
  let θ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - b₁) / (b₂ - b₁))
  have hden : 0 < b₂ - b₁ := sub_pos.mpr hb
  have harg : ContDiff ℝ ∞ (fun t : ℝ => (t - b₁) / (b₂ - b₁)) := by
    exact (contDiff_id.sub contDiff_const).div_const (b₂ - b₁)
  have hsmooth : ContDiff ℝ ∞ θ := by
    dsimp [θ]
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp harg)
  refine ⟨θ, hsmooth, ?_, ?_, ?_⟩
  · intro t
    constructor
    · dsimp [θ]
      linarith [Real.smoothTransition.le_one ((t - b₁) / (b₂ - b₁))]
    · dsimp [θ]
      linarith [Real.smoothTransition.nonneg ((t - b₁) / (b₂ - b₁))]
  · intro t ht
    dsimp [θ]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  · intro t ht
    dsimp [θ]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · rw [one_le_div hden]
      linarith

private theorem poissonHarnackWeakGradientCongr {d : ℕ}
    {D : Set (GKEK.Phase d)} {u : GKEK.Phase d → ℝ}
    {G G' : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn D u G)
    (hGG' : G =ᵐ[volume.restrict D] G') :
    GKEK.HasWeakMomentumGradientOn D u G' := by
  refine ⟨hG.1, hG.2.1.congr hGG', hG.2.2.1, ?_, ?_⟩
  · intro K hK hKD
    have hGG'K : G =ᵐ[volume.restrict K] G' :=
      hGG'.filter_mono (ae_mono (Measure.restrict_mono_set volume hKD))
    exact (memLp_congr_ae hGG'K).1 (hG.2.2.2.1 K hK hKD)
  · intro φ hφ hφD i
    have hpair : (fun x => G' x i * φ x) =ᵐ[volume.restrict D]
        fun x => G x i * φ x := by
      filter_upwards [hGG'] with x hx
      rw [← hx]
    calc
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
          -∫ x in D, G x i * φ x ∂volume := hG.2.2.2.2 φ hφ hφD i
      _ = -∫ x in D, G' x i * φ x ∂volume := by
        congr 1
        exact integral_congr_ae hpair.symm

/-- The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness). The fixed cutoff
and momentum-gradient data follow from the cutoff preparation. -/
theorem poisson_harnack_cutoff_data {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (W Q D : Set (GKEK.Phase d)) (hWopen : IsOpen W)
    (hWcompact : IsCompact (closure W)) (hWD : W ⊆ D)
    (b₁ b₂ b₃ : ℝ) (hb₁b₂ : b₁ < b₂) (hb₂b₃ : b₂ < b₃)
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃})
    (hQbelow : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hQW : closure Q ⊆ W) :
    ∃ (χ : GKEK.Phase d → ℝ) (P : GKEK.Phase d → GKEK.Pos d) (L : NNReal),
      LipschitzWith L χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D ∧
      (∀ x, ‖χ x‖ ≤ 1) ∧ (∀ x ∈ Q, χ x = 1) ∧
      (∀ q, ContDiff ℝ ∞ (fun p => χ (GKEK.Phase.mk q p))) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ χ P ∧
      IsCompact (tsupport P) ∧
      tsupport P ⊆ {x | b₁ ≤ GKEK.ham U x} ∧
      (∃ Lp : ℝ, 0 ≤ Lp ∧ ∀ x, ‖P x‖ ≤ Lp) ∧
      (∀ᵐ x ∂volume,
        (fderiv ℝ χ x) (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) := by
  obtain ⟨θ, hθsmooth, hθbounds, hθone, hθzero⟩ :=
    poissonHarnackCutoffProfile b₁ b₂ hb₁b₂
  let χ : GKEK.Phase d → ℝ := GKEK.Internal.Wells.poissonCutoff U W θ
  have hcut := GKEK.Internal.Wells.poisson_cutoff_properties
    U hU_lip W hWopen hWcompact b₁ b₂ b₃ hb₁b₂ hb₂b₃ hfrontier
    θ hθsmooth hθbounds hθone hθzero Q hQbelow hQW
  rcases hcut with ⟨⟨Lχ, hLχ, hχlip⟩, hχfiber, hχderiv,
    ⟨G, hG, hGae, hGradSupport⟩, hχtransport, hχQ⟩
  let P : GKEK.Phase d → GKEK.Pos d := fun x =>
    gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p
  have hPband : tsupport P ⊆
      W ∩ {x | b₁ ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ b₂} := by
    simpa [P, χ] using hGradSupport
  have hPae : G =ᵐ[volume] P := by
    simpa [P] using hGae
  have hPweak : GKEK.HasWeakMomentumGradientOn Set.univ χ P := by
    apply poissonHarnackWeakGradientCongr hG
    simpa only [Measure.restrict_univ] using hPae
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (WithLp.fst : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (WithLp.snd : GKEK.Phase d → GKEK.Pos d)
    exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU_lip.continuous.comp hq).add
      (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
  have hcutSupport := GKEK.Internal.Wells.poissonCutoff_compactSupportIn
    U W θ b₂ b₃ hθzero hWopen hWcompact hhamcont hfrontier hb₂b₃
  have hχcompact : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    simpa [χ] using hcutSupport.1
  have hχD : tsupport χ ⊆ D := by
    intro x hx
    have hxW : x ∈ W := by simpa [χ] using hcutSupport.2 hx
    exact hWD hxW
  have hχbound : ∀ x, ‖χ x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ W
    · change ‖GKEK.Internal.Wells.poissonCutoff U W θ x‖ ≤ 1
      rw [GKEK.Internal.Wells.poissonCutoff_of_mem U W θ x hx]
      rw [Real.norm_eq_abs, abs_of_nonneg (hθbounds _).1]
      exact (hθbounds _).2
    · simp [χ, GKEK.Internal.Wells.poissonCutoff_of_not_mem, hx]
  have hPcompact : IsCompact (tsupport P) :=
    hWcompact.of_isClosed_subset (isClosed_tsupport P)
      (fun x hx => subset_closure (hPband hx).1)
  obtain ⟨Lp, hLp, hPderiv⟩ := hχderiv 0
  have hPbound : ∀ x, ‖P x‖ ≤ Lp := by
    intro x
    let f : GKEK.Pos d → ℝ := fun p => χ (GKEK.Phase.mk x.q p)
    have hdf : ‖fderiv ℝ f x.p‖ ≤ Lp := by
      rw [← norm_iteratedFDeriv_one]
      exact hPderiv x.q x.p
    have hgrad : ‖gradient f x.p‖ = ‖fderiv ℝ f x.p‖ := by
      rw [gradient, (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map]
    change ‖gradient (fun p => χ (GKEK.Phase.mk x.q p)) x.p‖ ≤ Lp
    rw [hgrad]
    exact hdf
  refine ⟨χ, P, ⟨Lχ, hLχ⟩, ?_, hχcompact, hχD, hχbound, hχQ,
    hχfiber, hPweak, hPcompact, ?_, ⟨Lp, hLp, hPbound⟩, hχtransport⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    exact hχlip x y
  · intro x hx
    exact (hPband hx).2.1

end GKEK.Internal.Wells

end
