/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Adjoint potential under configuration reflection
-/

@[expose] public noncomputable section

open Set

namespace GKEK.Internal.Cauchy

private def kineticTruncationPositionReflection {d : ℕ} (x : Phase d) : Phase d :=
  Phase.mk (-x.q) x.p

private def kineticTruncationConfigurationNegation {d : ℕ} (q : Pos d) : Pos d := -q

private theorem kineticTruncation_reflectedConfigurationProjection {d : ℕ}
    (D : Set (ℝ × Phase d)) :
    GKEK.projQ
        (kineticTruncationPositionReflection '' (Prod.snd '' D)) =
      kineticTruncationConfigurationNegation '' (Phase.q '' (Prod.snd '' D)) := by
  unfold GKEK.projQ
  ext q
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, hx⟩
    refine ⟨Phase.q y, ⟨y, hy, rfl⟩, ?_⟩
    simpa [kineticTruncationPositionReflection,
      kineticTruncationConfigurationNegation, Phase.q, Phase.mk] using hx
  · rintro ⟨q₀, ⟨y, hy, rfl⟩, hq⟩
    refine ⟨kineticTruncationPositionReflection y, ⟨y, hy, rfl⟩, ?_⟩
    simpa [kineticTruncationPositionReflection,
      kineticTruncationConfigurationNegation, Phase.q, Phase.mk] using hq

private theorem kineticTruncation_configurationNegation_isometry {d : ℕ} :
    Isometry (kineticTruncationConfigurationNegation : Pos d → Pos d) := by
  intro x y
  simp [kineticTruncationConfigurationNegation]

private theorem kineticTruncation_locallyLipschitzOn_neg {d : ℕ}
    (S : Set (Pos d)) (U : Pos d → ℝ)
    (hU : LocallyLipschitzOn
      (kineticTruncationConfigurationNegation '' S) U) :
    LocallyLipschitzOn S (fun q => U (-q)) := by
  have hU' :
      LocallyLipschitzOn (kineticTruncationConfigurationNegation '' S)
        ((U ∘ kineticTruncationConfigurationNegation) ∘
          kineticTruncationConfigurationNegation) := by
    simpa [Function.comp_def, kineticTruncationConfigurationNegation] using hU
  have h := kineticTruncation_configurationNegation_isometry.locallyLipschitzOn_image
    (s := kineticTruncationConfigurationNegation '' S)
    (h := U ∘ kineticTruncationConfigurationNegation) hU'
  simpa [Function.comp_def, kineticTruncationConfigurationNegation,
    Set.image_image] using h

private theorem kineticTruncation_gradient_neg_comp {d : ℕ}
    (U : Pos d → ℝ) (q : Pos d) :
    gradient (fun x => U (-x)) q = -gradient U (-q) := by
  have hfun : (fun x : Pos d => U (-x)) = fun x => U ((-1 : ℝ) • x) := by
    funext x
    simp
  rw [hfun, gradient, fderiv_comp_smul]
  simp [gradient]

/-- **The admissible truncations step in the proof of Lemma (ca:lem:kinetic-local-estimates).**
Re-express the forward reflected drift as the adjoint drift of a locally Lipschitz reflected
potential. -/
theorem kineticTruncation_exists_adjointPotential {d : ℕ} {D : Set (ℝ × Phase d)}
    (U : Pos d → ℝ) (γ : ℝ) (direction : KineticOperatorDirection)
    (hUloc : LocallyLipschitzOn
      (GKEK.projQ
        ((if direction = .forward then
            (fun x : Phase d => Phase.mk (-x.q) x.p) else id) ''
          (Prod.snd '' D))) U) :
    ∃ V : Pos d → ℝ,
      LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) V ∧
        (fun z : ℝ × Phase d =>
          if direction = .forward then -gradient U (-z.2.q) - γ • z.2.p
          else gradient U z.2.q - γ • z.2.p) =
          fun z => gradient V z.2.q - γ • z.2.p := by
  by_cases hdir : direction = .forward
  · let S : Set (Pos d) := Phase.q '' (Prod.snd '' D)
    let V : Pos d → ℝ := fun q => U (-q)
    refine ⟨V, ?_, ?_⟩
    · have hUloc' :
          LocallyLipschitzOn
            (kineticTruncationConfigurationNegation '' S) U := by
        rw [← kineticTruncation_reflectedConfigurationProjection]
        change LocallyLipschitzOn
          (GKEK.projQ
            ((fun x : Phase d => Phase.mk (-x.q) x.p) '' (Prod.snd '' D))) U
        simpa [S, hdir] using hUloc
      simpa [V] using kineticTruncation_locallyLipschitzOn_neg S U hUloc'
    · subst direction
      funext z
      change -gradient U (-z.2.q) - γ • z.2.p =
        gradient (fun q => U (-q)) z.2.q - γ • z.2.p
      rw [kineticTruncation_gradient_neg_comp]
  · refine ⟨U, ?_, ?_⟩
    · have hId :
          (if direction = .forward then
              (fun x : Phase d => Phase.mk (-x.q) x.p) else id) =
            (id : Phase d → Phase d) := by simp [hdir]
      simpa [hId, GKEK.projQ] using hUloc
    · funext z
      simp [hdir]

end GKEK.Internal.Cauchy

end
