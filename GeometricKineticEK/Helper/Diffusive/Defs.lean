/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.distP
public import GeometricKineticEK.Frozen.Defs.cutP
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle

/-!
# Source objects for the diffusive saddle estimates
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Diffusive

open Set Filter Asymptotics
open scoped Topology
open scoped ENNReal NNReal ContDiff

/-- The unstable profile mass `I_{g,ε}=∫_I exp(-g/ε) ds` (equation (cg:eq:profile-integrals)). -/
def profileIntegral (g : ℝ → ℝ) (I : Set ℝ) (ε : ℝ) : ℝ :=
  ∫ s in I, Real.exp (-g s / ε)

/-- The stable profile mass `Z_{G,ε}=∫_Y exp(-G/ε) dy` (Assumption (ass:ek-defect)). -/
def transverseProfileIntegral {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (ε : ℝ) : ℝ :=
  ∫ y in Y, Real.exp (-G y / ε)

/-- The model capacity `K_ε=ε a exp(-H_*/ε) Z_{G,ε}/I_{g,ε}` (equation
(cp:eq:kinetic-cs-model-integrals)). -/
def modelCapacity (ε a Hstar ZG Ig : ℝ) : ℝ :=
  ε * a * Real.exp (-Hstar / ε) * ZG / Ig

/-- The two weighted geometric quantities from Definition (def:ek-geometry): the frozen path
distance and cut value for the same Hamiltonian, chart, and terminals. This bundles the frozen
definitions without introducing local copies of their path or surface classes. -/
noncomputable def ekGeometry {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (A B : Set (GKEK.Phase d)) : ℝ → ℝ≥0∞ × ℝ≥0∞ :=
  fun ε =>
    (GKEK.Raw.distP U (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε,
      GKEK.cutP hd U P A B ε)

/-- A smooth nonincreasing cutoff on the source half-line, equal to one through level one and zero
from level two onward (equation (cp:eq:kinetic-cs-profile)). -/
structure KineticProfileCutoff where
  toFun : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ toFun (Ici (0 : ℝ))
  range : ∀ t ∈ Ici (0 : ℝ), toFun t ∈ Icc (0 : ℝ) 1
  antitone : AntitoneOn toFun (Ici (0 : ℝ))
  one : ∀ t ∈ Icc (0 : ℝ) 1, toFun t = 1
  zero : ∀ t, 2 ≤ t → toFun t = 0

/-- The fixed-cutoff longitudinal profile data `ψ_ε`, `L_ε`, and its normalized primitive `f_ε`,
with constant extensions on the two sides of the bridge (equation (cp:eq:kinetic-cs-profile)). Users
establish positivity of `L_ε` before using the normalization; this definition records the source
expressions without asserting that positivity. -/
def kineticCsProfileTerms (θ : KineticProfileCutoff) (g : ℝ → ℝ) (δε : ℝ → ℝ)
    (I : Set ℝ) (sMinus sPlus ε : ℝ) :
    (ℝ → ℝ) × ℝ × (ℝ → ℝ) := by
  classical
  let ψ : ℝ → ℝ := fun s => θ.toFun (g s / δε ε)
  let L : ℝ := ∫ s in I, ψ s * Real.exp (-g s / ε)
  let f : ℝ → ℝ := fun s =>
    if s ∈ I then (∫ t in s..sPlus, ψ t * Real.exp (-g t / ε)) / L
    else if s ≤ sMinus then 1 else 0
  exact (ψ, L, f)

/-- The zero-extended longitudinal trial field `x_ε(Φ(s,y)) = χ(y) f'_ε(s) n` (equation
(cp:eq:kinetic-cs-field)). The support and cutoff properties of `χ` are hypotheses on the supplied
data in the estimates using this field. -/
def kineticCsField {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (χ : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong : ℝ → ℝ) (n : GKEK.Phase d) : GKEK.Phase d → GKEK.Phase d := by
  classical
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
  exact fun x => if x ∈ N then
    let c : GKEK.Chart (2 * d - 1) := P.symm (x - z)
    let sy := WithLp.ofLp c
    (χ sy.2 * deriv fLong sy.1) • n
  else 0

/-- The trial lifting, using the longitudinal profile in the bridge and the access separator off it
(equation (cp:eq:kinetic-cs-lifting)). The compact support and regularity claims are supplied by the
corresponding target theorem. -/
def kineticCsLifting {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (χ : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (fLong φ₀ : ℝ → ℝ) (ζ : GKEK.Phase d → ℝ) : GKEK.Phase d → ℝ := by
  classical
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))
  exact fun x => if x ∈ N then
    let c : GKEK.Chart (2 * d - 1) := P.symm (x - z)
    let sy := WithLp.ofLp c
    φ₀ sy.1 + χ sy.2 * (fLong sy.1 - φ₀ sy.1)
  else ζ x

/-- The left kinetic side layer in chart coordinates (equation (cp:eq:kinetic-cs-layers)). -/
def kineticCsLayerMinus {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ) :
    Set (GKEK.Phase d) :=
  (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
    (WithLp.ofLp c).1 < 0 ∧ δ < g (WithLp.ofLp c).1 ∧
      g (WithLp.ofLp c).1 < 2 * δ ∧ G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ}

/-- The right kinetic side layer in chart coordinates (equation (cp:eq:kinetic-cs-layers)). -/
def kineticCsLayerPlus {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ) :
    Set (GKEK.Phase d) :=
  (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
    0 < (WithLp.ofLp c).1 ∧ δ < g (WithLp.ofLp c).1 ∧
      g (WithLp.ofLp c).1 < 2 * δ ∧ G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ}


/-- The deterministic profile witness selected from the existential profile field of one frozen
saddle. Every result about a fixed saddle uses the same projections, so access, asymptotic, and
capacity statements cannot independently choose unrelated profiles. -/
@[irreducible] noncomputable def selectedSaddleProfileRadius {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) : ℝ :=
  Classical.choose hS.profiles

/-- The longitudinal profile selected together with a frozen saddle's radius. -/
@[irreducible] noncomputable def selectedSaddleLongitudinalProfile {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec hS.profiles)

/-- The transverse profile selected together with the frozen saddle's longitudinal profile. -/
@[irreducible] noncomputable def selectedSaddleTransverseProfile {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
      EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles))

/-- The modulus selected with the frozen saddle profiles. -/
@[irreducible] noncomputable def selectedSaddleProfileModulus {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec hS.profiles)))

private theorem selectedSaddleProfileModulus_choose_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileModulus hS =
      Classical.choose (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec hS.profiles))) := by
  delta selectedSaddleProfileModulus
  rfl

private theorem selectedSaddleProfileRadius_choose_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleProfileRadius hS = Classical.choose hS.profiles := by
  delta selectedSaddleProfileRadius
  rfl

private theorem selectedSaddleLongitudinalProfile_choose_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleLongitudinalProfile hS =
      Classical.choose (Classical.choose_spec hS.profiles) := by
  delta selectedSaddleLongitudinalProfile
  rfl

private theorem selectedSaddleTransverseProfile_choose_eq {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    selectedSaddleTransverseProfile hS =
      Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles)) := by
  delta selectedSaddleTransverseProfile
  rfl

/-- The Hamiltonian remainder for the single profile witness selected from a frozen saddle
(Assumption (ass:ek-profiles), Assumption (ass:ek-defect)). -/
noncomputable def selectedSaddleRemainder {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
  fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) -
    (Hs - selectedSaddleLongitudinalProfile hS s +
      selectedSaddleTransverseProfile hS y)

/-- The complete defect-scale assumption, evaluated on the profile witnesses selected from
`DiffusiveSaddle.profiles` (Assumption (ass:ek-defect)). -/
def saddleDefectSpec {d : ℕ}
    {U : GKEK.Pos d → ℝ} {z : GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (δ : ℝ → ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) : Prop :=
  (∀ ε > 0, 0 < δ ε) ∧ MonotoneOn δ (Ioi 0) ∧
    Tendsto δ (nhdsWithin (0 : ℝ) (Ioi 0)) (𝓝 0) ∧
    Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (nhdsWithin (0 : ℝ) (Ioi 0)) atTop ∧
    let R := fun s y => GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
      Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|)
      =o[nhdsWithin (0 : ℝ) (Ioi 0)] (fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε))

/-- The fixed chart and profile hypotheses through the original bridge, excluding both global
separation and the longitudinal derivative defect. This is the source interface for profile-only
comparison estimates (Assumption (ass:ek-profiles)). -/
structure DiffusiveProfileSource {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs r₀ : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) : Prop where
  chart : ‖n‖ = 1 ∧ n.p ≠ 0 ∧ (∀ y, inner ℝ n (E y) = 0) ∧
    a = γ * ‖n.p‖ ^ 2 ∧
    (∀ s y, P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y)
  profiles1 : 0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s)
  profiles2 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀}
  profiles3 : Bornology.IsBounded {y | G y < r₀} ∧ Hs = GKEK.ham U z ∧
    MonotoneOn omegaMod (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ omegaMod t)
  profiles4 : omegaMod 0 = 0 ∧ Tendsto (fun t => omegaMod t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) ∧
    0 < rs
  profiles5 : 4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), omegaMod t ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs})

/-- The chart, profile, and global-separation portion of a diffusive saddle, with the derivative
defect deliberately omitted. This is the source interface for the geometric results at Lemma
(cg:lem:component-access) and Proposition (cg:prop:global-geometry) (Assumption (ass:ek-profiles),
Assumption (ass:ek-global)). -/
structure DiffusiveGeometrySource {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs r₀ : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) : Prop where
  chart : ‖n‖ = 1 ∧ n.p ≠ 0 ∧ (∀ y, inner ℝ n (E y) = 0) ∧
    a = γ * ‖n.p‖ ^ 2 ∧
    (∀ s y, P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y)
  profiles1 : 0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s)
  profiles2 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀}
  profiles3 : Bornology.IsBounded {y | G y < r₀} ∧ Hs = GKEK.ham U z ∧
    MonotoneOn omegaMod (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ omegaMod t)
  profiles4 : omegaMod 0 = 0 ∧ Tendsto (fun t => omegaMod t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        omegaMod (g s) + omegaMod (G y)) ∧
    0 < rs
  profiles5 : 4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), omegaMod t ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
    (let N : Set (GKEK.Phase d) :=
       (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
     let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
     let Ws : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
     let Ic : Set ℝ := {s | g s < rs / 8}
     let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
       {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
     let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
       {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
     GKEK.Phase.mk qa 0 ∉ closure N ∧ GKEK.Phase.mk qb 0 ∉ closure N ∧
     max (U qa) (U qb) < Hs - rs ∧
     (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
         connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qa 0) ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
         connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qb 0)) ∧
     ∀ x ∈ Ws \ closure N,
       ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
          (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty))


-- The frozen profile field nests its defect existential after four profile witnesses. These
-- theorems expose consecutive source clauses in small checked pieces.
/-- The first four selected profile clauses (Assumption (ass:ek-profiles)). -/
theorem selectedSaddleProfileAssumptions {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    let r₀ := selectedSaddleProfileRadius hS
    let g := selectedSaddleLongitudinalProfile hS
    let G := selectedSaddleTransverseProfile hS
    0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  rw [selectedSaddleProfileRadius_choose_eq hS, selectedSaddleLongitudinalProfile_choose_eq hS,
    selectedSaddleTransverseProfile_choose_eq hS]
  exact ⟨h1, h2, h3, h4⟩

/-- The next four selected nonnegativity and sublevel clauses. -/
theorem selectedSaddleProfileTail4 {d : ℕ} {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    let r₀ := selectedSaddleProfileRadius hS
    let g := selectedSaddleLongitudinalProfile hS
    let G := selectedSaddleTransverseProfile hS
    (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  rw [selectedSaddleProfileRadius_choose_eq hS, selectedSaddleLongitudinalProfile_choose_eq hS,
    selectedSaddleTransverseProfile_choose_eq hS]
  exact ⟨h5, h6, h7, h8⟩

/-- The next four transverse-sublevel and modulus clauses. -/
theorem selectedSaddleProfileTail8 {d : ℕ} {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    let r₀ := Classical.choose hS.profiles
    let G := Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles))
    let omegaMod := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
    Bornology.IsBounded {y | G y < r₀} ∧ Hs = GKEK.ham U z ∧
      MonotoneOn omegaMod (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ omegaMod t) := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  exact ⟨h9, h10, h11, h12⟩

/-- The next four modulus and remainder clauses. -/
theorem selectedSaddleProfileTail12 {d : ℕ} {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    let r₀ := Classical.choose hS.profiles
    let g := Classical.choose (Classical.choose_spec hS.profiles)
    let G := Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles))
    let omegaMod := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
    omegaMod 0 = 0 ∧ Tendsto (fun t => omegaMod t / t) (𝓝[>] 0) (𝓝 0) ∧
      (∀ s y, g s < r₀ → G y < r₀ →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          omegaMod (g s) + omegaMod (G y)) ∧ 0 < rs := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  exact ⟨h13, h14, h15, h16⟩

/-- The original bridge and global separation clauses selected with the same profiles. -/
theorem selectedSaddleProfileTail16 {d : ℕ} {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    let r₀ := Classical.choose hS.profiles
    let g := Classical.choose (Classical.choose_spec hS.profiles)
    let G := Classical.choose (Classical.choose_spec (Classical.choose_spec hS.profiles))
    let omegaMod := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
    4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), omegaMod t ≤ t / 8) ∧
      I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
      (let N : Set (GKEK.Phase d) :=
         (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
       let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
       let Ws : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs + rs / 8}
       let Ic : Set ℝ := {s | g s < rs / 8}
       let AN : Set (GKEK.Phase d) := {GKEK.Phase.mk qa 0} ∪
         {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
       let BN : Set (GKEK.Phase d) := {GKEK.Phase.mk qb 0} ∪
         {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
       GKEK.Phase.mk qa 0 ∉ closure N ∧ GKEK.Phase.mk qb 0 ∉ closure N ∧
       max (U qa) (U qb) < Hs - rs ∧
       (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
         (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
           connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qa 0) ∧
         (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
           connectedComponentIn {x | GKEK.ham U x < Hs - δ₀} (GKEK.Phase.mk qb 0)) ∧
       ∀ x ∈ Ws \ closure N,
         ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
            (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty)) := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  exact ⟨h17, h18, h19, h20⟩

/-- The final selected defect-scale witness from the same frozen saddle. -/
theorem selectedSaddleProfileTail20 {d : ℕ} {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    ∃ δ : ℝ → ℝ, saddleDefectSpec (U := U) (z := z) (P := P) (Hs := Hs) (I := I) δ
      (selectedSaddleLongitudinalProfile hS) (selectedSaddleTransverseProfile hS) := by
  classical
  have hTail := Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hS.profiles)))
  rcases hTail with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      h16, h17, h18, h19, h20, h21⟩
  rw [selectedSaddleLongitudinalProfile_choose_eq hS,
    selectedSaddleTransverseProfile_choose_eq hS]
  unfold saddleDefectSpec
  exact h21

/-- The defect function chosen from the same frozen saddle witnesses as `g`, `G`, and `ω`, with its
entire source specification retained (Assumption (ass:ek-defect)). -/
noncomputable def selectedSaddleDefectData {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    {δ : ℝ → ℝ // saddleDefectSpec (U := U) (z := z) (P := P) (Hs := Hs)
      (I := I) δ
      (selectedSaddleLongitudinalProfile hS) (selectedSaddleTransverseProfile hS)} := by
  classical
  have hDefect : ∃ δ : ℝ → ℝ,
      saddleDefectSpec (U := U) (z := z) (P := P) (Hs := Hs) (I := I) δ
        (selectedSaddleLongitudinalProfile hS)
        (selectedSaddleTransverseProfile hS) :=
    selectedSaddleProfileTail20 hS
  exact ⟨Classical.choose hDefect, Classical.choose_spec hDefect⟩
/-- The scale component of `selectedSaddleDefectData`. -/
noncomputable def selectedSaddleDefectScale {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) : ℝ → ℝ :=
  (selectedSaddleDefectData hS).1

/-- The selected defect scale satisfies the full frozen-saddle defect assumption. -/
theorem selectedSaddleDefectScale_spec {d : ℕ}
    {hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1}
    {U : GKEK.Pos d → ℝ} {γ : ℝ} {qa qb : GKEK.Pos d}
    {z n : GKEK.Phase d}
    {E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d}
    {P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d}
    {Hs a rs : ℝ} {I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))}
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    saddleDefectSpec (U := U) (z := z) (P := P) (Hs := Hs) (I := I)
      (selectedSaddleDefectScale hS)
      (selectedSaddleLongitudinalProfile hS) (selectedSaddleTransverseProfile hS) :=
  (selectedSaddleDefectData hS).2

/-- The source access geometry at scale `r`: a diffeomorphic access tube joining the terminal
interiors, with low-energy access portions, together with a compact smooth separator whose exterior
gradient is confined above the saddle. This is the literal object in Definition
(cg:def:access-geometry). -/
def AccessGeometry {d : ℕ} (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r Hstar : ℝ) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (N A B : Set (GKEK.Phase d))
    (φ₀ : ℝ → ℝ) (scMinus scPlus : ℝ) : Prop :=
  ∃ tMinus sMinus sPlus tPlus : ℝ,
    0 < r ∧ Hstar = GKEK.ham U z ∧
    tMinus < sMinus ∧ sMinus < sPlus ∧ sPlus < tPlus ∧
    I = Ioo sMinus sPlus ∧
    I = {s | g s < 4 * r} ∧
    Y = {y | G y < r} ∧
    {s | g s < r / 8} = Ioo scMinus scPlus ∧
    N = (fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y)) ∧
    ContDiff ℝ ∞ φ₀ ∧ (∀ s, φ₀ s ∈ Icc (0 : ℝ) 1) ∧
    (∀ s ≤ scMinus, φ₀ s = 1) ∧
    (∀ s ≥ scPlus, φ₀ s = 0) ∧
    StrictAntiOn φ₀ (Ioo scMinus scPlus) ∧
    φ₀ 0 = 1 / 2 ∧ deriv φ₀ 0 < 0 ∧
    (A ∪ B) ∩ closure N = ∅ ∧
    (∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - r) ∧
    ∃ Ψ : GKEK.Chart (2 * d - 1) → GKEK.Phase d,
      ∃ Ψinv : GKEK.Phase d → GKEK.Chart (2 * d - 1),
      ∃ O : Set (GKEK.Chart (2 * d - 1)),
        ∃ V : Set (GKEK.Phase d),
      ∃ ζ : GKEK.Phase d → ℝ,
        (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
          A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
          (∀ x ∈ OA, ζ x = 1) ∧ (∀ x ∈ OB, ζ x = 0)) ∧
        IsOpen O ∧ IsOpen V ∧
        (WithLp.toLp 2 '' (Icc tMinus tPlus ×ˢ closure Y)) ⊆ O ∧
        MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧
        (∀ c ∈ O, Ψinv (Ψ c) = c) ∧ (∀ c ∈ V, Ψ (Ψinv c) = c) ∧
        ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧
        (∀ c ∈ (WithLp.toLp 2 '' (closure I ×ˢ closure Y)),
          Ψ c = z + P c) ∧
        Ψ '' (WithLp.toLp 2 '' ({tMinus} ×ˢ closure Y)) ⊆ interior A ∧
        Ψ '' (WithLp.toLp 2 '' ({tPlus} ×ˢ closure Y)) ⊆ interior B ∧
        (∀ s ∈ Icc tMinus sMinus, ∀ y ∈ closure Y,
          GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar - r) ∧
        (∀ s ∈ Icc sPlus tPlus, ∀ y ∈ closure Y,
          GKEK.ham U (Ψ (WithLp.toLp 2 (s, y))) ≤ Hstar - r) ∧
        HasCompactSupport ζ ∧ ContDiffOn ℝ 2 ζ Set.univ ∧
        (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ s ∈ I, ∀ y ∈ Y,
          ζ (z + P (WithLp.toLp 2 (s, y))) = φ₀ s) ∧
        tsupport (gradient ζ) \ N ⊆ {x | Hstar + r / 4 ≤ GKEK.ham U x} ∧
        (∀ x, ζ x = 1 / 2 → fderiv ℝ ζ x ≠ 0)

end GKEK.Internal.Diffusive

end
