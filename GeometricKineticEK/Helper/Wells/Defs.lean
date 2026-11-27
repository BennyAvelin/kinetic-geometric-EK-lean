/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.well
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Foundations.KolmogorovGeometry
public import GeometricKineticEK.Helper.Capacity.Defs

/-!
# Wells definitions

Definitions for the Wells statements.
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open GKEK
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

/-- Membership of a vector field in the source space `H₀¹(Q)^d`, represented as the closure of
compactly supported smooth fields in the componentwise `L²` plus weak-gradient `L²` norm. The array
`DW i j` is the weak derivative of component `i` in coordinate `j`. This literal closure encoding is
used for the Bogovskii cube estimates (the construction of the Bogovskii operator on a cube). -/
def HasH01Closure (Q : Set (GKEK.Pos d)) (W : GKEK.Pos d → GKEK.Pos d)
    (DW : Fin d → Fin d → GKEK.Pos d → ℝ) : Prop :=
  ∃ ψ : ℕ → Fin d → GKEK.Pos d → ℝ,
    (∀ n i, ContDiff ℝ ∞ (ψ n i) ∧ HasCompactSupport (ψ n i) ∧ tsupport (ψ n i) ⊆ Q) ∧
    (∀ i, Tendsto (fun n => eLpNorm (fun x => ψ n i x - (W x) i) 2
      (volume.restrict Q)) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun n => eLpNorm
      (fun x => fderiv ℝ (ψ n i) x (EuclideanSpace.single j 1) - DW i j x) 2
      (volume.restrict Q)) atTop (𝓝 0)

/-- The segment kernel in the cube Bogovskii right inverse. The profile `ω` is the compactly
supported smooth unit-mass bump on the cube's inscribed ball; the diagonal value is the source's
zero convention. -/
def bogovskiiKernel (omegaProfile : GKEK.Pos d → ℝ) (_hω_smooth : ContDiff ℝ ∞ omegaProfile)
    (_hω_compact : HasCompactSupport omegaProfile) (x y : GKEK.Pos d) : GKEK.Pos d :=
  if x = y then 0 else
    ∫ t in Set.Ioo (0 : ℝ) 1,
      (omegaProfile (y + t⁻¹ • (x - y)) * t ^ (-(d : ℝ))) • (t⁻¹ • (x - y)) ∂MeasureTheory.volume

/-- The Bogovskii integral field associated with `bogovskiiKernel` on a measurable cube (the segment
kernel of the Bogovskii right inverse on a cube). -/
def bogovskiiField (Q : Set (GKEK.Pos d)) (omegaProfile : GKEK.Pos d → ℝ)
    (hω_smooth : ContDiff ℝ ∞ omegaProfile) (hω_compact : HasCompactSupport omegaProfile)
    (f : GKEK.Pos d → ℝ) : GKEK.Pos d → GKEK.Pos d :=
  fun x =>
    ∫ y in Q, f y • bogovskiiKernel omegaProfile hω_smooth hω_compact x y ∂MeasureTheory.volume

/-- The bump on the unit-side cube obtained from the unit-ball profile (the construction of the
Bogovskii operator on a cube). -/
def bogovskiiUnitProfile (θ : GKEK.Pos d → ℝ) (x : GKEK.Pos d) : ℝ :=
  2 ^ d * θ ((2 : ℝ) • x)

/-- The field norm coefficient `A` of the Bogovskii constants on a cube, evaluated on the unit-side
bump `ψ`. For smooth compactly supported `ψ`, the supremum over points equals the essential supremum
for Lebesgue measure. -/
def bogovskiiA (ψ : GKEK.Pos d → ℝ) : ℝ :=
  (volume (Metric.ball (0 : GKEK.Pos d) 1)).toReal *
    (d : ℝ) ^ (((d : ℝ) + 1) / 2) * sSup (Set.range (fun x => |ψ x|))

/-- The directional coefficient `Kⱼ(φ)` used in the Bogovskii constants on a cube. The supremum is
taken over the absolute value of the derivative in direction `j`, which is continuous for the source
profiles. -/
def bogovskiiDirectionalConstant (j : Fin d) (φ : GKEK.Pos d → ℝ) : ℝ :=
  let e := EuclideanSpace.single j (1 : ℝ)
  let dφ := fun x => fderiv ℝ φ x e
  2 ^ (((d : ℝ) - 1) / 2) *
      ((∫ x, |φ x| ∂volume) + ∫ x, |fderiv ℝ dφ x e| ∂volume) +
    2 ^ d * sSup (Set.range (fun x => |dφ x|))

/-- The gradient norm coefficient `C₂` of the Bogovskii constants on a cube, evaluated on the
unit-side bump `ψ`. -/
def bogovskiiC2 (ψ : GKEK.Pos d → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin d, ∑ k : Fin d,
    (bogovskiiDirectionalConstant j (fun x => x k * ψ x) +
      (1 / 2 : ℝ) * bogovskiiDirectionalConstant j ψ) ^ 2)

/-- The product of centered open coordinate cubes in position and momentum space, used for the
product cube `Q` in the Poisson flatness argument (equation (eq:poisson-gap)). The two radii encode
its position and momentum side lengths separately. -/
def phaseProductCube (x₀ : GKEK.Phase d) (r_q r_p : ℝ) : Set (GKEK.Phase d) :=
  {x | (∀ i : Fin d, |x.q i - x₀.q i| < r_q) ∧
    ∀ i : Fin d, |x.p i - x₀.p i| < r_p}

/-- Communication height for a generic continuous phase Hamiltonian, defined by the infimum over
endpoint-constrained continuous paths and the supremum along each path (the source definition of
communication height). -/
def phaseCommunicationHeight (H : ContinuousMap (GKEK.Phase d) ℝ)
    (xa xb : GKEK.Phase d) : ℝ :=
  ⨅ σ : {σ : ContinuousMap unitInterval (GKEK.Phase d) // σ 0 = xa ∧ σ 1 = xb},
    ⨆ t : unitInterval, H (σ.1 t)

/-- The generic height specializes to the frozen Hamiltonian communication height whenever
`ham U` is continuous; in particular, `Standing U` supplies this continuity. -/
theorem phaseCommunicationHeight_ham (U : GKEK.Pos d → ℝ)
    (hham_continuous : Continuous (GKEK.ham U)) (xa xb : GKEK.Phase d) :
    phaseCommunicationHeight ⟨GKEK.ham U, hham_continuous⟩ xa xb =
      GKEK.Raw.commHeight U xa xb := rfl

/-- Coordinatewise membership criterion for `phaseProductCube`. -/
@[simp] theorem mem_phaseProductCube (x₀ x : GKEK.Phase d) (r_q r_p : ℝ) :
    x ∈ phaseProductCube x₀ r_q r_p ↔
      (∀ i : Fin d, |x.q i - x₀.q i| < r_q) ∧
        ∀ i : Fin d, |x.p i - x₀.p i| < r_p := Iff.rfl

/-- The energy cutoff used for the local Poisson flatness estimate: it is `θ(ℋ(x))` on `W` and zero
off `W` (equation (eq:poisson-cutoff)). The profile and component conditions are imposed at its
source use sites. -/
def poissonCutoff (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d))
    (θ : ℝ → ℝ) : GKEK.Phase d → ℝ :=
  by
    classical
    exact fun x => if x ∈ W then θ (GKEK.ham U x) else 0

/-- The whole-space weak Cauchy solution relation, expressed by the finite-strip solution class on
every finite horizon (equation (eq:cauchy)). The source data have one global positive-time bound and
the source's explicit domain measurability; the same time-dependent function is used on every strip.
-/
def kineticCauchySolution (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (_hU_lip : LocallyLipschitz U)
    (_hU_nonneg : ∀ q, 0 ≤ U q)
    (_hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ : ℝ) (_hγ : 0 < γ) (ε : ℝ) (_hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ) : Prop :=
  GKEK.MeasurableOnDomain Set.univ f ∧
  GKEK.MeasurableOnDomain Set.univ κ ∧
  GKEK.MeasurableOnDomain (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
  GKEK.EssentiallyBoundedOn MeasureTheory.volume Set.univ f ∧
  GKEK.EssentiallyBoundedOn MeasureTheory.volume Set.univ κ ∧
  GKEK.EssentiallyBoundedOn MeasureTheory.volume
    (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g ∧
  (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ κ x) ∧
  ∀ T : ℝ, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T f g κ u

/-- Full source data and all outputs of the Wells potential-selection statement (equation
(eq:potential-selection)). The three named potential definitions below choose from this complete
specification, so their values on the source domain retain the positive-time representatives,
finite-penalty limits, terminal values, and both successive limits together. -/
structure PotentialSelectionData {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (A B : Set (GKEK.Phase d)) where
  hd : 0 < d
  hU_lip : LocallyLipschitz U
  hU_nonneg : ∀ q, 0 ≤ U q
  hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q
  q_a : GKEK.Pos d
  q_b : GKEK.Pos d
  hqa_min : IsLocalMin U q_a
  hqb_min : IsLocalMin U q_b
  hqab : q_a ≠ q_b
  hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b
  lam : ℝ
  r_a : ℝ
  r_b : ℝ
  hγ : 0 < γ
  hε : 0 < ε
  hra : 0 < r_a
  hrb : 0 < r_b
  Adata : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}
  Bdata : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}
  hAeq : Adata.1 = A
  hBeq : Bdata.1 = B
  hAB : Disjoint Adata.1 Bdata.1
  hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ Adata.1
  hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ Bdata.1
  hA_well : Adata.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0)
  hB_well : Bdata.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)
  ustar : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ
  u : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ
  hustar : ∀ k, kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined γ hγ ε hε
    (fun _ => 0) (fun z => k.1 * Set.indicator Adata.1 (fun _ => (1 : ℝ)) z.2)
    (fun x => k.1 * Set.indicator (interior Adata.1 ∪ interior Bdata.1) (fun _ => (1 : ℝ)) x)
    (ustar k)
  hu : ∀ k, kineticCauchySolution .forward U hU_lip hU_nonneg hU_confined γ hγ ε hε
    (fun _ => 0) (fun z => k.1 * Set.indicator Adata.1 (fun _ => (1 : ℝ)) z.2)
    (fun x => k.1 * Set.indicator (interior Adata.1 ∪ interior Bdata.1) (fun _ => (1 : ℝ)) x)
    (u k)
  ustarRep : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ
  uRep : {k : ℝ // 0 < k} → ℝ → GKEK.Phase d → ℝ
  hstar : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ
  h : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ
  hStarInf : GKEK.Phase d → ℝ
  hInf : GKEK.Phase d → ℝ
  fullSpecification :
    (∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => ustarRep k z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t, 0 < t → ustarRep k t =ᵐ[GKEK.gibbs U ε] ustar k t) ∧
      (∀ x, ustarRep k 0 x = 0)) ∧
    (∀ k, ContinuousOn (fun z : ℝ × GKEK.Phase d => uRep k z.1 z.2)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      (∀ t, 0 < t → uRep k t =ᵐ[GKEK.gibbs U ε] u k t) ∧
      (∀ x, uRep k 0 x = 0)) ∧
    (∀ k x, MonotoneOn (fun t => ustarRep k t x) (Set.Ici 0) ∧
      Filter.Tendsto (fun t => ustarRep k t x) Filter.atTop (𝓝 (hstar k x))) ∧
    (∀ k x, MonotoneOn (fun t => uRep k t x) (Set.Ici 0) ∧
      Filter.Tendsto (fun t => uRep k t x) Filter.atTop (𝓝 (h k x))) ∧
    (∀ k x, Continuous (hstar k) ∧ Continuous (h k) ∧
      0 ≤ hstar k x ∧ hstar k x ≤ 1 ∧ 0 ≤ h k x ∧ h k x ≤ 1) ∧
    (∀ k, Filter.Tendsto (fun t => eLpNorm (fun x => ustarRep k t x - hstar k x) 2
        (GKEK.gibbs U ε)) Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun t => eLpNorm (fun x => uRep k t x - h k x) 2
        (GKEK.gibbs U ε)) Filter.atTop (𝓝 0)) ∧
    (∀ x, Filter.Tendsto (fun k => hstar k x) Filter.atTop (𝓝 (hStarInf x)) ∧
      Filter.Tendsto (fun k => h k x) Filter.atTop (𝓝 (hInf x))) ∧
    (∀ x, 0 ≤ hStarInf x ∧ hStarInf x ≤ 1 ∧ 0 ≤ hInf x ∧ hInf x ≤ 1) ∧
    Filter.Tendsto (fun k => eLpNorm (fun x => hstar k x - hStarInf x) 2
      (GKEK.gibbs U ε)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun k => eLpNorm (fun x => h k x - hInf x) 2
      (GKEK.gibbs U ε)) Filter.atTop (𝓝 0) ∧
    ContinuousOn hStarInf ((A ∪ B)ᶜ) ∧ ContinuousOn hInf ((A ∪ B)ᶜ) ∧
    (∀ x ∈ interior A, hInf x = 1 ∧ hStarInf x = 1) ∧
    (∀ x ∈ interior B, hInf x = 0 ∧ hStarInf x = 0)

/-- The single full source-selection witness shared by the named forward, adjoint,
and finite-penalty adjoint potentials. -/
noncomputable def chosenPotentialSelectionData {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (A B : Set (GKEK.Phase d)) : Option (PotentialSelectionData U γ ε A B) := by
  classical
  exact if h : Nonempty (PotentialSelectionData U γ ε A B) then
    some (Classical.choice h) else none

/-- The selected forward equilibrium potential from equation (eq:potential-selection). Its
source-domain value is the common pointwise penalty limit; zero is the documented junk value when no
full source selection data exists. -/
noncomputable def selectedForwardPotential {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (A B : Set (GKEK.Phase d)) : GKEK.Phase d → ℝ := fun x =>
  match chosenPotentialSelectionData U γ ε A B with
  | some data => data.hInf x
  | none => 0

/-- The selected adjoint equilibrium potential from equation (eq:potential-selection). Its
source-domain value is the common pointwise penalty limit; zero is the documented junk value when no
full source selection data exists. -/
noncomputable def selectedAdjointPotential {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (A B : Set (GKEK.Phase d)) : GKEK.Phase d → ℝ := fun x =>
  match chosenPotentialSelectionData U γ ε A B with
  | some data => data.hStarInf x
  | none => 0

/-- The continuous finite-penalty adjoint equilibrium potential from equation
(eq:potential-selection). For positive k it uses the same full selection witness as the two hard
potentials; outside k > 0 and outside the source domain it has the documented junk value zero. -/
noncomputable def penalizedAdjointPotential {d : ℕ} (U : GKEK.Pos d → ℝ)
    (γ ε k : ℝ) (A B : Set (GKEK.Phase d)) : GKEK.Phase d → ℝ := fun x =>
  if hk : 0 < k then
    match chosenPotentialSelectionData U γ ε A B with
    | some data => data.hstar ⟨k, hk⟩ x
    | none => 0
  else 0

/-- The thermal change of variables centered at `x₀`, as an affine equivalence from thermal
coordinates `(τ, y, ν)` to time--phase coordinates. The sign `σ` is `-1` for the generator and `1`
for its adjoint (equation (eq:thermal-rescaling)). -/
def thermalRescaling {d : ℕ} (x₀ : GKEK.Phase d) (σ ε : ℝ)
    (hσ : σ = 1 ∨ σ = -1) (hε : 0 < ε) (_hε_le : ε ≤ 1) :
    ℝ × GKEK.Phase d ≃ ℝ × GKEK.Phase d :=
  Equiv.mk
    (fun z => (ε * z.1, GKEK.Phase.mk
      (x₀.q + (σ * ε * z.1) • x₀.p + (σ * ε ^ 2) • z.2.q)
      (x₀.p + ε • z.2.p)))
    (fun z =>
      let τ := z.1 / ε
      (τ, GKEK.Phase.mk
        ((ε⁻¹) ^ 2 • (σ⁻¹ • (z.2.q - x₀.q) - (ε * τ) • x₀.p))
        (ε⁻¹ • (z.2.p - x₀.p))))
    (by
      intro z
      apply Prod.ext
      · dsimp
        field_simp
      · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
        apply Prod.ext
        · ext i
          simp only [GKEK.Phase.mk, GKEK.Phase.q, inv_pow,
            WithLp.equiv_apply, WithLp.ofLp_fst]
          rcases hσ with hσ | hσ
          · subst σ
            simp
            field_simp [hε.ne', pow_ne_zero 2 hε.ne']
            ring
          · subst σ
            simp
            field_simp [hε.ne', pow_ne_zero 2 hε.ne']
            ring
        · ext i
          simp [GKEK.Phase.mk, GKEK.Phase.p, hε.ne']
          )
    (by
      intro z
      apply Prod.ext
      · dsimp
        field_simp
      · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
        apply Prod.ext
        · ext i
          simp only [GKEK.Phase.mk, GKEK.Phase.q, inv_pow,
            WithLp.equiv_apply, WithLp.ofLp_fst]
          rcases hσ with hσ | hσ
          · subst σ
            simp
            field_simp [hε.ne', pow_ne_zero 2 hε.ne']
            ring
          · subst σ
            simp
            field_simp [hε.ne', pow_ne_zero 2 hε.ne']
            ring
        · ext i
          simp [GKEK.Phase.mk, GKEK.Phase.p, hε.ne']
          )

/-- The translated backward kinetic cylinders used in the local upper-bound argument (the cylinders
step in the proof of Lemma (lem:kinetic-upper)). -/
def kineticUpperCylinder (r : ℝ) : Set (ℝ × GKEK.Phase d) :=
  {z | 1 / 8 - r ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
    ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r}

/-- Identify the Wells backward cylinder with the shared open kinetic cylinder at `(1/8, 0)` (the
cylinders step in the proof of Lemma (lem:kinetic-upper)). -/
theorem kineticUpperCylinder_eq_kineticOpenCylinder (r : ℝ) (hr : 0 < r) :
    kineticUpperCylinder (d := d) r =
      GKEK.kineticOpenCylinder r hr (1 / 8, (0 : GKEK.Phase d)) := by
  ext z
  simp [kineticUpperCylinder, GKEK.kineticOpenCylinder,
    GKEK.Phase.q, GKEK.Phase.p]

/-- The origin is interior to the half-radius translated unit kinetic cylinder, and that cylinder is
contained in the unit-radius one (the cylinders step in the proof of Lemma (lem:kinetic-upper)). -/
theorem kinetic_upper_cylinder_properties :
    (0 : ℝ × GKEK.Phase d) ∈ interior (kineticUpperCylinder (d := d) (1 / 2)) ∧
      kineticUpperCylinder (d := d) (1 / 2) ⊆ kineticUpperCylinder (d := d) 1 := by
  constructor
  · have hopen : IsOpen (kineticUpperCylinder (d := d) (1 / 2)) := by
      change IsOpen {z : ℝ × GKEK.Phase d |
        1 / 8 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
          ‖z.2.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 / 2}
      have hq : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.q‖) := by
        fun_prop [GKEK.Phase.q]
      have hp : Continuous (fun z : ℝ × GKEK.Phase d => ‖z.2.p‖) := by
        fun_prop [GKEK.Phase.p]
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt hq continuous_const).inter (isOpen_lt hp continuous_const)))
    have hzero : (0 : ℝ × GKEK.Phase d) ∈ kineticUpperCylinder (d := d) (1 / 2) := by
      norm_num [kineticUpperCylinder, GKEK.Phase.q, GKEK.Phase.p]
    rw [hopen.interior_eq]
    exact hzero
  · intro z hz
    change 1 / 8 - (1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
      ‖z.2.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 / 2 at hz
    change 1 / 8 - (1 : ℝ) ^ 2 < z.1 ∧ z.1 < 1 / 8 ∧
      ‖z.2.q‖ < (1 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1
    rcases hz with ⟨htlo, hthi, hq, hp⟩
    norm_num at htlo hq hp ⊢
    constructor
    · linarith
    constructor
    · exact hthi
    constructor <;> linarith

/-- Evaluation of the cutoff on its component (equation (eq:poisson-cutoff)). -/
@[simp] theorem poissonCutoff_of_mem (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d))
    (θ : ℝ → ℝ) (x : GKEK.Phase d) (hx : x ∈ W) :
    poissonCutoff U W θ x = θ (GKEK.ham U x) := by
  simp [poissonCutoff, hx]

/-- Evaluation of the zero extension off its component (equation (eq:poisson-cutoff)). -/
@[simp] theorem poissonCutoff_of_not_mem (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d))
    (θ : ℝ → ℝ) (x : GKEK.Phase d) (hx : x ∉ W) :
    poissonCutoff U W θ x = 0 := by
  simp [poissonCutoff, hx]

/-- The zero extension of the energy profile has compact support inside its component when the
component has compact closure, its frontier is at level `b₃`, and the profile vanishes from `b₂`
onward (equation (eq:poisson-cutoff)). -/
theorem poissonCutoff_compactSupportIn (U : GKEK.Pos d → ℝ) (W : Set (GKEK.Phase d))
    (θ : ℝ → ℝ) (b₂ b₃ : ℝ) (hθ_zero : ∀ t, b₂ ≤ t → θ t = 0)
    (_hW_open : IsOpen W) (hWcompact : IsCompact (closure W))
    (hH_cont : Continuous (GKEK.ham U))
    (hfrontier : frontier W ⊆ {x | GKEK.ham U x = b₃}) (hb₂b₃ : b₂ < b₃) :
    IsCompact (closure (Function.support (poissonCutoff U W θ))) ∧
      closure (Function.support (poissonCutoff U W θ)) ⊆ W := by
  have hsupport_W : Function.support (poissonCutoff U W θ) ⊆ W := by
    intro x hx
    change poissonCutoff U W θ x ≠ 0 at hx
    by_contra hxW
    simp [poissonCutoff, hxW] at hx
  have hsupport_energy :
      Function.support (poissonCutoff U W θ) ⊆ {x | GKEK.ham U x ≤ b₂} := by
    intro x hx
    change poissonCutoff U W θ x ≠ 0 at hx
    have hxW : x ∈ W := hsupport_W hx
    have hθ : θ (GKEK.ham U x) ≠ 0 := by
      simpa [poissonCutoff, hxW] using hx
    by_contra hnot
    exact hθ (hθ_zero (GKEK.ham U x) (le_of_lt (not_le.mp hnot)))
  have hclosureW :
      closure (Function.support (poissonCutoff U W θ)) ⊆ closure W :=
    closure_minimal (hsupport_W.trans subset_closure) isClosed_closure
  have hclosure_energy :
      closure (Function.support (poissonCutoff U W θ)) ⊆ {x | GKEK.ham U x ≤ b₂} :=
    closure_minimal hsupport_energy (isClosed_le hH_cont continuous_const)
  have hclosure_in_W : closure (Function.support (poissonCutoff U W θ)) ⊆ W := by
    intro x hx
    have hxWclosure := hclosureW hx
    by_contra hxW
    have hxfrontier : x ∈ frontier W := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨hxWclosure, subset_closure hxW⟩
    have hxb₃ := hfrontier hxfrontier
    have hxb₂ := hclosure_energy hx
    change GKEK.ham U x = b₃ at hxb₃
    change GKEK.ham U x ≤ b₂ at hxb₂
    linarith
  refine ⟨hWcompact.of_isClosed_subset isClosed_closure hclosureW, hclosure_in_W⟩

end GKEK.Internal.Wells

end
