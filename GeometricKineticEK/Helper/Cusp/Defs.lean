/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import Mathlib.Analysis.Normed.Affine.Isometry
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.configCuts
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Cusp source definitions

Definitions for the cusp profile, mixed remainder, saddle-plane quantities, tube,
configuration current, and the source interfaces to the frozen cut and capacity definitions.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

variable {d : ℕ}

/-- The unseparated local cusp expansion (Assumption (sh:ass:geometry)), with the fixed threshold
and well used later in the paper. -/
structure CuspGeometryData (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) where
  chart : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))
  height : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  transverseDomain : Set (EuclideanSpace ℝ (Fin (d - 1)))
  transverseDomain_open : IsOpen transverseDomain
  transverseDomain_convex : Convex ℝ transverseDomain
  zero_mem_transverseDomain : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ transverseDomain
  unstable : ℝ → ℝ
  transverse : EuclideanSpace ℝ (Fin (d - 1)) → ℝ
  modulus : ℝ → ℝ
  unstable_convex : ConvexOn ℝ Set.univ unstable
  transverse_convex : ConvexOn ℝ Set.univ transverse
  unstable_nonneg : ∀ s, 0 ≤ unstable s
  transverse_nonneg : ∀ y, 0 ≤ transverse y
  unstable_zero : unstable 0 = 0
  transverse_zero : transverse 0 = 0
  modulus_monotone : MonotoneOn modulus (Ici 0)
  modulus_nonneg : ∀ t, 0 ≤ t → 0 ≤ modulus t
  modulus_zero : modulus 0 = 0
  modulus_small : Filter.Tendsto (fun t : ℝ => modulus t / t)
    (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)
  split : ∀ s ∈ Ioo (-radius) radius, ∀ y ∈ transverseDomain,
    |U (chart.symm (WithLp.toLp 2 (s, y))) - (height - unstable s + transverse y)| ≤
      modulus (unstable s) + modulus (transverse y)
  compactRadius : ℝ
  compactRadius_pos : 0 < compactRadius
  compactSublevel : IsCompact (closure {y | transverse y < compactRadius})
  compactSublevel_subset : closure {y | transverse y < compactRadius} ⊆ transverseDomain
  saddleRadius : ℝ
  saddleRadius_pos : 0 < saddleRadius
  saddleRadius_le : saddleRadius ≤ compactRadius
  modulus_eighth : ∀ t ∈ Icc 0 saddleRadius, modulus t ≤ t / 8

/-- The local cusp geometry and separating data from Assumption (sh:ass:geometry) and Assumption
(sh:ass:separation). Sharpness is the separate `CuspSharpProfile` predicate. This package
deliberately does not include the stronger original-force clauses in frozen `GKEK.CuspSaddle`;
results using those clauses take that frozen predicate directly. -/
structure CuspGeometrySeparation (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) where
  chart : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))
  height : ℝ
  radius : ℝ
  radius_pos : 0 < radius
  transverseDomain : Set (EuclideanSpace ℝ (Fin (d - 1)))
  transverseDomain_open : IsOpen transverseDomain
  transverseDomain_convex : Convex ℝ transverseDomain
  zero_mem_transverseDomain : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ transverseDomain
  unstable : ℝ → ℝ
  transverse : EuclideanSpace ℝ (Fin (d - 1)) → ℝ
  modulus : ℝ → ℝ
  unstable_convex : ConvexOn ℝ Set.univ unstable
  transverse_convex : ConvexOn ℝ Set.univ transverse
  unstable_nonneg : ∀ s, 0 ≤ unstable s
  transverse_nonneg : ∀ y, 0 ≤ transverse y
  unstable_zero : unstable 0 = 0
  transverse_zero : transverse 0 = 0
  modulus_monotone : MonotoneOn modulus (Ici 0)
  modulus_nonneg : ∀ t, 0 ≤ t → 0 ≤ modulus t
  modulus_zero : modulus 0 = 0
  modulus_small : Filter.Tendsto (fun t : ℝ => modulus t / t) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ))
  split : ∀ s ∈ Ioo (-radius) radius, ∀ y ∈ transverseDomain,
    |U (chart.symm (WithLp.toLp 2 (s, y))) - (height - unstable s + transverse y)| ≤
      modulus (unstable s) + modulus (transverse y)
  compactRadius : ℝ
  compactRadius_pos : 0 < compactRadius
  compactSublevel : IsCompact (closure {y | transverse y < compactRadius})
  compactSublevel_subset : closure {y | transverse y < compactRadius} ⊆ transverseDomain
  saddleRadius : ℝ
  saddleRadius_pos : 0 < saddleRadius
  saddleRadius_le : saddleRadius ≤ compactRadius
  modulus_eighth : ∀ t ∈ Icc 0 saddleRadius, modulus t ≤ t / 8
  separationGap : ℝ
  separationGap_pos : 0 < separationGap
  areaScale : ℝ
  areaScale_pos : 0 < areaScale
  separatingDomain : Set (Pos d)
  qa_inside : qa ∈ separatingDomain
  qb_outside : qb ∉ closure separatingDomain
  separating_c1 : GKEK.IsC1Domain separatingDomain hd
  separating_area : ∫⁻ q in frontier separatingDomain,
    ENNReal.ofReal (Real.exp (-U q / areaScale)) ∂μHE[d - 1] < ∞
  separator_patch :
    frontier separatingDomain ∩
        chart.symm '' (WithLp.toLp 2 '' (Ioo (-radius) radius ×ˢ transverseDomain)) =
      chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ transverseDomain))
  negative_slab_inside :
    chart.symm '' (WithLp.toLp 2 '' (Ioo (-radius) 0 ×ˢ transverseDomain)) ⊆
      separatingDomain
  away_from_saddle : ∀ q ∈ frontier separatingDomain \
      chart.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | transverse y < saddleRadius})),
    height + separationGap ≤ U q

/-- The one-sided square-root action `D(δ) = ∫₀ᵟ √f(t) dt` (Lemma (sh:lem:profile)). -/
def cuspProfileAction (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) δ, Real.sqrt (f t) ∂volume

/-- The independent sharp-profile hypothesis `g(s)/s²→∞` at the saddle (Assumption (sh:ass:sharp)).
-/
def CuspSharpProfile (g : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun s : ℝ => g s / s ^ 2) (nhdsWithin (0 : ℝ) {0}ᶜ) Filter.atTop

/-- The profile and force controls in the first sentence of the general-force assumption (Assumption
(sh:ass:force-general)). The bounds on compact subsets express local boundedness on `[0,a₁)`. -/
structure CuspForceControls (a₀ : ℝ) (f D : ℝ → ℝ) where
  a₁ : ℝ
  b : ℝ
  C_R : ℝ
  F : ℝ → ℝ
  J : ℝ → ℝ
  k : ℝ → ℝ
  a₁_pos : 0 < a₁
  a₁_lt : a₁ < a₀
  b_pos : 0 < b
  C_R_nonneg : 0 ≤ C_R
  F_measurable : Measurable (fun t : {x // x ∈ Ico 0 a₁} => F t.val)
  J_measurable : Measurable (fun t : {x // x ∈ Ico 0 a₁} => J t.val)
  F_nonneg : ∀ t ∈ Ico 0 a₁, 0 ≤ F t
  J_nonneg : ∀ t ∈ Ico 0 a₁, 0 ≤ J t
  F_locally_bounded : ∀ K : Set ℝ, IsCompact K → K ⊆ Ico 0 a₁ →
    ∃ M : ℝ, ∀ t ∈ K, F t ≤ M
  J_locally_bounded : ∀ K : Set ℝ, IsCompact K → K ⊆ Ico 0 a₁ →
    ∃ M : ℝ, ∀ t ∈ K, J t ≤ M
  k_monotone : MonotoneOn k (Ico 0 a₁)
  k_locally_lipschitz : LocallyLipschitzOn (Ico 0 a₁) k
  k_zero : k 0 = 0
  k_pos : ∀ t ∈ Ioo 0 a₁, 0 < k t

/-- The nested ordered-zero condition used for the two general-force integrals (Assumption
(sh:ass:force-general)). -/
def CuspOrderedLimitZero (a₁ : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ η, 0 < η → ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ a₁ ∧
    ∀ δ ∈ Ioo 0 δ₀, ∃ ε₀, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, F ε δ < η

/-- All data and hypotheses for one sign in Assumption (sh:ass:force-general). The derivative bounds
are on the product-measure a.e. set of the source, while the exit and ordered integral conditions
retain their stated order of limits. -/
structure CuspGeneralForceSide (a₀ σ : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ) where
  controls : CuspForceControls a₀ (fun t => g (σ * t))
    (cuspProfileAction (fun t => g (σ * t)))
  force_bound : ∀ᵐ z ∂(volume.restrict (Ioo 0 controls.a₁ ×ˢ Y₀)),
    |deriv (fun t => Rtilde (σ * t) z.2) z.1| ≤
        controls.F z.1 + controls.C_R * (G z.2) ^ controls.b ∧
    ‖gradient (fun y => Rtilde (σ * z.1) y) z.2‖ ≤ controls.J z.1
  exit_small : ∀ η, 0 < η → ∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ controls.a₁ ∧
    ∀ δ ∈ Ioo 0 δ₀,
      (controls.k δ + (∫ t in Ioc 0 δ, controls.F t ∂volume) +
        controls.C_R * δ * (controls.k δ) ^ controls.b) /
        cuspProfileAction (fun t => g (σ * t)) δ < η
  longitudinal_integrand : CuspOrderedLimitZero controls.a₁ (fun ε δ =>
    (g (σ * δ) / cuspProfileAction (fun t => g (σ * t)) δ) *
      (∫ t in Ioc 0 δ,
        (controls.F t + controls.C_R * (ε ^ controls.b + (controls.k t) ^ controls.b)) /
          (ε + g (σ * t)) ∂volume))
  transverse_integrand : CuspOrderedLimitZero controls.a₁ (fun ε δ =>
    ∫ t in Ioc 0 δ,
      (ε + (controls.J t) ^ 2) /
        (Real.sqrt (ε + g (σ * t)) * (ε + controls.k t)) ∂volume)

/-- Both sign-specific packages in Assumption (sh:ass:force-general); their witnesses may differ by
sign. -/
structure CuspGeneralForceData (a₀ : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (Rtilde : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ) where
  negative : CuspGeneralForceSide a₀ (-1) Y₀ g G Rtilde
  positive : CuspGeneralForceSide a₀ 1 Y₀ g G Rtilde

/-- Transverse Gibbs data from Lemma (sh:lem:gibbs). The profile assumptions are relative to Y₀;
values outside Y₀ do not affect the well, continuity requirement, or modulus estimate. -/
structure CuspGibbsSetup (N : ℕ) where
  Y₀ : Set (EuclideanSpace ℝ (Fin N))
  G : EuclideanSpace ℝ (Fin N) → ℝ
  rstar : ℝ
  omega : ℝ → ℝ
  W : EuclideanSpace ℝ (Fin N) → ℝ
  Y₀_open : IsOpen Y₀
  Y₀_convex : Convex ℝ Y₀
  zero_mem_Y₀ : (0 : EuclideanSpace ℝ (Fin N)) ∈ Y₀
  G_convex : ConvexOn ℝ Y₀ G
  G_nonneg : ∀ y ∈ Y₀, 0 ≤ G y
  G_zero : G 0 = 0
  rstar_pos : 0 < rstar
  compactSublevel : IsCompact (closure {y | y ∈ Y₀ ∧ G y < rstar})
  compactSublevel_subset : closure {y | y ∈ Y₀ ∧ G y < rstar} ⊆ Y₀
  omega_zero : omega 0 = 0
  omega_small : Filter.Tendsto (fun t : ℝ => omega t / t)
    (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0)
  omega_eighth : ∀ t ∈ Icc 0 rstar, omega t ≤ t / 8
  W_near_continuous : ∃ V, IsOpen V ∧ closure {y | y ∈ Y₀ ∧ G y < rstar} ⊆ V ∧ ContinuousOn W V
  W_modulus : ∀ y ∈ closure {y | y ∈ Y₀ ∧ G y < rstar}, |W y - G y| ≤ omega (G y)

/-- The source-relative convex transverse well `Y=Y₀ ∩ {G<r_*}` in a Gibbs setup. -/
def cuspGibbsWell {N : ℕ} (S : CuspGibbsSetup N) : Set (EuclideanSpace ℝ (Fin N)) :=
  {y | y ∈ S.Y₀ ∧ S.G y < S.rstar}

/-- The transverse Gibbs integral `I_{F,ε}=∫_Y exp(-F/ε)` used in the capacity estimates. -/
def cuspGibbsIntegral {N : ℕ} (S : CuspGibbsSetup N) (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (ε : ℝ) : ℝ := ∫ y in cuspGibbsWell S, Real.exp (-F y / ε) ∂volume

/-- The transverse energy `Q(q',p')=W(q')+|p'|²/2`. -/
def cuspTransverseEnergy {N : ℕ} (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (y v : EuclideanSpace ℝ (Fin N)) : ℝ := W y + ‖v‖ ^ 2 / 2

/-- The transverse Gaussian partition function `\widehat Z_{\perp,ε}`. -/
def cuspTransversePartition {N : ℕ} (S : CuspGibbsSetup N) (ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ ((N : ℝ) / 2) * cuspGibbsIntegral S S.W ε

/-- The normalized cusp-capacity scale in equation (sh:eq:result) (Theorem (sh:thm:capacity)). -/
def cuspCapacityScale (Hstar rstar ε : ℝ)
    (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) : ℝ :=
  ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * Real.exp (-Hstar / ε) *
    ∫ y in {y | G y < rstar}, Real.exp (-G y / ε) ∂volume

/-- The normalized physical transverse Gibbs tail from equation (sh:eq:physical-tail). -/
def cuspTransverseTail {N : ℕ} (S : CuspGibbsSetup N) (ε T : ℝ) : ℝ :=
  (∫ z in {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      z.1 ∈ cuspGibbsWell S ∧ T * ε ≤ cuspTransverseEnergy S.W z.1 z.2},
      Real.exp (-cuspTransverseEnergy S.W z.1 z.2 / ε) ∂volume) /
    cuspTransversePartition S ε

/-- The transverse kinetic generator `L_perp` in the barrier coordinates (equation
(sh:eq:barrier-op)). Its momentum Laplacian is written as the trace of the second derivative in an
orthonormal Euclidean basis. -/
def cuspTransverseGenerator {N : ℕ} (γ ε : ℝ)
    (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E : ℝ) (y v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  inner ℝ v (gradient (fun y' => φ s E y' v) y)
    - inner ℝ (gradient W y + gradient (R s) y + γ • v)
        (gradient (fun v' => φ s E y v') v)
    + γ * ε * ∑ i : Fin N,
        fderiv ℝ
          (fun v' => fderiv ℝ (fun v'' => φ s E y v'') v' (EuclideanSpace.single i 1))
          v (EuclideanSpace.single i 1)

/-- The longitudinal barrier `B_parallel` from the source tube computation (equation
(sh:eq:long-bound) and Proposition (sh:prop:branches)). -/
def cuspLongitudinalBarrier (f F k : ℝ → ℝ) (C C_R b ε θ K δ : ℝ)
    (Ebar : ℝ → ℝ) (q₁ p₁ : ℝ) : ℝ :=
  let Ω := fun t => ε + f t
  let E := p₁ ^ 2 / 2 - f q₁
  (E - Ebar q₁) ^ 2 / (θ ^ 2 * Ω q₁ ^ 2) +
    ∫ t in q₁..δ,
      (C * ε / (θ ^ 2 * (Ω t) ^ (3 / 2 : ℝ)) +
        C * (F t + C_R * K ^ b * (ε ^ b + k t ^ b)) / (θ * Ω t))

/-- The transverse barrier `B_perp` from equation (sh:eq:trans-barrier) (Proposition
(sh:prop:branches)). -/
def cuspTransverseBarrier {N : ℕ} (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (f k J : ℝ → ℝ) (ε K δ C q₁ : ℝ) (y v : EuclideanSpace ℝ (Fin N)) : ℝ :=
  cuspTransverseEnergy W y v / (K * (ε + k q₁)) + C / K *
    ∫ t in q₁..δ,
      (ε + J t ^ 2) /
        (Real.sqrt (ε + f t) * (ε + k t))

/-- The transverse cusp well `Y={G<r_*}` (Assumption (sh:ass:geometry)). -/
def cuspTransverseWell (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (rstar : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d - 1))) := {y | G y < rstar}

/-- The remainder in the rigid saddle coordinates, from the cusp split (Assumption
(sh:ass:geometry)). -/
def cuspRemainder (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (Hstar : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (q₁ : ℝ)
    (q' : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  U (Ψ.symm (WithLp.toLp 2 (q₁, q'))) - (Hstar - g q₁ + G q')

/-- The coupled remainder `R̃(q₁,q') = R(q₁,q') - R(0,q')` (equation (sh:eq:mixed-remainder)). -/
def cuspMixedRemainder (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ)
    (Hstar : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (q₁ : ℝ) (q' : EuclideanSpace ℝ (Fin (d - 1))) : ℝ :=
  cuspRemainder Ψ U Hstar g G q₁ q' - cuspRemainder Ψ U Hstar g G 0 q'

/-- The original two-sided force assumptions Assumption (sh:ass:force), kept separate from
separation. -/
structure CuspOriginalForceData {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} (geom : CuspGeometryData hd U) where
  a₁ : ℝ
  C : ℝ
  a₁_pos : 0 < a₁
  a₁_lt : a₁ < geom.radius
  profile_monotone : ∀ σ ∈ ({-1, 1} : Set ℝ),
    AntitoneOn (fun t => geom.unstable (σ * t) / t ^ 2) (Ioo 0 a₁)
  profile_integrable : ∀ σ ∈ ({-1, 1} : Set ℝ),
    ∫⁻ t in Ioc 0 a₁, (ENNReal.ofReal (Real.sqrt (geom.unstable (σ * t))))⁻¹ < ∞
  C_nonneg : 0 ≤ C
  linear_force : ∀ᵐ z ∂(volume.restrict (Ioo (-a₁) a₁ ×ˢ geom.transverseDomain)),
    let Rtilde := cuspMixedRemainder geom.chart U geom.height geom.unstable geom.transverse
    |deriv (fun s => Rtilde s z.2) z.1| ≤ C * (|z.1| + Real.sqrt (geom.transverse z.2)) ∧
    ‖gradient (fun y => Rtilde z.1 y) z.2‖ ≤ C * |z.1|



/-- The profile on one side of a cusp and its integrated square-root action (Lemma
(sh:lem:profile)). -/
def cuspProfileData (g : ℝ → ℝ) (σ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun t => g (σ * t), cuspProfileAction (fun t => g (σ * t)))

/-- The three transverse quantities on the saddle plane (equation (sh:eq:plane)). -/
structure CuspPlaneData (N : ℕ) where
  remainder : EuclideanSpace ℝ (Fin N) → ℝ
  potential : EuclideanSpace ℝ (Fin N) → ℝ
  energy : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ

/-- Construct `R₀(q') = R(0,q')`, `W = G + R₀`, and `Q = W + |p'|²/2` (equation (sh:eq:plane)). -/
def cuspPlaneData (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (U : Pos d → ℝ) (Hstar : ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) : CuspPlaneData (d - 1) :=
  let R₀ := fun q' : EuclideanSpace ℝ (Fin (d - 1)) =>
    cuspRemainder Ψ U Hstar g G 0 q'
  let W := fun q' : EuclideanSpace ℝ (Fin (d - 1)) => G q' + R₀ q'
  { remainder := R₀
    potential := W
    energy := fun q' p' => W q' + ‖p'‖ ^ 2 / 2 }

/-- The quantities defining the cusp tube width (equation (sh:eq:width)). -/
structure CuspTubeWidthData where
  omega : ℝ → ℝ
  transverseWidth : ℝ → ℝ
  theta : ℝ
  longitudinalEnergy : ℝ → ℝ → ℝ

/-- Define `Ωε = ε+f`, `sε = ε+k`, `ϑδ = ϑ* γ D(δ)/f(δ)`, and `E = p₁²/2-f(q₁)` (equation
(sh:eq:width)). -/
def cuspTubeWidthData (f k : ℝ → ℝ) (D : ℝ → ℝ) (thetaStar γ ε δ : ℝ)
    (_hthetaStar : 0 < thetaStar) (_hγ : 0 < γ) (_hε : 0 < ε) (_hδ : 0 < δ)
    (_hfδ : 0 < f δ) : CuspTubeWidthData :=
  { omega := fun q₁ => ε + f q₁
    transverseWidth := fun q₁ => ε + k q₁
    theta := thetaStar * γ * D δ / f δ
    longitudinalEnergy := fun q₁ p₁ => p₁ ^ 2 / 2 - f q₁ }

/-- The cusp tube in the rigid configuration and momentum coordinates (equation (sh:eq:tube)). Its
points satisfy the longitudinal slab, positive momentum, energy-width, transverse-domain, and
transverse-energy conditions in that definition. -/
def cuspTube (Y : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (f k : ℝ → ℝ) (Ebar : ℝ → ℝ) (ε θ K δ : ℝ) :
    Set (Chart (d - 1) × Chart (d - 1)) :=
  {z | let q := WithLp.ofLp z.1
       let p := WithLp.ofLp z.2
       0 < q.1 ∧ q.1 < δ ∧ 0 < p.1 ∧
       |p.1 ^ 2 / 2 - f q.1 - Ebar q.1| < θ * (ε + f q.1) ∧
       q.2 ∈ Y ∧ Q q.2 p.2 < K * (ε + k q.1)}

/-- A point in the rigid saddle chart of configuration and momentum coordinates. -/
def cuspChartPoint (q₁ : ℝ) (q' : EuclideanSpace ℝ (Fin (d - 1)))
    (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) : Chart (d - 1) × Chart (d - 1) :=
  (WithLp.toLp 2 (q₁, q'), WithLp.toLp 2 (p₁, p'))

/-- The phase-space coordinate map induced by the source rigid configuration chart and its
linear isometry on momentum. -/
def cuspPhaseCoordinates (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (x : Phase d) : Chart (d - 1) × Chart (d - 1) :=
  (Ψ x.q, Ψ.linearIsometryEquiv x.p)

/-- The physical phase point corresponding to rigid chart coordinates. -/
def cuspChartPhase (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (q₁ : ℝ) (q' : EuclideanSpace ℝ (Fin (d - 1)))
    (p₁ : ℝ) (p' : EuclideanSpace ℝ (Fin (d - 1))) : Phase d :=
  Phase.mk (Ψ.symm (WithLp.toLp 2 (q₁, q'))) (Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (p₁, p')))

/-- The positive thermal branch supremum in equation (sh:eq:branches). -/
def cuspPositiveBranchSup (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (h : Phase d → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (ε P T : ℝ) : ℝ :=
  sSup ((fun z => h (cuspChartPhase Ψ 0 z.1 (Real.sqrt ε * P) z.2)) ''
    {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
      z.1 ∈ Y ∧ Q z.1 z.2 ≤ T * ε})

/-- The negative thermal branch error supremum in equation (sh:eq:branches). -/
def cuspNegativeBranchSup (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (h : Phase d → ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (ε P T : ℝ) : ℝ :=
  sSup ((fun z => 1 - h (cuspChartPhase Ψ 0 z.1 (-Real.sqrt ε * P) z.2)) ''
    {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
      z.1 ∈ Y ∧ Q z.1 z.2 ≤ T * ε})

/-- The guarded source configuration-cut class, using the exact frozen definition (Definition
(sh:def:cuts)). The standing potential and admissible tilted terminals are carried by the source
interface. -/
def sourceConfigCuts (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (_hstand : GKEK.Standing U qa qb)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d))
    (_hA : GKEK.IsTerminal U lam qa A) (_hB : GKEK.IsTerminal U lam qb B)
    (_hAB : Disjoint A B) : Set (Set (Pos d)) :=
  GKEK.configCuts hd U A B

/-- The guarded source cusp geometric capacity is the frozen configuration-cut capacity (equation
(sh:eq:geometric-capacity)). Its body is the author-frozen `GKEK.capCusp` formula, not a second
capacity definition. -/
def sourceGeometricCapacity (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (_hstand : GKEK.Standing U qa qb)
    (lam : ℝ) (_hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d))
    (_hA : GKEK.IsTerminal U lam qa A) (_hB : GKEK.IsTerminal U lam qb B)
    (_hAB : Disjoint A B) (ε : ℝ) (_hε : 0 < ε) : ℝ≥0∞ :=
  GKEK.capCusp hd U A B ε

/-- The saddle configuration current and its exact half-Gaussian prefactor (Lemma (sh:lem:current)).
The current formula uses the selected equilibrium potential `h`. -/
structure CuspCurrentData (d : ℕ) (U : Pos d → ℝ) (ε : ℝ)
    (h : Phase d → ℝ) where
  current : Pos d → Pos d
  prefactor : ℝ

/-- Define `jε(q) = -∫ p hε(q,p)e^{-ℋ(q,p)/ε} dp` and `kε = ε(2πε)^((d-1)/2)` (Lemma
(sh:lem:current)). -/
def cuspCurrentData (U : Pos d → ℝ) (ε : ℝ) (h : Phase d → ℝ) :
    CuspCurrentData d U ε h :=
  { current := fun q => -∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-ham U (Phase.mk q p) / ε)) • p ∂volume
    prefactor := ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) }

/-- The current data unfolds to the source momentum integral and half-Gaussian prefactor (the
definition step in the proof of Lemma (sh:lem:current)). -/
theorem cuspCurrentDataFormula {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (h : Phase d → ℝ) (_hcont : Continuous h)
    (_h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (_hgaussian : ∀ q : Pos d,
      Integrable (fun p : Pos d =>
        (h (Phase.mk q p) * Real.exp (-ham U (Phase.mk q p) / ε)) • p) volume) :
    let D := cuspCurrentData U ε h
    D.current = (fun q => -∫ p : Pos d,
      (h (Phase.mk q p) * Real.exp (-ham U (Phase.mk q p) / ε)) • p ∂volume) ∧
      D.prefactor = ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) := by
  constructor <;> rfl

/-- The saddle patch on `q₁=0` used in the canonical flux formula (Theorem (sh:thm:capacity)). -/
def cuspSaddlePlanePatch {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) :
    Set (Pos d) :=
  geo.chart.symm '' (WithLp.toLp 2 ''
    ({0} ×ˢ {y | geo.transverse y < geo.saddleRadius}))

/-- The outward normal on the saddle patch, oriented toward increasing chart coordinate `q₁`.
(Theorem (sh:thm:capacity)). -/
def cuspSaddlePlaneNormal {d : ℕ} {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1}
    {U : Pos d → ℝ} {qa qb : Pos d} (geo : CuspGeometrySeparation hd U qa qb) : Pos d :=
  geo.chart.linearIsometryEquiv.symm (WithLp.toLp 2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin (d - 1)))))

/-- The canonical saddle-patch flux of a configuration current with the source orientation (Theorem
(sh:thm:capacity)). -/
noncomputable def cuspSaddlePatchFlux {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ} {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb) (j : Pos d → Pos d) : ℝ :=
  ∫ q in cuspSaddlePlanePatch geo,
    inner ℝ (j q) (cuspSaddlePlaneNormal geo) ∂μHE[d - 1]

/-- The local `L¹` weak momentum-gradient class used for rigid transport (the longitudinal cutoff
and rigid-coordinate argument for the cusp setup). The explicit representative is retained for the
change-of-variables formula. -/
def CuspWeakMomentumGradientOn {d : ℕ} (D : Set (Phase d))
    (u : Phase d → ℝ) (G : Phase d → Pos d) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn G D volume ∧
    ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x in D, G x i * φ x ∂volume

/-- The spacetime `L¹` weak momentum-gradient class used on finite strips under rigid transport (the
longitudinal cutoff and rigid-coordinate argument for the cusp setup). -/
def CuspWeakMomentumGradientSpacetimeOn {d : ℕ} (D : Set (ℝ × Phase d))
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn G D volume ∧
    ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → ∀ i,
      ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        -∫ z in D, G z i * φ z ∂volume

/-- A chosen outward unit normal for a `C¹` domain, described in the local graph charts from the
frozen `GKEK.IsC1Domain` definition (Definition (sh:def:cuts)). In coordinates where the domain is
the subgraph `x₁ < h(x')`, the outward normal is the normalized vector `(1,-∇h)`. -/
def CuspOutwardUnitNormal {d : ℕ} (O : Set (Pos d))
    (_hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (ν : Pos d → Pos d) : Prop :=
  ∀ x, x ∈ frontier O →
    ∃ Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1),
    ∃ h : EuclideanSpace ℝ (Fin (d - 1)) → ℝ,
    ContDiff ℝ 1 h ∧ ∃ V ∈ 𝓝 x,
      (∀ y ∈ V,
        ((y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2))) ∧
      ν x =
        (‖(WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹) •
          Ψ.linearIsometryEquiv.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))

end GKEK.Internal.Cusp

end
