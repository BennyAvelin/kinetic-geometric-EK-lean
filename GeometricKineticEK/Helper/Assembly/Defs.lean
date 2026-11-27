/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Assembly definitions

Source-facing alias for the matrix definition used in the Eyring--Kramers assembly (equation
(eq:ek-matrices)). The component formulas remain owned by Foundations and Frozen, respectively. -/

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Manifold Distributions

variable {d : ℕ}

/-- The separable cusp package used in the separable variant of the Eyring--Kramers theorem
(Assumption (sh:ass:geometry), Assumption (sh:ass:separation), Assumption (sh:ass:sharp), and
Theorem (thm:ek-separable)). It retains the source chart, profile, separator and small-scale guards;
only the mixed remainder is required to vanish, so no reciprocal-force integral is assumed. -/
def SeparableCuspSaddle (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) : Prop :=
  ∃ (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Hs a₀ r₀ rs : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ω : ℝ → ℝ),
    0 < a₀ ∧ IsOpen Y₀ ∧ Convex ℝ Y₀ ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ Y₀ ∧
    ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧
    (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    MonotoneOn ω (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Filter.Tendsto (fun t => ω t / t) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) ∧
    (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      |U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        ω (g s) + ω (G y)) ∧
    0 < r₀ ∧ IsCompact (closure {y | G y < r₀}) ∧
    closure {y | G y < r₀} ⊆ Y₀ ∧
    0 < rs ∧ rs ≤ r₀ ∧ (∀ t ∈ Icc 0 rs, ω t ≤ t / 8) ∧
    (∃ (ηs ε₁ : ℝ) (Os : Set (GKEK.Pos d)),
      0 < ηs ∧ 0 < ε₁ ∧ qa ∈ Os ∧ qb ∉ closure Os ∧
      GKEK.IsC1Domain Os hd ∧
      ∫⁻ q in frontier Os, ENNReal.ofReal (Real.exp (-U q / ε₁)) ∂μHE[d - 1] < ∞ ∧
      frontier Os ∩ Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) a₀ ×ˢ Y₀)) =
        Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y₀)) ∧
      Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) 0 ×ˢ Y₀)) ⊆ Os ∧
      ∀ q ∈ frontier Os \ Ψ.symm ''
        (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs})), Hs + ηs ≤ U q) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ),
      Filter.Tendsto (fun t : ℝ => g (σ * t) / t ^ 2)
        (nhdsWithin (0 : ℝ) (Ioi 0)) atTop) ∧
    (let R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
     ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀, R s y - R 0 y = 0)

/-- The symmetric diffusion and kinetic current fields of equation (eq:ek-matrices), using the
shared `GKEK.Sγ` and frozen `GKEK.Mγ`. -/
def ekMatrices (γ : ℝ) :
    (GKEK.Phase d → GKEK.Phase d) × (GKEK.Phase d → GKEK.Phase d) :=
  (GKEK.Sγ γ, GKEK.Mγ γ)

/-- The shared matrix alias and its symmetric-part identity from equation (eq:ek-matrices). -/
theorem ekMatrices_spec (γ : ℝ) (hγ : 0 < γ) :
    ekMatrices (d := d) γ = (GKEK.Sγ γ, GKEK.Mγ γ) ∧
      ∀ x y : GKEK.Phase d,
        inner ℝ (GKEK.Mγ γ x) y + inner ℝ x (GKEK.Mγ γ y) =
          2 * inner ℝ (GKEK.Sγ γ x) y := by
  have _hγ_nonneg : 0 ≤ γ := hγ.le
  constructor
  · rfl
  · intro x y
    simp [GKEK.Mγ, GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, real_inner_comm]
    ring

/-- All sets and faces in the fixed diffusive neck of equation (eq:ek-neck). -/
structure EKNeckData where
  sMinus : ℝ
  sPlus : ℝ
  scMinus : ℝ
  scPlus : ℝ
  I : Set ℝ
  Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))
  N : Set (GKEK.Phase d)
  Ic : Set ℝ
  endMinus : Set (GKEK.Phase d)
  endPlus : Set (GKEK.Phase d)
  lateralBoundary : Set (GKEK.Phase d)

/-- A finite kinetic curve in the reflected position coordinates used by the averaging argument: its
position has derivative equal to its momentum and its momentum is Lipschitz on the whole time
interval. -/
structure KineticPath (T : ℝ) where
  position : ℝ → GKEK.Pos d
  momentum : ℝ → GKEK.Pos d
  momentumLipschitz : ℝ≥0
  momentum_lipschitz : LipschitzOnWith momentumLipschitz momentum (Set.Icc 0 T)
  position_continuous : ContinuousOn position (Set.Icc 0 T)
  position_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) T,
    HasDerivAt position (momentum t) t

/-- The reflected phase point traced by a `KineticPath`. -/
def KineticPath.phaseCurve {T : ℝ} (c : KineticPath (d := d) T) :
    ℝ → GKEK.Phase d := fun t => GKEK.Phase.mk (c.position t) (c.momentum t)

/-- The continuous cusp modulus envelope used to regularize the source modulus (the continuous
nondecreasing modulus envelope). -/
noncomputable def cuspModulusEnvelope (ω : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Set.Icc (1 : ℝ) 2, ω (t * u) else 0

/-- The chart coordinate embedding of a set of pairs into `GKEK.Chart m`. -/
def chartPairSet (S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    Set (GKEK.Chart (2 * d - 1)) := (WithLp.toLp 2) '' S

/-- The independently stated boundaryless embedded `C¹` structure on a closed hypersurface (the
agreement of the local-graph definitions of C¹ hypersurfaces and domains with the source notions).
The supplied charted-space structure is used only to interpret the manifold and smooth-embedding
predicates on the subtype. -/
def c1EmbeddedSubtype {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (S : Set E)
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S}) : Prop := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) {x : E // x ∈ S} := cs
  exact IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) 1 {x : E // x ∈ S} ∧
    Manifold.IsSmoothEmbedding (𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (𝓘(ℝ, E)) 1
      (fun x : {x : E // x ∈ S} ↦ x.1)

/-- The constant chart metric `g_P=P^{-T}P^{-1}` on phase space (equation (eq:ek-chart)). -/
def ekChartMetric {m : ℕ} (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (x y : GKEK.Phase d) : ℝ := inner ℝ (P.symm x) (P.symm y)

/-- The fixed configuration-then-momentum order for physical phase coordinates. -/
abbrev ekPhaseCoordinateIndex (d : ℕ) := Fin d ⊕ Fin d

/-- The fixed longitudinal-then-transverse order for chart coordinates. -/
abbrev ekChartCoordinateIndex (d : ℕ) := Unit ⊕ Fin (2 * d - 1)

/-- Reindex physical coordinates by the usual `q` block followed by the `p` block. -/
noncomputable def ekPhaseCoordinateIndexEquiv (d : ℕ) :
    ekPhaseCoordinateIndex d ≃ Fin (2 * d) :=
  finSumFinEquiv.trans (Equiv.cast (show Fin (d + d) = Fin (2 * d) by congr 1; omega))

/-- Reindex chart coordinates with `s` first, followed by transverse coordinates. -/
noncomputable def ekChartCoordinateIndexEquiv (d : ℕ) (hd : 0 < d) :
    ekChartCoordinateIndex d ≃ Fin (2 * d) := by
  let e0 : Unit ≃ Fin 1 := Fintype.equivFin Unit
  let e1 : Unit ⊕ Fin (2 * d - 1) ≃ Fin 1 ⊕ Fin (2 * d - 1) :=
    Equiv.sumCongr e0 (Equiv.refl _)
  let e2 : Fin 1 ⊕ Fin (2 * d - 1) ≃ Fin (1 + (2 * d - 1)) := finSumFinEquiv
  exact e1.trans (e2.trans
    (Equiv.cast (show Fin (1 + (2 * d - 1)) = Fin (2 * d) by congr 1; omega)))

/-- The standard ordered basis of phase space in physical `q,p` coordinates. -/
noncomputable def ekPhaseCoordinateBasis (d : ℕ) :
    Module.Basis (Fin (2 * d)) ℝ (GKEK.Phase d) := by
  let b : Module.Basis (ekPhaseCoordinateIndex d) ℝ (GKEK.Pos d × GKEK.Pos d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  exact (b.reindex (ekPhaseCoordinateIndexEquiv d)).map
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm

/-- The standard ordered basis of chart space in `s,y` coordinates. -/
noncomputable def ekChartCoordinateBasis (d : ℕ) (hd : 0 < d) :
    Module.Basis (Fin (2 * d)) ℝ (GKEK.Chart (2 * d - 1)) := by
  let b : Module.Basis (ekChartCoordinateIndex d) ℝ
      (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
    (Module.Basis.singleton Unit ℝ).prod
      (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis
  exact (b.reindex (ekChartCoordinateIndexEquiv d hd)).map
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).symm

/-- The linear map with ordered columns `(n,E)` used for the signed frame determinant. -/
def ekFrameMap (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d :=
  ((LinearMap.smulRight
      (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))) n) +
    E.toLinearMap.comp
      (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1))))).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).toLinearMap

/-- The signed determinant of the ordered phase frame `(n,E)` in the fixed physical
configuration-then-momentum coordinates and the fixed chart order `s,y₁,…,yₘ` (equation
(eq:ek-chart)). -/
noncomputable def ekFrameDeterminant (hd : 0 < d) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) : ℝ :=
  Matrix.det (LinearMap.toMatrix (ekChartCoordinateBasis d hd) (ekPhaseCoordinateBasis d)
    (ekFrameMap n E))

/-- The signed determinant of the source chart map in the same fixed physical and chart coordinates
used by `ekFrameDeterminant` (equation (eq:ek-chart)). -/
noncomputable def ekChartDeterminant (hd : 0 < d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) : ℝ :=
  Matrix.det (LinearMap.toMatrix (ekChartCoordinateBasis d hd) (ekPhaseCoordinateBasis d)
    P.toLinearMap)

/-- The chart data built from the source frame columns `(w,E)` in equation (eq:ek-chart). The normal
coordinate identity `⟪n,w⟫=1` and `⟪n,E y⟫=0` prove injectivity; finite dimensionality then gives
surjectivity. The returned subtype exposes the scalar, linear chart action and affine chart. -/
noncomputable def ekChartDataFromFrame (γ : ℝ) (hγ : 0 < γ) (z n : GKEK.Phase d)
    (_hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ n (E y) = 0) (hd : 0 < d)
    (_hEorient : ekFrameDeterminant (d := d) hd n E = 1) :
    {data : ℝ × ((GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) ×
      (GKEK.Chart (2 * d - 1) → GKEK.Phase d)) //
      data.1 = γ * ‖n.p‖ ^ 2 ∧
        (∀ s y, data.2.1 (WithLp.toLp 2 (s, y)) =
          s • ((γ * ‖n.p‖ ^ 2)⁻¹ • GKEK.Mγ γ n) + E y) ∧
        (∀ s y, data.2.2 (WithLp.toLp 2 (s, y)) =
          z + s • ((γ * ‖n.p‖ ^ 2)⁻¹ • GKEK.Mγ γ n) + E y)} := by
  let a : ℝ := γ * ‖n.p‖ ^ 2
  have hnpn : ‖n.p‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  have ha : a ≠ 0 := mul_ne_zero hγ.ne' (pow_ne_zero 2 hnpn)
  have hM : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM]
    dsimp [a]
    field_simp
  letI instAssemblyEqEkChartContinuousSMulPhase :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  letI instAssemblyEqEkChartContinuousSMulChart :
      ContinuousSMul ℝ (GKEK.Chart (2 * d - 1)) := IsBoundedSMul.continuousSMul
  let f := ekFrameMap w E
  have hinj : Function.Injective f := by
    intro c c₂ hc
    change (WithLp.ofLp c).1 • w + E (WithLp.ofLp c).2 =
      (WithLp.ofLp c₂).1 • w + E (WithLp.ofLp c₂).2 at hc
    have hs : (WithLp.ofLp c).1 = (WithLp.ofLp c₂).1 := by
      have hh := congrArg (fun v : GKEK.Phase d => inner ℝ n v) hc
      simpa [inner_add_right, inner_smul_right, hnw, hE] using hh
    have he : E (WithLp.ofLp c).2 = E (WithLp.ofLp c₂).2 := by
      rw [hs] at hc
      exact add_left_cancel hc
    have hy : (WithLp.ofLp c).2 = (WithLp.ofLp c₂).2 := E.injective he
    exact (WithLp.ext_iff (p := 2)).2 (Prod.ext hs hy)
  have hchart : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = (2 * d - 1) + 1 := by
    calc
      _ = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp [Module.finrank_prod]
      _ = (2 * d - 1) + 1 := by omega
  have hphase : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1 := by
    calc
      _ = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
      _ = (2 * d - 1) + 1 := by omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := by rw [hchart, hphase]
  let e : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Phase d :=
    LinearEquiv.ofBijective f ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  let P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d := e.toContinuousLinearEquiv
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    intro s y
    change ekFrameMap w E (WithLp.toLp 2 (s, y)) = _
    simp [ekFrameMap]
  have hΦ : ∀ s y, Φ (WithLp.toLp 2 (s, y)) = z + s • w + E y := by
    intro s y
    change z + P (WithLp.toLp 2 (s, y)) = _
    rw [hP]
    exact (add_assoc z (s • w) (E y)).symm
  refine ⟨(a, (P, Φ)), rfl, ?_, ?_⟩
  · simpa [w, a] using hP
  · simpa [w, a] using hΦ

/-- Compatibility form of the chart data in equation (eq:ek-chart), retained for compatibility. New
code uses `ekChartDataFromFrame`, which constructs the equivalence rather than accepting it. -/
def ekChartData (γ : ℝ) (_hγ : 0 < γ) (z n : GKEK.Phase d)
    (_hn : ‖n‖ = 1) (_hnp : n.p ≠ 0)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (_hE : ∀ y, inner ℝ n (E y) = 0) (hd : 0 < d)
    (_hEorient : ekFrameDeterminant (d := d) hd n E = 1)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (_hP : ∀ s y, P (WithLp.toLp 2 (s, y)) =
      s • ((γ * ‖n.p‖ ^ 2)⁻¹ • GKEK.Mγ γ n) + E y) :
    ℝ × (GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) ×
      (GKEK.Chart (2 * d - 1) → GKEK.Phase d) :=
  let a := γ * ‖n.p‖ ^ 2
  (a, P, fun c => z + P c)


/-- The fixed diffusive neck data of equation (eq:ek-neck). The profile and scale guards ensure the
strict sublevels are nonempty bounded source sets before their endpoints are represented by `sInf`
and `sSup`. -/
noncomputable def ekNeckData (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (r0 rstar : ℝ) (_hgconv : ConvexOn ℝ Set.univ g)
    (_hGconv : ConvexOn ℝ Set.univ G) (_hgnonneg : ∀ s, 0 ≤ g s)
    (_hGnonneg : ∀ y, 0 ≤ G y) (_hgzero : g 0 = 0)
    (_hGzero : G 0 = 0) (_hgBounded : Bornology.IsBounded {s | g s < r0})
    (_hGBounded : Bornology.IsBounded {y | G y < r0}) (_hr0 : 0 < r0)
    (_hrstar : 0 < rstar) (_h4r : 4 * rstar < r0)
    (_hω : ∀ t ∈ Set.Icc (0 : ℝ) (4 * rstar), ω t ≤ t / 8)
    (Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d) : EKNeckData (d := d) := by
  let I : Set ℝ := {s | g s < 4 * rstar}
  let Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))) := {y | G y < rstar}
  let Ic : Set ℝ := {s | g s < rstar / 8}
  refine ⟨sInf I, sSup I, sInf Ic, sSup Ic, I, Y,
    Φ '' chartPairSet (I ×ˢ Y), Ic,
    Φ '' chartPairSet ({sInf I} ×ˢ closure Y),
    Φ '' chartPairSet ({sSup I} ×ˢ closure Y),
    Φ '' chartPairSet (closure I ×ˢ frontier Y)⟩

/-- The low-energy sides of the fixed bridge in equation (eq:ek-side-sets). The scalar coordinate is
`s(x)=n·(x-z)`. -/
def ekSideSets (U : GKEK.Pos d → ℝ) (z n xa xb : GKEK.Phase d)
    (Hstar rstar : ℝ) (N : Set (GKEK.Phase d)) (φ₀ : ℝ → ℝ) :
    Set (GKEK.Phase d) × Set (GKEK.Phase d) :=
  let Wstar := {x | GKEK.ham U x < Hstar + rstar / 8}
  let s := fun x : GKEK.Phase d => inner ℝ n (x - z)
  (insert xa {x | x ∈ frontier N ∧ x ∈ Wstar ∧ φ₀ (s x) = 1},
    insert xb {x | x ∈ frontier N ∧ x ∈ Wstar ∧ φ₀ (s x) = 0})

/-- The source capacity mass is the common equilibrium boundary mass (equation (eq:ek-source-mass)).
-/
def sourceCapacityMass (A : Set (GKEK.Phase d)) (ηA : Measure (GKEK.Phase d)) : ℝ≥0∞ :=
  ηA (frontier A)

/-- The signed distributional divergence identity on phase space for the currents in equation
(cp:eq:kinetic-cs-pairings). The density, if used, is already part of `F`. Both functions are
locally integrable. -/
def HasWeakPhaseDivergence (F : GKEK.Phase d → GKEK.Phase d)
    (D : GKEK.Phase d → ℝ) : Prop :=
  LocallyIntegrable F volume ∧ LocallyIntegrable D volume ∧
  ∀ φ, GKEK.IsPhaseTest φ →
    (∫ x, φ x * D x ∂volume) = -∫ x, fderiv ℝ φ x (F x) ∂volume

/-- The divergence representative for the locally Lipschitz phase currents in equation
(cp:eq:kinetic-cs-pairings). This is the orthonormal trace of the Fréchet derivative, used through
its almost-everywhere weak identity. -/
def weakPhaseDivergence (F : GKEK.Phase d → GKEK.Phase d) (x : GKEK.Phase d) : ℝ :=
  let b := stdOrthonormalBasis ℝ (GKEK.Phase d)
  ∑ i, inner ℝ (b i) (fderiv ℝ F x (b i))

set_option maxHeartbeats 500000 in
-- Summing the weak coordinate identities requires elaborating the phase-space operator instances.
/-- A compactly supported locally Lipschitz phase current has the integrable weak divergence used in
equation (cp:eq:kinetic-cs-pairings). -/
theorem hasWeakPhaseDivergence_of_locallyLipschitz
    (F : GKEK.Phase d → GKEK.Phase d) (hF : LocallyLipschitz F)
    (hFc : HasCompactSupport F) :
    HasWeakPhaseDivergence F (weakPhaseDivergence F) ∧
      Integrable (weakPhaseDivergence F) volume := by
  let b := stdOrthonormalBasis ℝ (GKEK.Phase d)
  let Ω : TopologicalSpace.Opens (GKEK.Phase d) := ⟨univ, isOpen_univ⟩
  have hweak : TauCeti.HasWeakFDerivOn volume Ω F (fderiv ℝ F) :=
    hF.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  let D := fun i x => inner ℝ (b i) (fderiv ℝ F x (b i))
  have hcoord (i : Fin (Module.finrank ℝ (GKEK.Phase d))) :=
    (hweak.clm_comp (innerSL ℝ (b i))).hasWeakLineDerivOn (b i)
  have hloc (i) : LocallyIntegrable (D i) volume :=
    locallyIntegrableOn_univ.mp (hcoord i).locallyIntegrableOn_deriv
  have hdiv : LocallyIntegrable (weakPhaseDivergence F) volume :=
    locallyIntegrable_finsetSum Finset.univ (fun i _ => hloc i)
  refine ⟨⟨locallyIntegrableOn_univ.mp hweak.locallyIntegrableOn, hdiv, ?_⟩, ?_⟩
  · intro φ hφ
    let ψ : 𝓓(Ω, ℝ) := ⟨φ, hφ.1, hφ.2, subset_univ _⟩
    have hφd : ∀ x, DifferentiableAt ℝ φ x := fun x =>
      hφ.1.differentiable (by simp) x
    have hparts (i) :
        (∫ x, fderiv ℝ φ x (b i) * inner ℝ (b i) (F x) ∂volume) =
          -∫ x, φ x * D i x ∂volume := by
      have hline (x) : lineDeriv ℝ φ x (b i) = fderiv ℝ φ x (b i) :=
        ((hφd x).hasFDerivAt.hasLineDerivAt (b i)).lineDeriv
      simpa only [ψ, D, TestFunction.coe_mk, hline,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul] using
        (hcoord i).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have hl (i) : Integrable (fun x => φ x * D i x) volume := by
      simpa only [smul_eq_mul] using
        (hloc i).integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2
    have hr (i) :
        Integrable (fun x => fderiv ℝ φ x (b i) * inner ℝ (b i) (F x)) volume := by
      apply Continuous.integrable_of_hasCompactSupport
      · exact ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          ((innerSL ℝ (b i)).continuous.comp hF.continuous)
      · exact (hFc.comp_left (g := innerSL ℝ (b i)) (map_zero _)).mul_left
    have hsum (x) :
        fderiv ℝ φ x (F x) = ∑ i, fderiv ℝ φ x (b i) * inner ℝ (b i) (F x) := by
      calc
        _ = fderiv ℝ φ x (∑ i, inner ℝ (b i) (F x) • b i) := by rw [b.sum_repr']
        _ = _ := by simp [map_sum, mul_comm]
    change (∫ x, φ x * ∑ i, D i x ∂volume) = -∫ x, fderiv ℝ φ x (F x) ∂volume
    simp_rw [Finset.mul_sum, hsum]
    rw [integral_finsetSum _ (fun i _ => hl i), integral_finsetSum _ (fun i _ => hr i)]
    simp_rw [hparts, Finset.sum_neg_distrib, neg_neg]
  · apply (integrableOn_iff_integrable_of_support_subset (s := tsupport F) ?_).mp
    · exact hdiv.integrableOn_isCompact hFc
    · intro x hx
      by_contra hxF
      exact hx (by simp [weakPhaseDivergence, fderiv_of_notMem_tsupport ℝ hxF])

/-- The selected adjoint equilibrium source paired with the same boundary measures that enter the
capacity mass (equation (eq:ek-sources)). This interface keeps the potential, boundary support, and
source decomposition together for every downstream averaging and capacity substitution. -/
def IsAdjointBoundarySource (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (A B : Set (GKEK.Phase d)) (hStar : GKEK.Phase d → ℝ)
    (ηA ηB : Measure (GKEK.Phase d)) : Prop :=
  IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧
    ηA (frontier A)ᶜ = 0 ∧ ηB (frontier B)ᶜ = 0 ∧
    (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → hStar x = 0) ∧
    (∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB) ∧
    (∀ ηA' ηB', IsFiniteMeasure ηA' → IsFiniteMeasure ηB' →
      ηA' (frontier A)ᶜ = 0 → ηB' (frontier B)ᶜ = 0 →
      (∀ φ, GKEK.IsPhaseTest φ →
        GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
          (∫ x, φ x ∂ηA') - ∫ x, φ x ∂ηB') → ηA' = ηA ∧ ηB' = ηB)

/-- The finite-time occupation potential of a killed solution, used in the penalty identity
(Proposition (prop:ek-penalty-finite-time)). -/
def killedTimeIntegral (w : ℝ → GKEK.Phase d → ℝ) (T : ℝ) : GKEK.Phase d → ℝ :=
  fun x => ∫ t in (0 : ℝ)..T, w t x

/-- The pointwise penalty-limit selection in equation (eq:ek-selected-killed-evolution). -/
noncomputable def selectedKilledEvolution
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ) (ε t : ℝ) : GKEK.Phase d → ℝ :=
  fun x => ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x

/-- The extended nonnegative infinite-time occupation integral in Proposition (lem:ek-averaging). It
is coerced to `ℝ` only after finiteness has been established. -/
noncomputable def infiniteTimeOccupation
    (wε : ℝ → GKEK.Phase d → ℝ) (x : GKEK.Phase d) : ℝ≥0∞ :=
  ⨆ T : ℝ≥0, ENNReal.ofReal (∫ t in (0 : ℝ)..(T : ℝ), wε t x)

/-- The source's adjoint interior penalty measure (Proposition (prop:ek-penalty-finite-time)). -/
def killedPenaltyMeasure (U : GKEK.Pos d → ℝ) (ε k : ℝ)
    (A : Set (GKEK.Phase d)) (hStar : GKEK.Phase d → ℝ) : Measure (GKEK.Phase d) :=
  (GKEK.gibbs U ε).withDensity (fun x =>
    ENNReal.ofReal (k * A.indicator (fun _ => 1) x * (1 - hStar x)))

/-- The occupation function and adjoint penalty measure from the finite time penalty argument (the
time integral and penalty measure step in the proof of Proposition (prop:ek-penalty-finite-time)).
-/
noncomputable def finiteTimePenaltyData (U : GKEK.Pos d → ℝ)
    (ε k T : ℝ) (A : Set (GKEK.Phase d))
    (w : ℝ → GKEK.Phase d → ℝ) (hStar : GKEK.Phase d → ℝ) :
    (GKEK.Phase d → ℝ) × Measure (GKEK.Phase d) :=
  (killedTimeIntegral w T, killedPenaltyMeasure U ε k A hStar)

end GKEK.Internal.Assembly

end
