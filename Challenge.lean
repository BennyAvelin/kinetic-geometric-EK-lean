/-
Copyright (c) 2026 Benny Avelin, Marçal Font. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font
-/
module

public import Mathlib

/-!
# Palomar Challenge

This module states the two main results of the paper: `GKEK.ek_cusp` for a cusp saddle and
`GKEK.ek_diffusive` for a diffusive saddle. The frozen definitions in their semantic closure are
included here so the statements can be checked using Mathlib alone. Each theorem has one deliberate
`sorry`; the matching proofs are supplied by the library through `Solution.lean`.

The declaration commands and their docstrings are generated from the frozen declaration slices by
`scripts/palomar_challenge.py`. The theorem proof bodies are replaced by the deliberate holes.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Configuration (and momentum) space `ℝ^d`. -/
abbrev Pos (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Phase space `ℝ^d × ℝ^d` with the Euclidean (L²) product structure. -/
abbrev Phase (d : ℕ) := WithLp 2 (Pos d × Pos d)

variable {d : ℕ}

/-- The phase point `(q, p)`. -/
def Phase.mk (q p : Pos d) : Phase d := WithLp.toLp 2 (q, p)

/-- Standing assumptions of the introduction: `U ∈ W^{1,∞}_loc` (locally Lipschitz
representative), confinement (eq:confinement), and exactly the two local minima
`q_a ≠ q_b`. -/
structure Standing (U : Pos d → ℝ) (qa qb : Pos d) : Prop where
  lip : LocallyLipschitz U
  nonneg : ∀ q, 0 ≤ U q
  coercive : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q
  ne : qa ≠ qb
  minima : {q | IsLocalMin U q} = {qa, qb}

/-- Position component. -/
def Phase.q (x : Phase d) : Pos d := (WithLp.ofLp x).1

/-- Momentum component. -/
def Phase.p (x : Phase d) : Pos d := (WithLp.ofLp x).2

/-- `𝓗(q,p) = U(q) + |p|²/2` (eq:gibbs). -/
def ham (U : Pos d → ℝ) (x : Phase d) : ℝ := U x.q + ‖x.p‖ ^ 2 / 2

/-- The unnormalized Gibbs measure `μ_ε = e^{-𝓗/ε} dq dp` (eq:gibbs). -/
def gibbs (U : Pos d → ℝ) (ε : ℝ) : Measure (Phase d) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))

/-- Partial gradient in `p`. -/
def gradP (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : Pos d :=
  gradient (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p

/-- Time derivative. -/
def dT (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  deriv (fun t => ψ (t, z.2)) z.1

/-- Partial gradient in `q` of a function on time × phase space. -/
def gradQ (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : Pos d :=
  gradient (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q

/-- Momentum Laplacian. -/
def lapP (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  Δ (fun p => ψ (z.1, Phase.mk z.2.q p)) z.2.p

/-- The formal Gibbs adjoint
`𝓛*_ε ψ = -p·∇_q ψ + (∇U - γ p)·∇_p ψ + γ ε Δ_p ψ` (eq:adjoint), applied to a test function
on time × phase space; `∇U` is the a.e. gradient (`gradient`, zero where `U` is not
differentiable). -/
def adjOp (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  -inner ℝ z.2.p (gradQ ψ z) + inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP ψ z)
    + γ * ε * lapP ψ z

section
open scoped ContDiff

/-- Test functions: smooth (`C^∞`, order `∞`) with compact support on `ℝ × ℝ^{2d}`.

Version 2 (2026-11-19). Version 1 wrote `ContDiff ℝ ⊤`, which in the pinned Mathlib means
analytic (`⊤ = ω` in `ℕ∞ω`); with compact support that admits only `ψ = 0`. -/
def IsTest (ψ : ℝ × Phase d → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ
end

/-- `w` is a solution, in the class of `ca:lem:pde-kinetic-evolution`, of the penalized
Cauchy problem `∂_t w - 𝓛_ε w + k 1_B w = 0`, `w(0) = 1_{Bᶜ}`, on `[0,∞)`, in the weak
form `ca:eq:kinetic-cauchy-weak`; and `w` is continuous for positive time (the
representative used for point evaluation). -/
structure IsPenalizedSolution (U : Pos d → ℝ) (γ ε : ℝ) (B : Set (Phase d)) (k : ℝ)
    (w : ℝ → Phase d → ℝ) : Prop where
  meas : Measurable (Function.uncurry w)
  bdd : ∃ C, ∀ t ≥ 0, ∀ x, |w t x| ≤ C
  cont_L2 : ∀ t₀ ≥ (0 : ℝ),
    Tendsto (fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂gibbs U ε) (𝓝[Ici 0] t₀) (𝓝 0)
  init : w 0 =ᵐ[gibbs U ε] (Bᶜ).indicator 1
  grad : ∃ G : ℝ → Phase d → Pos d, Measurable (Function.uncurry G) ∧
    (∀ T ≥ (0 : ℝ), ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂gibbs U ε < ∞) ∧
    ∀ ψ, IsTest ψ → tsupport ψ ⊆ Ioi 0 ×ˢ univ →
      ∫ z, w z.1 z.2 • gradP ψ z = -∫ z, ψ z • G z.1 z.2
  weak : ∀ ψ, IsTest ψ →
    ∫ t in Ioi 0, ∫ x, w t x * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)
        + k * B.indicator 1 x * ψ (t, x)) ∂gibbs U ε
      = ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂gibbs U ε
  cont : ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ univ)

/-- The well `K(λ)`: the connected component of `{𝓗 ≤ λ}` containing `x`. -/
def well (U : Pos d → ℝ) (lam : ℝ) (x : Phase d) : Set (Phase d) :=
  connectedComponentIn {y | ham U y ≤ lam} x

/-- Tilted ellipsoid `{|q - q₀|² + |p + θ(q - q₀)|² ≤ r²}` (eq:terminals). -/
def tiltedEllipsoid (q₀ : Pos d) (θ r : ℝ) : Set (Phase d) :=
  {x | ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2 ≤ r ^ 2}

/-- `A` is an admissible terminal at `q₀` for the level `λ` (eq:terminals): a positively tilted
closed ellipsoid centered at `(q₀, 0)` contained in the well `K(λ)` of `(q₀, 0)`. -/
def IsTerminal (U : Pos d → ℝ) (lam : ℝ) (q₀ : Pos d) (A : Set (Phase d)) : Prop :=
  (∃ θ r, 0 < θ ∧ 0 < r ∧ A = tiltedEllipsoid q₀ θ r) ∧ A ⊆ well U lam (Phase.mk q₀ 0)

/-- Numerator `(2πε)^{d/2} ∫_{B_d(q_a,r)} e^{-U/ε} dq` of eq:ek-cusp-time / eq:ek-diffusive-time. -/
def wellMass (U : Pos d → ℝ) (qa : Pos d) (r ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ ((d : ℝ) / 2) * ∫ q in Metric.ball qa r, Real.exp (-U q / ε)

section
namespace Chart
theorem _proof_1 : (1 + 1).AtLeastTwo := @Nat.instAtLeastTwoHAddOfNat 1 (@Nat.instNeZeroSucc 0)
end Chart
attribute [local instance] Chart._proof_1
/-- Orthonormal coordinates `ℝ × ℝ^m` (longitudinal, transverse). -/
abbrev Chart (m : ℕ) := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))
end

/-- `O` is an open set lying locally on one side of its boundary, which is a closed embedded
`C¹` hypersurface (sh:def:cuts (i)): near each boundary point, in orthonormal coordinates,
`O` is the subgraph and `∂O` the graph of a `C¹` function. -/
def IsC1Domain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (O : Set E) (_hm : Module.finrank ℝ E = m + 1) : Prop :=
  IsOpen O ∧ ∀ z ∈ frontier O, ∃ Ψ : E ≃ᵃⁱ[ℝ] Chart m, ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
    ContDiff ℝ 1 h ∧ ∃ V ∈ 𝓝 z, ∀ y ∈ V,
      (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
      (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)

/-- Projection to configuration space. -/
def projQ (S : Set (Phase d)) : Set (Pos d) := Phase.q '' S

/-- Configuration cuts `𝓢_q(A,B)`: boundaries of `C¹` domains `O` with `π_q A ⊆ O`,
`π_q B ⊆ ℝ^d \ cl O`, and finite weighted area for all small `ε`. -/
def configCuts (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (A B : Set (Phase d)) : Set (Set (Pos d)) :=
  {Sg | ∃ O : Set (Pos d), Sg = frontier O ∧ IsC1Domain O hd ∧ projQ A ⊆ O ∧
    projQ B ⊆ (closure O)ᶜ ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ∞}

/-- `𝓖^C_ε(A,B) = ε (2πε)^{(d-1)/2} inf_{Σ ∈ 𝓢_q(A,B)} ∫_Σ e^{-U/ε} dσ`. -/
def capCusp (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
    ⨅ Sg ∈ configCuts hd U A B, ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]

/-- The data and hypotheses of Assumptions `sh:ass:geometry`, `sh:ass:separation` and
`sh:ass:force`, in coordinates `Ψ q = (q₁, q') ∈ ℝ × ℝ^{d-1}` given by a rigid motion. -/
-- `ω` is a nondecreasing modulus with `ω(0)=0` and `ω(t)/t → 0` (continuity is not required;
-- a continuous majorant with the same properties exists).
structure CuspSaddle (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) : Prop where
  data : ∃ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
      (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ω : ℝ → ℝ),
    -- sh:ass:geometry
    0 < a₀ ∧ IsOpen Y₀ ∧ Convex ℝ Y₀ ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ Y₀ ∧
    ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    MonotoneOn ω (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      |U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    0 < r₀ ∧ IsCompact (closure {y | G y < r₀}) ∧ closure {y | G y < r₀} ⊆ Y₀ ∧
    -- the fixed threshold r_* and Y = {G < r_*}
    0 < rs ∧ rs ≤ r₀ ∧ (∀ t ∈ Icc 0 rs, ω t ≤ t / 8) ∧
    -- sh:ass:separation
    (∃ (ηs ε₁ : ℝ) (Os : Set (Pos d)), 0 < ηs ∧ 0 < ε₁ ∧ qa ∈ Os ∧ qb ∉ closure Os ∧
      IsC1Domain Os hd ∧
      ∫⁻ q in frontier Os, ENNReal.ofReal (Real.exp (-U q / ε₁)) ∂μHE[d - 1] < ∞ ∧
      frontier Os ∩ Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) a₀ ×ˢ Y₀))
        = Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y₀)) ∧
      Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) 0 ×ˢ Y₀)) ⊆ Os ∧
      ∀ q ∈ frontier Os \ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs})), Hs + ηs ≤ U q) ∧
    -- sh:ass:force, with the remainder R(q₁,q') = U - (H_* - g + G) and R̃ = R(q₁,q') - R(0,q')
    (∃ a₁ C : ℝ, 0 < a₁ ∧ a₁ < a₀ ∧
      (∀ sg ∈ ({-1, 1} : Set ℝ),
        AntitoneOn (fun t => g (sg * t) / t ^ 2) (Ioo 0 a₁) ∧
        ∫⁻ t in Ioc 0 a₁, (ENNReal.ofReal (Real.sqrt (g (sg * t))))⁻¹ < ∞) ∧
      let R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      let Rt : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun s y => R s y - R 0 y
      ∀ᵐ z ∂(volume.restrict (Ioo (-a₁) a₁ ×ˢ Y₀)),
        |deriv (fun s => Rt s z.2) z.1| ≤ C * (|z.1| + Real.sqrt (G z.2)) ∧
        ‖gradient (fun y => Rt z.1 y) z.2‖ ≤ C * |z.1|)

/-- The matrices `S_γ`, `M_γ` (eq:ek-matrices) acting on phase space:
`M_γ (q,p) = (p, -q + γ p)`. -/
def Mγ (γ : ℝ) (x : Phase d) : Phase d := Phase.mk x.p (-x.q + γ • x.p)

/-- The data and hypotheses of the diffusive chart eq:ek-chart and Assumptions
`ass:ek-profiles`, `ass:ek-global`, `ass:ek-defect`, together with the choices of
`r_*` and the bridge eq:ek-neck. `P` is the chart matrix `(w, E)`, `a = γ|n_p|²`. -/
structure DiffusiveSaddle (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (qa qb : Pos d)
    (z : Phase d) (n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    : Prop where
  chart : ‖n‖ = 1 ∧ n.p ≠ 0 ∧ (∀ y, inner ℝ n (E y) = 0) ∧
    a = γ * ‖n.p‖ ^ 2 ∧
    ∀ s y, P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • Mγ γ n) + E y
  profiles : ∃ (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ),
    0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
    g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀} ∧
    Hs = ham U z ∧
    MonotoneOn ω (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s y, g s < r₀ → G y < r₀ →
      |ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    -- r_*, the bridge 𝓝 = Φ(I × Y), I = {g < 4 r_*}, Y = {G < r_*}, I_c = {g < r_*/8}
    0 < rs ∧ 4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), ω t ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
    -- ass:ek-global
    (let N : Set (Phase d) := (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
     let sOf : Phase d → ℝ := fun x => inner ℝ n (x - z)
     let Ws : Set (Phase d) := {x | ham U x < Hs + rs / 8}
     let Ic : Set ℝ := {s | g s < rs / 8}
     let AN : Set (Phase d) := {Phase.mk qa 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
     let BN : Set (Phase d) := {Phase.mk qb 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
     Phase.mk qa 0 ∉ closure N ∧ Phase.mk qb 0 ∉ closure N ∧ max (U qa) (U qb) < Hs - rs ∧
     (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qa 0) ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qb 0)) ∧
     ∀ x ∈ Ws \ closure N,
       ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
          (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty)) ∧
    -- ass:ek-defect
    (∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧ MonotoneOn δ (Ioi 0) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop ∧
      let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
        fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
          Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|)
        =o[𝓝[>] 0] fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε))

/-- `Σ ⊆ E` is a closed embedded `C¹` hypersurface without boundary: closed, and near each of
its points, in some orthonormal coordinates `ℝ × ℝ^m`, the graph of a `C¹` function. -/
def IsC1Hypersurface {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (Sg : Set E) (_hm : Module.finrank ℝ E = m + 1) : Prop :=
  IsClosed Sg ∧ ∀ z ∈ Sg, ∃ Ψ : E ≃ᵃⁱ[ℝ] Chart m, ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
    ContDiff ℝ 1 h ∧ ∃ V ∈ 𝓝 z, ∀ y ∈ V, (y ∈ Sg ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)

/-- Phase-space cuts `𝓢(A,B)` (def:ek-geometry): closed embedded `C¹` hypersurfaces without
boundary in `ℝ^{2d} \ (A ∪ B)` meeting every absolutely continuous path from `A` to `B`. -/
def phaseCuts (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (A B : Set (Phase d)) :
    Set (Set (Phase d)) :=
  {Sg | IsC1Hypersurface Sg hd ∧ Disjoint Sg (A ∪ B) ∧
    ∀ σ : ℝ → Phase d, AbsolutelyContinuousOnInterval σ 0 1 → σ 0 ∈ A → σ 1 ∈ B →
      ∃ t ∈ Icc (0 : ℝ) 1, σ t ∈ Sg}

/-- The minimal cut `V_{ε,P}(A,B)` (eq:ek-cut): the `g_P`-surface measure is the image under
`P` of the Euclidean surface measure `μHE[2d-1]` in chart coordinates, so
`∫_Σ e^{-𝓗/ε} dσ_{g_P} = ∫_{P⁻¹Σ} e^{-𝓗(P y)/ε} dμHE[2d-1](y)`. -/
def cutP (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (U : Pos d → ℝ)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ Sg ∈ phaseCuts hd A B,
    ∫⁻ y in P.symm '' Sg, ENNReal.ofReal (Real.exp (-ham U (P y) / ε)) ∂μHE[2 * d - 1]

namespace Raw

/-- The analytic mean hitting time `T_ε(x) = lim_{t→∞} lim_{k→∞} ∫_0^t w_k(s,x) ds`
(eq:ek-t-selection), for a family `w k` of penalized solutions. The solutions take values in
`[0,1]` and decrease in `k`, so the limits are the infimum over `k` and the supremum over `t`.
This is a raw formula: it agrees with the source iterated limits for families of penalized
solutions (`IsPenalizedSolution`) at points outside `B`, which is the only use. -/
def hitTime (w : ℝ → ℝ → Phase d → ℝ) (x : Phase d) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ s in (0 : ℝ)..t, w k s x)

/-- Communication height `𝓗(x_a; x_b)` (eq:communication-height). The real infimum and
supremum represent the source quantity for continuous `U`, which is the only case used. -/
def commHeight (U : Pos d → ℝ) (xa xb : Phase d) : ℝ :=
  ⨅ σ : {σ : C(unitInterval, Phase d) // σ 0 = xa ∧ σ 1 = xb},
    ⨆ t : unitInterval, ham U (σ.1 t)

/-- The weighted geodesic distance `d_{ε,P}(A,B)` (eq:ek-distance), with `P⁻¹ = Pinv`; used
only with `Pinv` the inverse of the chart equivalence `P`. -/
def distP (U : Pos d → ℝ) (Pinv : Phase d →L[ℝ] Chart (2 * d - 1)) (A B : Set (Phase d))
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ σ : {σ : ℝ → Phase d // AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ A ∧ σ 1 ∈ B},
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (ham U (σ.1 t) / ε)) * ‖Pinv (deriv σ.1 t)‖ₑ

end Raw

section
open GKEK.Raw

/-- The level `λ` of the introduction: `max(U(q_a),U(q_b)) < λ < 𝓗(x_a;x_b)`. -/
def IsLevel (U : Pos d → ℝ) (qa qb : Pos d) (lam : ℝ) : Prop :=
  max (U qa) (U qb) < lam ∧ lam < commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
end

section
open GKEK.Raw

/-- `𝓖^D_ε(A,B) = ε a e^{H_*/ε} V_{ε,P}(A,B) / d_{ε,P}(A,B)` (eq:geometric-capacity). -/
def capDiff (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (U : Pos d → ℝ)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a : ℝ) (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * a * Real.exp (Hs / ε)) * cutP hd U P A B ε /
    distP U (P.symm : Phase d →L[ℝ] Chart (2 * d - 1)) A B ε
end

section
open GKEK.Raw

/-- **thm:ek-cusp.** The neighborhood `V₀` depends only on `U` (with its minima) and `B`; it is
chosen before the level `λ`, the friction `γ` and the saddle data. -/
theorem ek_cusp (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capCusp hd U A B ε).toReal := by
  sorry
end

section
open GKEK.Raw

/-- **thm:ek-diffusive.** As for `ek_cusp`, `V₀` depends only on `U` and `B`. The chart
need not be oriented (see the approval notes). -/
theorem ek_diffusive (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capDiff hd U P Hs a A B ε).toReal := by
  sorry
end

end GKEK

end
