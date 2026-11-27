/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkGeometricProfiles
public import GeometricKineticEK.Helper.Assembly.EqEkSources
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Diffusive.CgRemNeckReduction
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsFieldTransverseCutoff
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityScalarClosure
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityWeakCancellationAndCauchySchwarz
public import GeometricKineticEK.Helper.Wells.EqGeometricCapacity

/-! # Identification of the analytic capacity with the model and geometric capacities

Equation (eq:ek-capacity-profile). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Assembly

/-! ### Geometry source from the saddle -/

set_option maxHeartbeats 400000 in
-- The full global-separation predicate of the frozen saddle is large, as in
-- `EqEkGeometricProfiles`.
/-- The chart, profile and global-separation clauses of the frozen saddle, packaged with the
selected profiles (the same extraction as in `ekGeometricProfilesFromSaddle`). -/
private theorem ecpGeometrySource {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I) :
    GKEK.Internal.Diffusive.DiffusiveGeometrySource hd U γ qa qb z n E P Hs a rs
      (GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS) I
      (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS)
      (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS)
      (GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS) := by
  classical
  let r0 := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
  let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
  let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
  let modulus := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileAssumptions hS with
    ⟨hr0, hgconv, hGconv, hgnonneg⟩
  rcases GKEK.Internal.Diffusive.selectedSaddleProfileTail4 hS with
    ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  have hTail8 : Bornology.IsBounded {y | G y < r0} ∧
      Hs = GKEK.ham U z ∧ MonotoneOn modulus (Set.Icc 0 r0) ∧
      (∀ t ∈ Set.Icc 0 r0, 0 ≤ modulus t) := by
    dsimp only [r0, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail8
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail8 with ⟨hGBounded, hHs, hmodmono, hmodnonneg⟩
  have hTail12 : modulus 0 = 0 ∧
      Filter.Tendsto (fun t : ℝ => modulus t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ s y, g s < r0 → G y < r0 →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          modulus (g s) + modulus (G y)) ∧ 0 < rs := by
    dsimp only [r0, g, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail12
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail12 with ⟨hmodzero, hmodlimit, happrox, hrs⟩
  have hTail16 : 4 * rs < r0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (4 * rs), modulus t ≤ t / 8) ∧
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
    dsimp only [r0, g, G, modulus]
    delta GKEK.Internal.Diffusive.selectedSaddleProfileRadius
      GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile
      GKEK.Internal.Diffusive.selectedSaddleTransverseProfile
      GKEK.Internal.Diffusive.selectedSaddleProfileModulus
    with_reducible
      exact (@GKEK.Internal.Diffusive.selectedSaddleProfileTail16
        d hd U γ qa qb z n E P Hs a rs I hS)
  rcases hTail16 with ⟨h4rs, hmodbound, hI, hGlobalSource⟩
  refine ⟨hS.chart, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hr0, hgconv, hGconv, hgnonneg⟩
  · exact ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  · exact ⟨hGBounded, hHs, hmodmono, hmodnonneg⟩
  · exact ⟨hmodzero, hmodlimit, happrox, hrs⟩
  · exact ⟨h4rs, hmodbound, hI, hGlobalSource⟩

/-! ### Positivity of the profile integrals -/

/-- Positivity of `∫_{f < R} exp (-f/ε)` for a convex, nonnegative profile with bounded
sublevel set (adapted from the private `neckReduction_profileIntegral_pos` of
`GeometricKineticEK/Helper/Diffusive/CgRemNeckReduction.lean`). -/
private theorem ecpProfileIntegral_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (R ε : ℝ) (hR : 0 < R) (hε : 0 < ε)
    (hfconv : ConvexOn ℝ Set.univ f) (hfnn : ∀ x, 0 ≤ f x) (hfzero : f 0 = 0)
    (hbounded : Bornology.IsBounded {x | f x < R}) :
    0 < ∫ x in {x | f x < R}, Real.exp (-f x / ε) := by
  let S : Set E := {x | f x < R}
  let F : E → ℝ := fun x => Real.exp (-f x / ε)
  have hfcont : Continuous f := continuousOn_univ.mp (hfconv.continuousOn isOpen_univ)
  have hSopen : IsOpen S := by
    dsimp [S]
    exact hfcont.isOpen_preimage _ isOpen_Iio
  have hSzero : (0 : E) ∈ S := by
    dsimp [S]
    rw [hfzero]
    exact hR
  have hSpos : 0 < volume S := hSopen.measure_pos volume ⟨0, hSzero⟩
  have hmeas : AEStronglyMeasurable F (volume.restrict S) :=
    (by fun_prop : Continuous F).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict S), ‖F x‖ ≤ 1 := by
    filter_upwards with x
    have harg : -f x / ε ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hfnn x)) hε.le
    simpa only [F, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
      (Real.exp_le_one_iff.mpr harg)
  have hInt : IntegrableOn F S volume :=
    IntegrableOn.of_bound hbounded.measure_lt_top hmeas 1 hbound
  have hFnonneg : 0 ≤ᵐ[volume.restrict S] F := by
    filter_upwards with x
    exact Real.exp_nonneg _
  have hFsupport : Function.support F = Set.univ := by
    ext x
    simp [F, Function.mem_support]
  apply (setIntegral_pos_iff_support_of_nonneg_ae hFnonneg hInt).2
  simpa [hFsupport] using hSpos



/-! ### The adjoint source family -/

/-- A tilted ellipsoid contains a ball around its centre (adapted from the private lemma
`ekaBallInTiltedEllipsoid` of `GeometricKineticEK/Helper/Assembly/EqEkAveraging.lean`). -/
private theorem ecpBallInTiltedEllipsoid {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    ∃ ρ > 0, Metric.ball (GKEK.Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q 0
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) := hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add (hq'.const_smul θ)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  have hx₀ : F x₀ < r ^ 2 := by
    simpa [F, x₀, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using sq_pos_of_pos hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) x₀ hx₀
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  rw [GKEK.tiltedEllipsoid]
  exact (hball hx).le

/-- The common-level terminals are disjoint. -/
private theorem ecpTerminalsDisjoint {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) : Disjoint A B :=
  ((GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB).2.2.2 A hA).2.1

/-- For every `ε > 0` the selected adjoint potential has a boundary; the family is chosen once for
all `ε` (equation (eq:ek-sources) at each positive `ε`). -/
private theorem ecpSourceFamily {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ : ℝ) (hγ : 0 < γ) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d), ∀ ε, 0 < ε →
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) := by
  classical
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hd
  obtain ⟨θA, rA, hθA, hrA, hAeq⟩ := hA.1
  obtain ⟨θB, rB, hθB, hrB, hBeq⟩ := hB.1
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  have hAB := ecpTerminalsDisjoint U qa qb hU lam hlevel A B hA hB
  have hAball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qa 0) ρ ⊆ A := by
    obtain ⟨ρ, hρ, hball⟩ := ecpBallInTiltedEllipsoid qa θA rA hrA
    exact ⟨ρ, hρ, by simpa [hAeq] using hball⟩
  have hBball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qb 0) ρ ⊆ B := by
    obtain ⟨ρ, hρ, hball⟩ := ecpBallInTiltedEllipsoid qb θB rB hrB
    exact ⟨ρ, hρ, by simpa [hBeq] using hball⟩
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    exact hmem
  have hqbMin : IsLocalMin U qb := by
    have hmem : qb ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      rw [← hU.minima]
      exact hq
    simpa using hmem
  have hsrc : ∀ ε : ℝ, ∃ ηA ηB : Measure (GKEK.Phase d), 0 < ε →
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB := by
    intro ε
    by_cases hε : 0 < ε
    · obtain ⟨μA, μB, ηA, ηB, -, -, -, -, -, -, -, -, -, hsource, -⟩ :=
        GKEK.Internal.Assembly.ekSources hd U qa qb hqaMin hqbMin hU.ne hminima
          hU.lip hU.nonneg hU.coercive γ ε hγ hε lam hlevel A B hAclosure hBclosure hAB
          hA.2 hB.2 hAball hBball
      exact ⟨ηA, ηB, fun _ => hsource⟩
    · exact ⟨0, 0, fun h => absurd h hε⟩
  choose ηA ηB hηsrc using hsrc
  exact ⟨ηA, ηB, hηsrc⟩


/-! ### The cutoff and the bridge endpoints -/

/-- The fixed longitudinal cutoff `ϑ(t) = smoothTransition (2 - t)`: smooth, nonincreasing, equal to
one on `[0, 1]` and zero from `2` on (equation (cp:eq:kinetic-cs-profile)). It does not depend on
`ε`. -/
private noncomputable def ecpCutoff : GKEK.Internal.Diffusive.KineticProfileCutoff where
  toFun t := Real.smoothTransition (2 - t)
  smooth := (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).contDiffOn
  range t _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  antitone t _ s _ hts := Real.smoothTransition.monotone (by linarith)
  one t ht := Real.smoothTransition.one_of_one_le (by linarith [ht.2])
  zero t ht := Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The two endpoints of a bounded open strict sublevel interval of a continuous function lie
on the level set. -/
private theorem ecpEndpoints {g : ℝ → ℝ} (hg : Continuous g) {c sm sp : ℝ} (hlt : sm < sp)
    (hI : {s | g s < c} = Ioo sm sp) : g sm = c ∧ g sp = c := by
  have hclosed : IsClosed {s | g s ≤ c} := isClosed_le hg continuous_const
  have hsub : closure (Ioo sm sp) ⊆ {s | g s ≤ c} := by
    refine closure_minimal ?_ hclosed
    rw [← hI]
    exact fun s hs => (le_of_lt hs : g s ≤ c)
  rw [closure_Ioo hlt.ne] at hsub
  have hsm : g sm ≤ c := hsub ⟨le_rfl, hlt.le⟩
  have hsp : g sp ≤ c := hsub ⟨hlt.le, le_rfl⟩
  have hsm' : ¬ g sm < c := by
    intro h
    have : sm ∈ {s | g s < c} := h
    rw [hI] at this
    exact lt_irrefl _ this.1
  have hsp' : ¬ g sp < c := by
    intro h
    have : sp ∈ {s | g s < c} := h
    rw [hI] at this
    exact lt_irrefl _ this.2
  exact ⟨le_antisymm hsm (not_lt.mp hsm'), le_antisymm hsp (not_lt.mp hsp')⟩

/-! ### Scalar and extended-real bookkeeping -/

/-- The absorbed cancellation inequality gives `c_ε / K_ε → 1`: the scalar closure step in the proof
of Theorem (thm:ek-geometric-capacity) applied to `(√(c/K) - 1)² ≤ ρ (1 + √(c/K))`, obtained from
`c + K ≤ (2 + ρ)√(cK) + ρ K` by dividing by `K`. -/
private theorem ecpScalarRatio (c K ρ : ℝ → ℝ) (hρ : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c ε ∧ 0 < K ε ∧
      c ε + K ε ≤ (2 + ρ ε) * Real.sqrt (c ε * K ε) + ρ ε * K ε) :
    Tendsto (fun ε => c ε / K ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine (GKEK.Internal.Diffusive.scalarClosure c K ρ ?_ ?_ hρ ?_).2
  · filter_upwards [h] with ε hε using hε.2.1
  · filter_upwards [h] with ε hε using hε.1
  · filter_upwards [h] with ε hε
    obtain ⟨hc, hK, hineq⟩ := hε
    set t := Real.sqrt (c ε / K ε) with ht
    have ht2 : t ^ 2 = c ε / K ε := Real.sq_sqrt (div_pos hc hK).le
    have hsq : Real.sqrt (c ε * K ε) = t * K ε := by
      have : c ε * K ε = (c ε / K ε) * K ε ^ 2 := by field_simp
      rw [this, Real.sqrt_mul (div_pos hc hK).le, Real.sqrt_sq hK.le]
    rw [hsq] at hineq
    have hc' : c ε = t ^ 2 * K ε := by rw [ht2]; field_simp
    rw [hc'] at hineq
    have hdiv : t ^ 2 + 1 ≤ (2 + ρ ε) * t + ρ ε := by
      by_contra hcon
      rw [not_le] at hcon
      nlinarith [mul_lt_mul_of_pos_right hcon hK]
    nlinarith [hdiv]

/-- The ratio of `ofReal`'s: if `m = ofReal c` and `n = ofReal K` eventually with `K > 0` and
`c / K → 1` then `m / n → 1` in `ℝ≥0∞`. -/
private theorem ecpOfRealRatio {c K : ℝ → ℝ} {m n : ℝ → ℝ≥0∞}
    (hm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε = ENNReal.ofReal (c ε))
    (hn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), n ε = ENNReal.ofReal (K ε))
    (hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < K ε)
    (h : Tendsto (fun ε => c ε / K ε) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun ε => m ε / n ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun ε => ENNReal.ofReal (c ε / K ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have := (ENNReal.continuous_ofReal.tendsto 1).comp h
    rw [ENNReal.ofReal_one] at this
    exact this
  refine h1.congr' ?_
  filter_upwards [hm, hn, hK] with ε hmε hnε hKε
  rw [hmε, hnε, ENNReal.ofReal_div_of_pos hKε]


/-- Equation (eq:ek-capacity-profile): at a diffusive saddle with disjoint tilted-ellipsoid
terminals, the Wells adjoint boundary source has mass `c_ε` with `c_ε ∼ K_ε ∼ 𝒢^D_ε(A,B)` as
`ε ↓ 0`, where `K_ε = ε a e^{-H_*/ε} Z_{G,ε}/I_{g,ε}` is the model capacity of the selected saddle
profiles. -/
theorem ekCapacityProfileFromSaddle {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (γ : ℝ) (hγ : 0 < γ) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (N : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) ''
      GKEK.Internal.Assembly.chartPairSet (I.1 ×ˢ I.2))
    (hPlacement : Disjoint (A ∪ B) (closure N) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) :
    let r0 := GKEK.Internal.Diffusive.selectedSaddleProfileRadius hS
    let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hS
    let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hS
    let modulus := GKEK.Internal.Diffusive.selectedSaddleProfileModulus hS
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      0 < r0 ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧
      (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r0} ∧ Bornology.IsBounded {y | G y < r0} ∧
      Hs = GKEK.ham U z ∧ MonotoneOn modulus (Set.Icc 0 r0) ∧
      (∀ t ∈ Set.Icc 0 r0, 0 ≤ modulus t) ∧ modulus 0 = 0 ∧
      Filter.Tendsto (fun t : ℝ => modulus t / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ s y, g s < r0 → G y < r0 →
        |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          modulus (g s) + modulus (G y)) ∧
      0 < rs ∧ 4 * rs < r0 ∧ I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
      (∀ ε > 0, GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      (∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧
        0 < ENNReal.ofReal (GKEK.Internal.Diffusive.modelCapacity ε a Hs
          (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
          (GKEK.Internal.Diffusive.profileIntegral g I.1 ε)) ∧
        0 < GKEK.capDiff hd U P Hs a A B ε ∧ GKEK.capDiff hd U P Hs a A B ε < ⊤) ∧
      (Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          ENNReal.ofReal (GKEK.Internal.Diffusive.modelCapacity ε a Hs
            (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
            (GKEK.Internal.Diffusive.profileIntegral g I.1 ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
      (Filter.Tendsto
        (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
          GKEK.capDiff hd U P Hs a A B ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) ∧
      (Filter.Tendsto
        (fun ε => ENNReal.ofReal (GKEK.Internal.Diffusive.modelCapacity ε a Hs
            (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
            (GKEK.Internal.Diffusive.profileIntegral g I.1 ε)) /
          GKEK.capDiff hd U P Hs a A B ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) := by
  classical
  intro r0 g G modulus
  have hProf := ekGeometricProfilesFromSaddle hd U qa qb hU γ hγ lam hlevel A B hA hB z n E P
    Hs a rs I hS N hN hPlacement
  obtain ⟨hr0, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbdd, hGbdd, hHs, hmodmono,
    hmodnonneg, hmodzero, hmodlim, happrox, hrs, h4rs, hI, -, -, -, -, hEventual, hDistEq,
    hCutEq⟩ := hProf
  obtain ⟨ηA, ηB, hsrc⟩ := ecpSourceFamily U qa qb hU γ hγ lam hlevel A B hA hB
  have hAB := ecpTerminalsDisjoint U qa qb hU lam hlevel A B hA hB
  have hPlacementI : Disjoint (A ∪ B)
        (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          ((WithLp.toLp 2) '' (I.1 ×ˢ I.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
    refine ⟨?_, hPlacement.2⟩
    simpa [hN, GKEK.Internal.Assembly.chartPairSet] using hPlacement.1
  have hGeom := ecpGeometrySource hd U γ qa qb z n E P Hs a rs I hS
  have hgcont : Continuous g := continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have ha : 0 < a := by
    obtain ⟨-, hnp, -, haEq, -⟩ := hS.chart
    have hpn : 0 < ‖n.p‖ := norm_pos_iff.mpr hnp
    rw [haEq]
    positivity
  obtain ⟨rtilde, hrtilde, hscale, phi₀, scMinus, scPlus, N', hAccess, -, -, hKratio⟩ :=
    GKEK.Internal.Diffusive.neckReduction hd U γ qa qb z n E P Hs a rs I hU lam lam A B hA hB
      hPlacementI r0 g G modulus hγ hGeom
  have hrtildeLt : rtilde < r0 := by linarith
  obtain ⟨chi, hchiSmooth, hchiCompact, hchiRange, hchiSupp, hchiOne, hchiZero⟩ :=
    GKEK.Internal.Diffusive.transverseCutoff_exists G r0 rtilde ⟨hrtilde, hrtildeLt⟩ hGconv
      hGnonneg hGzero hGbdd
  obtain ⟨tMinus, sMinus, sPlus, tPlus, -, -, -, hsMsP, -, hIeq, -⟩ := id hAccess
  have hEnds : {s | g s < 4 * rtilde} = Ioo sMinus sPlus ∧ g sMinus = 4 * rtilde ∧
      g sPlus = 4 * rtilde := ⟨hIeq, ecpEndpoints hgcont hsMsP hIeq⟩
  obtain ⟨grad, -, rho, hrho, -, ε₀, hε₀, hε⟩ :=
    GKEK.Internal.Diffusive.weakCancellationAndCauchySchwarz hd U γ a hγ qa qb hU lam hlevel A B
      hA hB hAB z n E P Hs rs I hS hPlacementI ηA ηB hsrc rtilde ⟨hrtilde, hscale⟩
      {s | g s < 4 * rtilde} {y | G y < rtilde} ⟨rfl, rfl⟩ phi₀ scMinus scPlus N' hAccess
      ecpCutoff sMinus sPlus hEnds chi
      ⟨hchiSmooth, hchiCompact, hchiSupp, hchiRange, hchiOne, hchiZero⟩
  have hεev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < ε₀ := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT hε₀] with ε h1 h2 using ⟨h1, h2.2⟩
  set c : ℝ → ℝ := fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal
    with hc
  set Kred : ℝ → ℝ := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hs
    (GKEK.Internal.Diffusive.transverseProfileIntegral G {y | G y < rtilde} ε)
    (GKEK.Internal.Diffusive.profileIntegral g {s | g s < 4 * rtilde} ε) with hKred
  have hmass : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) ∧
      GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧ 0 < Kred ε ∧
      c ε + Kred ε ≤ (2 + rho ε) * Real.sqrt (c ε * Kred ε) + rho ε * Kred ε := by
    filter_upwards [hεev] with ε hεe
    obtain ⟨-, -, -, -, hmp, hmf, hKp, -, hineq⟩ := hε ε hεe.1 hεe.2
    exact ⟨hmp, hmf, hKp, hineq⟩
  have hcK : Tendsto (fun ε => c ε / Kred ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine ecpScalarRatio c Kred rho hrho ?_
    filter_upwards [hmass] with ε hm
    exact ⟨ENNReal.toReal_pos hm.1.ne' hm.2.1.ne, hm.2.2.1, hm.2.2.2⟩
  have hI1 : I.1 = {s | g s < 4 * rs} := congrArg Prod.fst hI
  have hI2 : I.2 = {y | G y < rs} := congrArg Prod.snd hI
  have hrsr0 : rs < r0 := by linarith
  have hIpos : ∀ ε, 0 < ε → 0 < GKEK.Internal.Diffusive.profileIntegral g I.1 ε := by
    intro ε hε
    unfold GKEK.Internal.Diffusive.profileIntegral
    rw [hI1]
    exact ecpProfileIntegral_pos g (4 * rs) ε (by linarith) hε hgconv hgnonneg hgzero
      (hgbdd.subset fun s hs => lt_trans hs h4rs)
  have hZpos : ∀ ε, 0 < ε → 0 < GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε := by
    intro ε hε
    unfold GKEK.Internal.Diffusive.transverseProfileIntegral
    rw [hI2]
    exact ecpProfileIntegral_pos G rs ε hrs hε hGconv hGnonneg hGzero
      (hGbdd.subset fun y hy => lt_trans (show G y < rs from hy) hrsr0)
  set Korig : ℝ → ℝ := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hs
    (GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε)
    (GKEK.Internal.Diffusive.profileIntegral g I.1 ε) with hKorig
  have hKratio' : Tendsto (fun ε => Kred ε / Korig ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := hKratio
  have hKorigPos : ∀ ε, 0 < ε → 0 < Korig ε := by
    intro ε hε
    simp only [hKorig, GKEK.Internal.Diffusive.modelCapacity]
    have h1 := hIpos ε hε
    have h2 := hZpos ε hε
    positivity
  have hKorigEv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Korig ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos using hKorigPos ε hεpos
  have hcKorig : Tendsto (fun ε => c ε / Korig ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hcK.mul hKratio'
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hmass, hKorigEv] with ε hm hKo
    have hKp := hm.2.2.1
    rw [div_mul_div_comm, mul_comm (c ε) (Kred ε), mul_div_mul_left _ _ hKp.ne']
  set capR : ℝ → ℝ := fun ε => ε * a * Real.exp (Hs / ε) *
    (GKEK.cutP hd U P A B ε).toReal / (GKEK.Raw.distP U P.symm A B ε).toReal with hcapR
  have hcapEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.capDiff hd U P Hs a A B ε = ENNReal.ofReal (capR ε) := by
    filter_upwards [hEventual, self_mem_nhdsWithin] with ε hev hεpos
    obtain ⟨hd1, hd2, hc1, hc2⟩ := hev
    have hε0 : 0 < ε := hεpos
    have hnn : 0 ≤ ε * a * Real.exp (Hs / ε) := by positivity
    rw [GKEK.capDiff, hcapR]
    simp only
    rw [ENNReal.ofReal_div_of_pos hd1, ENNReal.ofReal_mul hnn,
      ENNReal.ofReal_toReal hc2.ne, ENNReal.ofReal_toReal hd2.ne]
  have hcapRpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capR ε := by
    filter_upwards [hEventual, self_mem_nhdsWithin] with ε hev hεpos
    obtain ⟨hd1, -, hc1, -⟩ := hev
    have hε0 : 0 < ε := hεpos
    simp only [hcapR]
    positivity
  have hDistNe : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (Hs / ε) * GKEK.Internal.Diffusive.profileIntegral g I.1 ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact (mul_pos (Real.exp_pos _) (hIpos ε hεpos)).ne'
  have hCutNe : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Real.exp (-Hs / ε) * GKEK.Internal.Diffusive.transverseProfileIntegral G I.2 ε ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hεpos
    exact (mul_pos (Real.exp_pos _) (hZpos ε hεpos)).ne'
  have hv := (Asymptotics.isEquivalent_iff_tendsto_one hDistNe).mp hDistEq
  have hu := (Asymptotics.isEquivalent_iff_tendsto_one hCutNe).mp hCutEq
  have hKcap : Tendsto (fun ε => Korig ε / capR ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hv.div hu one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hEventual, self_mem_nhdsWithin] with ε hev hεpos
    obtain ⟨hd1, -, hc1, -⟩ := hev
    have hε0 : 0 < ε := hεpos
    have h1 := hIpos ε hεpos
    have h2 := hZpos ε hεpos
    simp only [Pi.div_apply, hKorig, hcapR, GKEK.Internal.Diffusive.modelCapacity]
    have he1 := (Real.exp_pos (Hs / ε)).ne'
    have he2 := (Real.exp_pos (-Hs / ε)).ne'
    field_simp
  have hmassEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = ENNReal.ofReal (c ε) := by
    filter_upwards [hmass] with ε hm
    exact (ENNReal.ofReal_toReal hm.2.1.ne).symm
  have T1 := ecpOfRealRatio (m := fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (n := fun ε => ENNReal.ofReal (Korig ε)) hmassEq (Eventually.of_forall fun _ => rfl)
    hKorigEv hcKorig
  have hcapRlim : Tendsto (fun ε => c ε / capR ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hcKorig.mul hKcap
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hKorigEv, hcapRpos] with ε hKo hcp
    rw [div_mul_div_comm, mul_comm (c ε) (Korig ε), mul_div_mul_left _ _ hKo.ne']
  have T2 := ecpOfRealRatio (m := fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε))
    (n := fun ε => GKEK.capDiff hd U P Hs a A B ε) hmassEq hcapEq hcapRpos hcapRlim
  have T3 := ecpOfRealRatio (c := Korig) (K := capR)
    (m := fun ε => ENNReal.ofReal (Korig ε)) (n := fun ε => GKEK.capDiff hd U P Hs a A B ε)
    (Eventually.of_forall fun _ => rfl) hcapEq hcapRpos hKcap
  refine ⟨ηA, ηB, hr0, hgconv, hGconv, hgnonneg, hGnonneg, hgzero, hGzero, hgbdd, hGbdd, hHs,
    hmodmono, hmodnonneg, hmodzero, hmodlim, happrox, hrs, h4rs, hI, hsrc, ?_, T1, T2, T3⟩
  filter_upwards [hmass, hcapEq, hcapRpos, hKorigEv] with ε hm hceq hcp hKo
  refine ⟨hm.1, hm.2.1, ENNReal.ofReal_pos.mpr hKo, ?_, ?_⟩
  · rw [hceq]
    exact ENNReal.ofReal_pos.mpr hcp
  · rw [hceq]
    exact ENNReal.ofReal_lt_top

end GKEK.Internal.Assembly

end
