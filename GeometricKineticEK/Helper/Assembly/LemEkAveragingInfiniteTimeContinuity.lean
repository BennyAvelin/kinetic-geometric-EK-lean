/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingStationaryHarnackClass
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingUniformLocalBounds
public import GeometricKineticEK.Helper.Regularity.KrSecInterfaceAveragingHolder

/-! # Local uniform convergence of the killed occupation to a continuous finite limit -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem itcPhaseReflect {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
      (GKEK.Phase.mk (-x.q) x.p).p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  simp only [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply, neg_neg]

private theorem itcCoordContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => x.q) ∧ Continuous (fun x : GKEK.Phase d => x.p) :=
  ⟨continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _),
    continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)⟩

private theorem itcReflectContinuous {d : ℕ} :
    Continuous (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) := by
  obtain ⟨hq, hp⟩ := itcCoordContinuous (d := d)
  exact (WithLp.prod_continuous_toLp 2 _ _).comp (hq.neg.prodMk hp)

private theorem itcHamContinuous {d : ℕ} {U : GKEK.Pos d → ℝ} (hU : Continuous U) :
    Continuous (GKEK.ham U) := by
  obtain ⟨hq, hp⟩ := itcCoordContinuous (d := d)
  unfold GKEK.ham
  exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)

/-- A terminal is closed. -/
private theorem itcTerminal_isClosed {d : ℕ} {U : GKEK.Pos d → ℝ} {lam : ℝ} {q₀ : GKEK.Pos d}
    {B : Set (GKEK.Phase d)} (hB : GKEK.IsTerminal U lam q₀ B) : IsClosed B := by
  obtain ⟨⟨θ, r, -, -, rfl⟩, -⟩ := hB
  obtain ⟨hq, hp⟩ := itcCoordContinuous (d := d)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q₀) := hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q₀)) :=
    hp.add (hq'.const_smul θ)
  have hc : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2) :=
    ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hc continuous_const

/-- An auxiliary starting terminal at `qa` for the level `lam`: the tilt-one ellipsoid of a small
radius lies in the connected ball inside the strict sublevel set. -/
private theorem itcAuxTerminal {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) :
    ∃ A : Set (GKEK.Phase d), GKEK.IsTerminal U lam qa A := by
  have hham := itcHamContinuous hU.lip.continuous
  have hhamP : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
      GKEK.ham U (WithLp.toLp 2 z)) := hham.comp (WithLp.prod_continuous_toLp 2 _ _)
  have h0 : GKEK.ham U (WithLp.toLp 2 (qa, (0 : GKEK.Pos d))) < lam := by
    have : GKEK.ham U (WithLp.toLp 2 (qa, (0 : GKEK.Pos d))) = U qa := by
      simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p]
    rw [this]
    exact lt_of_le_of_lt (le_max_left _ _) hlevel.1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt hhamP continuous_const)
    (qa, (0 : GKEK.Pos d)) h0
  refine ⟨GKEK.tiltedEllipsoid qa 1 (δ / 4), ⟨1, δ / 4, one_pos, by positivity, rfl⟩, ?_⟩
  have hpre : IsPreconnected (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ :
      Set (GKEK.Phase d)) :=
    ((convex_ball _ _).isPreconnected).image _ (WithLp.prod_continuous_toLp 2 _ _).continuousOn
  have hmem : (GKEK.Phase.mk qa 0) ∈ (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ :
      Set (GKEK.Phase d)) :=
    ⟨(qa, 0), Metric.mem_ball_self hδ, rfl⟩
  have hsub : (WithLp.toLp 2 '' Metric.ball (qa, (0 : GKEK.Pos d)) δ : Set (GKEK.Phase d)) ⊆
      GKEK.well U lam (GKEK.Phase.mk qa 0) :=
    hpre.subset_connectedComponentIn hmem (by
      rintro _ ⟨z, hz, rfl⟩
      exact (hball hz).le)
  intro x hx
  apply hsub
  simp only [GKEK.tiltedEllipsoid, Set.mem_ofPred_eq, one_smul] at hx
  refine ⟨WithLp.ofLp x, ?_, by simp⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
  have ha := norm_nonneg (x.q - qa)
  have hb := norm_nonneg (x.p + (x.q - qa))
  have hnorm : ‖x.p‖ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := by
    calc ‖x.p‖ = ‖(x.p + (x.q - qa)) - (x.q - qa)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x.p + (x.q - qa)‖ + ‖x.q - qa‖ := norm_sub_le _ _
  have h1 : ‖x.q - qa‖ ≤ δ / 4 := by nlinarith
  have h2 : ‖x.p + (x.q - qa)‖ ≤ δ / 4 := by nlinarith
  exact max_lt (by change ‖x.q - qa‖ < δ; linarith) (by change ‖x.p‖ < δ; linarith)

/-! ### Pointwise range, measurability and monotonicity of the occupation -/

/-- The selected survival function takes values in `[0,1]` at every phase point and positive
time, by the pointwise source range of `stationaryHarnackClass` at the reflected point. -/
private theorem itcRange {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ T > 0, ∀ x, 0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε T x ∧
      GKEK.Internal.Assembly.selectedKilledEvolution w ε T x ≤ 1 := by
  intro T hT x
  have hClass := GKEK.Internal.Assembly.stationaryHarnackClass U qa qb hU γ ε hγ hε lam
    hlevel B hB w hw
  rcases hClass with ⟨_, hClass⟩
  rcases hClass T hT with ⟨_, _, _, hrange, _⟩
  have h := hrange (0, GKEK.Phase.mk (-x.q) x.p)
  change 0 ≤ 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T
      (GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q) (GKEK.Phase.mk (-x.q) x.p).p) ∧ _ at h
  rw [itcPhaseReflect] at h
  constructor <;> linarith [h.1, h.2]

/-- At each phase point the selected survival function is measurable on the positive half-line:
after truncation below by `0`, the infimum of continuous functions is upper semicontinuous. -/
private theorem itcSurvivalAEMeasurable {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (B : Set (GKEK.Phase d)) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (hrange : ∀ T > 0, ∀ x, 0 ≤ GKEK.Internal.Assembly.selectedKilledEvolution w ε T x)
    (x : GKEK.Phase d) :
    AEMeasurable (fun t => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x)
      (volume.restrict (Ioi (0 : ℝ))) := by
  classical
  have hcont : ∀ k : {k : ℝ // 0 < k}, ContinuousOn (fun t => w ε k.1 t x) (Ioi 0) := fun k =>
    (hw k.1 k.2).cont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun t ht => ⟨ht, trivial⟩)
  let F : {k : ℝ // 0 < k} → Ioi (0 : ℝ) → ℝ := fun k t => max (w ε k.1 t.1 x) 0
  have hFc : ∀ k, Continuous (F k) := fun k =>
    ((continuousOn_iff_continuous_domRestrict.1 (hcont k)).max continuous_const)
  have hUSC : UpperSemicontinuous (fun t : Ioi (0 : ℝ) => ⨅ k, F k t) := by
    have := upperSemicontinuousOn_ciInf (s := (Set.univ : Set (Ioi (0 : ℝ)))) (f := F)
      (fun t _ => ⟨0, by rintro _ ⟨k, rfl⟩; exact le_max_right _ _⟩)
      (fun k => (hFc k).upperSemicontinuous.upperSemicontinuousOn _)
    exact upperSemicontinuousOn_univ_iff.mp this
  have hEq : ∀ t : Ioi (0 : ℝ),
      GKEK.Internal.Assembly.selectedKilledEvolution w ε t.1 x = ⨅ k, F k t := by
    intro t
    unfold GKEK.Internal.Assembly.selectedKilledEvolution
    by_cases hb : BddBelow (Set.range fun k : {k : ℝ // 0 < k} => w ε k.1 t.1 x)
    · have hg := hrange t.1 t.2 x
      unfold GKEK.Internal.Assembly.selectedKilledEvolution at hg
      refine iInf_congr fun k => ?_
      exact (max_eq_left (hg.trans (ciInf_le hb k))).symm
    · rw [Real.iInf_of_not_bddBelow hb]
      obtain ⟨_, ⟨k₀, rfl⟩, hk₀⟩ := not_bddBelow_iff.1 hb 0
      refine le_antisymm (le_ciInf fun k => le_max_right _ _) ?_
      calc (⨅ k, F k t) ≤ F k₀ t :=
            ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact le_max_right _ _⟩ k₀
        _ = 0 := by simp [F, hk₀.le]
  refine aemeasurable_restrict_of_measurable_subtype measurableSet_Ioi ?_
  exact (funext hEq ▸ hUSC.measurable)

/-! ### From the cylinder equation to the global-coefficient weak solution

The following private lemmas are copied (renamed) from the private helpers `ihnOpenCylinderIsOpen`,
`ihnCylinderMeasurable`, `ihnOpenSubClosed`, `ihnCoefficientClass`, `ihnBridge`,
`ihnCylinderH` and `ihnCoefficientClassMono` of
`GeometricKineticEK.Helper.Assembly.EqEkInhomogeneousHarnack` (same repository, same author),
which are not exported. -/

private theorem itcSpacetimeCoordContinuous {d : ℕ} :
    Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) ∧
      Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) :=
  ⟨(itcCoordContinuous (d := d)).1.comp continuous_snd,
    (itcCoordContinuous (d := d)).2.comp continuous_snd⟩

private theorem itcOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr w) := by
  obtain ⟨hq, hp⟩ := itcSpacetimeCoordContinuous (d := d)
  have hshear : Continuous (fun z : ℝ × GKEK.Phase d => (z.1 - w.1) • w.2.p) :=
    (continuous_fst.sub continuous_const).smul continuous_const
  have hqexpr : Continuous (fun z : ℝ × GKEK.Phase d =>
      z.2.q - w.2.q - (z.1 - w.1) • w.2.p) :=
    (hq.sub continuous_const).sub hshear
  have hpexpr : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p - w.2.p) :=
    hp.sub continuous_const
  simp only [GKEK.kineticOpenCylinder, Set.ofPred_and]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hqexpr) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hpexpr) continuous_const)))

private theorem itcCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder (d := d) r hr w) :=
  (GKEK.Internal.Regularity.ivlCylinderVolumeBounds r hr w).1

private theorem itcOpenSubClosed {d : ℕ} (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) r hr w := by
  intro z hz
  simp only [GKEK.kineticOpenCylinder, GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz ⊢
  exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

/-- The diffusion matrix `γε · id` is symmetric with ellipticity constants `γε ≤ max (γε) M`, and
the measurable extensions `B'`, `S'` by zero have the bounds of the coefficient class. -/
private theorem itcCoefficientClass {d : ℕ} (lam M : ℝ) (hlam : 0 < lam)
    (Q : Set (ℝ × GKEK.Phase d))
    (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' : ℝ × GKEK.Phase d → ℝ)
    (hB'm : Measurable B') (hS'm : Measurable S')
    (hB'b : ∀ᵐ z ∂volume, z ∈ Q → ‖B' z‖ ≤ M) (hB'0 : ∀ z, z ∉ Q → B' z = 0)
    (hS'b : ∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1) (hM : 0 ≤ M) :
    GKEK.Internal.Regularity.CoefficientClass lam (max lam M)
      (fun _ => lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' := by
  have hΛ : 0 ≤ max lam M := hM.trans (le_max_right _ _)
  have hnorm : ∀ᵐ z ∂volume, ‖B' z‖ ≤ max lam M := by
    filter_upwards [hB'b] with z hz
    by_cases hzQ : z ∈ Q
    · exact (hz hzQ).trans (le_max_right _ _)
    · rw [hB'0 z hzQ, norm_zero]
      exact hΛ
  have hstruct : ∀ᵐ z ∂volume,
      (∀ ξ η, inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) η =
        inner ℝ ξ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) η)) ∧
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ∧
        inner ℝ ((lam • ContinuousLinearMap.id ℝ (GKEK.Pos d)) ξ) ξ ≤ max lam M * ‖ξ‖ ^ 2) ∧
      ‖B' z‖ ≤ max lam M := by
    filter_upwards [hnorm] with z hz
    refine ⟨fun ξ η => ?_, fun ξ => ?_, hz⟩
    · simp [real_inner_smul_left, real_inner_smul_right]
    · have hsq : 0 ≤ ‖ξ‖ ^ 2 := sq_nonneg _
      refine ⟨by simp [real_inner_smul_left], ?_⟩
      have := mul_le_mul_of_nonneg_right (le_max_left lam M) hsq
      simpa [real_inner_smul_left] using this
  have hS'ess : GKEK.EssentiallyBoundedOn volume Set.univ S' := by
    rw [GKEK.EssentiallyBoundedOn, Measure.restrict_univ]
    refine memLp_top_of_bound hS'm.aestronglyMeasurable 1 ?_
    filter_upwards [hS'b] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  exact ⟨hlam, le_max_left _ _, measurable_const, hB'm, hS'm, hstruct, hS'ess⟩

/-- Replacing the drift and source by measurable representatives, extended by zero off the
cylinder, turns the cylinder equation into a weak solution of the global-coefficient class. -/
private theorem itcBridge {d : ℕ} (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hM : 0 ≤ M)
    (R : ℝ) (hR : 0 < R) (w : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hBM : ∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR w), ‖B y‖ ≤ M)
    (hS : ∀ z ∈ GKEK.kineticCylinder (d := d) R hR w, 0 ≤ S z ∧ S z ≤ 1)
    (hsol : GKEK.IsKineticCylinderLocalWeakSolution R hR w γ ε B S f) :
    ∃ (B' : ℝ × GKEK.Phase d → GKEK.Pos d) (S' : ℝ × GKEK.Phase d → ℝ),
      GKEK.Internal.Regularity.CoefficientClass (γ * ε) (max (γ * ε) M)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' ∧
      (∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1) ∧
      GKEK.IsWeakSolution (GKEK.kineticOpenCylinder (d := d) R hR w)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) B' S' f := by
  classical
  obtain ⟨G, ⟨hGrad, hint1, hint2, heq⟩, hfEss, hG2, hBEss, hSEss⟩ := hsol
  set Q := GKEK.kineticCylinder (d := d) R hR w with hQdef
  set U := GKEK.kineticOpenCylinder (d := d) R hR w with hUdef
  have hQm : MeasurableSet Q := itcCylinderMeasurable R hR w
  have hUQ : U ⊆ Q := itcOpenSubClosed R hR w
  have hBae : AEStronglyMeasurable B (volume.restrict Q) := hBEss.aestronglyMeasurable
  have hSae : AEStronglyMeasurable S (volume.restrict Q) := hSEss.aestronglyMeasurable
  set B' : ℝ × GKEK.Phase d → GKEK.Pos d := Q.indicator (hBae.mk B) with hB'def
  set S' : ℝ × GKEK.Phase d → ℝ := Q.indicator (hSae.mk S) with hS'def
  have hB'm : Measurable B' := hBae.stronglyMeasurable_mk.measurable.indicator hQm
  have hS'm : Measurable S' := hSae.stronglyMeasurable_mk.measurable.indicator hQm
  have hB'ae : B' =ᵐ[volume.restrict Q] B := by
    filter_upwards [hBae.ae_eq_mk, ae_restrict_mem hQm] with z hz hzQ
    rw [hB'def, Set.indicator_of_mem hzQ, ← hz]
  have hS'ae : S' =ᵐ[volume.restrict Q] S := by
    filter_upwards [hSae.ae_eq_mk, ae_restrict_mem hQm] with z hz hzQ
    rw [hS'def, Set.indicator_of_mem hzQ, ← hz]
  have hB'0 : ∀ z, z ∉ Q → B' z = 0 := fun z hz => Set.indicator_of_notMem hz _
  have hB'b : ∀ᵐ z ∂volume, z ∈ Q → ‖B' z‖ ≤ M := by
    refine (ae_restrict_iff' hQm).1 ?_
    filter_upwards [hBM, hB'ae] with z hz1 hz2
    rw [hz2]
    exact hz1
  have hS'b : ∀ᵐ z ∂volume, 0 ≤ S' z ∧ S' z ≤ 1 := by
    have h1 : ∀ᵐ z ∂volume, z ∈ Q → S' z = S z := (ae_restrict_iff' hQm).1 hS'ae
    filter_upwards [h1] with z hz
    by_cases hzQ : z ∈ Q
    · rw [hz hzQ]
      exact hS z hzQ
    · rw [hS'def, Set.indicator_of_notMem hzQ]
      exact ⟨le_rfl, zero_le_one⟩
  have hcoef := itcCoefficientClass (γ * ε) M (mul_pos hγ hε) Q B' S' hB'm hS'm hB'b hB'0
    hS'b hM
  refine ⟨B', S', hcoef, hS'b, ?_⟩
  have hB'U : ∀ᵐ z ∂volume.restrict U, B' z = B z :=
    ae_restrict_of_ae_restrict_of_subset hUQ hB'ae
  have hS'U : ∀ᵐ z ∂volume.restrict U, S' z = S z :=
    ae_restrict_of_ae_restrict_of_subset hUQ hS'ae
  have key : ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
      -∫ z in U, f z * GKEK.kineticTransport φ z ∂volume =
        -∫ z in U, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
            (GKEK.gradP φ z) ∂volume
          + ∫ z in U, (inner ℝ (B' z) (G z) + S' z) * φ z ∂volume := by
    intro φ hφ hsupp
    rw [heq φ hφ hsupp]
    have h1 : ∫ z in U, (inner ℝ (B' z) (G z) + S' z) * φ z ∂volume =
        ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [hB'U, hS'U] with z hz1 hz2
      rw [hz1, hz2]
    have h2 : ∫ z in U, inner ℝ (((γ * ε) • ContinuousLinearMap.id ℝ (GKEK.Pos d)) (G z))
          (GKEK.gradP φ z) ∂volume = γ * ε * ∫ z in U, inner ℝ (G z) (GKEK.gradP φ z) ∂volume := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp [real_inner_smul_left]
    rw [h1, h2]
    ring
  refine ⟨⟨G, hGrad, fun φ hφ hsupp _ => (key φ hφ hsupp).le⟩,
    ⟨G, hGrad, fun φ hφ hsupp _ => (key φ hφ hsupp).ge⟩⟩

/-- A cylinder equation gives the cylinder `H` hypothesis: the solution is essentially bounded and
the weak momentum gradient is square integrable on the finite-volume cylinder. -/
private theorem itcCylinderH {d : ℕ} (γ ε : ℝ) (r : ℝ) (hr : 0 < r) (w : ℝ × GKEK.Phase d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (hsol : GKEK.IsKineticCylinderLocalWeakSolution r hr w γ ε B S f) :
    GKEK.IsKineticCylinderH r hr w f := by
  obtain ⟨G, ⟨hGrad, -, -, -⟩, hfEss, hG2, -, -⟩ := hsol
  have hfin : volume (GKEK.kineticCylinder (d := d) r hr w) < ⊤ :=
    (GKEK.Internal.Regularity.ivlCylinderVolumeBounds r hr w).2.2
  have hQfin : IsFiniteMeasure (volume.restrict (GKEK.kineticCylinder (d := d) r hr w)) :=
    isFiniteMeasure_restrict.2 hfin.ne
  have hfTop : MemLp f ⊤ (volume.restrict (GKEK.kineticCylinder r hr w)) := hfEss
  exact ⟨G, hfTop.mono_exponent (by norm_num), hG2, hGrad⟩

/-- The coefficient class is monotone in the upper bound. -/
private theorem itcCoefficientClassMono {d : ℕ} {lam Λ Λ' : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d} {B : ℝ × GKEK.Phase d → GKEK.Pos d}
    {S : ℝ × GKEK.Phase d → ℝ} (h : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hΛ : Λ ≤ Λ') : GKEK.Internal.Regularity.CoefficientClass lam Λ' A B S := by
  obtain ⟨h0, h1, hAm, hBm, hSm, hst, hSess⟩ := h
  refine ⟨h0, h1.trans hΛ, hAm, hBm, hSm, ?_, hSess⟩
  filter_upwards [hst] with z hz
  obtain ⟨hsym, hell, hB⟩ := hz
  refine ⟨hsym, fun ξ => ⟨(hell ξ).1, (hell ξ).2.trans ?_⟩, hB.trans hΛ⟩
  exact mul_le_mul_of_nonneg_right hΛ (sq_nonneg _)


/-! ### The Hölder estimate on an open cylinder, uniform in the solution -/

/-- Uniform Hölder estimate (the strict-pair Hölder estimate used for averaging) for a continuous
cylinder solution: the exponent and constant depend only on the radii, the drift bound and the data
`γ, ε`; the estimate involves the `L²` norm of the solution on the large cylinder (bounded by `N`),
the center's momentum, and the source in `[0,1]`. -/
private theorem itcCylinderHolder {d : ℕ} (hd : 0 < d) (γ ε M : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hM : 0 ≤ M) (r R : ℝ) (hr : 0 < r) (hrR : r < R) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ (w : ℝ × GKEK.Phase d) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ) (N : ℝ),
        (∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) w),
          ‖B y‖ ≤ M) →
        (∀ z ∈ GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) w, 0 ≤ S z ∧ S z ≤ 1) →
        GKEK.IsKineticCylinderLocalWeakSolution R (lt_trans hr hrR) w γ ε B S f →
        (eLpNorm f 2 (volume.restrict
          (GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) w))).toReal ≤ N →
        ContinuousOn f (GKEK.kineticOpenCylinder (d := d) r hr w) →
        ∀ z ∈ GKEK.kineticOpenCylinder (d := d) r hr w,
          ∀ z' ∈ GKEK.kineticOpenCylinder (d := d) r hr w,
            |f z - f z'| ≤ C * (1 + ‖w.2.p‖) ^ α * (N + 1) * ‖z - z'‖ ^ α := by
  obtain ⟨α, C, hα, hC, hHold⟩ := GKEK.Internal.Regularity.averagingHolder hd (γ * ε)
    (max (max (γ * ε) M) 1) r R hr hrR
  refine ⟨α, C, hα, hC, ?_⟩
  intro w B S f N hBM hS hsol hN hfc z hz z' hz'
  have hR : 0 < R := lt_trans hr hrR
  obtain ⟨B', S', hcoef, hS'b, hweak⟩ := itcBridge γ ε M hγ hε hM R hR w B S f hBM hS hsol
  have hH := itcCylinderH γ ε R hR w B S f hsol
  have hSΛ : ∀ᵐ y ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR w),
      |S' y| ≤ max (max (γ * ε) M) 1 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hS'b] with y hy
    rw [abs_of_nonneg hy.1]
    exact hy.2.trans (le_max_right _ _)
  obtain ⟨g, hgc, hgae, hg⟩ := hHold w _ B' S' f
    (itcCoefficientClassMono hcoef (le_max_left _ _)) hweak hH hSΛ
  have hsubO : GKEK.kineticOpenCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) r hr w :=
    itcOpenSubClosed r hr w
  have hOpen := itcOpenCylinderIsOpen (d := d) r hr w
  have hgf : Set.EqOn g f (GKEK.kineticOpenCylinder (d := d) r hr w) := by
    have hae : ∀ᵐ x ∂volume.restrict (GKEK.kineticOpenCylinder (d := d) r hr w), g x = f x :=
      ae_restrict_of_ae_restrict_of_subset hsubO hgae
    exact Measure.eqOn_open_of_ae_eq hae hOpen (hgc.mono hsubO) hfc
  have hS'norm : (eLpNorm S' ⊤ (volume.restrict
      (GKEK.kineticCylinder (d := d) R hR w))).toReal ≤ 1 := by
    have hle : eLpNorm S' ⊤ (volume.restrict (GKEK.kineticCylinder (d := d) R hR w)) ≤
        ENNReal.ofReal 1 := by
      obtain ⟨_, _, _, _, hS'm, _⟩ := hcoef
      rw [eLpNorm_exponent_top hS'm.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_bound (ae_restrict_of_ae ?_)
      filter_upwards [hS'b] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      exact hy.2
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa using this
  have hbound := hg z (hsubO hz) z' (hsubO hz')
  rw [hgf hz, hgf hz'] at hbound
  refine hbound.trans ?_
  have hnonneg : 0 ≤ C * (1 + ‖w.2.p‖) ^ α := by positivity
  have hsum : (eLpNorm f 2 (volume.restrict
        (GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) w))).toReal +
      (eLpNorm S' ⊤ (volume.restrict
        (GKEK.kineticCylinder (d := d) R (lt_trans hr hrR) w))).toReal ≤ N + 1 :=
    add_le_add hN hS'norm
  have hz0 : 0 ≤ ‖z - z'‖ ^ α := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hnonneg) hz0

/-! ### Integrability and monotonicity of the finite-time occupation -/

private theorem itcIntervalIntegrable {d : ℕ} (f : ℝ → GKEK.Phase d → ℝ)
    (hmeas : ∀ x, AEMeasurable (fun t => f t x) (volume.restrict (Ioi (0 : ℝ))))
    (hrange : ∀ t > 0, ∀ x, 0 ≤ f t x ∧ f t x ≤ 1) (x : GKEK.Phase d) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => f t x) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  refine Integrable.of_bound ((hmeas x).mono_set Ioc_subset_Ioi_self).aestronglyMeasurable 1 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h := hrange t ht.1 x
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [h.1, h.2]

private theorem itcMono {d : ℕ} (f : ℝ → GKEK.Phase d → ℝ)
    (hmeas : ∀ x, AEMeasurable (fun t => f t x) (volume.restrict (Ioi (0 : ℝ))))
    (hrange : ∀ t > 0, ∀ x, 0 ≤ f t x ∧ f t x ≤ 1) (T₁ T₂ : ℝ) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂)
    (x : GKEK.Phase d) :
    GKEK.Internal.Assembly.killedTimeIntegral f T₁ x ≤
      GKEK.Internal.Assembly.killedTimeIntegral f T₂ x := by
  unfold GKEK.Internal.Assembly.killedTimeIntegral
  refine intervalIntegral.integral_mono_interval le_rfl h0 h12 ?_
    (itcIntervalIntegrable f hmeas hrange x (h0.trans h12))
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => (hrange t ht.1 x).1)

private theorem itcTimeZero {d : ℕ} (f : ℝ → GKEK.Phase d → ℝ) (x : GKEK.Phase d) :
    GKEK.Internal.Assembly.killedTimeIntegral f 0 x = 0 := by
  change (∫ t in (0 : ℝ)..(0 : ℝ), f t x) = 0
  exact intervalIntegral.integral_same

/-! ### Convergence of an increasing, locally bounded, locally equicontinuous family -/

/-- Abstract convergence step: an increasing family `u_T` that is zero at `T = 0`, locally bounded
and locally equicontinuous on the open set `Bᶜ` has a finite continuous supremum on `Bᶜ`, to which
it converges locally uniformly. -/
private theorem itcLimitFacts {X : Type*} [TopologicalSpace X] (uT : ℝ → X → ℝ) (B : Set X)
    (hB : IsClosed B) (hzero : ∀ x, uT 0 x = 0)
    (hmono : ∀ T₁ T₂, 0 ≤ T₁ → T₁ ≤ T₂ → ∀ x, uT T₁ x ≤ uT T₂ x)
    (hbound : ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C, ∀ T ≥ 0, ∀ x ∈ K, uT T x ≤ C)
    (hequi : ∀ x₀ ∉ B, ∀ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ T > 0, |uT T x - uT T x₀| < δ) :
    (∀ x ∉ B, (⨆ T : ℝ≥0, ENNReal.ofReal (uT (T : ℝ) x)) < ⊤) ∧
    ContinuousOn (fun x => (⨆ T : ℝ≥0, ENNReal.ofReal (uT (T : ℝ) x)).toReal) Bᶜ ∧
    ∀ K, IsCompact K → K ⊆ Bᶜ → ∀ δ > 0, ∃ T₀, ∀ T ≥ T₀, ∀ x ∈ K,
      |uT T x - (⨆ T : ℝ≥0, ENNReal.ofReal (uT (T : ℝ) x)).toReal| < δ := by
  classical
  set occ : X → ℝ≥0∞ := fun x => ⨆ T : ℝ≥0, ENNReal.ofReal (uT (T : ℝ) x) with hocc
  have hnn : ∀ T ≥ (0 : ℝ), ∀ x, 0 ≤ uT T x := fun T hT x => by
    rw [← hzero x]
    exact hmono 0 T le_rfl hT x
  have hfin : ∀ x ∉ B, occ x < ⊤ := by
    intro x hx
    obtain ⟨C, hC⟩ := hbound {x} isCompact_singleton (by simpa using hx)
    refine lt_of_le_of_lt (iSup_le fun T => ?_) (ENNReal.ofReal_lt_top (r := C))
    exact ENNReal.ofReal_le_ofReal (hC T T.2 x rfl)
  have hle : ∀ x ∉ B, ∀ T ≥ (0 : ℝ), uT T x ≤ (occ x).toReal := by
    intro x hx T hT
    have h1 : ENNReal.ofReal (uT T x) ≤ occ x :=
      le_iSup_of_le (⟨T, hT⟩ : ℝ≥0) (by rfl)
    have h2 := ENNReal.toReal_mono (hfin x hx).ne h1
    rwa [ENNReal.toReal_ofReal (hnn T hT x)] at h2
  have hlt : ∀ x ∉ B, ∀ δ > 0, ∃ T₀ ≥ (0 : ℝ), ∀ T ≥ T₀, (occ x).toReal - δ < uT T x := by
    intro x hx δ hδ
    by_cases hneg : (occ x).toReal - δ < 0
    · exact ⟨0, le_rfl, fun T hT => lt_of_lt_of_le hneg (hnn T hT x)⟩
    · rw [not_lt] at hneg
      have hocc' : ENNReal.ofReal (occ x).toReal = occ x := ENNReal.ofReal_toReal (hfin x hx).ne
      have hlt' : ENNReal.ofReal ((occ x).toReal - δ) < occ x :=
        lt_of_lt_of_eq (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, by linarith⟩) hocc'
      obtain ⟨T, hT⟩ := lt_iSup_iff.1 hlt'
      refine ⟨(T : ℝ), T.2, fun T' hT' => ?_⟩
      have h3 := (ENNReal.ofReal_lt_ofReal_iff'.1 hT).1
      exact lt_of_lt_of_le h3 (hmono _ _ T.2 hT' x)
  have hlimEqui : ∀ x₀ ∉ B, ∀ δ > 0, ∀ᶠ x in 𝓝 x₀, x ∉ B ∧
      |(occ x).toReal - (occ x₀).toReal| ≤ δ := by
    intro x₀ hx₀ δ hδ
    filter_upwards [hequi x₀ hx₀ δ hδ, hB.isOpen_compl.mem_nhds hx₀] with x hx hxB
    refine ⟨hxB, ?_⟩
    have key : ∀ η > 0, (occ x).toReal - (occ x₀).toReal < δ + η ∧
        (occ x₀).toReal - (occ x).toReal < δ + η := by
      intro η hη
      obtain ⟨T₁, hT₁, h₁⟩ := hlt x hxB η hη
      obtain ⟨T₂, hT₂, h₂⟩ := hlt x₀ hx₀ η hη
      set T : ℝ := max (max T₁ T₂) 1 with hT
      have hT1 : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
      have hT2 : T₂ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
      have hTpos : 0 < T := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hxT := hx T hTpos
      rw [abs_lt] at hxT
      have e1 := h₁ T hT1
      have e2 := h₂ T hT2
      have e3 := hle x hxB T hTpos.le
      have e4 := hle x₀ hx₀ T hTpos.le
      constructor <;> linarith [hxT.1, hxT.2]
    refine abs_le.2 ⟨?_, ?_⟩
    · refine le_of_forall_pos_lt_add fun η hη => ?_
      have := (key η hη).2
      linarith
    · refine le_of_forall_pos_lt_add fun η hη => ?_
      have := (key η hη).1
      linarith
  refine ⟨hfin, ?_, ?_⟩
  · intro x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hlimEqui x₀ hx₀ (δ / 2) (by linarith)] with x hx
    rw [Real.dist_eq]
    linarith [hx.2]
  · intro K hK hKB δ hδ
    have hV : ∀ c : X, ∃ V ∈ 𝓝 c, c ∈ K → ∀ x ∈ V, x ∉ B ∧
        |(occ x).toReal - (occ c).toReal| ≤ δ / 3 ∧ ∀ T > 0, |uT T x - uT T c| < δ / 3 := by
      intro c
      by_cases hc : c ∈ K
      · have hcB : c ∉ B := hKB hc
        refine ⟨_, (hlimEqui c hcB (δ / 3) (by linarith)).and
          (hequi c hcB (δ / 3) (by linarith)), fun _ x hx => ⟨hx.1.1, hx.1.2, hx.2⟩⟩
      · exact ⟨Set.univ, univ_mem, fun h => absurd h hc⟩
    choose V hVn hVprop using hV
    obtain ⟨t, htK, hcover⟩ := hK.elim_nhds_subcover V (fun c _ => hVn c)
    have hT : ∀ c : X, ∃ T₀ : ℝ, 0 ≤ T₀ ∧
        (c ∈ K → ∀ T ≥ T₀, (occ c).toReal - δ / 3 < uT T c) := by
      intro c
      by_cases hc : c ∈ K
      · obtain ⟨T₀, h0, h⟩ := hlt c (hKB hc) (δ / 3) (by linarith)
        exact ⟨T₀, h0, fun _ => h⟩
      · exact ⟨0, le_rfl, fun h => absurd h hc⟩
    choose Tc hTc0 hTc using hT
    refine ⟨1 + ∑ c ∈ t, Tc c, fun T hT x hx => ?_⟩
    have hsum : 0 ≤ ∑ c ∈ t, Tc c := Finset.sum_nonneg fun c _ => hTc0 c
    have hT1 : 1 ≤ T := by linarith
    obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.1 (hcover hx)
    have hcK := htK c hct
    obtain ⟨hxB, hlim, hloc⟩ := hVprop c hcK x hxc
    have hTcT : Tc c ≤ T := by
      have := Finset.single_le_sum (f := Tc) (fun c _ => hTc0 c) hct
      linarith
    have e1 := hTc c hcK T hTcT
    have e2 := hloc T (by linarith)
    have e3 := hle x hxB T (by linarith)
    rw [abs_lt] at e2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 e3)]
    rw [abs_le] at hlim
    linarith [e2.1, e2.2, hlim.1, hlim.2]

/-! ### Compact bounds from `uniformLocalBounds` -/

/-- Compact exterior bounds for the finite-time occupation, from `uniformLocalBounds` applied
at the auxiliary starting terminal. -/
private theorem itcCompactBound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ K, IsCompact K → K ⊆ Bᶜ → ∃ C, ∀ T ≥ (0 : ℝ), ∀ x ∈ K,
      GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T x ≤ C := by
  obtain ⟨A, hA⟩ := itcAuxTerminal U qa qb hU lam hlevel
  have h := GKEK.Internal.Assembly.uniformLocalBounds U qa qb hU γ ε hγ hε lam hlevel A B hA hB
    w hw
  dsimp only at h
  obtain ⟨ηA, ηB, -, -, -, z₀, -, -, -, -, hK⟩ := h
  intro K hK' hKB
  obtain ⟨C, -, hC⟩ := hK K hK' hKB
  exact ⟨C, hC⟩

/-! ### Geometry of the cylinders used for the equicontinuity -/

private theorem itcCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (w : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder (d := d) r hr w ⊆ GKEK.kineticCylinder (d := d) R hR w := by
  intro x hx
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  exact ⟨by linarith, h2, lt_of_lt_of_le h3 hr3, lt_of_lt_of_le h4 hrR⟩

private theorem itcDist_le_add {d : ℕ} (x y : GKEK.Phase d) :
    dist x y ≤ ‖x.q - y.q‖ + ‖x.p - y.p‖ := by
  rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, dist_eq_norm]
  change Real.sqrt (‖x.q - y.q‖ ^ 2 + ‖x.p - y.p‖ ^ 2) ≤ _
  have h1 := norm_nonneg (x.q - y.q)
  have h2 := norm_nonneg (x.p - y.p)
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- A cylinder of radius `R ≤ 1` at the sheared center over `y₀` (time offset `s ∈ [0,R²]`)
projects into a small ball around `y₀`, and its time stays in `[-R², R²]`. -/
private theorem itcCylinder_dist {d : ℕ} (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (s : ℝ)
    (hs0 : 0 ≤ s) (hsR : s ≤ R ^ 2) (y₀ : GKEK.Phase d) (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder (d := d) R hR
      (s, GKEK.Phase.mk (y₀.q + s • y₀.p) y₀.p)) :
    -R ^ 2 ≤ z.1 ∧ z.1 ≤ R ^ 2 ∧ dist z.2 y₀ ≤ R * (2 + ‖y₀.p‖) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  change s - R ^ 2 < z.1 at h1
  change z.1 ≤ s at h2
  change ‖z.2.q - (y₀.q + s • y₀.p) - (z.1 - s) • y₀.p‖ < R ^ 3 at h3
  change ‖z.2.p - y₀.p‖ < R at h4
  have hz1 : -R ^ 2 ≤ z.1 := by linarith
  have hz2 : z.1 ≤ R ^ 2 := by linarith
  have hR2 : R ^ 2 ≤ R := by nlinarith
  have hR3 : R ^ 3 ≤ R := by nlinarith [mul_pos hR hR]
  refine ⟨hz1, hz2, ?_⟩
  have hid : z.2.q - y₀.q =
      (z.2.q - (y₀.q + s • y₀.p) - (z.1 - s) • y₀.p) + z.1 • y₀.p := by module
  have hzabs : |z.1| ≤ R ^ 2 := abs_le.2 ⟨hz1, hz2⟩
  have hp0 := norm_nonneg y₀.p
  have hq : ‖z.2.q - y₀.q‖ ≤ R * (1 + ‖y₀.p‖) := by
    rw [hid]
    calc ‖(z.2.q - (y₀.q + s • y₀.p) - (z.1 - s) • y₀.p) + z.1 • y₀.p‖
        ≤ ‖z.2.q - (y₀.q + s • y₀.p) - (z.1 - s) • y₀.p‖ + ‖z.1 • y₀.p‖ := norm_add_le _ _
      _ ≤ R ^ 3 + R ^ 2 * ‖y₀.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add h3.le (mul_le_mul_of_nonneg_right hzabs hp0)
      _ ≤ R * (1 + ‖y₀.p‖) := by nlinarith
  calc dist z.2 y₀ ≤ ‖z.2.q - y₀.q‖ + ‖z.2.p - y₀.p‖ := itcDist_le_add _ _
    _ ≤ R * (2 + ‖y₀.p‖) := by nlinarith

/-! ### Local equicontinuity of the finite-time occupations -/

private theorem itcEquicontinuousAt {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) (hd : 0 < d) :
    ∀ x₀ ∉ B, ∀ δ > 0, ∀ᶠ x in 𝓝 x₀, ∀ T > (0 : ℝ),
      |GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T x -
        GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T x₀| < δ := by
  classical
  intro x₀ hx₀ δ hδ
  have hBc : IsClosed B := itcTerminal_isClosed hB
  have hClass := GKEK.Internal.Assembly.stationaryHarnackClass U qa qb hU γ ε hγ hε lam
    hlevel B hB w hw
  dsimp only at hClass
  obtain ⟨hdrift, hT⟩ := hClass
  let rf : GKEK.Phase d → GKEK.Phase d := fun x => GKEK.Phase.mk (-x.q) x.p
  have hrfrf : ∀ x, rf (rf x) = x := fun x => itcPhaseReflect x
  have hEopen : IsOpen {x : GKEK.Phase d | GKEK.Phase.mk (-x.q) x.p ∉ B} :=
    hBc.isOpen_compl.preimage itcReflectContinuous
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = rf x₀ := ⟨_, rfl⟩
  have hy₀E : y₀ ∈ {x : GKEK.Phase d | GKEK.Phase.mk (-x.q) x.p ∉ B} := by
    change rf y₀ ∉ B
    rw [hy₀, hrfrf]
    exact hx₀
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hEopen y₀ hy₀E
  have hρ₀ : 0 < ρ' / 2 := by positivity
  have hcb : Metric.closedBall y₀ (ρ' / 2) ⊆
      {x : GKEK.Phase d | GKEK.Phase.mk (-x.q) x.p ∉ B} := fun y hy => hball (by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  have hKc : IsCompact (rf '' Metric.closedBall y₀ (ρ' / 2)) :=
    (isCompact_closedBall y₀ (ρ' / 2)).image itcReflectContinuous
  have hKcB : rf '' Metric.closedBall y₀ (ρ' / 2) ⊆ Bᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    exact hcb hy
  obtain ⟨M₁, hM₁⟩ := itcCompactBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw _ hKc hKcB
  -- the radii and the sheared center
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = min 1 (ρ' / 2 / (2 + ‖y₀.p‖)) := ⟨_, rfl⟩
  have hpos2 : 0 < 2 + ‖y₀.p‖ := by positivity
  have hR0 : 0 < R := by rw [hR]; exact lt_min one_pos (by positivity)
  have hR1 : R ≤ 1 := by rw [hR]; exact min_le_left _ _
  have hRρ : R * (2 + ‖y₀.p‖) ≤ ρ' / 2 := by
    have h := min_le_right 1 (ρ' / 2 / (2 + ‖y₀.p‖))
    rw [← hR] at h
    calc R * (2 + ‖y₀.p‖) ≤ ρ' / 2 / (2 + ‖y₀.p‖) * (2 + ‖y₀.p‖) :=
          mul_le_mul_of_nonneg_right h hpos2.le
      _ = ρ' / 2 := div_mul_cancel₀ _ hpos2.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = R / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrR : r < R := by rw [hr]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r ^ 2 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsr : s < r ^ 2 := by rw [hs]; nlinarith [pow_pos hr0 2]
  have hsR : s ≤ R ^ 2 := by
    have : r ^ 2 ≤ R ^ 2 := by gcongr
    linarith
  obtain ⟨wc, hwc⟩ : ∃ wc : ℝ × GKEK.Phase d,
      wc = (s, GKEK.Phase.mk (y₀.q + s • y₀.p) y₀.p) := ⟨_, rfl⟩
  have hR' : 0 < R := hR0
  -- the cylinder lies in a compact subset of the reflected exterior
  have hKt : IsCompact (Icc (-R ^ 2) (R ^ 2) ×ˢ Metric.closedBall y₀ (ρ' / 2) :
      Set (ℝ × GKEK.Phase d)) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hQKt : GKEK.kineticCylinder (d := d) R hR0 wc ⊆
      Icc (-R ^ 2) (R ^ 2) ×ˢ Metric.closedBall y₀ (ρ' / 2) := by
    intro z hz
    rw [hwc] at hz
    obtain ⟨h1, h2, h3⟩ := itcCylinder_dist R hR0 hR1 s hs0.le hsR y₀ z hz
    exact ⟨⟨h1, h2⟩, Metric.mem_closedBall.2 (h3.trans hRρ)⟩
  have hKtE : (Icc (-R ^ 2) (R ^ 2) ×ˢ Metric.closedBall y₀ (ρ' / 2) :
      Set (ℝ × GKEK.Phase d)) ⊆ univ ×ˢ {x : GKEK.Phase d | GKEK.Phase.mk (-x.q) x.p ∉ B} :=
    fun z hz => ⟨trivial, hcb hz.2⟩
  have hQE := hQKt.trans hKtE
  obtain ⟨Md, hMd0, hMd⟩ := hdrift _ hKt hKtE
  have hBM := ae_restrict_of_ae_restrict_of_subset hQKt hMd
  obtain ⟨α, C, hα, hC, hHol⟩ := itcCylinderHolder hd γ ε Md hγ hε hMd0 r R hr0 hrR
  have hQmeas := itcCylinderMeasurable (d := d) R hR0 wc
  have hvol : volume (GKEK.kineticCylinder (d := d) R hR0 wc) < ⊤ :=
    lt_of_le_of_lt (measure_mono hQKt) hKt.measure_lt_top
  -- the uniform `L²` bound on the large cylinder
  let Nb : ℝ≥0∞ := volume (GKEK.kineticCylinder (d := d) R hR0 wc) ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
    ENNReal.ofReal M₁
  have hNb : Nb ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hvol.ne) ENNReal.ofReal_ne_top
  have hNorm : ∀ T > (0 : ℝ), (eLpNorm (fun z : ℝ × GKEK.Phase d =>
      GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T (rf z.2)) 2
      (volume.restrict (GKEK.kineticCylinder (d := d) R hR0 wc))).toReal ≤ Nb.toReal := by
    intro T hTpos
    have hmeas : AEStronglyMeasurable (fun z : ℝ × GKEK.Phase d =>
        GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T (rf z.2))
        (volume.restrict (GKEK.kineticCylinder (d := d) R hR0 wc)) :=
      ((hT T hTpos).1.mono hQE).aestronglyMeasurable hQmeas
    have hbd : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder (d := d) R hR0 wc),
        ‖GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T (rf z.2)‖ ≤ M₁ := by
      refine (ae_restrict_iff' hQmeas).2 (ae_of_all _ fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ((hT T hTpos).2.2.1 z)]
      exact hM₁ T hTpos.le _ ⟨z.2, (hQKt hz).2, rfl⟩
    have hle := eLpNorm_le_of_ae_bound (p := 2) hmeas hbd
    rw [Measure.restrict_apply_univ] at hle
    exact ENNReal.toReal_mono hNb hle
  -- the slice `{0} × phase` inside the small open cylinder
  have hsub : GKEK.kineticOpenCylinder (d := d) r hr0 wc ⊆ univ ×ˢ
      {x : GKEK.Phase d | GKEK.Phase.mk (-x.q) x.p ∉ B} := fun z hz =>
    hQE (itcCylinderMono hr0 hR0 hrR.le wc (itcOpenSubClosed r hr0 wc hz))
  have hΦ : Continuous (fun x : GKEK.Phase d => ((0 : ℝ), rf x)) :=
    continuous_const.prodMk itcReflectContinuous
  have hmem₀ : ((0 : ℝ), y₀) ∈ GKEK.kineticOpenCylinder (d := d) r hr0 wc := by
    rw [hwc]
    refine ⟨by change s - r ^ 2 < 0; linarith, by change (0 : ℝ) < s; exact hs0, ?_, ?_⟩
    · have h0 : y₀.q - (y₀.q + s • y₀.p) - (0 - s) • y₀.p = 0 := by module
      change ‖y₀.q - (y₀.q + s • y₀.p) - (0 - s) • y₀.p‖ < r ^ 3
      rw [h0, norm_zero]
      positivity
    · change ‖y₀.p - y₀.p‖ < r
      rw [sub_self, norm_zero]
      exact hr0
  set K₀ : ℝ := C * (1 + ‖wc.2.p‖) ^ α * (Nb.toReal + 1) with hK₀
  have hnb : ∀ᶠ x in 𝓝 x₀, ((0 : ℝ), rf x) ∈ GKEK.kineticOpenCylinder (d := d) r hr0 wc := by
    refine (((itcOpenCylinderIsOpen (d := d) r hr0 wc).preimage hΦ).mem_nhds ?_)
    change ((0 : ℝ), rf x₀) ∈ GKEK.kineticOpenCylinder (d := d) r hr0 wc
    rw [← hy₀]
    exact hmem₀
  have hcont : Continuous (fun x : GKEK.Phase d =>
      K₀ * ‖((0 : ℝ), rf x) - ((0 : ℝ), y₀)‖ ^ α) :=
    continuous_const.mul ((continuous_norm.comp (hΦ.sub continuous_const)).rpow_const
      (fun _ => Or.inr hα.le))
  have hval : K₀ * ‖((0 : ℝ), rf x₀) - ((0 : ℝ), y₀)‖ ^ α < δ := by
    rw [← hy₀, sub_self, norm_zero, Real.zero_rpow hα.ne', mul_zero]
    exact hδ
  have hsmall := (hcont.tendsto x₀).eventually (gt_mem_nhds hval)
  filter_upwards [hnb, hsmall] with x hx1 hx2 T hTpos
  obtain ⟨hfc, -, -, hS, hsol⟩ := hT T hTpos
  have hbound := hHol wc _ (fun z => 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T
      (GKEK.Phase.mk (-z.2.q) z.2.p)) _ Nb.toReal hBM
    (fun z _ => ⟨(hS z).1, (hS z).2⟩) (hsol R hR0 wc hQE) (hNorm T hTpos)
    (hfc.mono hsub) _ hx1 _ hmem₀
  have e1 : GKEK.Phase.mk (-(rf x).q) (rf x).p = x := hrfrf x
  change |GKEK.Internal.Assembly.killedTimeIntegral
      (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
        (GKEK.Phase.mk (-(rf x).q) (rf x).p) -
      GKEK.Internal.Assembly.killedTimeIntegral
        (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T
        (GKEK.Phase.mk (-y₀.q) y₀.p)| ≤ _ at hbound
  have e2' : GKEK.Phase.mk (-y₀.q) y₀.p = x₀ := by rw [hy₀]; exact hrfrf x₀
  rw [e1, e2'] at hbound
  exact lt_of_le_of_lt hbound hx2

/-- The infinite time continuity step in the proof of Proposition (lem:ek-averaging). For fixed
noise `ε > 0`, the finite-time occupations `u_T = ∫₀ᵀ w_ε` of the canonical selected killed
evolution are nondecreasing in `T`; the extended infinite-time occupation is finite on `Bᶜ`; its
real part `u_∞` is continuous on `Bᶜ`; and `u_T → u_∞` uniformly on every compact subset of `Bᶜ`. -/
theorem infiniteTimeContinuity {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
    let uT := fun T => GKEK.Internal.Assembly.killedTimeIntegral wε T
    let uInf := fun x => (GKEK.Internal.Assembly.infiniteTimeOccupation wε x).toReal
    (∀ T₁ T₂, 0 ≤ T₁ → T₁ ≤ T₂ → ∀ x, uT T₁ x ≤ uT T₂ x) ∧
    (∀ x ∉ B, GKEK.Internal.Assembly.infiniteTimeOccupation wε x < ⊤) ∧
    ContinuousOn uInf Bᶜ ∧
    ∀ K, IsCompact K → K ⊆ Bᶜ → ∀ δ, 0 < δ → ∃ T₀, ∀ T, T₀ ≤ T → ∀ x ∈ K,
      |uT T x - uInf x| < δ := by
  classical
  dsimp only
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact hU.ne (Subsingleton.elim _ _)
  have hrange := itcRange U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  have hmeas := itcSurvivalAEMeasurable U γ ε B w hw (fun T hT x => (hrange T hT x).1)
  have hmono : ∀ T₁ T₂, 0 ≤ T₁ → T₁ ≤ T₂ → ∀ x,
      GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T₁ x ≤
        GKEK.Internal.Assembly.killedTimeIntegral
          (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T₂ x :=
    fun T₁ T₂ h0 h12 x => itcMono _ hmeas hrange T₁ T₂ h0 h12 x
  obtain ⟨hfin, hcont, hconv⟩ := itcLimitFacts
    (fun T x => GKEK.Internal.Assembly.killedTimeIntegral
      (GKEK.Internal.Assembly.selectedKilledEvolution w ε) T x) B (itcTerminal_isClosed hB)
    (fun x => itcTimeZero _ x) hmono
    (itcCompactBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw)
    (itcEquicontinuousAt U qa qb hU γ ε hγ hε lam hlevel B hB w hw hd)
  exact ⟨hmono, hfin, hcont, hconv⟩

end GKEK.Internal.Assembly

end
