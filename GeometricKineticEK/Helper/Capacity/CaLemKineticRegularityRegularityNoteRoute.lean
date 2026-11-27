/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNotePointwiseSection
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNoteContraction
public import GeometricKineticEK.Helper.Capacity.CaEqPdeBoundaryParabolic
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamilyIdentification
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNotePastFraction
public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityNoteUpperTransfer
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic

/-! # Recentered boundary regularity route

The export on the regularity note route step in the proof of Lemma (ca:lem:kinetic-regularity)
follows the recentered proof, and its section transfer. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Capacity

private theorem kineticRegularityNoteRouteTerminals {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (qa qb : GKEK.Pos d) (θA θB rA rB : ℝ)
    (hθA : 0 < θA) (hθB : 0 < θB) (hrA : 0 < rA) (hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hA : A.1 = GKEK.tiltedEllipsoid qa θA rA)
    (hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (hAB : Disjoint A.1 B.1) :
    ∃ lam : ℝ, GKEK.IsTerminal U lam qa A.1 ∧ GKEK.IsTerminal U lam qb B.1 ∧ qa ≠ qb := by
  have hAcompact : IsCompact A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAeq⟩
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hBcompact : IsCompact B.1 := by
    rcases B.2 with ⟨Ω, hΩ, hBeq⟩
    rw [hBeq]
    exact hΩ.1.isCompact_closure
  have hKcompact : IsCompact (A.1 ∪ B.1) := hAcompact.union hBcompact
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  obtain ⟨C, hC⟩ := hKcompact.bddAbove_image hham.continuousOn
  let lam : ℝ := max C 0 + 1
  have hlam : C ≤ lam := by dsimp [lam]; linarith [le_max_left C 0]
  have hApre : IsPreconnected A.1 := by
    rcases A.2 with ⟨Ω, hΩ, hAeq⟩
    have hEll : GKEK.tiltedEllipsoid qa θA rA = closure Ω := hA.symm.trans hAeq
    rw [hA, hEll]
    exact hΩ.2.1.isPreconnected.closure
  have hBpre : IsPreconnected B.1 := by
    rcases B.2 with ⟨Ω, hΩ, hBeq⟩
    have hEll : GKEK.tiltedEllipsoid qb θB rB = closure Ω := hB.symm.trans hBeq
    rw [hB, hEll]
    exact hΩ.2.1.isPreconnected.closure
  have hqaA : GKEK.Phase.mk qa 0 ∈ A.1 := by
    rw [hA]
    change ‖qa - qa‖ ^ 2 + ‖(0 : GKEK.Pos d) + θA • (qa - qa)‖ ^ 2 ≤ rA ^ 2
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, smul_zero, add_zero]
    positivity
  have hqbB : GKEK.Phase.mk qb 0 ∈ B.1 := by
    rw [hB]
    change ‖qb - qb‖ ^ 2 + ‖(0 : GKEK.Pos d) + θB • (qb - qb)‖ ^ 2 ≤ rB ^ 2
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, smul_zero, add_zero]
    positivity
  have hAsub : A.1 ⊆ {x | GKEK.ham U x ≤ lam} := by
    intro x hx
    have hxK : x ∈ A.1 ∪ B.1 := Or.inl hx
    exact le_trans (hC ⟨x, hxK, rfl⟩) hlam
  have hBsub : B.1 ⊆ {x | GKEK.ham U x ≤ lam} := by
    intro x hx
    have hxK : x ∈ A.1 ∪ B.1 := Or.inr hx
    exact le_trans (hC ⟨x, hxK, rfl⟩) hlam
  have hAt : GKEK.IsTerminal U lam qa A.1 := by
    refine ⟨⟨θA, rA, hθA, hrA, hA⟩, ?_⟩
    change A.1 ⊆ connectedComponentIn {x | GKEK.ham U x ≤ lam} (GKEK.Phase.mk qa 0)
    exact hApre.subset_connectedComponentIn hqaA hAsub
  have hBt : GKEK.IsTerminal U lam qb B.1 := by
    refine ⟨⟨θB, rB, hθB, hrB, hB⟩, ?_⟩
    change B.1 ⊆ connectedComponentIn {x | GKEK.ham U x ≤ lam} (GKEK.Phase.mk qb 0)
    exact hBpre.subset_connectedComponentIn hqbB hBsub
  have hqab : qa ≠ qb := by
    intro h
    apply (Set.disjoint_left.mp hAB) hqaA
    simpa [h] using hqbB
  exact ⟨lam, hAt, hBt, hqab⟩

private theorem kineticRegularityNoteRouteNeighborhood {d : ℕ}
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (D : Set (GKEK.Phase d))
    (hD : D = A.1 ∨ D = B.1) (z : GKEK.Phase d) (hz : z ∈ frontier D) :
    ∃ V : Set (GKEK.Phase d), ∃ R : ℝ, ∃ hR : 0 < R,
      IsOpen V ∧ Bornology.IsBounded V ∧ z ∈ V ∧
      (D = A.1 → Disjoint V B.1) ∧ (D = B.1 → Disjoint V A.1) ∧
      R ≤ 1 ∧
      ∀ w ∈ GKEK.kineticCylinder R hR
        (0, GKEK.Phase.mk (-z.q) z.p),
        GKEK.Phase.mk (-w.2.q) w.2.p ∈ V := by
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBeq⟩
    rw [hBeq]
    exact isClosed_closure
  have hzD : z ∈ D := by
    have hzcl : z ∈ closure D := frontier_subset_closure hz
    rcases hD with hDA | hDB
    · simpa [hDA, hAclosed.closure_eq] using hzcl
    · simpa [hDB, hBclosed.closure_eq] using hzcl
  have hzF : z ∈ (if D = A.1 then B.1 else A.1)ᶜ := by
    by_cases hDA : D = A.1
    · change z ∉ (if D = A.1 then B.1 else A.1)
      simp only [hDA, ↓reduceIte]
      intro hzB
      have hzA : z ∈ A.1 := by simpa [hDA] using hzD
      exact (Set.disjoint_left.mp hAB) hzA hzB
    · change z ∉ (if D = A.1 then B.1 else A.1)
      simp only [hDA, ↓reduceIte]
      intro hzA
      have hDB : D = B.1 := by
        rcases hD with h | h
        · exact (hDA h).elim
        · exact h
      have hzB : z ∈ B.1 := by simpa [hDB] using hzD
      exact (Set.disjoint_left.mp hAB) hzA hzB
  have hFclosed : IsClosed (if D = A.1 then B.1 else A.1) := by
    split_ifs <;> assumption
  have hFopen : IsOpen ((if D = A.1 then B.1 else A.1)ᶜ) := hFclosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hFopen z hzF
  let ρ : ℝ := min (δ / 2) 1
  let R : ℝ := min (1 / 2) (ρ / (4 * (‖z.p‖ + 2)))
  let V : Set (GKEK.Phase d) := Metric.ball z ρ
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hRle : R ≤ 1 := by
    dsimp [R]
    exact (min_le_left _ _).trans (by norm_num)
  have hRρ : R * (‖z.p‖ + 2) ≤ ρ / 4 := by
    dsimp [R]
    have hp : 0 ≤ ‖z.p‖ + 2 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans_eq <| by
      field_simp
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVbounded : Bornology.IsBounded V := Metric.isBounded_ball
  have hzV : z ∈ V := Metric.mem_ball_self hρ
  have hVsub : V ⊆ (if D = A.1 then B.1 else A.1)ᶜ := by
    intro x hx
    apply hball
    have hxδ : dist x z < δ := by
      have hxρ : dist x z < ρ := by simpa [V, Metric.mem_ball, dist_comm] using hx
      dsimp [ρ] at hxρ
      calc
        dist x z < min (δ / 2) 1 := hxρ
        _ ≤ δ / 2 := min_le_left _ _
        _ < δ := by linarith
    simpa [dist_comm] using hxδ
  have hVA : D = A.1 → Disjoint V B.1 := by
    intro hDA
    apply Set.disjoint_left.mpr
    intro x hxV hxB
    have hxF : x ∉ B.1 := by simpa [hDA] using hVsub hxV
    exact hxF hxB
  have hVB : D = B.1 → Disjoint V A.1 := by
    intro hDB
    apply Set.disjoint_left.mpr
    intro x hxV hxA
    have hxF := hVsub hxV
    by_cases hDA : D = A.1
    · have hABeq : A.1 = B.1 := hDA.symm.trans hDB
      have hxB : x ∈ B.1 := hABeq ▸ hxA
      have hxF' : x ∉ B.1 := by simpa [hDA] using hxF
      exact hxF' hxB
    · have hxF' : x ∉ A.1 := by simpa [hDA] using hxF
      exact hxF' hxA
  refine ⟨V, R, hR, hVopen, hVbounded, hzV, hVA, hVB, hRle, ?_⟩
  intro w hw
  have htime : |w.1| < R ^ 2 := by
    have ht₁ : -R ^ 2 < w.1 := by simpa using hw.1
    have ht₂ : w.1 ≤ 0 := hw.2.1
    exact abs_lt.mpr ⟨ht₁, lt_of_le_of_lt ht₂ (by positivity)⟩
  have hqbound : ‖-w.2.q - z.q‖ < R ^ 3 + R ^ 2 * ‖z.p‖ := by
    have hq := hw.2.2.1
    have hq' : ‖w.2.q + z.q - w.1 • z.p‖ < R ^ 3 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hq
    have hqeq : -w.2.q - z.q =
        -(w.2.q + z.q - w.1 • z.p) - w.1 • z.p := by module
    rw [hqeq]
    calc
      ‖-(w.2.q + z.q - w.1 • z.p) - w.1 • z.p‖ ≤
          ‖-(w.2.q + z.q - w.1 • z.p)‖ + ‖w.1 • z.p‖ := norm_sub_le _ _
      _ = ‖w.2.q + z.q - w.1 • z.p‖ + ‖w.1 • z.p‖ := by rw [norm_neg]
      _ < R ^ 3 + R ^ 2 * ‖z.p‖ := by
        have hsmul : ‖w.1 • z.p‖ = |w.1| * ‖z.p‖ := norm_smul _ _
        rw [hsmul]
        have hpbound := mul_le_mul_of_nonneg_right htime.le (norm_nonneg z.p)
        linarith [hq', hpbound]
  have hpbound : ‖w.2.p - z.p‖ < R := hw.2.2.2
  have hPhase := kineticRegularityNoteContractionPhaseNormBound
    (q := -w.2.q - z.q) (p := w.2.p - z.p)
  have hphaseEq : GKEK.Phase.mk (-w.2.q - z.q) (w.2.p - z.p) =
      GKEK.Phase.mk (-w.2.q) w.2.p - z := by
    apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hdist : dist (GKEK.Phase.mk (-w.2.q) w.2.p) z < ρ := by
    rw [dist_eq_norm, ← hphaseEq]
    calc
      ‖GKEK.Phase.mk (-w.2.q - z.q) (w.2.p - z.p)‖ ≤
          ‖-w.2.q - z.q‖ + ‖w.2.p - z.p‖ := hPhase
      _ < R ^ 3 + R ^ 2 * ‖z.p‖ + R := add_lt_add hqbound hpbound
      _ ≤ ρ / 4 := by
        have hRcube : R ^ 3 ≤ R := by nlinarith [hRle, hR]
        have hR2 : R ^ 2 ≤ R := by nlinarith [hRle, hR]
        have hRmomentum : R ^ 2 * ‖z.p‖ ≤ R * ‖z.p‖ :=
          mul_le_mul_of_nonneg_right hR2 (norm_nonneg _)
        nlinarith [hRρ, hRcube, hRmomentum]
      _ < ρ := by nlinarith [hρ]
  exact Metric.mem_ball.mpr (by simpa [V, Metric.mem_ball, dist_comm] using hdist)

private theorem kineticRegularityNoteRouteCylinderMono {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticCylinder R (lt_of_lt_of_le hr hR) (0, (0 : GKEK.Phase d)) := by
  intro w hw
  have hw' : -r ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < r ^ 3 ∧ ‖w.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
  have hw'' : -R ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < R ^ 3 ∧ ‖w.2.p‖ < R :=
    ⟨by nlinarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hR⟩
  simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using hw''

private theorem kineticRegularityNoteRouteOpenCylinderIsOpen {d : ℕ} (r : ℝ) (hr : 0 < r) :
    IsOpen (GKEK.kineticOpenCylinder (d := d) r hr (0, (0 : GKEK.Phase d))) := by
  have hq : Continuous fun w : ℝ × GKEK.Phase d => w.2.q := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hset : GKEK.kineticOpenCylinder (d := d) r hr (0, (0 : GKEK.Phase d)) =
      {w | -r ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < r ^ 3 ∧ ‖w.2.p‖ < r} := by
    ext w
    simp [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p]
  rw [hset]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp) continuous_const)))

private theorem kineticRegularityNoteRouteOpenCylinderMono {d : ℕ} :
    GKEK.kineticOpenCylinder (d := d) 2 (by norm_num) (0, (0 : GKEK.Phase d)) ⊆
      GKEK.kineticOpenCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d)) := by
  intro w hw
  have hw' : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 2 := by
    simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have ht' : -(4 : ℝ) ^ 2 < w.1 := by linarith
  have hq' : ‖w.2.q‖ < (4 : ℝ) ^ 3 := lt_of_lt_of_le hq (by norm_num)
  have hp' : ‖w.2.p‖ < 4 := lt_of_lt_of_le hp (by norm_num)
  simpa [GKEK.kineticOpenCylinder, GKEK.Phase.q, GKEK.Phase.p] using
    (show -(4 : ℝ) ^ 2 < w.1 ∧ w.1 < 0 ∧ ‖w.2.q‖ < (4 : ℝ) ^ 3 ∧ ‖w.2.p‖ < 4 from
      ⟨ht', htop, hq', hp'⟩)

private theorem kineticRegularityNoteRouteWeakGradientRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {f : ℝ × GKEK.Phase d → ℝ} {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn V f G := by
  refine ⟨hV, hG.2.1.mono_measure (Measure.restrict_mono_set volume hVU), ?_, ?_, ?_⟩
  · intro K hK hKV
    exact hG.2.2.1 K hK (hKV.trans hVU)
  · intro K hK hKV
    exact hG.2.2.2.1 K hK (hKV.trans hVU)
  · intro φ hφ hφV i
    have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
    have hleft : Function.support
        (fun w => f w * GKEK.spacetimeMomentumPartial φ i w) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro w hw
      have hnotφ : w ∉ tsupport φ := fun hs => hw (hφV hs)
      have hgradzero : GKEK.gradP φ w = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hnotφ (htest.2.2 hs)
      have hzero : GKEK.spacetimeMomentumPartial φ i w = 0 := by
        have hcoord : GKEK.gradP φ w i = GKEK.spacetimeMomentumPartial φ i w := by
          unfold GKEK.gradP GKEK.spacetimeMomentumPartial
          calc
            (gradient (fun p : GKEK.Pos d => φ (w.1, GKEK.Phase.mk w.2.q p)) w.2.p) i =
                inner ℝ (gradient (fun p : GKEK.Pos d =>
                  φ (w.1, GKEK.Phase.mk w.2.q p)) w.2.p) (EuclideanSpace.single i 1) := by
                    rw [EuclideanSpace.inner_single_right]
                    simp
            _ = fderiv ℝ (fun p : GKEK.Pos d => φ (w.1, GKEK.Phase.mk w.2.q p))
                w.2.p (EuclideanSpace.single i 1) := inner_gradient_left
        rw [← hcoord, hgradzero]
        simp
      simp [hzero]
    have hright : Function.support (fun w => G w i * φ w) ⊆ V := by
      apply Function.support_subset_iff'.2
      intro w hw
      have hzero : φ w = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hs
        exact hw (hφV hs)
      simp [hzero]
    have hleftEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) hG.1.measurableSet hVU (fun w hw => by
        have hnot : w ∉ V := hw.2
        have hzero : f w * GKEK.spacetimeMomentumPartial φ i w = 0 := by
          by_contra hn
          exact hnot (hleft (Function.mem_support.mpr hn))
        exact hzero)
    have hrightEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) hG.1.measurableSet hVU (fun w hw => by
        have hnot : w ∉ V := hw.2
        have hzero : G w i * φ w = 0 := by
          by_contra hn
          exact hnot (hright (Function.mem_support.mpr hn))
        exact hzero)
    calc
      ∫ w in V, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume =
          ∫ w in U, f w * GKEK.spacetimeMomentumPartial φ i w ∂volume := hleftEq.symm
      _ = -∫ w in U, G w i * φ w ∂volume := hG.2.2.2.2 φ hφ (hφV.trans hVU) i
      _ = -∫ w in V, G w i * φ w ∂volume := by rw [hrightEq]

private theorem kineticRegularityNoteRouteWeakSubsolutionRestrict {d : ℕ}
    {U V : Set (ℝ × GKEK.Phase d)} (hVU : V ⊆ U) (hV : IsOpen V)
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hsub : GKEK.WeakSubsolutionWithGradient U A B S f G) :
    GKEK.WeakSubsolutionWithGradient V A B S f G := by
  rcases hsub with ⟨hG, hineq⟩
  refine ⟨kineticRegularityNoteRouteWeakGradientRestrict hVU hV hG, ?_⟩
  intro φ hφ hφV hφnonneg
  have htest := GKEK.Internal.Regularity.kinetic_test_derivative_supports hφ.1
  have htransport : Function.support
      (fun w => f w * GKEK.kineticTransport φ w) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : GKEK.kineticTransport φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV (htest.1.2 hs))
    simp [hzero]
  have hdiffusion : Function.support
      (fun w => inner ℝ (A w (G w)) (GKEK.gradP φ w)) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : GKEK.gradP φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV (htest.2.2 hs))
    simp [hzero]
  have hsource : Function.support
      (fun w => (inner ℝ (B w) (G w) + S w) * φ w) ⊆ V := by
    apply Function.support_subset_iff'.2
    intro w hw
    have hzero : φ w = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hw (hφV hs)
    simp [hzero]
  have htransportEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : f w * GKEK.kineticTransport φ w = 0 := by
        by_contra hn
        exact hnot (htransport (Function.mem_support.mpr hn))
      exact hzero)
  have hdiffusionEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : inner ℝ (A w (G w)) (GKEK.gradP φ w) = 0 := by
        by_contra hn
        exact hnot (hdiffusion (Function.mem_support.mpr hn))
      exact hzero)
  have hsourceEq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (μ := volume) hG.1.measurableSet hVU (fun w hw => by
      have hnot : w ∉ V := hw.2
      have hzero : (inner ℝ (B w) (G w) + S w) * φ w = 0 := by
        by_contra hn
        exact hnot (hsource (Function.mem_support.mpr hn))
      exact hzero)
  have hineq' := hineq φ hφ (hφV.trans hVU) hφnonneg
  rw [← htransportEq, ← hdiffusionEq, ← hsourceEq]
  exact hineq'

private theorem kineticRegularityNoteRouteSubsolutionRestrict {d : ℕ}
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (u : ℝ × GKEK.Phase d → ℝ)
    (h : GKEK.IsKineticCylinderUpperBoundSubsolution 4 (by norm_num)
      (0, (0 : GKEK.Phase d)) γ ε B u) :
    GKEK.IsKineticCylinderUpperBoundSubsolution 2 (by norm_num)
      (0, (0 : GKEK.Phase d)) γ ε B u := by
  obtain ⟨hnn, G, hweak, huBound, hGMem, hBbound, htrunc⟩ := h
  let Q2 := GKEK.kineticCylinder (d := d) 2 (by norm_num) (0, (0 : GKEK.Phase d))
  let Q4 := GKEK.kineticCylinder (d := d) 4 (by norm_num) (0, (0 : GKEK.Phase d))
  have hQ24 : Q2 ⊆ Q4 := by
    exact kineticRegularityNoteRouteCylinderMono (by norm_num) (by norm_num)
  have hmono := Measure.restrict_mono_set (volume : Measure (ℝ × GKEK.Phase d)) hQ24
  have hU24 := kineticRegularityNoteRouteOpenCylinderMono (d := d)
  have hU2open := kineticRegularityNoteRouteOpenCylinderIsOpen (d := d) 2 (by norm_num)
  refine ⟨ae_restrict_of_ae_restrict_of_subset hQ24 hnn,
    G, kineticRegularityNoteRouteWeakSubsolutionRestrict hU24 hU2open hweak,
    ?_, hGMem.mono_measure hmono, hBbound.mono_measure hmono, ?_⟩
  · exact huBound.mono_measure hmono
  · intro C hC
    obtain ⟨GC, hGC, hGCMem⟩ := htrunc C hC
    exact ⟨GC, kineticRegularityNoteRouteWeakSubsolutionRestrict hU24 hU2open hGC,
      hGCMem.mono_measure hmono⟩

private theorem kineticRegularityNoteRouteCylinderMonoAt {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  intro w hw
  have hw' : z₀.1 - r ^ 2 < w.1 ∧ w.1 ≤ z₀.1 ∧
      ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖w.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticCylinder] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have hr3 : r ^ 3 ≤ R ^ 3 := by nlinarith
  simpa [GKEK.kineticCylinder] using
    (show z₀.1 - R ^ 2 < w.1 ∧ w.1 ≤ z₀.1 ∧
      ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖w.2.p - z₀.2.p‖ < R from
        ⟨by linarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hrR⟩)

private theorem kineticRegularityNoteRouteOpenCylinderMonoAt {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticOpenCylinder R hR z₀ := by
  intro w hw
  have hw' : z₀.1 - r ^ 2 < w.1 ∧ w.1 < z₀.1 ∧
      ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
      ‖w.2.p - z₀.2.p‖ < r := by
    simpa [GKEK.kineticOpenCylinder] using hw
  rcases hw' with ⟨ht, htop, hq, hp⟩
  have hr2 : r ^ 2 ≤ R ^ 2 := by nlinarith
  have hr3 : r ^ 3 ≤ R ^ 3 := by nlinarith
  simpa [GKEK.kineticOpenCylinder] using
    (show z₀.1 - R ^ 2 < w.1 ∧ w.1 < z₀.1 ∧
      ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < R ^ 3 ∧
      ‖w.2.p - z₀.2.p‖ < R from
        ⟨by linarith, htop, lt_of_lt_of_le hq hr3, lt_of_lt_of_le hp hrR⟩)

private theorem kineticRegularityNoteRouteOpenCylinderIsOpenAt {d : ℕ} (r : ℝ)
    (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have hq : Continuous fun w : ℝ × GKEK.Phase d =>
      w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p := by fun_prop [GKEK.Phase.q]
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p - z₀.2.p := by
    fun_prop [GKEK.Phase.p]
  have hset : GKEK.kineticOpenCylinder (d := d) r hr z₀ =
      {w | z₀.1 - r ^ 2 < w.1 ∧ w.1 < z₀.1 ∧
        ‖w.2.q - z₀.2.q - (w.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
        ‖w.2.p - z₀.2.p‖ < r} := by
    ext w
    simp [GKEK.kineticOpenCylinder]
  rw [hset]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp) continuous_const)))

private theorem kineticRegularityNoteRouteSubsolutionRestrictAt {d : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (z₀ : ℝ × GKEK.Phase d)
    (γ ε : ℝ) (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (u : ℝ × GKEK.Phase d → ℝ)
    (h : GKEK.IsKineticCylinderUpperBoundSubsolution R hR z₀ γ ε B u) :
    GKEK.IsKineticCylinderUpperBoundSubsolution r hr z₀ γ ε B u := by
  obtain ⟨hnn, G, hweak, huBound, hGMem, hBbound, htrunc⟩ := h
  let Qr := GKEK.kineticCylinder r hr z₀
  let QR := GKEK.kineticCylinder R hR z₀
  have hQrR : Qr ⊆ QR := kineticRegularityNoteRouteCylinderMonoAt hr hR hrR z₀
  have hmono := Measure.restrict_mono_set (volume : Measure (ℝ × GKEK.Phase d)) hQrR
  have hUrR := kineticRegularityNoteRouteOpenCylinderMonoAt hr hR hrR z₀
  have hUropen := kineticRegularityNoteRouteOpenCylinderIsOpenAt r hr z₀
  refine ⟨ae_restrict_of_ae_restrict_of_subset hQrR hnn, G,
    kineticRegularityNoteRouteWeakSubsolutionRestrict hUrR hUropen hweak,
    huBound.mono_measure hmono, hGMem.mono_measure hmono, hBbound.mono_measure hmono,
    ?_⟩
  intro C hC
  obtain ⟨GC, hGC, hGCMem⟩ := htrunc C hC
  exact ⟨GC, kineticRegularityNoteRouteWeakSubsolutionRestrict hUrR hUropen hGC,
    hGCMem.mono_measure hmono⟩

private theorem kineticRegularityNoteRouteTransferGradient {d : ℕ}
    (hk₁ hk₂ : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ)
    (heq : ∀ k x, hk₁ k x = hk₂ k x)
    (μ : Measure (GKEK.Phase d))
    (hgrad : ∀ k, ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ (hk₂ k) G ∧
      MemLp G (2 : ℝ≥0∞) μ) :
    ∀ k, ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ (hk₁ k) G ∧
      MemLp G (2 : ℝ≥0∞) μ := by
  intro k
  obtain ⟨G, hG, hGmem⟩ := hgrad k
  refine ⟨G, ?_, hGmem⟩
  have hfunctions : hk₁ k = hk₂ k := funext (heq k)
  rw [hfunctions]
  exact hG

private instance kineticRegularityNoteRoutePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance kineticRegularityNoteRoutePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance kineticRegularityNoteRouteTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance kineticRegularityNoteRouteTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem kineticRegularityNoteRoutePhaseExt {d : ℕ} {x y : GKEK.Phase d}
    (hq : x.q = y.q) (hp : x.p = y.p) : x = y := by
  have hx : x = GKEK.Phase.mk x.q x.p := rfl
  have hy : y = GKEK.Phase.mk y.q y.p := rfl
  rw [hx, hy, hq, hp]

@[simp] private theorem kineticRegularityNoteRouteMkAdd {d : ℕ}
    (q p q' p' : GKEK.Pos d) :
    GKEK.Phase.mk q p + GKEK.Phase.mk q' p' = GKEK.Phase.mk (q + q') (p + p') := rfl

@[simp] private theorem kineticRegularityNoteRouteMkQ {d : ℕ}
    (q p : GKEK.Pos d) : (GKEK.Phase.mk q p).q = q := rfl

@[simp] private theorem kineticRegularityNoteRouteMkP {d : ℕ}
    (q p : GKEK.Pos d) : (GKEK.Phase.mk q p).p = p := rfl

@[simp] private theorem kineticRegularityNoteRouteMkSmul {d : ℕ}
    (c : ℝ) (q p : GKEK.Pos d) :
    c • GKEK.Phase.mk q p = GKEK.Phase.mk (c • q) (c • p) := rfl

@[simp] private theorem kineticRegularityNoteRouteAddQ {d : ℕ}
    (x y : GKEK.Phase d) : (x + y).q = x.q + y.q := rfl

@[simp] private theorem kineticRegularityNoteRouteAddP {d : ℕ}
    (x y : GKEK.Phase d) : (x + y).p = x.p + y.p := rfl

@[simp] private theorem kineticRegularityNoteRouteSmulQ {d : ℕ}
    (c : ℝ) (x : GKEK.Phase d) : (c • x).q = c • x.q := rfl

@[simp] private theorem kineticRegularityNoteRouteSmulP {d : ℕ}
    (c : ℝ) (x : GKEK.Phase d) : (c • x).p = c • x.p := rfl

@[simp] private theorem kineticRegularityNoteRouteZeroQ {d : ℕ} :
    (0 : GKEK.Phase d).q = 0 := rfl

@[simp] private theorem kineticRegularityNoteRouteZeroP {d : ℕ} :
    (0 : GKEK.Phase d).p = 0 := rfl

private def kineticRegularityNoteRouteLinFun {d : ℕ} (ell : ℝ)
    (b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (ell ^ 2 * w.1,
    GKEK.Phase.mk ((ell ^ 2 * w.1) • b + ell ^ 3 • w.2.q) (ell • w.2.p))

private noncomputable def kineticRegularityNoteRouteLinInv {d : ℕ} (ell : ℝ)
    (b : GKEK.Pos d) (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (ell⁻¹ ^ 2 * z.1,
    GKEK.Phase.mk (ell⁻¹ ^ 3 • (z.2.q - z.1 • b)) (ell⁻¹ • z.2.p))

private noncomputable def kineticRegularityNoteRouteLinEquiv {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (b : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃ₗ[ℝ] (ℝ × GKEK.Phase d) where
  toFun := kineticRegularityNoteRouteLinFun ell b
  map_add' w w' := by
    refine Prod.ext ?_ (kineticRegularityNoteRoutePhaseExt ?_ ?_)
    · simp [kineticRegularityNoteRouteLinFun]; ring
    · simp [kineticRegularityNoteRouteLinFun]; module
    · simp [kineticRegularityNoteRouteLinFun]
  map_smul' c w := by
    refine Prod.ext ?_ (kineticRegularityNoteRoutePhaseExt ?_ ?_)
    · simp [kineticRegularityNoteRouteLinFun]; ring
    · simp [kineticRegularityNoteRouteLinFun]; module
    · simp [kineticRegularityNoteRouteLinFun]; module
  invFun := kineticRegularityNoteRouteLinInv ell b
  left_inv w := by
    have hne : ell ≠ 0 := hell.ne'
    refine Prod.ext ?_ (kineticRegularityNoteRoutePhaseExt ?_ ?_)
    · change ell⁻¹ ^ 2 * (ell ^ 2 * w.1) = w.1
      field_simp
    · change ell⁻¹ ^ 3 • (((ell ^ 2 * w.1) • b + ell ^ 3 • w.2.q) -
        (ell ^ 2 * w.1) • b) = w.2.q
      rw [add_sub_cancel_left, smul_smul]
      have h : ell⁻¹ ^ 3 * ell ^ 3 = 1 := by field_simp
      rw [h, one_smul]
    · change ell⁻¹ • (ell • w.2.p) = w.2.p
      rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  right_inv z := by
    have hne : ell ≠ 0 := hell.ne'
    refine Prod.ext ?_ (kineticRegularityNoteRoutePhaseExt ?_ ?_)
    · change ell ^ 2 * (ell⁻¹ ^ 2 * z.1) = z.1
      field_simp
    · change ((ell ^ 2 * (ell⁻¹ ^ 2 * z.1)) • b +
        ell ^ 3 • (ell⁻¹ ^ 3 • (z.2.q - z.1 • b))) = z.2.q
      have h2 : ell ^ 2 * (ell⁻¹ ^ 2 * z.1) = z.1 := by field_simp
      have h3 : ell ^ 3 * ell⁻¹ ^ 3 = 1 := by field_simp
      rw [h2, smul_smul, h3, one_smul]
      abel
    · change ell • (ell⁻¹ • z.2.p) = z.2.p
      rw [smul_smul, mul_inv_cancel₀ hne, one_smul]

private noncomputable def kineticRegularityNoteRoutePhi {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
  ((kineticRegularityNoteRouteLinEquiv hell b).toContinuousLinearEquiv).toHomeomorph.trans
    (Homeomorph.addLeft ((0 : ℝ), GKEK.Phase.mk a b))

@[simp] private theorem kineticRegularityNoteRouteLinEquiv_apply {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) :
    kineticRegularityNoteRouteLinEquiv hell b w = kineticRegularityNoteRouteLinFun ell b w := rfl

private theorem kineticRegularityNoteRoutePhi_apply {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) (w : ℝ × GKEK.Phase d) :
    kineticRegularityNoteRoutePhi hell a b w =
      (ell ^ 2 * w.1,
        GKEK.Phase.mk (a + (ell ^ 2 * w.1) • b + ell ^ 3 • w.2.q)
          (b + ell • w.2.p)) := by
  refine Prod.ext ?_ (kineticRegularityNoteRoutePhaseExt ?_ ?_)
  · simp [kineticRegularityNoteRoutePhi, kineticRegularityNoteRouteLinFun]
  · simp [kineticRegularityNoteRoutePhi, kineticRegularityNoteRouteLinFun]
    abel
  · simp [kineticRegularityNoteRoutePhi, kineticRegularityNoteRouteLinFun]

private theorem kineticRegularityNoteRouteVolumeHaar {d : ℕ} :
    (volume : Measure (ℝ × GKEK.Phase d)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  infer_instance

private theorem kineticRegularityNoteRoutePhiMapVolume {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) :
    ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧
      Measure.map (kineticRegularityNoteRoutePhi hell a b)
        (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume := by
  have := kineticRegularityNoteRouteVolumeHaar (d := d)
  have hdet : LinearMap.det ((kineticRegularityNoteRouteLinEquiv hell b :
      (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) :
      (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d)) ≠ 0 :=
    (LinearEquiv.isUnit_det' (kineticRegularityNoteRouteLinEquiv hell b)).ne_zero
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (ℝ × GKEK.Phase d)) hdet
  refine ⟨ENNReal.ofReal |(LinearMap.det ((kineticRegularityNoteRouteLinEquiv hell b :
      (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) :
      (ℝ × GKEK.Phase d) →ₗ[ℝ] (ℝ × GKEK.Phase d)))⁻¹|,
    ?_, ENNReal.ofReal_ne_top, ?_⟩
  · simpa using hdet
  · have hΦ : (kineticRegularityNoteRoutePhi hell a b :
        ℝ × GKEK.Phase d → ℝ × GKEK.Phase d) =
      (fun x => ((0 : ℝ), GKEK.Phase.mk a b) + x) ∘
        (kineticRegularityNoteRouteLinEquiv hell b) := rfl
    have hmeas : Measurable
        (kineticRegularityNoteRouteLinEquiv hell b :
          (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d) :=
      (kineticRegularityNoteRouteLinEquiv hell b).toContinuousLinearEquiv.continuous.measurable
    rw [hΦ, ← Measure.map_map (measurable_const_add _) hmeas]
    rw [show (kineticRegularityNoteRouteLinEquiv hell b :
      (ℝ × GKEK.Phase d) → ℝ × GKEK.Phase d) =
      ((kineticRegularityNoteRouteLinEquiv hell b : (ℝ × GKEK.Phase d) ≃ₗ[ℝ] _) :
        (ℝ × GKEK.Phase d) →ₗ[ℝ] _) from rfl, hmap,
      Measure.map_smul, Measure.IsAddLeftInvariant.map_add_left_eq_self]
    · exact (measurable_const_add _).aemeasurable

private theorem kineticRegularityNoteRoutePhiRestrictMap {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ : Measure.map (kineticRegularityNoteRoutePhi hell a b)
      (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (T : Set (ℝ × GKEK.Phase d)) :
    (volume.restrict ((kineticRegularityNoteRoutePhi hell a b) ⁻¹' T)).map
        (kineticRegularityNoteRoutePhi hell a b) = κ • volume.restrict T := by
  rw [← (kineticRegularityNoteRoutePhi hell a b).measurableEmbedding.restrict_map,
    hκ, Measure.restrict_smul]

private theorem kineticRegularityNoteRoutePhiAeForward {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκ : Measure.map (kineticRegularityNoteRoutePhi hell a b)
      (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {T : Set (ℝ × GKEK.Phase d)} {P : ℝ × GKEK.Phase d → Prop}
    (h : ∀ᵐ z ∂(volume.restrict T), P z) :
    ∀ᵐ w ∂(volume.restrict ((kineticRegularityNoteRoutePhi hell a b) ⁻¹' T)),
      P (kineticRegularityNoteRoutePhi hell a b w) := by
  have h' : ∀ᵐ z ∂((volume.restrict
      ((kineticRegularityNoteRoutePhi hell a b) ⁻¹' T)).map
        (kineticRegularityNoteRoutePhi hell a b)), P z := by
    rw [kineticRegularityNoteRoutePhiRestrictMap hell a b hκ T,
      Measure.ae_ennreal_smul_measure_eq hκ0]
    exact h
  exact ((kineticRegularityNoteRoutePhi hell a b).measurableEmbedding.ae_map_iff).1 h'

private theorem kineticRegularityNoteRoutePhiAeBackward {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) {κ : ℝ≥0∞} (hκ0 : κ ≠ 0)
    (hκ : Measure.map (kineticRegularityNoteRoutePhi hell a b)
      (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    {T : Set (ℝ × GKEK.Phase d)} {P : ℝ × GKEK.Phase d → Prop}
    (h : ∀ᵐ w ∂(volume.restrict
      ((kineticRegularityNoteRoutePhi hell a b) ⁻¹' T)),
        P (kineticRegularityNoteRoutePhi hell a b w)) :
    ∀ᵐ z ∂(volume.restrict T), P z := by
  have h' := ((kineticRegularityNoteRoutePhi hell a b).measurableEmbedding.ae_map_iff).2 h
  rw [kineticRegularityNoteRoutePhiRestrictMap hell a b hκ T,
    Measure.ae_ennreal_smul_measure_eq hκ0] at h'
  exact h'

private theorem kineticRegularityNoteRoutePhiCylinderPreimage {d : ℕ} {ell r : ℝ}
    (hell : 0 < ell) (hr : 0 < r) (a b : GKEK.Pos d) :
    (kineticRegularityNoteRoutePhi hell a b) ⁻¹'
      GKEK.kineticCylinder (r * ell) (mul_pos hr hell) (0, GKEK.Phase.mk a b) =
      GKEK.kineticCylinder r hr (0, (0 : GKEK.Phase d)) := by
  ext w
  rw [Set.mem_preimage, kineticRegularityNoteRoutePhi_apply hell a b w]
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, kineticRegularityNoteRouteMkQ,
    kineticRegularityNoteRouteMkP, kineticRegularityNoteRouteZeroQ,
    kineticRegularityNoteRouteZeroP, zero_sub, sub_zero, smul_zero]
  have h2 : 0 < ell ^ 2 := by positivity
  have h3 : 0 < ell ^ 3 := by positivity
  have hprod2 : (r * ell) ^ 2 = r ^ 2 * ell ^ 2 := by ring
  have hprod3 : (r * ell) ^ 3 = r ^ 3 * ell ^ 3 := by ring
  constructor
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hprod2]
    · nlinarith
    · have hcancel :
      a + (ell ^ 2 * w.1) • b + ell ^ 3 • w.2.q - a - (ell ^ 2 * w.1) • b =
            ell ^ 3 • w.2.q := by abel
      rw [hcancel, norm_smul, Real.norm_of_nonneg h3.le] at hq
      have hq' : ell ^ 3 * ‖w.2.q‖ < ell ^ 3 * r ^ 3 := by
        nlinarith [hprod3, hq]
      exact lt_of_mul_lt_mul_left hq' h3.le
    · have hcancel : b + ell • w.2.p - b = ell • w.2.p := by abel
      rw [hcancel, norm_smul, Real.norm_of_nonneg hell.le] at hp
      nlinarith [mul_comm r ell]
  · rintro ⟨ht, htop, hq, hp⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hprod2]
    · nlinarith
    · have hcancel :
      a + (ell ^ 2 * w.1) • b + ell ^ 3 • w.2.q - a - (ell ^ 2 * w.1) • b =
            ell ^ 3 • w.2.q := by abel
      rw [hcancel, norm_smul, Real.norm_of_nonneg h3.le]
      have hq' := mul_lt_mul_of_pos_left hq h3
      calc
        ell ^ 3 * ‖w.2.q‖ < ell ^ 3 * r ^ 3 := hq'
        _ = (r * ell) ^ 3 := by rw [hprod3, mul_comm]
    · have hcancel : b + ell • w.2.p - b = ell • w.2.p := by abel
      rw [hcancel, norm_smul, Real.norm_of_nonneg hell.le]
      nlinarith [mul_comm r ell]

private theorem kineticRegularityNoteRouteCylinderBounded {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    Bornology.IsBounded (GKEK.kineticCylinder r hr z₀) := by
  rw [Metric.isBounded_iff_subset_closedBall z₀]
  let K : ℝ := r ^ 2 + r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r + 1
  refine ⟨K, ?_⟩
  intro z hz
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have htime : ‖z.1 - z₀.1‖ ≤ r ^ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hqsplit : z.2.q - z₀.2.q =
      (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) + (z.1 - z₀.1) • z₀.2.p := by
    abel
  have hqdiff : ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
    rw [hqsplit]
    calc
      ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) + (z.1 - z₀.1) • z₀.2.p‖ ≤
          ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ + ‖(z.1 - z₀.1) • z₀.2.p‖ :=
        norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (le_of_lt hq) (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
  have hpdiff : ‖z.2.p - z₀.2.p‖ ≤ r := le_of_lt hp
  have hphaseSq : ‖z.2 - z₀.2‖ ^ 2 =
      ‖z.2.q - z₀.2.q‖ ^ 2 + ‖z.2.p - z₀.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 (z.2 - z₀.2)
  have hphase : ‖z.2 - z₀.2‖ ≤ ‖z.2.q - z₀.2.q‖ + ‖z.2.p - z₀.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg (z.2.q - z₀.2.q))
      (norm_nonneg (z.2.p - z₀.2.p)), norm_nonneg (z.2 - z₀.2),
      norm_nonneg (z.2.q - z₀.2.q), norm_nonneg (z.2.p - z₀.2.p)]
  have hphaseBound : ‖z.2 - z₀.2‖ ≤ K := by
    dsimp [K]
    linarith [hphase, hqdiff, hpdiff, sq_nonneg r, norm_nonneg z₀.2.p]
  have hnorm : ‖z - z₀‖ = max ‖z.1 - z₀.1‖ ‖z.2 - z₀.2‖ := by
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  have hnormBound : ‖z - z₀‖ ≤ K := by
    rw [hnorm]
    apply max_le
    · have hK : r ^ 2 ≤ K := by
        dsimp [K]
        nlinarith [sq_nonneg r, norm_nonneg z₀.2.p,
          mul_nonneg (sq_nonneg r) (norm_nonneg z₀.2.p)]
      exact htime.trans hK
    · exact hphaseBound
  simpa [Metric.mem_closedBall, dist_eq_norm] using hnormBound

private theorem kineticRegularityNoteRouteCylinderFinite {d : ℕ}
    (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    volume (GKEK.kineticCylinder r hr z₀) < ⊤ :=
  (kineticRegularityNoteRouteCylinderBounded r hr z₀).measure_lt_top

private theorem kineticRegularityNoteRouteToRealELpNormTwo {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs]

private theorem kineticRegularityNoteRouteIntegralComp {d : ℕ} {ell : ℝ}
    (hell : 0 < ell) (a b : GKEK.Pos d) {κ : ℝ≥0∞}
    (hκ : Measure.map (kineticRegularityNoteRoutePhi hell a b)
      (volume : Measure (ℝ × GKEK.Phase d)) = κ • volume)
    (g : ℝ × GKEK.Phase d → ℝ) (T : Set (ℝ × GKEK.Phase d)) :
    ∫ w in (kineticRegularityNoteRoutePhi hell a b) ⁻¹' T,
      g (kineticRegularityNoteRoutePhi hell a b w) = κ.toReal * ∫ z in T, g z := by
  rw [← (kineticRegularityNoteRoutePhi hell a b).measurableEmbedding.setIntegral_map g T,
    hκ, Measure.restrict_smul, integral_smul_measure, smul_eq_mul]

private theorem kineticRegularityNoteRouteL2DCT {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ]
    (F : {r : ℝ // 0 < r} → α → ℝ) (f : α → ℝ)
    (hFmeas : ∀ j, Measurable (F j)) (hfmeas : Measurable f)
    (hpoint : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (f x)))
    (hbound : ∀ j x, |F j x - f x| ≤ 1) :
    Tendsto (fun j => ∫ x, (F j x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
  let ρ : ℝ → {r : ℝ // 0 < r} := fun t => ⟨max t 1, by positivity⟩
  have hρ : Tendsto ρ atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (j.1 + 1)] with t ht
    change j.1 ≤ max t 1
    exact le_trans (by linarith) (le_max_of_le_left ht)
  let F' : ℝ → α → ℝ := fun t => F (ρ t)
  have hIntegrandMeas (t : ℝ) : Measurable (fun x => (F' t x - f x) ^ 2) :=
    ((hFmeas (ρ t)).sub hfmeas).pow_const 2
  have hDiffBound (t : ℝ) (x : α) :
      ‖(F' t x - f x) ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hprod : (1 - |F' t x - f x|) * (1 + |F' t x - f x|) ≥ 0 :=
      mul_nonneg (by linarith [hbound (ρ t) x]) (by positivity)
    nlinarith [sq_abs (F' t x - f x), hbound (ρ t) x, hprod]
  have hIntegrandLimit (x : α) :
      Tendsto (fun t => (F' t x - f x) ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t => F' t x - f x) atTop (𝓝 0) := by
      simpa [F'] using (hpoint x).comp hρ |>.sub_const (f x)
    simpa using hsub.pow 2
  have hOneIntegrable : Integrable (fun _ : α => (1 : ℝ)) μ :=
    (integrable_const_iff).2 (Or.inr ‹IsFiniteMeasure μ›)
  have hDCT : Tendsto (fun t : ℝ => ∫ x, (F' t x - f x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ : α => (1 : ℝ))
        (Filter.Eventually.of_forall fun t => (hIntegrandMeas t).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall (hDiffBound t))
        hOneIntegrable (Filter.Eventually.of_forall hIntegrandLimit))
  have hval : Tendsto (fun j : {r : ℝ // 0 < r} => j.1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    let a : {r : ℝ // 0 < r} := ⟨max (b + 1) 1, by positivity⟩
    filter_upwards [eventually_ge_atTop a] with j hj
    change max (b + 1) 1 ≤ j.1 at hj
    exact (le_trans (le_trans (by linarith) (le_max_left _ _)) hj)
  have hcomp := hDCT.comp hval
  have hEq : (fun j : {r : ℝ // 0 < r} =>
      ∫ x, (F j x - f x) ^ 2 ∂μ) =ᶠ[atTop]
      (fun j => ∫ x, (F' j.1 x - f x) ^ 2 ∂μ) := by
    filter_upwards [eventually_ge_atTop ⟨1, by norm_num⟩] with j hj
    change (∫ x, (F j x - f x) ^ 2 ∂μ) =
      ∫ x, (F (ρ j.1) x - f x) ^ 2 ∂μ
    have hjval : (1 : ℝ) ≤ j.1 := by
      change (⟨1, by norm_num⟩ : {r : ℝ // 0 < r}) ≤ j at hj
      exact hj
    have hrate : ρ j.1 = j := by
      apply Subtype.ext
      simp [ρ, max_eq_left hjval]
    rw [hrate]
  exact hcomp.congr' hEq.symm

private theorem kineticRegularityNoteRouteEssSupReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (hμpos : μ Set.univ ≠ 0) (f : α → ℝ)
    (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ᵐ x ∂μ, f x ≤ M) ∧
      ∀ C : ℝ, (∀ᵐ x ∂μ, f x ≤ C) → M ≤ C := by
  let M : ℝ := (eLpNormEssSup f μ).toReal
  have hessLe : eLpNormEssSup f μ ≤ ENNReal.ofReal 1 := by
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [] with x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h01 x).1]
    exact ENNReal.ofReal_le_ofReal (h01 x).2
  have hessFinite : eLpNormEssSup f μ < ⊤ := hessLe.trans_lt ENNReal.ofReal_lt_top
  have hMnonneg : 0 ≤ M := ENNReal.toReal_nonneg
  have hMupper : ∀ᵐ x ∂μ, f x ≤ M := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f μ] with x hx
    have hx' : ENNReal.ofReal |f x| ≤ eLpNormEssSup f μ := by
      simpa [Real.eNorm_eq_ofReal_abs] using hx
    have hxreal := (ENNReal.ofReal_le_iff_le_toReal hessFinite.ne).1 hx'
    exact (le_trans (le_abs_self _) hxreal)
  have hMleast : ∀ C : ℝ, (∀ᵐ x ∂μ, f x ≤ C) → M ≤ C := by
    intro C hC
    by_cases hC0 : 0 ≤ C
    · have hnorm : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ ENNReal.ofReal C := by
        filter_upwards [ae_of_all μ fun x => (h01 x).1, hC] with x hx hxb
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
        exact ENNReal.ofReal_le_ofReal hxb
      have hessC : eLpNormEssSup f μ ≤ ENNReal.ofReal C :=
        eLpNormEssSup_le_of_ae_eNorm_bound hnorm
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hessC
      simpa [M, ENNReal.toReal_ofReal hC0] using hreal
    · have hfalse : ∀ᵐ x ∂μ, False := by
        filter_upwards [hC] with x hx
        exact hC0 ((h01 x).1.trans hx)
      have hmass : μ Set.univ = 0 := by
        simpa using (ae_iff.mp hfalse)
      exact (hμpos hmass).elim
  exact ⟨M, hMnonneg, hMupper, hMleast⟩

set_option linter.style.haveILetI false in
/-- Intermediate parabolic stage for the regularity note route step in the proof of Lemma
(ca:lem:kinetic-regularity). It converts the stationary family into local reflected subsolutions and
their pointwise and strong local limits. The recentered contraction and section-transfer steps are
composed separately to obtain the boundary-value conclusion of the lemma. -/
theorem kineticRegularityNoteRouteParabolicStage {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (qa qb : GKEK.Pos d) (θA θB rA rB : ℝ)
    (hθA : 0 < θA) (hθB : 0 < θB) (hrA : 0 < rA) (hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hA : A.1 = GKEK.tiltedEllipsoid qa θA rA)
    (hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (hAB : Disjoint A.1 B.1)
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hstationary : ∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
      (hk k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x))
    (hrange : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1)
    (h : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) :
    ∀ D : Set (GKEK.Phase d), (D = A.1 ∨ D = B.1) → ∀ z, z ∈ frontier D →
      ∃ V : Set (GKEK.Phase d), ∃ R : ℝ, ∃ hR : 0 < R,
        IsOpen V ∧ Bornology.IsBounded V ∧ z ∈ V ∧
        (D = A.1 → Disjoint V B.1) ∧ (D = B.1 → Disjoint V A.1) ∧ R ≤ 1 ∧
        ∃ uFamily : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ,
          ∃ u : GKEK.Phase d → ℝ,
          (∀ j x, 0 ≤ uFamily j x ∧ uFamily j x ≤ 1) ∧
          (∀ j x, uFamily j x = if D = A.1 then 1 - (hk j).1 x else (hk j).1 x) ∧
          (∀ j, Continuous (uFamily j)) ∧
          (∀ x, u x = if D = A.1 then 1 - h x else h x) ∧
          (∀ x, Tendsto (fun j => uFamily j x) atTop (𝓝 (u x))) ∧
          (∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution R hR
            (0, GKEK.Phase.mk (-z.q) z.p) γ ε
            (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
            (fun w => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))) ∧
          (∀ w : ℝ × GKEK.Phase d,
            Tendsto (fun j => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))
              atTop (𝓝 (u (GKEK.Phase.mk (-w.2.q) w.2.p)))) ∧
          Tendsto (fun j => ∫ w in GKEK.kineticCylinder R hR
            (0, GKEK.Phase.mk (-z.q) z.p),
              (uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p) -
                u (GKEK.Phase.mk (-w.2.q) w.2.p)) ^ 2 ∂volume) atTop (𝓝 0) := by
  classical
  obtain ⟨fSel, hfSel, hfSel01, hkSel, hkStarSel, GSel, GStarSel, uSel, uStarSel,
    hSel, hStarSel, hpackage⟩ :=
    kineticSelectedFamily hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
  rcases hpackage with ⟨hstripSel, hcontSel, hstationSel, hgradSel, htimeSel, htimeL2Sel,
    hpointSel, hL2Sel, hL2StarSel, hmemSel, hmemStarSel, henergySel, hmassSel⟩
  let hkBundled : {r : ℝ // 0 < r} →
      {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1} :=
    fun k => ⟨hk k, fun x => hrange k x⟩
  have hident := kineticSelectedFamilyPointwiseIdentification hd U hUlip hU0 hUconf
    γ ε hγ hε A B hAB .forward hkBundled hkSel h hSel hstationary
    (fun k => (hstationSel k).1) hpoint (fun x => (hpointSel x).1)
  have hgrad : ∀ k, ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ (hk k).1 G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    kineticRegularityNoteRouteTransferGradient (fun k => (hk k).1)
      (fun k => (hkSel k).1) (fun k x => hident.1 k x)
      (GKEK.gibbs U ε) (fun k => ⟨GSel k, (hgradSel k).1, (hgradSel k).2.1⟩)
  obtain ⟨lam, hAterm, hBterm, qa_ne_qb⟩ :=
    kineticRegularityNoteRouteTerminals U hUlip qa qb θA θB rA rB
      hθA hθB hrA hrB A B hA hB hAB
  have hlim : ∀ x, h x = hSel x := hident.2
  have hL2 : Tendsto (fun k => ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0) := by
    have hEq : (fun k => ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) =ᶠ[atTop]
        (fun k => ∫ x, ((hkSel k).1 x - hSel x) ^ 2 ∂GKEK.gibbs U ε) := by
      filter_upwards [] with k
      congr 1
      funext x
      have hhk := hident.1 k x
      change (hk k).1 x = (hkSel k).1 x at hhk
      rw [hhk, hlim x]
    exact hL2Sel.congr' hEq.symm
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    obtain ⟨c, hc, C₀, hC₀, hconf⟩ := hUconf
    have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C₀, hc, hC₀, hconf⟩
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1
  letI instKineticRegularityNoteRouteGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    hGibbsFinite
  have hmeas : Measurable h := by
    let seq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hseq : Tendsto seq atTop atTop := by
      refine Filter.tendsto_atTop_atTop.2 fun b => ⟨⌈b.1⌉₊, fun n hn => ?_⟩
      change b.1 ≤ (n : ℝ) + 1
      have h1 : b.1 ≤ (⌈b.1⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈b.1⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact measurable_of_tendsto_metrizable (fun n => (hk (seq n)).continuous.measurable)
      (tendsto_pi_nhds.2 fun x => (hpoint x).comp hseq)
  have hparabolicAt : ∀ (D : Set (GKEK.Phase d)), (D = A.1 ∨ D = B.1) →
      ∀ z, z ∈ frontier D →
      ∃ V : Set (GKEK.Phase d), ∃ R : ℝ, ∃ hR : 0 < R,
        IsOpen V ∧ Bornology.IsBounded V ∧ z ∈ V ∧
        (D = A.1 → Disjoint V B.1) ∧ (D = B.1 → Disjoint V A.1) ∧ R ≤ 1 ∧
        ∃ uFamily : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ,
          ∃ u : GKEK.Phase d → ℝ,
          (∀ j x, 0 ≤ uFamily j x ∧ uFamily j x ≤ 1) ∧
          (∀ j x, uFamily j x = if D = A.1 then 1 - (hk j).1 x else (hk j).1 x) ∧
          (∀ j, Continuous (uFamily j)) ∧
          (∀ x, u x = if D = A.1 then 1 - h x else h x) ∧
          (∀ x, Tendsto (fun j => uFamily j x) atTop (𝓝 (u x))) ∧
          (∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution R hR
            (0, GKEK.Phase.mk (-z.q) z.p) γ ε
            (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
            (fun w => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))) ∧
          (∀ w : ℝ × GKEK.Phase d,
            Tendsto (fun j => uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p))
            atTop (𝓝 (u (GKEK.Phase.mk (-w.2.q) w.2.p)))) ∧
          Tendsto (fun j => ∫ w in GKEK.kineticCylinder R hR
            (0, GKEK.Phase.mk (-z.q) z.p),
              (uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p) -
                u (GKEK.Phase.mk (-w.2.q) w.2.p)) ^ 2 ∂volume) atTop (𝓝 0) := by
    intro D hD z hz
    obtain ⟨V, R, hR, hVopen, hVbounded, hzV, hVA, hVB, hRle, hCylV⟩ :=
      kineticRegularityNoteRouteNeighborhood A B hAB D hD z hz
    have hAclosed : IsClosed A.1 := by
      rcases A.2 with ⟨Ω, _, hAeq⟩
      rw [hAeq]
      exact isClosed_closure
    have hBclosed : IsClosed B.1 := by
      rcases B.2 with ⟨Ω, _, hBeq⟩
      rw [hBeq]
      exact isClosed_closure
    have hDclosed : IsClosed D := by
      rcases hD with hDA | hDB
      · simpa [hDA] using hAclosed
      · simpa [hDB] using hBclosed
    have hzD : z ∈ D := by
      have hzcl := frontier_subset_closure hz
      simpa [hDclosed.closure_eq] using hzcl
    let uFamily : {r : ℝ // 0 < r} → GKEK.Phase d → ℝ := fun j x =>
      if D = A.1 then 1 - (hk j).1 x else (hk j).1 x
    let u : GKEK.Phase d → ℝ := fun x => if D = A.1 then 1 - h x else h x
    have huCont (j : {r : ℝ // 0 < r}) : Continuous (uFamily j) := by
      by_cases hDA : D = A.1
      · simp only [uFamily, ite_eq_left hDA]
        exact Continuous.sub continuous_const (hk j).continuous
      · simp only [uFamily, ite_eq_right hDA]
        exact (hk j).continuous
    have huPoint (x : GKEK.Phase d) : Tendsto (fun j => uFamily j x) atTop (𝓝 (u x)) := by
      by_cases hDA : D = A.1
      · simpa [uFamily, u, hDA] using (tendsto_const_nhds.sub (hpoint x))
      · simpa [uFamily, u, hDA] using hpoint x
    have huRange (j : {r : ℝ // 0 < r}) (x : GKEK.Phase d) :
        0 ≤ uFamily j x ∧ uFamily j x ≤ 1 := by
      by_cases hDA : D = A.1
      · simp only [uFamily, hDA, ↓reduceIte]
        constructor <;> linarith [(hrange j x).1, (hrange j x).2]
      · simp only [uFamily, hDA, ↓reduceIte]
        exact hrange j x
    have huLimitMeas : Measurable u := by
      by_cases hDA : D = A.1
      · simp only [u, ite_eq_left hDA]
        exact Measurable.sub measurable_const hmeas
      · simp only [u, ite_eq_right hDA]
        exact hmeas
    let μV : Measure (GKEK.Phase d) := (GKEK.gibbs U ε).restrict V
    have hμVFinite : IsFiniteMeasure μV := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (subset_univ V)).trans_lt hGibbsFinite.measure_univ_lt_top
    letI instKineticRegularityNoteRouteRestrictedGibbsFinite : IsFiniteMeasure μV := hμVFinite
    have huBound (j : {r : ℝ // 0 < r}) (x : GKEK.Phase d) :
        |uFamily j x - u x| ≤ 1 := by
      have huLim01 : 0 ≤ u x ∧ u x ≤ 1 :=
        ⟨ge_of_tendsto' (huPoint x) fun j => (huRange j x).1,
          le_of_tendsto' (huPoint x) fun j => (huRange j x).2⟩
      rw [abs_le]
      constructor <;> linarith [(huRange j x).1, (huRange j x).2, huLim01.1, huLim01.2]
    have hL2V := kineticRegularityNoteRouteL2DCT (μ := μV)
      (fun j x => uFamily j x) u (fun j => (huCont j).measurable)
      huLimitMeas huPoint huBound
    have hL2set : Tendsto (fun j => ∫ x in V, (uFamily j x - u x) ^ 2
        ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
      simpa [μV] using hL2V
    obtain ⟨hsub, hpointPhysical, hL2Physical⟩ := pdeBoundaryParabolic hd U
      hUlip hU0 hUconf γ ε hγ hε qa qb lam θA θB rA rB hθA hθB hrA hrB
      A B hA hB hAterm hBterm qa_ne_qb hAB D hD V hVopen hVbounded hVA hVB
      id hk hstationary hrange hgrad uFamily
      (fun j x hDA => by simp [uFamily, hDA])
      (fun j x hDB => by
        have hDA : D ≠ A.1 := by
          intro hDA
          have hzA : z ∈ A.1 := by simpa [hDA] using hzD
          have hzB : z ∈ B.1 := by simpa [hDB] using hzD
          exact (Set.disjoint_left.mp hAB) hzA hzB
        simp [uFamily, hDA])
      u huPoint hL2set R hR z hz hCylV
    refine ⟨V, R, hR, hVopen, hVbounded, hzV, hVA, hVB, hRle,
      uFamily, u, huRange, ?_, ?_, ?_, huPoint, hsub, hpointPhysical, hL2Physical⟩
    · intro j x
      rfl
    · exact huCont
    · intro x
      rfl
  exact hparabolicAt

private theorem kineticRegularityNoteRouteCylinderPositive {d : ℕ} :
    0 < volume (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))) := by
  let Q : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
  let O : Set (ℝ × GKEK.Phase d) :=
    {w | -3 < w.1 ∧ w.1 < -2 ∧ ‖w.2.q‖ < 1 ∧ ‖w.2.p‖ < 1}
  have ht₁ : IsOpen {w : ℝ × GKEK.Phase d | -3 < w.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {w : ℝ × GKEK.Phase d | w.1 < -2} :=
    isOpen_lt continuous_fst continuous_const
  have hq : Continuous fun w : ℝ × GKEK.Phase d => w.2.q := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.fst w.2)
    exact (WithLp.continuous_fst 2 _ _).comp continuous_snd
  have hp : Continuous fun w : ℝ × GKEK.Phase d => w.2.p := by
    change Continuous (fun w : ℝ × GKEK.Phase d => WithLp.snd w.2)
    exact (WithLp.continuous_snd 2 _ _).comp continuous_snd
  have hO : IsOpen O := by
    dsimp [O]
    exact ht₁.inter (ht₂.inter
      ((isOpen_lt (continuous_norm.comp hq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp) continuous_const)))
  have hOsub : O ⊆ Q := by
    intro w hw
    have ht : -(2 : ℝ) ^ 2 < w.1 ∧ w.1 ≤ 0 := by
      constructor
      · norm_num
        linarith [hw.1]
      · linarith [hw.2.1]
    have hq' : ‖w.2.q‖ < (2 : ℝ) ^ 3 :=
      lt_of_lt_of_le hw.2.2.1 (by norm_num)
    have hp' : ‖w.2.p‖ < 2 := lt_of_lt_of_le hw.2.2.2 (by norm_num)
    simpa [Q, GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p] using
      (show -(2 : ℝ) ^ 2 < w.1 ∧ w.1 ≤ 0 ∧ ‖w.2.q‖ < (2 : ℝ) ^ 3 ∧
        ‖w.2.p‖ < 2 from ⟨ht.1, ht.2, hq', hp'⟩)
  have hw₀ : ((-(5 / 2 : ℝ)), (0 : GKEK.Phase d)) ∈ O := by
    simp [O, GKEK.Phase.q, GKEK.Phase.p]
    norm_num
  exact lt_of_lt_of_le (hO.measure_pos volume ⟨_, hw₀⟩) (measure_mono hOsub)

private theorem kineticRegularityNoteRoutePhaseQContinuous {d : ℕ} :
    Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
  exact continuous_fst.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous

private theorem kineticRegularityNoteRoutePhasePContinuous {d : ℕ} :
    Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d =>
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
  exact continuous_snd.comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous

private theorem kineticRegularityNoteRoutePhaseMkContinuous {d : ℕ} {α : Type*}
    [TopologicalSpace α]
    {q p : α → GKEK.Pos d} (hq : Continuous q) (hp : Continuous p) :
    Continuous (fun x => GKEK.Phase.mk (q x) (p x)) := by
  change Continuous (fun x => WithLp.toLp 2 (q x, p x))
  exact (WithLp.prod_continuous_toLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)).comp
    (hq.prodMk hp)

/-- **The regularity note route step in the proof of Lemma (ca:lem:kinetic-regularity)**. The
recentered subsolution, contraction, and section-transfer routes give the boundary values and
continuity of the pointwise hard-penalty limit. -/
theorem kineticRegularityNoteRoute {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (qa qb : GKEK.Pos d) (θA θB rA rB : ℝ)
    (hθA : 0 < θA) (hθB : 0 < θB) (hrA : 0 < rA) (hrB : 0 < rB)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hA : A.1 = GKEK.tiltedEllipsoid qa θA rA)
    (hB : B.1 = GKEK.tiltedEllipsoid qb θB rB)
    (hAB : Disjoint A.1 B.1)
    (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hstationary : ∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε
      (hk k).1 (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x))
    (hrange : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1)
    (henergy : ∃ Cε, 0 ≤ Cε ∧ ∀ k, 0 < k.1 →
      k.1 * (∫ x in A.1, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k.1 * (∫ x in B.1, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (h : GKEK.Phase d → ℝ)
    (hpoint : ∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) :
    (∀ z ∈ frontier A.1, h z = 1 ∧ Tendsto h (𝓝 z) (𝓝 1)) ∧
      ∀ z ∈ frontier B.1, h z = 0 ∧ Tendsto h (𝓝 z) (𝓝 0) := by
  classical
  obtain ⟨Cε, hCε, henergyBound⟩ := henergy
  have hterminal := kineticRegularityNoteRouteTerminals U hUlip qa qb θA θB rA rB
    hθA hθB hrA hrB A B hA hB hAB
  obtain ⟨lam, hAterm, hBterm, hqaneq⟩ := hterminal
  have hstage := kineticRegularityNoteRouteParabolicStage hd U hUlip hU0 hUconf γ ε hγ hε
    qa qb θA θB rA rB hθA hθB hrA hrB A B hA hB hAB hk hstationary hrange h hpoint
  have boundaryPoint (D : Set (GKEK.Phase d)) (hD : D = A.1 ∨ D = B.1)
      (z : GKEK.Phase d) (hz : z ∈ frontier D) :
      h z = (if D = A.1 then 1 else 0) ∧
        Tendsto h (𝓝 z) (𝓝 (if D = A.1 then 1 else 0)) := by
    obtain ⟨V, R, hR, hVopen, hVbounded, hzV, hVA, hVB, hRle,
      uFamily, uLimit, huRange, huFormula, huContinuous, huLimitFormula, huPoint,
      hsubStage, hpointPhysical, hL2Physical⟩ := hstage D hD z hz
    let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (-z.q) z.p)
    let F : {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ := fun j w =>
      uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p)
    let f : ℝ × GKEK.Phase d → ℝ := fun w =>
      uLimit (GKEK.Phase.mk (-w.2.q) w.2.p)
    have hReflectContinuous : Continuous (fun w : ℝ × GKEK.Phase d =>
        GKEK.Phase.mk (-w.2.q) w.2.p) :=
      kineticRegularityNoteRoutePhaseMkContinuous
        ((kineticRegularityNoteRoutePhaseQContinuous.comp continuous_snd).neg)
        (kineticRegularityNoteRoutePhasePContinuous.comp continuous_snd)
    have huLimitRange (x : GKEK.Phase d) : 0 ≤ uLimit x ∧ uLimit x ≤ 1 := by
      exact ⟨ge_of_tendsto' (huPoint x) (fun j => (huRange j x).1),
        le_of_tendsto' (huPoint x) (fun j => (huRange j x).2)⟩
    have humeas : Measurable uLimit := by
      let seq : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
      have hseq : Tendsto seq atTop atTop := by
        refine Filter.tendsto_atTop_atTop.2 fun j =>
          ⟨⌈j.1⌉₊, fun n hn => ?_⟩
        change j.1 ≤ (n : ℝ) + 1
        have hceil : j.1 ≤ (⌈j.1⌉₊ : ℝ) := Nat.le_ceil _
        have hn' : (⌈j.1⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      exact measurable_of_tendsto_metrizable (fun n => (huContinuous (seq n)).measurable)
        (tendsto_pi_nhds.2 fun x => (huPoint x).comp hseq)
    have hFmeas (j : {r : ℝ // 0 < r}) : Measurable (F j) := by
      exact (huContinuous j).measurable.comp hReflectContinuous.measurable
    have hfmeas : Measurable f := humeas.comp hReflectContinuous.measurable
    have hFbound (j : {r : ℝ // 0 < r}) (w : ℝ × GKEK.Phase d) :
        |F j w| ≤ 1 := by
      change |uFamily j (GKEK.Phase.mk (-w.2.q) w.2.p)| ≤ 1
      rw [abs_le]
      have hr := huRange j (GKEK.Phase.mk (-w.2.q) w.2.p)
      exact ⟨by linarith [hr.1], hr.2⟩
    have hfbound (w : ℝ × GKEK.Phase d) : |f w| ≤ 1 := by
      change |uLimit (GKEK.Phase.mk (-w.2.q) w.2.p)| ≤ 1
      rw [abs_le]
      have hr := huLimitRange (GKEK.Phase.mk (-w.2.q) w.2.p)
      exact ⟨by linarith [hr.1], hr.2⟩
    have hFrange (j : {r : ℝ // 0 < r}) (w : ℝ × GKEK.Phase d) :
        F j w ∈ Set.Icc (0 : ℝ) 1 := by
      exact huRange j (GKEK.Phase.mk (-w.2.q) w.2.p)
    have hfrange (w : ℝ × GKEK.Phase d) : f w ∈ Set.Icc (0 : ℝ) 1 := by
      exact huLimitRange (GKEK.Phase.mk (-w.2.q) w.2.p)
    have hFpoint (w : ℝ × GKEK.Phase d) :
        Tendsto (fun j => F j w) atTop (𝓝 (f w)) := by
      exact hpointPhysical w
    let qD : GKEK.Pos d := if D = A.1 then qa else qb
    let θD : ℝ := if D = A.1 then θA else θB
    let rD : ℝ := if D = A.1 then rA else rB
    have hDθ : 0 < θD := by
      by_cases hDA : D = A.1
      · simpa [θD, hDA] using hθA
      · have hDB : D = B.1 := by
          rcases hD with h | h
          · exact (hDA h).elim
          · exact h
        simpa [θD, hDA] using hθB
    have hDr : 0 < rD := by
      by_cases hDA : D = A.1
      · simpa [rD, hDA] using hrA
      · have hDB : D = B.1 := by
          rcases hD with h | h
          · exact (hDA h).elim
          · exact h
        simpa [rD, hDA] using hrB
    have hDshape : D = GKEK.tiltedEllipsoid qD θD rD := by
      by_cases hDA : D = A.1
      · simpa [qD, θD, rD, hDA] using hA
      · have hDB : D = B.1 := by
          rcases hD with h | h
          · exact (hDA h).elim
          · exact h
        have hBA : B.1 ≠ A.1 := by
          intro hBA
          exact hDA (hDB.trans hBA)
        simpa [qD, θD, rD, hDA, hDB, hBA] using hB
    obtain ⟨Bz, ellScale, hellScale, hellScaleLe, hellFour, hBz,
      hellBz, hscaled⟩ := pdeBoundaryScaling hd U hUlip hU0 hUconf γ ε hγ hε
      qa qb qD lam θA θB rA rB θD rD hθA hθB hrA hrB hDθ hDr A.1 B.1 D
      hAterm hBterm hA hB hqaneq hAB hD hDshape z hz z.q z.p rfl rfl R hR
      uFamily hsubStage
    obtain ⟨δ₀, ellGeom, hδ₀, hδ₀lt, hellGeom, hellGeomLe, hgeometryRaw⟩ :=
      kineticRegularityNotePastFraction qD θD rD hDθ hDr D hDshape z hz
    let ell₀ : ℝ := min ellScale ellGeom
    have hell₀ : 0 < ell₀ := lt_min hellScale hellGeom
    have hell₀le : ell₀ ≤ 1 := (min_le_left _ _).trans hellScaleLe
    have hgeometry : ∀ ell, 0 < ell → ell < ell₀ →
        let rstar : ℝ := 1 / 20
        let E : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder rstar (by norm_num) (-2 * rstar ^ 2, (0 : GKEK.Phase d))
        ENNReal.ofReal δ₀ * volume E ≤ volume {w ∈ E |
          GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
            (z.p + ell • w.2.p) ∈ D} := by
      intro ell hell hEll
      have hEllGeom : ell < ellGeom := lt_of_lt_of_le hEll (min_le_right _ _)
      have hraw := (hgeometryRaw ell hell hEllGeom).2.2.2.1
      apply hraw.trans
      apply measure_mono
      intro w hw
      rcases hw with ⟨hwE, hwrest⟩
      rcases hwrest with ⟨_, hwD⟩
      exact ⟨hwE, interior_subset hwD⟩
    have hkinf : Tendsto (fun j : {r : ℝ // 0 < r} => (j : ℝ)) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro (b : ℝ)
      let i₀ : {r : ℝ // 0 < r} := ⟨max (b + 1) 1, by positivity⟩
      filter_upwards [eventually_ge_atTop i₀] with i hi
      change max (b + 1) 1 ≤ i.1 at hi
      calc
        b ≤ max (b + 1) 1 := le_trans (by linarith) (le_max_left _ _)
        _ ≤ i.1 := hi
    let g : ℝ → {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ) := fun _ j =>
      ⟨uFamily j, huContinuous j⟩
    have henergyProfile : ∀ ell j, 0 < ell → ell < ell₀ →
        ∫ x in D, ((g ell j).1 x) ^ 2 ∂GKEK.gibbs U ε ≤ Cε / (j : ℝ) := by
      intro ell j hell hEll
      change ∫ x in D, (uFamily j x) ^ 2 ∂GKEK.gibbs U ε ≤ _
      by_cases hDA : D = A.1
      · have hform : ∀ x, uFamily j x = 1 - (hk j).1 x := by
          intro x
          simpa [hDA] using huFormula j x
        have hAeq : (∫ x in D, (uFamily j x) ^ 2 ∂GKEK.gibbs U ε) =
            ∫ x in A.1, (1 - (hk j).1 x) ^ 2 ∂GKEK.gibbs U ε := by
          rw [hDA]
          congr 1
          funext x
          rw [hform]
        have hother : 0 ≤ (j : ℝ) *
            (∫ x in B.1, ((hk j).1 x) ^ 2 ∂GKEK.gibbs U ε) :=
          mul_nonneg j.2.le (integral_nonneg fun x => sq_nonneg _)
        have hfirst : (j : ℝ) *
            (∫ x in A.1, (1 - (hk j).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε := by
          linarith [henergyBound j j.2]
        rw [hAeq]
        apply (le_div_iff₀ j.2).2
        nlinarith [hfirst]
      · have hDB : D = B.1 := by
          rcases hD with h | h
          · exact (hDA h).elim
          · exact h
        have hform : ∀ x, uFamily j x = (hk j).1 x := by
          intro x
          simpa [hDA] using huFormula j x
        have hBeq : (∫ x in D, (uFamily j x) ^ 2 ∂GKEK.gibbs U ε) =
            ∫ x in B.1, ((hk j).1 x) ^ 2 ∂GKEK.gibbs U ε := by
          rw [hDB]
          congr 1
          funext x
          rw [hform]
        have hother : 0 ≤ (j : ℝ) *
            (∫ x in A.1, (1 - (hk j).1 x) ^ 2 ∂GKEK.gibbs U ε) :=
          mul_nonneg j.2.le (integral_nonneg fun x => sq_nonneg _)
        have hsecond : (j : ℝ) *
            (∫ x in B.1, ((hk j).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε := by
          linarith [henergyBound j j.2]
        rw [hBeq]
        apply (le_div_iff₀ j.2).2
        nlinarith [hsecond]
    have hgrange : ∀ ell j x, 0 < ell → ell < ell₀ →
        0 ≤ (g ell j).1 x ∧ (g ell j).1 x ≤ 1 := by
      intro ell j x _ _
      exact huRange j x
    let fScaled : ℝ → {r : ℝ // 0 < r} → ℝ × GKEK.Phase d → ℝ := fun ell j w =>
      uFamily j (GKEK.Phase.mk
        (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p))
    let fLimit : ℝ → ℝ × GKEK.Phase d → ℝ := fun ell w =>
      uLimit (GKEK.Phase.mk
        (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p))
    have hScaledPhaseContinuous (ell : ℝ) : Continuous
        (fun w : ℝ × GKEK.Phase d => GKEK.Phase.mk
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
          (z.p + ell • w.2.p)) := by
      apply kineticRegularityNoteRoutePhaseMkContinuous
      · have ht : Continuous (fun w : ℝ × GKEK.Phase d => ell ^ 2 * w.1) :=
          continuous_const.mul continuous_fst
        have hq1 : Continuous (fun w : ℝ × GKEK.Phase d =>
            (ell ^ 2 * w.1) • z.p) := ht.smul continuous_const
        have hq2 : Continuous (fun w : ℝ × GKEK.Phase d => ell ^ 3 • w.2.q) :=
          (continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ell ^ 3)).smul
            (kineticRegularityNoteRoutePhaseQContinuous.comp continuous_snd)
        exact (continuous_const.sub hq1).sub hq2
      · exact continuous_const.add
          ((continuous_const : Continuous (fun _ : ℝ × GKEK.Phase d => ell)).smul
            (kineticRegularityNoteRoutePhasePContinuous.comp continuous_snd))
    have hPhiReflect (ell : ℝ) (hell : 0 < ell) (w : ℝ × GKEK.Phase d) :
        GKEK.Phase.mk
            (-(kineticRegularityNoteRoutePhi hell (-z.q) z.p w).2.q)
            (kineticRegularityNoteRoutePhi hell (-z.q) z.p w).2.p =
          GKEK.Phase.mk
            (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
            (z.p + ell • w.2.p) := by
      apply kineticRegularityNoteRoutePhaseExt
      all_goals simp [kineticRegularityNoteRoutePhi_apply, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p]
      module
    let Bscaled : ℝ → ℝ × GKEK.Phase d → GKEK.Pos d := fun ell w =>
      -ell • (gradient U (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) +
        γ • (z.p + ell • w.2.p))
    have hscale : ∀ ell j w, 0 < ell → ell < ell₀ →
        fScaled ell j w = (g ell j).1 (GKEK.Phase.mk
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p)) := by
      intro ell j w _ _
      rfl
    have hBscale : ∀ ell w, 0 < ell → ell < ell₀ →
        Bscaled ell w = -ell • (gradient U
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) +
            γ • (z.p + ell • w.2.p)) := by
      intro ell w _ _
      rfl
    have hsubScaled : ∀ ell, 0 < ell → ell < ell₀ → ∀ j,
        GKEK.IsKineticCylinderUpperBoundSubsolution 2 (by norm_num)
          (0, (0 : GKEK.Phase d)) γ ε (Bscaled ell) (fScaled ell j) := by
      intro ell hell hEll j
      have hs := (hscaled ell hell (lt_of_lt_of_le hEll (min_le_left _ _)) j).1
      have hs' := kineticRegularityNoteRouteSubsolutionRestrictAt
        (by norm_num : 0 < (2 : ℝ)) (by norm_num : 0 < (4 : ℝ)) (by norm_num : (2 : ℝ) ≤ 4)
        (0, (0 : GKEK.Phase d)) γ ε (Bscaled ell)
        (fScaled ell j) hs
      exact hs'
    have hBbound : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict
        (GKEK.kineticCylinder 4 (by norm_num) (0, (0 : GKEK.Phase d))),
        ‖Bscaled ell w‖ ≤ ell * Bz := by
      intro ell hell hEll
      exact (hscaled ell hell (lt_of_lt_of_le hEll (min_le_left _ _))
        ⟨1, one_pos⟩).2
    have hMpositiveMeasure :
        (volume.restrict (GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))))
          Set.univ ≠ 0 := by
      rw [Measure.restrict_apply_univ]
      exact ne_of_gt kineticRegularityNoteRouteCylinderPositive
    let Q2 : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder 2 (by norm_num) (0, (0 : GKEK.Phase d))
    let μ2 : Measure (ℝ × GKEK.Phase d) := volume.restrict Q2
    have hfScaledRange (ell : ℝ) (j : {r : ℝ // 0 < r}) (w : ℝ × GKEK.Phase d) :
        0 ≤ fScaled ell j w ∧ fScaled ell j w ≤ 1 := by
      exact huRange j _
    have hfLimitRange (ell : ℝ) (w : ℝ × GKEK.Phase d) :
        0 ≤ fLimit ell w ∧ fLimit ell w ≤ 1 := by
      exact huLimitRange _
    letI instKineticRegularityNoteRouteQ2Finite : IsFiniteMeasure μ2 := by
      refine ⟨?_⟩
      simpa [μ2, Q2, Measure.restrict_apply_univ] using
        kineticRegularityNoteRouteCylinderFinite 2 (by norm_num) (0, (0 : GKEK.Phase d))
    have hMdata (ell : ℝ) :
        ∃ M : ℝ, 0 ≤ M ∧ (∀ᵐ w ∂μ2, fLimit ell w ≤ M) ∧
          ∀ C : ℝ, (∀ᵐ w ∂μ2, fLimit ell w ≤ C) → M ≤ C := by
      exact kineticRegularityNoteRouteEssSupReal hMpositiveMeasure (fLimit ell)
        (hfLimitRange ell)
    choose M hMnonneg hMupper hMleast using hMdata
    have htransferExists (ell : ℝ) (hell : 0 < ell) (hEll : ell < ell₀) :
        ∃ Ctr : ℝ, 0 ≤ Ctr ∧
          (∀ j, ∀ᵐ w ∂volume.restrict
            (GKEK.kineticCylinder (ell / 2) (by positivity) z₀),
            F j w ≤ M ell + Ctr * Real.sqrt
              (∫ w in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
                (max (F j w - M ell) 0) ^ 2 ∂volume)) ∧
          Tendsto (fun j : {r : ℝ // 0 < r} => Ctr * Real.sqrt
            (∫ w in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
              (max (F j w - M ell) 0) ^ 2 ∂volume)) atTop (𝓝 0) := by
      let T2 : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (2 * ell) (by positivity) z₀
      let TR : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder R hR z₀
      have h2R : 2 * ell ≤ R := by
        have hEllS : ell ≤ ellScale := le_trans hEll.le (min_le_left _ _)
        nlinarith [hellFour]
      have hT2sub : T2 ⊆ TR :=
        kineticRegularityNoteRouteCylinderMonoAt (by positivity) hR h2R z₀
      letI instKineticRegularityNoteRouteStageFinite : IsFiniteMeasure
          (volume.restrict TR) := ⟨by
        simpa [TR, Measure.restrict_apply_univ] using
          kineticRegularityNoteRouteCylinderFinite R hR z₀⟩
      letI instKineticRegularityNoteRouteT2Finite : IsFiniteMeasure
          (volume.restrict T2) := ⟨by
        simpa [T2, Measure.restrict_apply_univ] using
          kineticRegularityNoteRouteCylinderFinite (2 * ell) (by positivity) z₀⟩
      have hFmemR (j : {r : ℝ // 0 < r}) : MemLp (F j) 2 (volume.restrict TR) := by
        apply memLp_of_bounded
        · filter_upwards with w
          exact hFrange j w
        · exact (hFmeas j).aestronglyMeasurable.restrict
      have hfmemR : MemLp f 2 (volume.restrict TR) := by
        apply memLp_of_bounded
        · filter_upwards with w
          exact hfrange w
        · exact hfmeas.aestronglyMeasurable.restrict
      have hFmemT2 (j : {r : ℝ // 0 < r}) : MemLp (F j) 2 (volume.restrict T2) :=
        (hFmemR j).mono_measure (Measure.restrict_mono_set volume hT2sub)
      have hfmemT2 : MemLp f 2 (volume.restrict T2) :=
        hfmemR.mono_measure (Measure.restrict_mono_set volume hT2sub)
      have hfullIntegral : Tendsto (fun j : {r : ℝ // 0 < r} =>
          ∫ w in TR, (F j w - f w) ^ 2 ∂volume) atTop (𝓝 0) := by
        simpa [TR, F, f, z₀] using hL2Physical
      have hsmallLe (j : {r : ℝ // 0 < r}) :
          (∫ w in T2, (F j w - f w) ^ 2 ∂volume) ≤
            ∫ w in TR, (F j w - f w) ^ 2 ∂volume := by
        have hdom : volume.restrict T2 ≤ volume.restrict TR :=
          Measure.restrict_mono_set volume hT2sub
        have hdiff := (hFmemR j).sub hfmemR
        have hmono := integral_mono_measure hdom
          (Filter.Eventually.of_forall fun w => sq_nonneg (F j w - f w))
          hdiff.integrable_sq
        simpa [T2, TR] using hmono
      have hsmallIntegral : Tendsto (fun j : {r : ℝ // 0 < r} =>
          ∫ w in T2, (F j w - f w) ^ 2 ∂volume) atTop (𝓝 0) :=
        squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
          hsmallLe hfullIntegral
      have hstrong : Tendsto (fun j : {r : ℝ // 0 < r} =>
          GKEK.Internal.Cauchy.localLpNorm (F j - f) 2 T2) atTop (𝓝 0) := by
        have heq (j : {r : ℝ // 0 < r}) :
            GKEK.Internal.Cauchy.localLpNorm (F j - f) 2 T2 =
              Real.sqrt (∫ w in T2, (F j w - f w) ^ 2 ∂volume) := by
          unfold GKEK.Internal.Cauchy.localLpNorm
          rw [kineticRegularityNoteRouteToRealELpNormTwo ((hFmemT2 j).sub hfmemT2)]
          rfl
        have hsqrt : Tendsto (fun j : {r : ℝ // 0 < r} =>
            Real.sqrt (∫ w in T2, (F j w - f w) ^ 2 ∂volume)) atTop (𝓝 0) := by
          convert (Real.continuous_sqrt.continuousAt.tendsto.comp hsmallIntegral) using 1
          · ext j
            rfl
          · simp
        simpa only [heq] using hsqrt
      let Φ : (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
        kineticRegularityNoteRoutePhi hell (-z.q) z.p
      obtain ⟨κ, hκ0, hκtop, hκ⟩ :=
        kineticRegularityNoteRoutePhiMapVolume hell (-z.q) z.p
      have hpre2 : Φ ⁻¹' T2 = Q2 := by
        simpa [Φ, T2, z₀, Q2] using
          kineticRegularityNoteRoutePhiCylinderPreimage hell (by norm_num : 0 < (2 : ℝ))
            (-z.q) z.p
      have hPhiValue (w : ℝ × GKEK.Phase d) : f (Φ w) = fLimit ell w := by
        change uLimit (GKEK.Phase.mk (-(Φ w).2.q) (Φ w).2.p) = _
        rw [hPhiReflect ell hell w]
      have hMpre : ∀ᵐ w ∂volume.restrict (Φ ⁻¹' T2), f (Φ w) ≤ M ell := by
        have hMpre' : ∀ᵐ w ∂volume.restrict (Φ ⁻¹' T2),
            fLimit ell w ≤ M ell := by
          simpa only [hpre2] using hMupper ell
        filter_upwards [hMpre'] with w hw
        rw [hPhiValue w]
        exact hw
      have hMphys : ∀ᵐ w ∂volume.restrict T2, f w ≤ M ell := by
        exact kineticRegularityNoteRoutePhiAeBackward hell (-z.q) z.p hκ0 hκ
          (T := T2) hMpre
      have hsubPhys : ∀ j, GKEK.IsKineticCylinderUpperBoundSubsolution
          (2 * ell) (by positivity) z₀ γ ε
          (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2) (F j) := by
        intro j
        have hs : GKEK.IsKineticCylinderUpperBoundSubsolution R hR z₀ γ ε
            (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2) (F j) := by
          simpa [F, z₀] using hsubStage j
        exact kineticRegularityNoteRouteSubsolutionRestrictAt (by positivity) hR h2R
          z₀ γ ε _ (F j) hs
      have hupperTransfer := kineticRegularityNoteUpperTransfer (by omega : 0 < d)
        γ ε hγ hε ell hell z₀
        (fun w => -gradient U (-GKEK.Phase.q w.2) - γ • GKEK.Phase.p w.2)
        (fun j => ⟨uFamily j, huContinuous j⟩) F
        (by intro j w; rfl) f hfmemT2 (fun j => hFmemT2 j) (M ell) hMphys hsubPhys
        hstrong
      obtain ⟨Ctr, hCtr, hbound, herror⟩ := hupperTransfer
      exact ⟨Ctr, hCtr, hbound, herror⟩
    choose Ctransfer hCtransfer htransferBound htransferError using htransferExists
    let e : ℝ → {r : ℝ // 0 < r} → ℝ := fun ell j =>
      if hEll : 0 < ell ∧ ell < ell₀ then
        Ctransfer ell hEll.1 hEll.2 * Real.sqrt
          (∫ w in GKEK.kineticCylinder (2 * ell) (mul_pos (by norm_num) hEll.1) z₀,
            (max (F j w - M ell) 0) ^ 2 ∂volume)
      else 0
    have heNonneg : ∀ ell j, 0 < ell → ell < ell₀ → 0 ≤ e ell j := by
      intro ell j hell hEll
      have heq : e ell j = Ctransfer ell hell hEll * Real.sqrt
          (∫ w in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
            (max (F j w - M ell) 0) ^ 2 ∂volume) := by
        simp [e, hell, hEll]
      rw [heq]
      exact mul_nonneg (hCtransfer ell hell hEll) (Real.sqrt_nonneg _)
    have he : ∀ ell, 0 < ell → ell < ell₀ →
        Tendsto (e ell) atTop (𝓝 0) := by
      intro ell hell hEll
      have heq : e ell = fun j => Ctransfer ell hell hEll * Real.sqrt
          (∫ w in GKEK.kineticCylinder (2 * ell) (by positivity) z₀,
            (max (F j w - M ell) 0) ^ 2 ∂volume) := by
        funext j
        simp [e, hell, hEll]
      rw [heq]
      exact htransferError ell hell hEll
    have hupper : ∀ ell j, 0 < ell → ell < ell₀ → ∀ᵐ w ∂volume.restrict
        (GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d))),
        fScaled ell j w ≤ M ell + e ell j := by
      intro ell j hell hEll
      let Tsmall : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (ell / 2) (by positivity) z₀
      let Φ : (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
        kineticRegularityNoteRoutePhi hell (-z.q) z.p
      obtain ⟨κ, hκ0, _, hκ⟩ := kineticRegularityNoteRoutePhiMapVolume hell (-z.q) z.p
      have hpre : Φ ⁻¹' Tsmall =
          GKEK.kineticCylinder (1 / 2) (by norm_num) (0, (0 : GKEK.Phase d)) := by
        have hpre' := kineticRegularityNoteRoutePhiCylinderPreimage hell
          (by norm_num : 0 < (1 / 2 : ℝ)) (-z.q) z.p
        simpa only [Tsmall, Φ, z₀, div_eq_mul_inv, one_div, mul_comm, one_mul] using hpre'
      have hsource := htransferBound ell hell hEll j
      have hscaledAE := kineticRegularityNoteRoutePhiAeForward hell (-z.q) z.p hκ0 hκ
        (T := Tsmall) hsource
      filter_upwards [hpre ▸ hscaledAE] with w hw
      have hvalue : F j (Φ w) = fScaled ell j w := by
        change uFamily j (GKEK.Phase.mk (-(Φ w).2.q) (Φ w).2.p) = _
        apply congrArg (uFamily j)
        apply kineticRegularityNoteRoutePhaseExt
        all_goals simp [Φ, kineticRegularityNoteRoutePhi_apply, GKEK.Phase.mk,
          GKEK.Phase.q, GKEK.Phase.p]
        module
      simpa [e, hell, hEll, Tsmall, Φ, hvalue] using hw
    have hfScaledMeas (ell : ℝ) (j : {r : ℝ // 0 < r}) :
        Measurable (fScaled ell j) := by
      exact (huContinuous j).measurable.comp (hScaledPhaseContinuous ell).measurable
    have hfLimitMeas (ell : ℝ) : Measurable (fLimit ell) := by
      exact humeas.comp (hScaledPhaseContinuous ell).measurable
    have hfScaledMem (ell : ℝ) (j : {r : ℝ // 0 < r}) :
        MemLp (fScaled ell j) 2 μ2 := by
      apply memLp_of_bounded
      · filter_upwards with w
        exact hfScaledRange ell j w
      · exact (hfScaledMeas ell j).aestronglyMeasurable
    have hfLimitMem (ell : ℝ) : MemLp (fLimit ell) 2 μ2 := by
      apply memLp_of_bounded
      · filter_upwards with w
        exact hfLimitRange ell w
      · exact (hfLimitMeas ell).aestronglyMeasurable
    have hlimitRep : ∀ ell w, 0 < ell → ell < ell₀ →
        fLimit ell w = uLimit (GKEK.Phase.mk
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p)) := by
      intro ell w _ _
      rfl
    have hstrongScaled : ∀ ell, 0 < ell → ell < ell₀ →
        Tendsto (fun j : {r : ℝ // 0 < r} =>
          GKEK.Internal.Cauchy.localLpNorm (fScaled ell j - fLimit ell) 2 Q2)
          atTop (𝓝 0) := by
      intro ell hell hEll
      let T2 : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (2 * ell) (by positivity) z₀
      let TR : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder R hR z₀
      have h2R : 2 * ell ≤ R := by
        have hEllS : ell ≤ ellScale := le_trans hEll.le (min_le_left _ _)
        nlinarith [hellFour]
      have hT2sub : T2 ⊆ TR :=
        kineticRegularityNoteRouteCylinderMonoAt (by positivity) hR h2R z₀
      letI instKineticRegularityNoteRouteStageFinite : IsFiniteMeasure
          (volume.restrict TR) := ⟨by
        simpa [TR, Measure.restrict_apply_univ] using
          kineticRegularityNoteRouteCylinderFinite R hR z₀⟩
      letI instKineticRegularityNoteRouteT2Finite : IsFiniteMeasure
          (volume.restrict T2) := ⟨by
        simpa [T2, Measure.restrict_apply_univ] using
          kineticRegularityNoteRouteCylinderFinite (2 * ell) (by positivity) z₀⟩
      have hFmemR (j : {r : ℝ // 0 < r}) : MemLp (F j) 2 (volume.restrict TR) := by
        apply memLp_of_bounded
        · filter_upwards with w
          exact hFrange j w
        · exact (hFmeas j).aestronglyMeasurable.restrict
      have hfmemR : MemLp f 2 (volume.restrict TR) := by
        apply memLp_of_bounded
        · filter_upwards with w
          exact hfrange w
        · exact hfmeas.aestronglyMeasurable.restrict
      have hFmemT2 (j : {r : ℝ // 0 < r}) : MemLp (F j) 2 (volume.restrict T2) :=
        (hFmemR j).mono_measure (Measure.restrict_mono_set volume hT2sub)
      have hfmemT2 : MemLp f 2 (volume.restrict T2) :=
        hfmemR.mono_measure (Measure.restrict_mono_set volume hT2sub)
      have hfullIntegral : Tendsto (fun j : {r : ℝ // 0 < r} =>
          ∫ w in TR, (F j w - f w) ^ 2 ∂volume) atTop (𝓝 0) := by
        simpa [TR, F, f, z₀] using hL2Physical
      have hsmallLe (j : {r : ℝ // 0 < r}) :
          (∫ w in T2, (F j w - f w) ^ 2 ∂volume) ≤
            ∫ w in TR, (F j w - f w) ^ 2 ∂volume := by
        have hdom : volume.restrict T2 ≤ volume.restrict TR :=
          Measure.restrict_mono_set volume hT2sub
        have hdiff := (hFmemR j).sub hfmemR
        have hmono := integral_mono_measure hdom
          (Filter.Eventually.of_forall fun w => sq_nonneg (F j w - f w))
          hdiff.integrable_sq
        simpa [T2, TR] using hmono
      have hsmallIntegral : Tendsto (fun j : {r : ℝ // 0 < r} =>
          ∫ w in T2, (F j w - f w) ^ 2 ∂volume) atTop (𝓝 0) :=
        squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _)
          hsmallLe hfullIntegral
      let Φ : (ℝ × GKEK.Phase d) ≃ₜ (ℝ × GKEK.Phase d) :=
        kineticRegularityNoteRoutePhi hell (-z.q) z.p
      obtain ⟨κ, hκ0, _, hκ⟩ :=
        kineticRegularityNoteRoutePhiMapVolume hell (-z.q) z.p
      have hpre2 : Φ ⁻¹' T2 = Q2 := by
        simpa [Φ, T2, z₀] using
          kineticRegularityNoteRoutePhiCylinderPreimage hell (by norm_num : 0 < (2 : ℝ))
            (-z.q) z.p
      have hPhiF (j : {r : ℝ // 0 < r}) (w : ℝ × GKEK.Phase d) :
          F j (Φ w) = fScaled ell j w := by
        change uFamily j (GKEK.Phase.mk (-(Φ w).2.q) (Φ w).2.p) = _
        rw [hPhiReflect ell hell w]
      have hPhiLimit (w : ℝ × GKEK.Phase d) : f (Φ w) = fLimit ell w := by
        change uLimit (GKEK.Phase.mk (-(Φ w).2.q) (Φ w).2.p) = _
        rw [hPhiReflect ell hell w]
      have hscaledIntegralEq (j : {r : ℝ // 0 < r}) :
          ∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume =
            κ.toReal * ∫ w in T2, (F j w - f w) ^ 2 ∂volume := by
        have hcomp := kineticRegularityNoteRouteIntegralComp hell (-z.q) z.p hκ
          (fun w => (F j w - f w) ^ 2) T2
        rw [hpre2] at hcomp
        calc
          ∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume =
              ∫ w in Q2, (F j (Φ w) - f (Φ w)) ^ 2 ∂volume := by
                apply setIntegral_congr_ae
                · simp only [Q2, GKEK.kineticCylinder, Set.ofPred_and]
                  exact (measurableSet_lt measurable_const measurable_fst).inter
                    ((measurableSet_le measurable_fst measurable_const).inter
                      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
                        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))
                · filter_upwards [] with w hw
                  rw [← hPhiF j w, ← hPhiLimit w]
          _ = κ.toReal * ∫ w in T2, (F j w - f w) ^ 2 ∂volume := hcomp
      have hscaledIntegral : Tendsto (fun j : {r : ℝ // 0 < r} =>
          ∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume)
          atTop (𝓝 0) := by
        rw [show (fun j : {r : ℝ // 0 < r} =>
          ∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume) =
          fun j => κ.toReal * ∫ w in T2, (F j w - f w) ^ 2 ∂volume from funext hscaledIntegralEq]
        simpa using hsmallIntegral.const_mul κ.toReal
      have hnormEq (j : {r : ℝ // 0 < r}) :
          GKEK.Internal.Cauchy.localLpNorm (fScaled ell j - fLimit ell) 2 Q2 =
            Real.sqrt (∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume) := by
        unfold GKEK.Internal.Cauchy.localLpNorm
        rw [kineticRegularityNoteRouteToRealELpNormTwo
          ((hfScaledMem ell j).sub (hfLimitMem ell))]
        rfl
      have hsqrt : Tendsto (fun j : {r : ℝ // 0 < r} =>
          Real.sqrt (∫ w in Q2, (fScaled ell j w - fLimit ell w) ^ 2 ∂volume))
          atTop (𝓝 0) := by
          convert (Real.continuous_sqrt.continuousAt.tendsto.comp hscaledIntegral) using 1
          · ext j
            rfl
          · simp
      simpa only [hnormEq] using hsqrt
    have hLimitRep : ∀ ell w, 0 < ell → ell < ell₀ →
        fLimit ell w = uLimit (GKEK.Phase.mk
          (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q) (z.p + ell • w.2.p)) :=
      hlimitRep
    have hMrangeAE : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂μ2,
        0 ≤ fLimit ell w ∧ fLimit ell w ≤ 1 := by
      intro ell _ _
      exact Filter.Eventually.of_forall (hfLimitRange ell)
    have hMupper' : ∀ ell, 0 < ell → ell < ell₀ → ∀ᵐ w ∂μ2,
        fLimit ell w ≤ M ell := by
      intro ell _ _
      exact hMupper ell
    have hMleast' : ∀ ell, 0 < ell → ell < ell₀ → ∀ C : ℝ,
        (∀ᵐ w ∂μ2, fLimit ell w ≤ C) → M ell ≤ C := by
      intro ell _ _ C hC
      exact hMleast ell C hC
    have hsubScaled' : ∀ ell j, 0 < ell → ell < ell₀ →
        GKEK.IsKineticCylinderUpperBoundSubsolution 2 (by norm_num)
          (0, (0 : GKEK.Phase d)) γ ε (Bscaled ell) (fScaled ell j) := by
      intro ell j hell hEll
      exact hsubScaled ell hell hEll j
    have hcontractData := kineticRegularityNoteContraction hd U hUlip hU0 hUconf
      γ ε hγ hε A B hAB D hD z hz Bz Cε hBz hCε ell₀ hell₀ hell₀le
      (fun j => j) hkinf g hgrange henergyProfile fScaled hscale Bscaled hBscale
      hBbound hsubScaled' δ₀ ⟨hδ₀, hδ₀lt⟩ hgeometry fLimit uLimit hLimitRep
      (fun ell hell hEll => hfLimitMem ell) hstrongScaled M hMrangeAE hMupper' hMleast'
      e heNonneg he hupper
    obtain ⟨θ₀, hθ₀pos, hθ₀lt, hdrop⟩ := hcontractData
    let hkBundled : {r : ℝ // 0 < r} →
        {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1} :=
      fun j => ⟨hk j, hrange j⟩
    have hscaleSection : ∀ ell j w, 0 < ell → ell < ell₀ →
        fScaled ell j w = if D = A.1 then 1 - (hk j).1
          (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
            (z.p + ell • w.2.p)) else (hk j).1
          (GKEK.Phase.mk (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
            (z.p + ell • w.2.p)) := by
      intro ell j w _ _
      change uFamily j (GKEK.Phase.mk
        (z.q - (ell ^ 2 * w.1) • z.p - ell ^ 3 • w.2.q)
        (z.p + ell • w.2.p)) = _
      rw [huFormula]
    have hcontract : ∀ ell (hell : 0 < ell), ell < ell₀ → ∀ β : ℝ,
        0 < β → β < M ell → ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ᵐ w ∂volume.restrict
            (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
            fScaled ell j w ≤ (1 - θ₀) * (M ell + e ell j) + θ₀ * β := by
      intro ell hell hEll β hβ hβM
      exact (hdrop ell hell hEll).1 β hβ hβM
    have hzero : ∀ ell (hell : 0 < ell), ell < ell₀ → M ell = 0 →
        ∀ᶠ j : {r : ℝ // 0 < r} in atTop,
          ∀ᵐ w ∂volume.restrict
            (GKEK.kineticCylinder (1 / 40) (by norm_num) (0, (0 : GKEK.Phase d))),
            fScaled ell j w ≤ e ell j := by
      intro ell hell hEll hMzero
      exact (hdrop ell hell hEll).2.1 hMzero
    have hrecurrence : ∀ ell (_hell : 0 < ell), ell < ell₀ →
        M ((1 / 20 / 8) * ell) ≤ (1 - θ₀) * M ell := by
      intro ell hell hEll
      exact (hdrop ell hell hEll).2.2.2.2
    have hMnonneg' : ∀ ell, 0 < ell → ell < ell₀ → 0 ≤ M ell := by
      intro ell _ _
      exact hMnonneg ell
    have hsection := kineticRegularityNotePointwiseSection hd U hUlip hU0 hUconf
      γ ε hγ hε A B hAB D hD z hz hkBundled h hpoint ell₀ hell₀ θ₀
      ⟨hθ₀pos, hθ₀lt⟩ M e he fScaled hscaleSection hMnonneg' hcontract hzero hrecurrence
    by_cases hDA : D = A.1
    · refine ⟨?_, ?_⟩
      · simpa [hDA] using hsection.2.1
      · simpa [hDA] using hsection.1
    · refine ⟨?_, ?_⟩
      · simpa [hDA] using hsection.2.1
      · simpa [hDA] using hsection.1
  have hAresult : ∀ z ∈ frontier A.1, h z = 1 ∧ Tendsto h (𝓝 z) (𝓝 1) := by
    intro z hz
    have h := boundaryPoint A.1 (Or.inl rfl) z hz
    simpa using h
  have hBresult : ∀ z ∈ frontier B.1, h z = 0 ∧ Tendsto h (𝓝 z) (𝓝 0) := by
    intro z hz
    have h := boundaryPoint B.1 (Or.inr rfl) z hz
    have hBpoint : GKEK.Phase.mk qb (0 : GKEK.Pos d) ∈ B.1 := by
      rw [hB]
      change ‖qb - qb‖ ^ 2 + ‖(0 : GKEK.Pos d) + θB • (qb - qb)‖ ^ 2 ≤ rB ^ 2
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, smul_zero, add_zero]
      exact sq_nonneg rB
    have hBneA : B.1 ≠ A.1 := by
      intro hBA
      have hApoint : GKEK.Phase.mk qb (0 : GKEK.Pos d) ∈ A.1 := hBA ▸ hBpoint
      exact (Set.disjoint_left.mp hAB) hApoint hBpoint
    simpa [hBneA] using h
  exact ⟨hAresult, hBresult⟩

end GKEK.Internal.Capacity

end
