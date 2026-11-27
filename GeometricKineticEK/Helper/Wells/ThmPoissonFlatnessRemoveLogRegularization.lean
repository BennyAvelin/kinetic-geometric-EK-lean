/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalization
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalizedSup

/-! # Remove the logarithmic regularization from the Poisson flatness estimate -/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open scoped ContDiff Laplacian

namespace GKEK.Internal.Wells

private theorem poissonRemoveLog_segment_mem_cube {d : ℕ}
    (c xQ x : GKEK.Phase d) (r_q r_p t : ℝ)
    (hc : c ∈ phaseProductCube xQ r_q r_p)
    (hx : (∀ i : Fin d, |x.q i - xQ.q i| ≤ r_q) ∧
      ∀ i : Fin d, |x.p i - xQ.p i| ≤ r_p)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • c + t • x ∈ phaseProductCube xQ r_q r_p := by
  simp only [mem_phaseProductCube] at hc hx ⊢
  refine ⟨?_, ?_⟩
  · intro i
    have hform : ((1 - t) • c + t • x).q i - xQ.q i =
        (1 - t) * (c.q i - xQ.q i) + t * (x.q i - xQ.q i) := by
      simp [GKEK.Phase.q, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hform]
    have hca := hc.1 i
    have hxa := hx.1 i
    have hgapc : 0 < r_q - |c.q i - xQ.q i| := by linarith
    have hgapx : 0 ≤ r_q - |x.q i - xQ.q i| := by linarith
    have ht1' : 0 ≤ 1 - t := by linarith
    have ht1pos : 0 < 1 - t := by linarith
    have hgap : 0 < (1 - t) * (r_q - |c.q i - xQ.q i|) +
        t * (r_q - |x.q i - xQ.q i|) := by
      have hfirst := mul_pos ht1pos hgapc
      have hsecond := mul_nonneg ht0 hgapx
      linarith
    have hbound : |(1 - t) * (c.q i - xQ.q i) +
        t * (x.q i - xQ.q i)| ≤
          (1 - t) * |c.q i - xQ.q i| + t * |x.q i - xQ.q i| := by
      calc
        _ ≤ |(1 - t) * (c.q i - xQ.q i)| + |t * (x.q i - xQ.q i)| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_of_nonneg ht1', abs_mul, abs_of_nonneg ht0]
    have hstrict :
        (1 - t) * |c.q i - xQ.q i| + t * |x.q i - xQ.q i| < r_q := by
      have hsum : (1 - t) * (r_q - |c.q i - xQ.q i|) +
          t * (r_q - |x.q i - xQ.q i|) =
          r_q - ((1 - t) * |c.q i - xQ.q i| + t * |x.q i - xQ.q i|) := by
        ring
      linarith [hgap]
    exact (hbound.trans_lt hstrict)
  · intro i
    have hform : ((1 - t) • c + t • x).p i - xQ.p i =
        (1 - t) * (c.p i - xQ.p i) + t * (x.p i - xQ.p i) := by
      simp [GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hform]
    have hcp := hc.2 i
    have hxp := hx.2 i
    have hgapc : 0 < r_p - |c.p i - xQ.p i| := by linarith
    have hgapx : 0 ≤ r_p - |x.p i - xQ.p i| := by linarith
    have ht1' : 0 ≤ 1 - t := by linarith
    have ht1pos : 0 < 1 - t := by linarith
    have hgap : 0 < (1 - t) * (r_p - |c.p i - xQ.p i|) +
        t * (r_p - |x.p i - xQ.p i|) := by
      have hfirst := mul_pos ht1pos hgapc
      have hsecond := mul_nonneg ht0 hgapx
      linarith
    have hbound : |(1 - t) * (c.p i - xQ.p i) +
        t * (x.p i - xQ.p i)| ≤
          (1 - t) * |c.p i - xQ.p i| + t * |x.p i - xQ.p i| := by
      calc
        _ ≤ |(1 - t) * (c.p i - xQ.p i)| + |t * (x.p i - xQ.p i)| := abs_add_le _ _
        _ = _ := by
          rw [abs_mul, abs_of_nonneg ht1', abs_mul, abs_of_nonneg ht0]
    have hstrict :
        (1 - t) * |c.p i - xQ.p i| + t * |x.p i - xQ.p i| < r_p := by
      have hsum : (1 - t) * (r_p - |c.p i - xQ.p i|) +
          t * (r_p - |x.p i - xQ.p i|) =
          r_p - ((1 - t) * |c.p i - xQ.p i| + t * |x.p i - xQ.p i|) := by
        ring
      linarith [hgap]
    exact hbound.trans_lt hstrict

private theorem poissonRemoveLog_closureCube_subset_closedBall {d : ℕ}
    (U : GKEK.Pos d → ℝ) (q₀ : GKEK.Pos d) (ϱ b₁ b₂ b₃ r_q r_p : ℝ)
    (xQ : GKEK.Phase d) (Q : Set (GKEK.Phase d))
    (hQ : Q = phaseProductCube xQ r_q r_p)
    (hϱ : 0 < ϱ)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (_h_rq : 0 < r_q) (_h_rp : 0 < r_p)
    (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁}) :
    closure Q ⊆ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  have hx₀cube : x₀ ∈ phaseProductCube xQ r_q r_p := by simpa [hQ] using hx₀Q
  have hclosureCube : ∀ z ∈ closure Q,
      (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p := by
    have hQsubset : Q ⊆ {z | (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      intro z hz
      have hz' : (∀ i : Fin d, |z.q i - xQ.q i| < r_q) ∧
          ∀ i : Fin d, |z.p i - xQ.p i| < r_p := by
        simpa [hQ, phaseProductCube] using hz
      exact ⟨fun i => (hz'.1 i).le, fun i => (hz'.2 i).le⟩
    have hqcont : ∀ i : Fin d, Continuous (fun z : GKEK.Phase d => |z.q i - xQ.q i|) := by
      intro i
      fun_prop [GKEK.Phase.q]
    have hpcont : ∀ i : Fin d, Continuous (fun z : GKEK.Phase d => |z.p i - xQ.p i|) := by
      intro i
      fun_prop [GKEK.Phase.p]
    have hqclosed : IsClosed {z : GKEK.Phase d | ∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Iic.preimage (hqcont i)
    have hpclosed : IsClosed {z : GKEK.Phase d | ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_Iic.preimage (hpcont i)
    have hclosed : IsClosed {z : GKEK.Phase d | (∀ i : Fin d, |z.q i - xQ.q i| ≤ r_q) ∧
        ∀ i : Fin d, |z.p i - xQ.p i| ≤ r_p} := by
      rw [Set.ofPred_and]
      exact hqclosed.inter hpclosed
    exact fun z hz => closure_minimal hQsubset hclosed hz
  intro x hxcl
  by_contra hxball
  have hdist : ϱ < dist x₀ x := by simpa [x₀, dist_comm] using hxball
  have hdistpos : 0 < dist x₀ x := lt_trans hϱ hdist
  let t : ℝ := ϱ / dist x₀ x
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_one hdistpos).2 hdist
  let y : GKEK.Phase d := (1 - t) • x₀ + t • x
  have hyQcube : y ∈ phaseProductCube xQ r_q r_p := by
    dsimp [y]
    exact poissonRemoveLog_segment_mem_cube x₀ xQ x r_q r_p t
      hx₀cube (hclosureCube x hxcl) ht0 ht1
  have hyQ : y ∈ Q := by simpa [hQ] using hyQcube
  have hycl : y ∈ closure Q := subset_closure hyQ
  have hdistY : dist y x₀ = ϱ := by
    have hysub : y - x₀ = t • (x - x₀) := by
      dsimp [y]
      module
    calc
      dist y x₀ = ‖y - x₀‖ := dist_eq_norm _ _
      _ = ‖t • (x - x₀)‖ := by rw [hysub]
      _ = t * dist x₀ x := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, dist_eq_norm]
        rw [norm_sub_rev]
      _ = ϱ := by
        dsimp [t]
        field_simp [ne_of_gt hdistpos]
  have hylo := hQsub hycl
  have hyhi := hlevels.2.2.2 y hdistY
  have hb13 : b₁ < b₃ := lt_trans hlevels.2.1 hlevels.2.2.1
  change GKEK.ham U y < b₁ at hylo
  linarith

private theorem poissonRemoveLogAdjointZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (φ : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (_hφ : ContDiff ℝ ∞ φ) (hx : x ∉ tsupport φ) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := by
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    have hys : y ∉ Function.support φ := fun hys => hy (subset_tsupport φ hys)
    simp only [Function.support, Set.mem_ofPred_eq, ne_eq, not_not] at hys
    exact hys
  have hzeroCD : ContDiff ℝ ∞ (fun _ : GKEK.Phase d => (0 : ℝ)) := contDiff_const
  have hqmap : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hpmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hqEq : (fun q : GKEK.Pos d => φ (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      (fun _ => (0 : ℝ)) := hzero.comp_tendsto hqmap.continuous.continuousAt
  have hpEq : (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun _ => (0 : ℝ)) := hzero.comp_tendsto hpmap.continuous.continuousAt
  have hqGrad : GKEK.gradQ (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x) = 0 := by
    change gradient (fun q => φ (GKEK.Phase.mk q x.p)) x.q = 0
    rw [hqEq.gradient_eq]
    simp
  have hpGrad : GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x) = 0 := by
    change gradient (fun p => φ (GKEK.Phase.mk x.q p)) x.p = 0
    rw [hpEq.gradient_eq]
    simp
  have hLap : GKEK.lapP (fun z : ℝ × GKEK.Phase d => φ z.2) (0, x) = 0 := by
    change Δ (fun p => φ (GKEK.Phase.mk x.q p)) x.p = 0
    simpa using (InnerProductSpace.laplacian_congr_nhds hpEq).self_of_nhds
  have hφx : φ x = 0 := hzero.self_of_nhds
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hqGrad, hpGrad, hLap, hφx]

/-- **The remove log regularization step in the proof of Theorem (thm:poisson-flatness)**. The
positive regularized geometric means have a positive limit, and the normalized pointwise estimate
passes to that limit. -/
theorem poisson_flatness_remove_log_regularization {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧ ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q V : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q))
    (V' : Set (GKEK.Phase d)) (hV'_open : IsOpen V')
    (hV'_bounded : Bornology.IsBounded V')
    (hVclosure' : closure V ⊆ V') (hV'Q : closure V' ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ T : GKEK.Phase d → ℝ,
        GKEK.IsLocalPoissonSolution D U γ ε T →
        (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
        ∃ T' : GKEK.Phase d → ℝ,
          ContinuousOn T' D ∧
          (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
          (∀ x ∈ D, 0 ≤ T' x) ∧
          ∃ M : ℝ, 0 < M ∧
            Filter.Tendsto
              (fun δ : ℝ => Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T' x + δ) ∂volume))
              (𝓝[>] (0 : ℝ)) (𝓝 M) ∧
            ∀ x ∈ V, |T' x / M - 1| ≤
              C * ε ^ (-(3 * (d : ℝ) / 2)) *
                Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) := by
  classical
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q₀ 0
  have hQball := poissonRemoveLog_closureCube_subset_closedBall U q₀ ϱ b₁ b₂ b₃
    r_q r_p xQ Q hQ hϱ hlevels h_rq h_rp hx₀Q hQsub
  have hQ_D : closure Q ⊆ D := hQball.trans hballD
  have hQcompact : IsCompact (closure Q) := by
    apply (ProperSpace.isCompact_closedBall x₀ ϱ).of_isClosed_subset isClosed_closure
    exact hQball
  have hV_D : V ⊆ D := by
    intro x hx
    have hxcl : x ∈ closure V := subset_closure hx
    have hxV' : x ∈ closure V' := subset_closure (hVclosure' hxcl)
    exact hQ_D (subset_closure (hV'Q hxV'))
  obtain ⟨C, hC, ε₀, hε₀, hε₀le, hsup⟩ :=
    poisson_normalized_sup hd U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ
      hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q
      hQsub hV_open hx₀V hVQ hΔ V' hV'_open hV'_bounded hVclosure' hV'Q
  refine ⟨C, hC, ε₀, hε₀, hε₀le, ?_⟩
  intro ε hε hεsmall T hT hTnonneg
  obtain ⟨T', hT'cont, hT'ae, hT'nonneg, hnorm⟩ :=
    hsup ε hε hεsmall T hT hTnonneg
  let Mδ : ℝ → ℝ := fun δ =>
    Real.exp ((volume Q).toReal⁻¹ * ∫ x in Q, Real.log (T' x + δ) ∂volume)
  have hlogIntegrable : ∀ δ, 0 < δ →
      IntegrableOn (fun x => Real.log (T' x + δ)) Q volume := by
    intro δ hδ
    have hgeo := poisson_flatness_geometric_mean hd U hU_lip γ ε hγ hε
      D hD_open T hT hTnonneg xQ r_q r_p h_rq h_rp
      (by simpa [hQ] using hQcompact) (by simpa [hQ] using hQ_D) δ hδ
    have hgeoLog : IntegrableOn (fun x => Real.log (T x + δ)) Q volume := by
      simpa [hQ] using hgeo.1
    have hTaeQ : T' =ᵐ[volume.restrict Q] T :=
      hT'ae.filter_mono (ae_mono (Measure.restrict_mono_set volume
        (subset_trans subset_closure hQ_D)))
    have hcongr : (fun x => Real.log (T' x + δ)) =ᵐ[volume.restrict Q]
        (fun x => Real.log (T x + δ)) := by
      filter_upwards [hTaeQ] with x hx
      simp [hx]
    exact hgeoLog.congr hcongr.symm
  have hMmono : MonotoneOn Mδ (Ioi 0) := by
    intro δ₁ hδ₁ δ₂ hδ₂ hδ₁₂
    have hlogmono :
        ∫ x in Q, Real.log (T' x + δ₁) ∂volume ≤
          ∫ x in Q, Real.log (T' x + δ₂) ∂volume := by
      apply integral_mono_ae (hlogIntegrable δ₁ hδ₁) (hlogIntegrable δ₂ hδ₂)
      filter_upwards [ae_restrict_mem hQ_open.measurableSet] with x hx
      have hTx : 0 ≤ T' x := hT'nonneg x (hQ_D (subset_closure hx))
      have hδ₁' : 0 < δ₁ := by simpa using hδ₁
      have hδ₂' : 0 < δ₂ := by simpa using hδ₂
      exact Real.log_le_log (add_pos_of_nonneg_of_pos hTx hδ₁') (by linarith)
    dsimp [Mδ]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left hlogmono (inv_nonneg.mpr (measureReal_nonneg))
  have hMbelow : BddBelow (Mδ '' Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro y ⟨δ, hδ, rfl⟩
    exact (Real.exp_pos _).le
  have hMlim : Tendsto Mδ (𝓝[>] (0 : ℝ))
      (𝓝 (sInf (Mδ '' Ioi 0))) :=
    hMmono.tendsto_nhdsGT hMbelow
  have hMnonneg : 0 ≤ sInf (Mδ '' Ioi 0) := by
    apply isClosed_Ici.mem_of_tendsto hMlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with δ hδ
    exact (Real.exp_pos _).le
  have hMpos : 0 < sInf (Mδ '' Ioi 0) := by
    by_contra hnot
    have hMzero : sInf (Mδ '' Ioi 0) = 0 := le_antisymm (le_of_not_gt hnot) hMnonneg
    have hMtoZero : Tendsto Mδ (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa [hMzero] using hMlim
    let E : ℝ := C * ε ^ (-(3 * (d : ℝ) / 2)) *
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))
    have hE : 0 ≤ E := by
      dsimp [E]
      positivity
    have hprod : Tendsto (fun δ => (1 + E) * Mδ δ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using hMtoZero.const_mul (1 + E)
    have hT'zero : ∀ x ∈ V, T' x = 0 := by
      intro x hxV
      have hupper : ∀ δ, 0 < δ → T' x ≤ (1 + E) * Mδ δ := by
        intro δ hδ
        have hpoint := (hnorm δ hδ).2.2 x hxV
        have hratio : (T' x + δ) / Mδ δ ≤ 1 + E := by
          have hle := le_trans (le_abs_self ((T' x + δ) / Mδ δ - 1)) hpoint
          linarith
        have hMδ : 0 < Mδ δ := Real.exp_pos _
        have hmul := (div_le_iff₀ hMδ).mp hratio
        linarith
      have hxnonneg : 0 ≤ T' x := hT'nonneg x (hV_D hxV)
      by_contra hxne
      have hTx : 0 < T' x := lt_of_le_of_ne hxnonneg (Ne.symm hxne)
      have hsmall : Set.Iio (T' x) ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds hTx
      have hevent : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), (1 + E) * Mδ δ < T' x :=
        hprod.eventually hsmall
      have hδposEv : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := by
        change ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi 0
        exact self_mem_nhdsWithin
      obtain ⟨δ, hδsmall, hδpos⟩ := (hevent.and hδposEv).exists
      exact (not_lt_of_ge (hupper δ hδpos)) hδsmall
    have hVnonempty : ∃ x, x ∈ V := ⟨x₀, by simpa [x₀] using hx₀V⟩
    obtain ⟨x, hxV⟩ := hVnonempty
    let s := V ∩ D
    have hs : s ∈ 𝓝 x := by
      apply Filter.inter_mem
      · exact hV_open.mem_nhds hxV
      · exact hD_open.mem_nhds (hV_D hxV)
    obtain ⟨φ, hφsupport, hφcompact, hφsmooth, hφrange, hφx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hs
    have hφtest : GKEK.IsPhaseTest φ := ⟨hφsmooth, hφcompact⟩
    have hφsupportD : tsupport φ ⊆ D := hφsupport.trans inter_subset_right
    have hφnonneg : ∀ y, 0 ≤ φ y := by
      intro y
      exact (hφrange ⟨y, rfl⟩).1
    have hφcont : Continuous φ := hφsmooth.continuous
    have hφintpos : 0 < ∫ y, φ y ∂volume :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφcont hφcompact
        hφnonneg (by rw [hφx]; norm_num)
    have hφopzero : ∀ y, y ∉ tsupport φ →
        GKEK.phaseLebesgueAdjointFor .forward U γ ε φ y = 0 := by
      intro y hy
      exact poissonRemoveLogAdjointZeroOutside U γ ε φ y hφsmooth hy
    have hleftzero :
        (∫ y in D, T y *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ y) ∂volume) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hT'ae] with y hTy
      by_cases hy : y ∈ tsupport φ
      · have hyV : y ∈ V := hφsupport hy |>.1
        have hTy' : T y = 0 := hTy.symm.trans (hT'zero y hyV)
        simp [hTy']
      · simp [hφopzero y hy]
    have hrightEq : (∫ y in D, (fun _ : GKEK.Phase d => (1 : ℝ)) y * φ y ∂volume) =
        ∫ y, φ y ∂volume := by
      rw [show (fun y : GKEK.Phase d => (1 : ℝ) * φ y) = φ by funext y; ring]
      calc
        ∫ y in D, φ y ∂volume = ∫ y, D.indicator φ y ∂volume :=
          (integral_indicator hD_open.measurableSet).symm
        _ = ∫ y, φ y ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          by_cases hyD : y ∈ D
          · simp [hyD]
          · have hySupport : y ∉ tsupport φ := fun hys => hyD (hφsupportD hys)
            simp [hyD, image_eq_zero_of_notMem_tsupport hySupport]
    have hweak := hT.2.2.2.2 φ hφtest hφsupportD
    rw [hleftzero, hrightEq] at hweak
    linarith
  let M : ℝ := sInf (Mδ '' Ioi 0)
  refine ⟨T', hT'cont, hT'ae, hT'nonneg, M, ?_, ?_, ?_⟩
  · exact hMpos
  · simpa [M] using hMlim
  · intro x hxV
    let E : ℝ := C * ε ^ (-(3 * (d : ℝ) / 2)) *
      Real.exp (-((b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε)))
    have hratio : Tendsto (fun δ => (T' x + δ) / Mδ δ - 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (T' x / M - 1)) := by
      have hδ : Tendsto (fun δ : ℝ => T' x + δ)
          (𝓝[>] (0 : ℝ)) (𝓝 (T' x)) := by
        have hbase' : Tendsto (fun δ : ℝ => T' x + δ)
            (𝓝 (0 : ℝ)) (𝓝 (T' x)) := by
          simpa only [add_zero, id_eq] using
            (tendsto_const_nhds.add (Filter.tendsto_id :
              Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
        exact hbase'.mono_left nhdsWithin_le_nhds
      have hdiv := hδ.div hMlim (ne_of_gt hMpos)
      simpa [M] using hdiv.sub_const 1
    have hvalues : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (T' x + δ) / Mδ δ - 1 ∈ Set.Icc (-E) E := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hbound := (hnorm δ hδ).2.2 x hxV
      exact abs_le.mp hbound
    have hlimval := isClosed_Icc.mem_of_tendsto hratio hvalues
    simpa [E, abs_le] using hlimval

end GKEK.Internal.Wells

end
