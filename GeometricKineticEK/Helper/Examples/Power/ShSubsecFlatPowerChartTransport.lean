/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkChartIdentities
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChart
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# Power-saddle chart transport
-/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open MeasureTheory Set

private theorem powerChartTransportRadialSource (d : ℕ) :
    (fun y : EuclideanSpace ℝ (Fin (d - 1)) => ‖y‖) 0 = 0 ∧
      (d = 1 ∨ ∃ W : Set (EuclideanSpace ℝ (Fin (d - 1))),
        IsOpen W ∧ Convex ℝ W ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ W ∧
          ConvexOn ℝ W (fun y : EuclideanSpace ℝ (Fin (d - 1)) => ‖y‖) ∧
          (∀ y ∈ W, 0 ≤ ‖y‖) ∧
          ∃ ρ > 0, IsCompact (closure {y | y ∈ W ∧ ‖y‖ < ρ}) ∧
            closure {y | y ∈ W ∧ ‖y‖ < ρ} ⊆ W) := by
  let V := EuclideanSpace ℝ (Fin (d - 1))
  dsimp only
  constructor
  · simp
  · right
    refine ⟨Metric.ball 0 1, Metric.isOpen_ball, convex_ball 0 1, ?_, ?_, ?_⟩
    · simp
    · exact convexOn_norm (convex_ball 0 1)
    · constructor
      · intro y hy
        exact norm_nonneg y
      · refine ⟨1 / 2, by norm_num, ?_, ?_⟩
        · let A : Set V := {y | y ∈ Metric.ball 0 1 ∧ ‖y‖ < 1 / 2}
          have hA : A ⊆ Metric.ball 0 (1 / 2) := by
            intro y hy
            rw [Metric.mem_ball, dist_zero_right]
            exact hy.2
          have hclosure : closure A ⊆ Metric.closedBall 0 (1 / 2) :=
            closure_minimal (hA.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
          simpa only [A] using
            (isCompact_closedBall (0 : V) (1 / 2)).of_isClosed_subset
              isClosed_closure hclosure
        · let A : Set V := {y | y ∈ Metric.ball 0 1 ∧ ‖y‖ < 1 / 2}
          have hA : A ⊆ Metric.ball 0 (1 / 2) := by
            intro y hy
            rw [Metric.mem_ball, dist_zero_right]
            exact hy.2
          have hclosure : closure A ⊆ Metric.closedBall 0 (1 / 2) :=
            closure_minimal (hA.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
          have hsubset : Metric.closedBall (0 : V) (1 / 2) ⊆ Metric.ball 0 1 := by
            intro y hy
            rw [Metric.mem_closedBall, dist_zero_right] at hy
            rw [Metric.mem_ball, dist_zero_right]
            linarith
          simpa only [A] using hclosure.trans hsubset

private theorem powerChartTransportFirstCoordinate {d : ℕ}
    (n w : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hnw : inner ℝ n w = 1) (hE : ∀ y, inner ℝ n (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    ∀ c, (WithLp.ofLp c).1 = inner ℝ n (P c) := by
  intro c
  have hc : c = WithLp.toLp 2 ((WithLp.ofLp c).1, (WithLp.ofLp c).2) :=
    (WithLp.toLp_ofLp (p := 2) c).symm
  rw [hc, hP]
  simp [inner_add_right, inner_smul_right, hnw, hE]

private def powerChartTransportZeroSection {d : ℕ} :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] GKEK.Chart (2 * d - 1) :=
  { toFun := fun y => WithLp.toLp 2 (0, y)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      change (0, x + y) = (0, x) + (0, y)
      simp
    map_smul' := by
      intro c y
      apply WithLp.ofLp_injective
      change (0, c • y) = c • (0, y)
      simp }

private def powerChartTransportTailProjection {d : ℕ} :
    GKEK.Chart (2 * d - 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)) :=
  { toFun := fun c => (WithLp.ofLp c).2
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }

set_option linter.style.longLine false
/-- Section (sh:subsec:flat-power): transport a supplied power-saddle chart to the oriented nested
product coordinates and preserve its stable sublevel and integral formulas. -/
theorem powerChartTransport {d : ℕ} (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (Λ m : ℝ) (hΛ : 0 < Λ) (hm : 2 < m) (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1)) (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) : let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0; let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1; let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2; let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y => Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m - Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) * inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m; ∃ E₀ P₀, GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E₀ P₀ (γ / (1 + γ ^ 2)) ∧ GKEK.Internal.Assembly.ekFrameDeterminant hd0 (GKEK.psNormal γ (GKEK.psDir Ψ)) E₀ = 1 ∧ GKEK.Internal.Assembly.ekChartDeterminant hd0 P₀ = 1 ∧ ∃ Φ₀ : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)))), (∀ y, Φ₀ y = WithLp.toLp 2 (inner ℝ (E₀ y) (GKEK.psTransverse γ (GKEK.psDir Ψ)), WithLp.toLp 2 ((WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).q)).2, (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).p)).2))) ∧ ∃ F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1)), MeasurePreserving F volume volume ∧ (∀ y, E y = E₀ (F y)) ∧ (∀ s y, P (WithLp.toLp 2 (s, y)) = P₀ (WithLp.toLp 2 (s, F y))) ∧ let coords : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) := fun y => let outer := WithLp.ofLp (Φ₀ (F y)); let inner := WithLp.ofLp outer.2; (outer.1, inner); MeasurePreserving coords volume (volume.prod (volume.prod volume)) ∧ (∀ y, let t := inner ℝ (E₀ (F y)) (GKEK.psTransverse γ (GKEK.psDir Ψ)); let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).q)).2; let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).p)).2; coords y = (t, (q', p'))) ∧ (∀ s y, let t := inner ℝ (E₀ y) (GKEK.psTransverse γ (GKEK.psDir Ψ)); let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).q)).2; let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).p)).2; let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv ((z + P₀ (WithLp.toLp 2 (s, y))).q - Ψ.symm 0)); let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv (z + P₀ (WithLp.toLp 2 (s, y))).p); qfull.1 = (GKEK.psL γ / γ) * s - t / GKEK.psL γ ∧ qfull.2 = q' ∧ pfull.1 = γ * t / GKEK.psL γ ∧ pfull.2 = p') ∧ (∀ s y, g s = (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s ∧ G y = (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) ∧ R s y = (fun s y => Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m - Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) * inner ℝ (E₀ y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m) s (F y)) ∧ (∀ I, ({s | g s < 4 * I}, {y | G y < I}) = ({s | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s < 4 * I}, F.symm '' {y | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 y < I})) ∧ (∀ rs, {y | G y < rs} = coords ⁻¹' {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) | γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs}) ∧ (∀ (rs : ℝ) (f : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) → ℝ), IntegrableOn f {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) | γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs} (volume.prod (volume.prod volume)) → ∫ y in {y | G y < rs}, f (coords y) = ∫ x in {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) | γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 + Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs}, f x ∂(volume.prod (volume.prod volume))) ∧ (∀ rs, (fun c => z + P c) '' (GKEK.Internal.Assembly.chartPairSet (d := d) ({s | g s < 4 * rs} ×ˢ {y | G y < rs})) = (fun c => z + P₀ c) '' (GKEK.Internal.Assembly.chartPairSet (d := d) ({s | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s < 4 * rs} ×ˢ {y | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 y < rs}))) ∧ (∀ (S : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (f : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ), MeasurableSet S → IntegrableOn f S volume → ∫ y in F.symm '' S, f (F y) = ∫ y in S, f y) ∧ (∀ (U : GKEK.Pos d → ℝ) (Hs : ℝ) (O : Set (GKEK.Pos d)), IsOpen O → Ψ.symm 0 ∈ O → EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m + Uperp (WithLp.ofLp (Ψ q)).2) O → ∀ s y, (z + P (WithLp.toLp 2 (s, y))).q ∈ O → GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hs - g s + G y + R s y) := by
  dsimp only
  rcases hchart with ⟨hn, hnp, hE, ha, hP⟩
  have hsource := powerChartTransportRadialSource d
  obtain ⟨E₀, P₀, hchart₀, hframe₀, hdet₀, hrest⟩ :=
    GKEK.Internal.Examples.Power.powerChart hd0 γ hγ Λ m hΛ hm Ψ
      (fun y : EuclideanSpace ℝ (Fin (d - 1)) => ‖y‖) hsource.1 hsource.2
  dsimp only at hrest
  rcases hrest with ⟨Φ₀, hΦ₀, hparts₀, _, _, _⟩
  rcases hchart₀ with ⟨hn₀, hnp₀, hE₀, ha₀, hP₀⟩
  let n : GKEK.Phase d := GKEK.psNormal γ (GKEK.psDir Ψ)
  let w : GKEK.Phase d := (γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n
  have hM : inner ℝ n (GKEK.Mγ γ n) = γ * ‖n.p‖ ^ 2 := by
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  have hcoef : γ / (1 + γ ^ 2) ≠ 0 := by positivity
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n ((γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM, ← ha]
    field_simp [hcoef]
  have hnw₀ : inner ℝ n w = 1 := by
    change inner ℝ n ((γ / (1 + γ ^ 2))⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM, ← ha₀]
    field_simp [hcoef]
  have hfirst : ∀ c : GKEK.Chart (2 * d - 1),
      (WithLp.ofLp c).1 = inner ℝ n (P c) :=
    powerChartTransportFirstCoordinate n w E P hnw hE hP
  have hP₀w : ∀ s y, P₀ (WithLp.toLp 2 (s, y)) = s • w + E₀ y := by
    intro s y
    simpa [w] using hP₀ s y
  have hidentities₀ := GKEK.Internal.Assembly.ekChartIdentities
    hd0 γ 1 hγ (GKEK.Phase.mk (Ψ.symm 0) 0) n E₀ P₀
    (γ / (1 + γ ^ 2)) w hn₀ hnp₀ hE₀ hframe₀
    hP₀w ha₀ rfl
  have hfirst₀ : ∀ c : GKEK.Chart (2 * d - 1),
      (WithLp.ofLp c).1 = inner ℝ n (P₀ c) := by
    intro c
    simpa using hidentities₀.2.2.2.2.1 (P₀ c)
  let Fmap := powerChartTransportTailProjection.comp
    (P₀.symm.toLinearMap.comp (P.toLinearMap.comp powerChartTransportZeroSection))
  have hfirst_zero (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      (WithLp.ofLp (P₀.symm (P (WithLp.toLp 2 (0, y))))).1 = 0 := by
    rw [hfirst₀, P₀.apply_symm_apply, hP]
    simpa only [inner_add_right, inner_smul_right, zero_mul, zero_add] using hE y
  have hchart_point (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      P₀.symm (P (WithLp.toLp 2 (0, y))) =
        WithLp.toLp 2 (0, Fmap y) := by
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext (hfirst_zero y) rfl
  have hEtransport (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      E y = E₀ (Fmap y) := by
    calc
      E y = P (WithLp.toLp 2 (0, y)) := by
        symm
        rw [hP]
        simp
      _ = P₀ (P₀.symm (P (WithLp.toLp 2 (0, y)))) :=
        (P₀.apply_symm_apply _).symm
      _ = P₀ (WithLp.toLp 2 (0, Fmap y)) := by rw [hchart_point]
      _ = E₀ (Fmap y) := by rw [hP₀]; simp
  have hFnorm (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : ‖Fmap y‖ = ‖y‖ := by
    calc
      ‖Fmap y‖ = ‖E₀ (Fmap y)‖ := (E₀.norm_map _).symm
      _ = ‖E y‖ := by rw [← hEtransport y]
      _ = ‖y‖ := E.norm_map y
  let Fli : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    { toLinearMap := Fmap
      norm_map' := by intro y; exact hFnorm y }
  have hFsurj : Function.Surjective Fli := by
    intro y₀
    let c : GKEK.Chart (2 * d - 1) := P.symm (E₀ y₀)
    have hcfirst : (WithLp.ofLp c).1 = 0 := by
      calc
        (WithLp.ofLp c).1 = inner ℝ n (P c) := hfirst c
        _ = inner ℝ n (E₀ y₀) := by simp [c]
        _ = 0 := hE₀ y₀
    have hc : c = WithLp.toLp 2 (0, (WithLp.ofLp c).2) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext hcfirst rfl
    have hPc : P (WithLp.toLp 2 (0, (WithLp.ofLp c).2)) = E₀ y₀ := by
      rw [← hc]
      simp [c]
    refine ⟨(WithLp.ofLp c).2, ?_⟩
    change Fmap (WithLp.ofLp c).2 = y₀
    apply E₀.injective
    rw [← hEtransport]
    calc
      E ((WithLp.ofLp c).2) = P (WithLp.toLp 2 (0, (WithLp.ofLp c).2)) := by
        symm
        rw [hP]
        simp
      _ = E₀ y₀ := hPc
  let F : EuclideanSpace ℝ (Fin (2 * d - 1)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (2 * d - 1)) := LinearIsometryEquiv.ofSurjective Fli hFsurj
  have hFapply (y : EuclideanSpace ℝ (Fin (2 * d - 1))) : F y = Fmap y := rfl
  have hEtransportF : ∀ y, E y = E₀ (F y) := by
    intro y
    rw [hFapply]
    exact hEtransport y
  have hPtransport : ∀ s y,
      P (WithLp.toLp 2 (s, y)) = P₀ (WithLp.toLp 2 (s, F y)) := by
    intro s y
    rw [hP s y, hP₀ s (F y), hEtransportF y]
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let coords : EuclideanSpace ℝ (Fin (2 * d - 1)) →
      ℝ × (EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1))) :=
    fun y =>
      let outer := WithLp.ofLp (Φ₀ (F y))
      let inner := WithLp.ofLp outer.2
      (outer.1, inner)
  have hcoords (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      coords y =
        (inner ℝ (E₀ (F y)) (GKEK.psTransverse γ (GKEK.psDir Ψ)),
          ((WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).q)).2,
            (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).p)).2)) := by
    dsimp only [coords]
    rw [hΦ₀ (F y)]
  have hparts : ∀ s y,
      let t := inner ℝ (E₀ y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
      let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).q)).2
      let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ y).p)).2
      let qfull := WithLp.ofLp
        (Ψ.linearIsometryEquiv ((z + P₀ (WithLp.toLp 2 (s, y))).q - Ψ.symm 0))
      let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv (z + P₀ (WithLp.toLp 2 (s, y))).p)
      qfull.1 = (GKEK.psL γ / γ) * s - t / GKEK.psL γ ∧
        qfull.2 = q' ∧ pfull.1 = γ * t / GKEK.psL γ ∧ pfull.2 = p' := by
    intro s y
    rcases hparts₀ s y with ⟨h1, h2, h3, h4, _⟩
    exact ⟨h1, h2, h3, h4⟩
  let V := EuclideanSpace ℝ (Fin (d - 1))
  let C₂ := WithLp 2 (V × V)
  let C := WithLp 2 (ℝ × C₂)
  let outer : C ≃ᵐ ℝ × C₂ := (MeasurableEquiv.toLp 2 (ℝ × C₂)).symm
  let innerUnwrap : C₂ ≃ᵐ V × V := (MeasurableEquiv.toLp 2 (V × V)).symm
  let flatten : ℝ × C₂ ≃ᵐ ℝ × (V × V) :=
    (MeasurableEquiv.refl ℝ).prodCongr innerUnwrap
  have hflattenMP : MeasurePreserving (flatten : ℝ × C₂ → ℝ × (V × V))
      (volume.prod volume) (volume.prod (volume.prod volume)) := by
    change MeasurePreserving (Prod.map id WithLp.ofLp) _ _
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (WithLp.volume_preserving_ofLp (U := V) (V := V))
  have houterMP : MeasurePreserving (outer : C → ℝ × C₂) volume
      (volume.prod volume) :=
    WithLp.volume_preserving_ofLp (U := ℝ) (V := C₂)
  have hcoordsMP : MeasurePreserving coords volume
      (volume.prod (volume.prod volume)) := by
    have h := hflattenMP.comp (houterMP.comp
      (Φ₀.measurePreserving.comp F.measurePreserving))
    have hfun : coords = flatten ∘ outer ∘ Φ₀ ∘ F := by
      funext y
      rfl
    rw [hfun]
    exact h
  have hcoordsEmbedding : MeasurableEmbedding coords := by
    have hFE : MeasurableEmbedding (fun y => Φ₀ (F y)) :=
      Φ₀.toHomeomorph.measurableEmbedding.comp F.toHomeomorph.measurableEmbedding
    have hOuter : MeasurableEmbedding (outer : C → ℝ × C₂) :=
      outer.measurableEmbedding
    have hFlatten : MeasurableEmbedding (flatten : ℝ × C₂ → ℝ × (V × V)) :=
      flatten.measurableEmbedding
    change MeasurableEmbedding (flatten ∘ outer ∘ Φ₀ ∘ F)
    exact hFlatten.comp (hOuter.comp hFE)
  have hprofile : ∀ s y,
      (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s =
        (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s ∧
      (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y =
        (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) ∧
      (Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
        Λ * |(GKEK.psL γ / γ) * s -
          (1 / GKEK.psL γ) * inner ℝ (E y)
            (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m) =
      (Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
        Λ * |(GKEK.psL γ / γ) * s -
          (1 / GKEK.psL γ) * inner ℝ (E₀ (F y))
            (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m) := by
    intro s y
    constructor
    · rfl
    constructor
    · change
        γ ^ 2 / (2 * GKEK.psL γ ^ 2) *
            (inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))) ^ 2 +
          Uperp (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 +
            ‖(WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2‖ ^ 2 / 2 = _
      rw [hEtransportF y]
      rfl
    · rw [hEtransportF y]
  have hstable : ∀ I,
      ({s | (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s < 4 * I},
        {y | (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < I}) =
      ({s | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s < 4 * I},
        F.symm '' {y | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 y < I}) := by
    intro I
    apply Prod.ext
    · ext s
      change (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s < 4 * I ↔
        (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s < 4 * I
      rw [(hprofile s 0).1]
    · ext y
      change (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < I ↔
        y ∈ F.symm '' {y | (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 y < I}
      constructor
      · intro hy
        refine ⟨F y, ?_, F.symm_apply_apply y⟩
        change (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) < I
        simpa only [(hprofile 0 y).2.1] using hy
      · rintro ⟨y₀, hy₀, hyy₀⟩
        have : y₀ = F y := by simpa using congrArg F hyy₀
        subst y₀
        change (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < I
        change (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) < I at hy₀
        simpa only [(hprofile 0 y).2.1] using hy₀
  have hsublevel : ∀ rs,
      {y | (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < rs} =
        coords ⁻¹' {x : ℝ × (V × V) |
          γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 +
            Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs} := by
    intro rs
    ext y
    rw [Set.mem_preimage]
    change (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < rs ↔
      γ ^ 2 / (2 * GKEK.psL γ ^ 2) * (coords y).1 ^ 2 +
        Uperp (coords y).2.1 + ‖(coords y).2.2‖ ^ 2 / 2 < rs
    rw [(hprofile 0 y).2.1, hcoords y]
    rfl
  have hintegral : ∀ (rs : ℝ)
      (f : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
        EuclideanSpace ℝ (Fin (d - 1))) → ℝ),
      IntegrableOn f {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
          EuclideanSpace ℝ (Fin (d - 1))) |
          γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 +
            Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs}
        (volume.prod (volume.prod volume)) →
      ∫ y in {y | (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y < rs}, f (coords y) =
        ∫ x in {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
            EuclideanSpace ℝ (Fin (d - 1))) |
          (γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 +
            Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs)}, f x
          ∂(volume.prod (volume.prod volume)) := by
    intro rs f _hf
    rw [hsublevel rs]
    simpa [V] using hcoordsMP.setIntegral_preimage_emb hcoordsEmbedding f
      {x : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
          EuclideanSpace ℝ (Fin (d - 1))) |
        γ ^ 2 / (2 * GKEK.psL γ ^ 2) * x.1 ^ 2 +
          Uperp x.2.1 + ‖x.2.2‖ ^ 2 / 2 < rs}
  have hFintegral : ∀ (S : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
      (f : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ), MeasurableSet S →
      IntegrableOn f S volume →
      ∫ y in F.symm '' S, f (F y) = ∫ y in S, f y := by
    intro S f hS hf
    have hpre : F ⁻¹' S = F.symm '' S := by
      ext y
      constructor
      · intro hy
        exact ⟨F y, hy, F.symm_apply_apply y⟩
      · rintro ⟨x, hx, hxy⟩
        have hx' : x = F y := by
          calc
            x = F (F.symm x) := (F.apply_symm_apply x).symm
            _ = F y := congrArg F hxy
        change F y ∈ S
        rw [← hx']
        exact hx
    rw [← hpre]
    exact F.measurePreserving.setIntegral_preimage_emb
      F.toHomeomorph.measurableEmbedding f S
  have hcanonical : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E₀ P₀
      (γ / (1 + γ ^ 2)) := ⟨hn₀, hnp₀, hE₀, ha₀, hP₀⟩
  refine ⟨E₀, P₀, hcanonical, hframe₀, hdet₀, Φ₀, hΦ₀, F,
    F.measurePreserving, hEtransportF, hPtransport, hcoordsMP, ?_, hparts,
    hprofile, hstable, hsublevel, hintegral, ?_, hFintegral, ?_⟩
  · exact hcoords
  · intro rs
    -- The chart image depends on the transverse set only through its transported image.
    ext x
    constructor
    · rintro ⟨c, ⟨v, hv, rfl⟩, rfl⟩
      rcases v with ⟨s, y⟩
      rcases hv with ⟨hs, hy⟩
      refine ⟨WithLp.toLp 2 (s, F y), ?_, ?_⟩
      · refine ⟨(s, F y), ⟨hs, ?_⟩, rfl⟩
        simpa only [Set.mem_ofPred_eq, (hprofile s y).2.1] using hy
      · change z + P₀ (WithLp.toLp 2 (s, F y)) =
          z + P (WithLp.toLp 2 (s, y))
        rw [hPtransport s y]
    · rintro ⟨c, ⟨v, hv, rfl⟩, rfl⟩
      rcases v with ⟨s, y₀⟩
      rcases hv with ⟨hs, hy₀⟩
      refine ⟨WithLp.toLp 2 (s, F.symm y₀), ?_, ?_⟩
      · refine ⟨(s, F.symm y₀), ⟨hs, ?_⟩, rfl⟩
        have hy : (GKEK.psProfiles γ Λ m Ψ Uperp E).2 (F.symm y₀) < rs := by
          change (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 y₀ < rs at hy₀
          have hyF : (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2
              (F (F.symm y₀)) < rs := by simpa using hy₀
          simpa only [(hprofile s (F.symm y₀)).2.1] using hyF
        simpa using hy
      · change z + P (WithLp.toLp 2 (s, F.symm y₀)) =
          z + P₀ (WithLp.toLp 2 (s, y₀))
        rw [hPtransport s (F.symm y₀), F.apply_symm_apply]
  · intro U Hs O hO hz hU s y hqO
    let x₀ := z + P₀ (WithLp.toLp 2 (s, F y))
    have hpoint : z + P (WithLp.toLp 2 (s, y)) = x₀ := by
      rw [hPtransport]
    have hqO₀ : x₀.q ∈ O := by
      rw [← hpoint]
      simpa [z] using hqO
    let t := inner ℝ (E₀ (F y))
      (GKEK.psTransverse γ (GKEK.psDir Ψ))
    let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).q)).2
    let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E₀ (F y)).p)).2
    let qfull := WithLp.ofLp
      (Ψ.linearIsometryEquiv (x₀.q - Ψ.symm 0))
    let pfull := WithLp.ofLp (Ψ.linearIsometryEquiv x₀.p)
    rcases hparts₀ s (F y) with ⟨hqfirst, hqtail, hpfirst, hptail, _⟩
    have hzero : Ψ (Ψ.symm 0) = 0 := by simp
    have hΨq : Ψ x₀.q = Ψ.linearIsometryEquiv (x₀.q - Ψ.symm 0) := by
      have h := Ψ.map_vsub x₀.q (Ψ.symm 0)
      simpa [hzero] using h.symm
    have hUq : U x₀.q = Hs - Λ * |qfull.1| ^ m + Uperp qfull.2 := by
      have h := hU hqO₀
      change U x₀.q = Hs - Λ * |(WithLp.ofLp (Ψ x₀.q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ x₀.q)).2 at h
      rw [hΨq] at h
      change U x₀.q = Hs - Λ * |qfull.1| ^ m + Uperp qfull.2
      exact h
    have hpnorm : ‖x₀.p‖ ^ 2 = pfull.1 ^ 2 + ‖pfull.2‖ ^ 2 := by
      calc
        ‖x₀.p‖ ^ 2 = ‖Ψ.linearIsometryEquiv x₀.p‖ ^ 2 := by
          rw [Ψ.linearIsometryEquiv.norm_map]
        _ = pfull.1 ^ 2 + ‖pfull.2‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          simp [pfull]
    calc
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = GKEK.ham U x₀ := by
        rw [hpoint]
      _ = Hs - (GKEK.psProfiles γ Λ m Ψ Uperp E₀).1 s +
          (GKEK.psProfiles γ Λ m Ψ Uperp E₀).2 (F y) +
          (Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
            Λ * |(GKEK.psL γ / γ) * s -
              (1 / GKEK.psL γ) * inner ℝ (E₀ (F y))
                (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m) := by
        rw [GKEK.ham, hUq, hpnorm]
        simp only [GKEK.psProfiles]
        rw [hqfirst, hqtail, hpfirst, hptail]
        ring_nf
      _ = Hs - (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s +
          (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y +
          (Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
            Λ * |(GKEK.psL γ / γ) * s -
              (1 / GKEK.psL γ) * inner ℝ (E y)
                (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m) := by
        rw [(hprofile s y).1, (hprofile s y).2.1, (hprofile s y).2.2]

set_option linter.style.longLine true
end GKEK.Internal.Examples.Power
