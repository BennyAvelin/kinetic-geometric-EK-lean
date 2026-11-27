/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShCorLinearCapacityApplication
public import GeometricKineticEK.Helper.Cusp.ShCorLinearGeneralForceWitnesses
public import GeometricKineticEK.Helper.Cusp.ShCorLinearSharpFromForce
public import GeometricKineticEK.Helper.Cusp.ShRemSaddleHeight

/-! # The linear force criterion and the original force specialization (Corollary (sh:cor:linear))

.

The first implication is the capacity application step in the proof of Corollary (sh:cor:linear)
(which already builds the general-force data of the general force witnesses step in the proof of
Corollary (sh:cor:linear) from the linear bounds and the two profile conditions). The final
implication unpacks the frozen `GKEK.CuspSaddle` into the geometry and separation package, the
unseparated geometry package, and the original force package, all with the same data, then applies
the sharp from force step in the proof of Corollary (sh:cor:linear) and Remark
(sh:rem:saddle-height). -/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Cusp

-- The packages are existential witnesses, not all mentioned in the conclusion.
set_option linter.unusedVariables false in
/-- The unseparated geometry package of a frozen `CuspSaddle` datum: the data of Assumption
(sh:ass:geometry) together with the separation and force data, repackaged. -/
private theorem cuspSaddle_packages {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (saddle : GKEK.CuspSaddle hd U qa qb) :
    ∃ (geo : CuspGeometrySeparation hd U qa qb) (geom : CuspGeometryData hd U)
      (orig : CuspOriginalForceData geom),
      geo.chart = geom.chart ∧ geo.height = geom.height ∧ geo.radius = geom.radius ∧
      geo.transverseDomain = geom.transverseDomain ∧ geo.unstable = geom.unstable ∧
      geo.transverse = geom.transverse := by
  obtain ⟨Ψ, Hs, a₀, r₀, rs, Y₀, g, G, ω, ha₀, hYo, hYc, hY0, hgc, hGc, hg0, hG0, hgz, hGz,
    hωm, hωn, hω0, hωs, hsplit, hr₀, hcpt, hsub, hrs, hrsle, hω8, hsep, hforce⟩ := saddle.data
  obtain ⟨ηs, ε₁, Os, hηs, hε₁, hqa, hqb, hc1, harea, hpatch, hslab, haway⟩ := hsep
  obtain ⟨a₁, C, ha₁, ha₁a₀, hprof, hlin⟩ := hforce
  let geom : CuspGeometryData hd U :=
    { chart := Ψ, height := Hs, radius := a₀, radius_pos := ha₀, transverseDomain := Y₀,
      transverseDomain_open := hYo, transverseDomain_convex := hYc,
      zero_mem_transverseDomain := hY0, unstable := g, transverse := G, modulus := ω,
      unstable_convex := hgc, transverse_convex := hGc, unstable_nonneg := hg0,
      transverse_nonneg := hG0, unstable_zero := hgz, transverse_zero := hGz,
      modulus_monotone := hωm, modulus_nonneg := hωn, modulus_zero := hω0,
      modulus_small := hωs, split := hsplit, compactRadius := r₀, compactRadius_pos := hr₀,
      compactSublevel := hcpt, compactSublevel_subset := hsub, saddleRadius := rs,
      saddleRadius_pos := hrs, saddleRadius_le := hrsle, modulus_eighth := hω8 }
  let geo : CuspGeometrySeparation hd U qa qb :=
    { chart := Ψ, height := Hs, radius := a₀, radius_pos := ha₀, transverseDomain := Y₀,
      transverseDomain_open := hYo, transverseDomain_convex := hYc,
      zero_mem_transverseDomain := hY0, unstable := g, transverse := G, modulus := ω,
      unstable_convex := hgc, transverse_convex := hGc, unstable_nonneg := hg0,
      transverse_nonneg := hG0, unstable_zero := hgz, transverse_zero := hGz,
      modulus_monotone := hωm, modulus_nonneg := hωn, modulus_zero := hω0,
      modulus_small := hωs, split := hsplit, compactRadius := r₀, compactRadius_pos := hr₀,
      compactSublevel := hcpt, compactSublevel_subset := hsub, saddleRadius := rs,
      saddleRadius_pos := hrs, saddleRadius_le := hrsle, modulus_eighth := hω8,
      separationGap := ηs, separationGap_pos := hηs, areaScale := ε₁, areaScale_pos := hε₁,
      separatingDomain := Os, qa_inside := hqa, qb_outside := hqb, separating_c1 := hc1,
      separating_area := harea, separator_patch := hpatch, negative_slab_inside := hslab,
      away_from_saddle := haway }
  have hlin' : ∀ᵐ z ∂(volume.restrict (Ioo (-a₁) a₁ ×ˢ Y₀)),
      |deriv (fun s => cuspMixedRemainder Ψ U Hs g G s z.2) z.1| ≤
        C * (|z.1| + Real.sqrt (G z.2)) ∧
      ‖gradient (fun y => cuspMixedRemainder Ψ U Hs g G z.1 y) z.2‖ ≤ C * |z.1| := hlin
  let orig : CuspOriginalForceData geom :=
    { a₁ := a₁, C := max C 0, a₁_pos := ha₁, a₁_lt := ha₁a₀,
      profile_monotone := fun σ hσ => (hprof σ hσ).1,
      profile_integrable := fun σ hσ => (hprof σ hσ).2,
      C_nonneg := le_max_right C 0,
      linear_force := by
        filter_upwards [hlin'] with z hz
        have hX : 0 ≤ |z.1| + Real.sqrt (G z.2) := by positivity
        have hY : 0 ≤ |z.1| := abs_nonneg _
        exact ⟨hz.1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hX),
          hz.2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hY)⟩ }
  exact ⟨geo, geom, orig, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The binder names are those of the manuscript statement; some are not mentioned in the conclusion.
set_option linter.unusedVariables false in
/-- Corollary (sh:cor:linear): under the common linear derivative bounds and the two profile
conditions for each sign, the general-force data exist and the capacity asymptotics and both branch
limits hold for the exact Wells selector; and a frozen cusp saddle with its original force package
gives geometry and separation, sharpness, the communication-height identity, and the linear and
profile conditions on the same data. -/
theorem cuspLinearCorollary {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) :
    (∀ (geo : CuspGeometrySeparation hd U qa qb) (hsharp : CuspSharpProfile geo.unstable)
        (lam γ : ℝ), GKEK.IsLevel U qa qb lam → 0 < γ →
      ∀ A B : Set (Phase d), GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B →
        Disjoint A B → ∀ a₁ C, 0 < a₁ → a₁ < geo.radius → 0 ≤ C →
        (∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
          ∀ᵐ z ∂(volume.restrict (Ioo 0 a₁ ×ˢ geo.transverseDomain)),
            |deriv (fun t => cuspMixedRemainder geo.chart U geo.height geo.unstable
              geo.transverse (σ * t) z.2) z.1| ≤ C * (z.1 + Real.sqrt (geo.transverse z.2)) ∧
            ‖gradient (fun y => cuspMixedRemainder geo.chart U geo.height geo.unstable
              geo.transverse (σ * z.1) y) z.2‖ ≤ C * z.1) →
        (∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
          (∫⁻ t in Ioc 0 a₁,
            (ENNReal.ofReal (Real.sqrt (geo.unstable (σ * t))))⁻¹ ∂volume) < (⊤ : ENNReal) ∧
          Filter.Tendsto (fun δ => geo.unstable (σ * δ) /
            cuspProfileAction (fun t => geo.unstable (σ * t)) δ *
              ∫ t in Ioc 0 δ, t / geo.unstable (σ * t) ∂volume)
            (nhdsWithin 0 (Ioo 0 a₁)) (nhds 0)) →
        ∃ force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable
          geo.transverse
          (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y),
        ∃ μA μB ηA ηB : ℝ → Measure (Phase d),
          (∀ ε, 0 < ε →
            IsFiniteMeasure (μA ε) ∧ IsFiniteMeasure (μB ε) ∧
            IsFiniteMeasure (ηA ε) ∧ IsFiniteMeasure (ηB ε) ∧
            μA ε ((frontier A)ᶜ) = 0 ∧ μB ε ((frontier B)ᶜ) = 0 ∧
            ηA ε ((frontier A)ᶜ) = 0 ∧ ηB ε ((frontier B)ᶜ) = 0 ∧
            (∀ φ, GKEK.IsPhaseTest φ →
              GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
                (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
                  (∫ x, φ x ∂(μA ε)) - ∫ x, φ x ∂(μB ε)) ∧
            GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
              (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε) ∧
            GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) = μA ε (frontier A)) ∧
          (∀ ε, 0 < ε → GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤) ∧
          Filter.Tendsto
            (fun ε => GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) /
              ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
            (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
          Filter.Tendsto
            (fun ε => GKEK.capCusp hd U A B ε /
              ENNReal.ofReal (cuspCapacityScale geo.height geo.saddleRadius ε geo.transverse))
            (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
          ∀ P T, 0 < P → 0 ≤ T →
            Filter.Tendsto (fun ε => cuspPositiveBranchSup geo.chart
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
              {y | geo.transverse y < geo.saddleRadius}
              (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
              (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
            Filter.Tendsto (fun ε => cuspNegativeBranchSup geo.chart
              (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
              {y | geo.transverse y < geo.saddleRadius}
              (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
              (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    ∀ saddle : GKEK.CuspSaddle hd U qa qb,
      ∃ geo : CuspGeometrySeparation hd U qa qb, ∃ geom : CuspGeometryData hd U,
      ∃ orig : CuspOriginalForceData geom,
        GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) = geo.height ∧
        geo.chart = geom.chart ∧ geo.height = geom.height ∧ geo.radius = geom.radius ∧
        geo.transverseDomain = geom.transverseDomain ∧ geo.unstable = geom.unstable ∧
        geo.transverse = geom.transverse ∧ CuspSharpProfile geo.unstable ∧
        (∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
          (∀ᵐ z ∂(volume.restrict (Ioo 0 orig.a₁ ×ˢ geom.transverseDomain)),
            |deriv (fun t => cuspMixedRemainder geom.chart U geom.height geom.unstable
              geom.transverse (σ * t) z.2) z.1| ≤
                orig.C * (z.1 + Real.sqrt (geom.transverse z.2)) ∧
            ‖gradient (fun y => cuspMixedRemainder geom.chart U geom.height geom.unstable
              geom.transverse (σ * z.1) y) z.2‖ ≤ orig.C * z.1) ∧
          (∀ σ, σ ∈ ({-1, 1} : Set ℝ) →
            (∫⁻ t in Ioc 0 orig.a₁,
              (ENNReal.ofReal (Real.sqrt (geom.unstable (σ * t))))⁻¹ ∂volume) <
                (⊤ : ENNReal) ∧
            Filter.Tendsto (fun δ => geom.unstable (σ * δ) /
              cuspProfileAction (fun t => geom.unstable (σ * t)) δ *
                ∫ t in Ioc 0 δ, t / geom.unstable (σ * t) ∂volume)
              (nhdsWithin 0 (Ioo 0 orig.a₁)) (nhds 0))) := by
  refine ⟨?_, ?_⟩
  · intro geo hsharp lam γ hlevel hγ A B hA hB hAB a₁ C ha₁ ha₁geo hC hlinear hprofile
    exact cuspLinearCapacityApplication hd U qa qb geo hsharp hstand lam γ hlevel hγ A B hA hB
      hAB a₁ C ha₁ ha₁geo hC hlinear hprofile
  · intro saddle
    obtain ⟨geo, geom, orig, hchart, hheight, hradius, hdom, hunst, htrans⟩ :=
      cuspSaddle_packages hd U qa qb saddle
    have hsharp := cuspSharpFromOriginalForce geom orig hstand.lip
    refine ⟨geo, geom, orig, (cuspSaddleHeight hd U qa qb geo hstand).1, hchart, hheight, hradius,
      hdom, hunst, htrans, hunst ▸ hsharp.1, fun σ hσ => ⟨(hsharp.2 σ hσ).2.2 σ hσ, ?_⟩⟩
    intro τ hτ
    exact ⟨(hsharp.2 τ hτ).1, (hsharp.2 τ hτ).2.1⟩

end GKEK.Internal.Cusp

end
