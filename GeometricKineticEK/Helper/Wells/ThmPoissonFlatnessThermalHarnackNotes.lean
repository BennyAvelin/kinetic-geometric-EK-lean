/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessGeometricMean
public import GeometricKineticEK.Helper.Wells.ItemThermalProjection
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessLaterCylinderInfimum
public import GeometricKineticEK.Helper.Wells.EqPoissonNormalization
public import GeometricKineticEK.Helper.Regularity.KrSecInterfacePoissonThermalPair
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.CenteredCylinderData
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.SourceData
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes.BoundedPullback

/-! # Thermal-scale Poisson Harnack estimate via Theorem C -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem poissonHarnack_essInf_eq_sSup_aeLower {α : Type*}
    [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    essInf f μ = sSup {b : ℝ | ∀ᵐ x ∂μ, b ≤ f x} := by
  rw [essInf_eq_sSup]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, ae_iff, not_le]

private theorem poissonHarnack_essSup_eq_sInf_aeUpper {α : Type*}
    [MeasurableSpace α] (f : α → ℝ) (μ : Measure α) :
    essSup f μ = sInf {b : ℝ | ∀ᵐ x ∂μ, f x ≤ b} := by
  rw [essSup_eq_sInf]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, ae_iff, not_le]

set_option linter.unusedVariables false in
/-- **The thermal harnack notes step in the proof of Theorem (thm:poisson-flatness)**. The fixed
strong Harnack pair of Theorem C, the thermal projection, the later-cylinder infimum, and the
uniform normalized-source estimate give the earlier-cylinder bound. -/
theorem poisson_flatness_thermal_harnack_notes {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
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
    (hV'_bounded : Bornology.IsBounded V') (hVclosure' : closure V ⊆ V')
    (hV'Q : closure V' ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, ∃ hε₀le : ε₀ ≤ 1, 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀),
        ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            (∀ x ∈ D, 0 ≤ T' x) ∧
            ∀ δ : ℝ, 0 < δ → ∀ xbar ∈ closure V',
              let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T' x + δ) ∂volume)
              let r₀ : ℝ := 1 / 20
              let a : ℝ := r₀ / 4
              let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
                (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
              let Qminus := GKEK.kineticCylinder a (by positivity)
                (r₀ ^ 2 / 32, (0 : GKEK.Phase d))
              let Qplus := GKEK.kineticCylinder a (by positivity)
                (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d))
              let Qambient := GKEK.kineticOpenCylinder 1 (by norm_num)
                (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d))
              (volume Qplus > 0) ∧
              (∀ z ∈ Qambient, (Φ z).2 ∈ Q) ∧
              (∀ᵐ z ∂(volume.restrict Qminus),
                (T' (Φ z).2 + δ) / Mδ ≤ C) := by
  classical
  obtain ⟨hQsubD, Bsource, hBsource, hSource⟩ :=
    GKEK.Internal.Wells.poisson_harnack_source_data hd U hU_lip γ hγ q₀
      hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ
      hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
  let r₀ : ℝ := 1 / 20
  let a : ℝ := r₀ / 4
  let tPlus : ℝ := 77 / 32 * r₀ ^ 2
  let QplusOpen : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder a (by positivity) (tPlus, (0 : GKEK.Phase d))
  let QplusClosed : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder a (by positivity) (tPlus, (0 : GKEK.Phase d))
  let Qambient : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticOpenCylinder 1 (by norm_num) (tPlus, (0 : GKEK.Phase d))
  have ha : 0 < a := by positivity
  obtain ⟨hQplusOpen, hQplusBounded, hQplusOpenVol, hQplusTimeRaw,
      hQplusMeasureEq⟩ :=
    GKEK.Internal.Wells.poisson_harnack_centered_cylinder_data a ha tPlus
  have hQplusVol : 0 < volume QplusClosed := by
    have hvol : volume QplusClosed = volume QplusOpen := by
      simpa [QplusClosed, QplusOpen] using
        congrArg (fun μ : Measure (ℝ × GKEK.Phase d) => μ Set.univ)
          hQplusMeasureEq
    rw [hvol]
    exact hQplusOpenVol
  have hQplusTimeBounded : Bornology.IsBounded (Prod.fst '' QplusOpen) :=
    hQplusBounded.image_fst
  have hQplusTime : volume (Prod.fst '' QplusOpen) ≤
      ENNReal.ofReal (a ^ 2) := by
    simpa [QplusOpen] using hQplusTimeRaw
  obtain ⟨Cinf, hCinf, εinf, hεinf, hεinfle, hLater⟩ :=
    GKEK.Internal.Wells.poisson_flatness_later_cylinder_infimum
      U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier
      b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub
      hV_open hx₀V hVQ hΔ V' hV'_open hV'_bounded hVclosure' hV'Q
      QplusOpen hQplusOpen hQplusBounded hQplusTimeBounded hQplusOpenVol
  have hKcompact : IsCompact (closure V') :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hV'_bounded.closure
  have hKsubD : closure V' ⊆ D :=
    hV'Q.trans (subset_closure.trans hQsubD)
  obtain ⟨hQambientOpen, hQambientBounded, hQambientVol,
      hQambientTimeRaw, _⟩ :=
    GKEK.Internal.Wells.poisson_harnack_centered_cylinder_data
      (d := d) 1 (by norm_num) tPlus
  have hQambientTime : volume (Prod.fst '' Qambient) ≤ ENNReal.ofReal 1 := by
    simpa [Qambient] using hQambientTimeRaw
  obtain ⟨Kproj, hKprojCompact, hKprojD, εproj, hεproj, hεprojle,
      hProjection⟩ :=
    GKEK.Internal.Wells.thermal_projection (closure V') Q hKcompact hV'Q
      hQ_open Qambient hQambientOpen hQambientBounded 1 (by norm_num)
      hQambientTime
  have hεprojle1 : εproj ≤ 1 := hεprojle
  have hzero : (0 : GKEK.Phase d) = GKEK.Phase.mk 0 0 := by
    apply WithLp.ofLp_injective
    rfl
  have hQambientPair : Qambient =
      GKEK.kineticOpenCylinder 1 (by norm_num)
        ((19 / 8 + 1 / 32 : ℝ) * (1 / 20 : ℝ) ^ 2,
          GKEK.Phase.mk 0 0) := by
    dsimp [Qambient]
    congr 1
    exact Prod.ext (by norm_num [tPlus, r₀]) hzero
  have hQambientCompact : IsCompact (closure Qambient) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hQambientBounded.closure
  have hKsubD' : closure V' ⊆ D := hKsubD
  obtain ⟨εpair, hεpairle1, hεpair, Bstar, Char, hBstar, hChar,
      hThermalPair⟩ :=
    GKEK.Internal.Regularity.poissonThermalPair hd γ hγ U hU_lip
      (closure V') D hKcompact hKsubD' hD_open Qambient
      hQambientOpen hQambientBounded hQambientCompact
      hQambientPair hQambientTime
  let ε₀ : ℝ := min εinf (min εproj εpair)
  have hε₀le : ε₀ ≤ 1 :=
    le_trans (min_le_left _ _) hεinfle
  have hε₀pos : 0 < ε₀ := lt_min hεinf (lt_min hεproj hεpair)
  let C : ℝ := Char * (Real.exp 1 + Bsource)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ε₀, hε₀le, hε₀pos, ?_⟩
  intro ε hε hεsmall T hT hTnonneg
  have hεle1 : ε ≤ 1 := le_trans (le_of_lt hεsmall) hε₀le
  have hεinfsmall : ε < εinf :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεprojsmall : ε ≤ εproj := by
    apply le_trans (le_of_lt hεsmall)
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεpairSmall : ε ≤ εpair := by
    apply le_trans (le_of_lt hεsmall)
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨T', hTcont, hTae, hTnonneg', hLaterFor⟩ :=
    hLater ε hε hεinfsmall T hT hTnonneg
  have hTnonnegAE : ∀ᵐ x ∂(volume.restrict D), 0 ≤ T' x := by
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
    exact hTnonneg' x hx
  have hSourceFor := hSource ε hε hεle1 T T' hT hTcont hTae hTnonneg'
  have hT'local : GKEK.IsLocalPoissonSolution D U γ ε T' := hSourceFor.1
  refine ⟨T', hTcont, hTae, hTnonneg', ?_⟩
  intro δ hδ xbar hxbar
  dsimp only
  let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
    ∫ x in Q, Real.log (T' x + δ) ∂volume)
  have hMδ : 0 < Mδ := Real.exp_pos _
  have hsourceBound : ε / Mδ ≤ Bsource := by
    simpa [Mδ] using (hSourceFor.2 δ hδ)
  have hprojection : ∀ z ∈ Qambient,
      (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl)
        hε (le_trans (le_of_lt hεsmall) hε₀le) z).2 ∈ Q := by
    intro z hz
    exact hKprojD (hProjection xbar hxbar (-1) (Or.inr rfl)
      ε hε hεprojsmall z hz)
  obtain ⟨hImage, hPairFor⟩ :=
    hThermalPair xbar hxbar ε hε hεpairSmall
  have hresult := hPairFor T' T' hTcont Filter.EventuallyEq.rfl T'
    hT'local.1 hT'local.2 hTnonnegAE Filter.EventuallyEq.rfl δ Mδ hδ hMδ
  rcases hresult with
    ⟨_, _, _, _, hQminusSub, hQplusSub, hHarnack, _⟩
  let Qminus : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder a (by positivity)
      (r₀ ^ 2 / 32, (0 : GKEK.Phase d))
  let Qplus : Set (ℝ × GKEK.Phase d) := QplusClosed
  let QminusPair : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder a (by positivity)
      ((1 / 32 : ℝ) * r₀ ^ 2, GKEK.Phase.mk 0 0)
  let QplusPair : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder a (by positivity)
      ((19 / 8 + 1 / 32 : ℝ) * r₀ ^ 2, GKEK.Phase.mk 0 0)
  have hQminusEq : Qminus = QminusPair := by
    dsimp [Qminus, QminusPair]
    congr 1
    apply Prod.ext
    · ring
    · exact hzero
  have hQplusEq : Qplus = QplusPair := by
    dsimp [Qplus, QplusClosed, QplusPair, tPlus]
    congr 1
    apply Prod.ext
    · ring
    · exact hzero
  have hQminusSubClosure : Qminus ⊆ closure Qambient := by
    rw [hQminusEq]
    exact hQminusSub
  have hImage' : Set.image
      (GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl)
        hε (le_trans (le_of_lt hεsmall) hε₀le)) (closure Qambient) ⊆
        {z : ℝ × GKEK.Phase d | z.2 ∈ D} := by
    simpa [Qambient] using hImage
  have hbounded :=
    GKEK.Internal.Wells.poisson_harnack_bounded_pullback xbar ε hε hεle1
      D T' hTcont δ Mδ hMδ Qminus (closure Qambient) hQambientCompact
      hQminusSubClosure hImage' 
  let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε (Or.inr rfl)
    hε (le_trans (le_of_lt hεsmall) hε₀le)
  let ratio : ℝ × GKEK.Phase d → ℝ := fun z => (T' (Φ z).2 + δ) / Mδ
  have hessInf : essInf ratio (volume.restrict Qplus) ≤ Real.exp 1 := by
    rcases hLaterFor δ hδ xbar hxbar with ⟨_, _, _, _, hessInfOpen⟩
    have hessInfOpen' : essInf ratio (volume.restrict QplusOpen) ≤ Real.exp 1 := by
      simpa [ratio, Φ, QplusOpen, r₀, a, tPlus, Mδ] using hessInfOpen
    rw [hQplusMeasureEq]
    exact hessInfOpen'
  have hlower : sSup {b : ℝ | ∀ᵐ z ∂(volume.restrict Qplus), b ≤ ratio z} ≤
      Real.exp 1 := by
    rw [← poissonHarnack_essInf_eq_sSup_aeLower]
    exact hessInf
  have hHarnackPair :
      sInf {b : ℝ | ∀ᵐ z ∂(volume.restrict QminusPair), ratio z ≤ b} ≤
      Char * (sSup {b : ℝ | ∀ᵐ z ∂(volume.restrict QplusPair), b ≤ ratio z} +
        ε / Mδ) := by
    simpa [ratio, QminusPair, QplusPair, r₀, a, tPlus] using hHarnack
  have hHarnackTarget := hHarnackPair
  rw [← hQminusEq, ← hQplusEq] at hHarnackTarget
  have hHarnack' : essSup ratio (volume.restrict Qminus) ≤
      Char * (sSup {b : ℝ | ∀ᵐ z ∂(volume.restrict Qplus), b ≤ ratio z} +
        ε / Mδ) := by
    rw [poissonHarnack_essSup_eq_sInf_aeUpper]
    simpa [ratio] using hHarnackTarget
  have hessSup : essSup ratio (volume.restrict Qminus) ≤ C := by
    dsimp [C]
    calc
      essSup ratio (volume.restrict Qminus) ≤
          Char * (sSup {b : ℝ | ∀ᵐ z ∂(volume.restrict Qplus), b ≤ ratio z} +
            ε / Mδ) := hHarnack'
      _ ≤ Char * (Real.exp 1 + Bsource) :=
        mul_le_mul_of_nonneg_left (add_le_add hlower hsourceBound) hChar.le
  have hAE : ∀ᵐ z ∂(volume.restrict Qminus), ratio z ≤ C := by
    have haeEss : ∀ᵐ z ∂(volume.restrict Qminus),
        ratio z ≤ essSup ratio (volume.restrict Qminus) := ae_le_essSup hbounded
    filter_upwards [haeEss] with z hz
    exact hz.trans hessSup
  refine ⟨?_, ⟨hprojection, hAE⟩⟩
  simpa [Qplus, QplusClosed, r₀, a, tPlus] using hQplusVol

end GKEK.Internal.Wells

end
