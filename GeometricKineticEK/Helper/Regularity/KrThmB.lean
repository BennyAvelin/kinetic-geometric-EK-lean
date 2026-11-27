/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmBBoundedness
public import GeometricKineticEK.Helper.Regularity.KrThmBRepresentative
public import GeometricKineticEK.Helper.Regularity.KrThmBEuclidean
public import GeometricKineticEK.Helper.Regularity.KrThmBAe

/-! # Euclidean Hölder regularity -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- The Hölder regularity of kinetic weak solutions: the normalized kinetic-cylinder Hölder estimate
and continuous representative. -/
theorem holderTheorem {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d)
        (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsWeakSolution
          (GKEK.kineticOpenCylinder (d := d) 2 (by norm_num)
            (0, GKEK.Phase.mk 0 0)) A B S f →
        GKEK.IsKineticCylinderH (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) f →
        ∃ fRep : ℝ × GKEK.Phase d → ℝ,
          ContinuousOn fRep
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)) ∧
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0)), fRep z = f z) ∧
          ∀ z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0),
            |fRep z| ≤ C *
              ((eLpNorm f 2 (volume.restrict
                (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))).toReal +
              (eLpNorm S ⊤ (volume.restrict
                (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))).toReal) ∧
          ∀ z₁ z₂,
            z₁ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) →
            z₂ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
              (0, GKEK.Phase.mk 0 0) → z₁ ≠ z₂ →
            |fRep z₁ - fRep z₂| ≤ C *
              Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
                ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α *
              ((eLpNorm f 2 (volume.restrict
                (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))).toReal +
              (eLpNorm S ⊤ (volume.restrict
                (GKEK.kineticCylinder (d := d) 2 (by norm_num)
                  (0, GKEK.Phase.mk 0 0)))).toReal) := by
  let hD := GKEK.Internal.Regularity.measureToPointwiseTheorem
    (d := d) hd lam Λ
  let hDspec := Classical.choose_spec hD
  let hDδ := hDspec.2 (1 / 2) (by norm_num) (by norm_num)
  let μ : ℝ := Classical.choose hDδ
  let K : ℝ := 4 / μ
  let β : ℝ := Real.log (1 - μ / 2) / Real.log (1 / 40)
  have hdec := GKEK.Internal.Regularity.intrinsicOscillationDecay
    (d := d) hd lam Λ
  dsimp only at hdec
  rcases hdec with ⟨_, _, _, _, hβpos, hβle, _, _⟩
  have hBounded := GKEK.Internal.Regularity.holderInitialBound
    (d := d) hd lam Λ
  let Cbound : ℝ := Classical.choose hBounded
  have hBoundedSpec := Classical.choose_spec hBounded
  have hCbound : 0 < Cbound := hBoundedSpec.1
  have hBoundAll := hBoundedSpec.2
  obtain ⟨Cstep, hCstep, hEuclideanAll⟩ :=
    GKEK.Internal.Regularity.holderEuclideanStep (d := d) lam Λ
  obtain ⟨_, _, hRepresentativeAll⟩ :=
    GKEK.Internal.Regularity.holderRepresentative (d := d) hd lam Λ
  have hβpos' : 0 < β := by simpa only [β, μ] using hβpos
  have hβle' : β ≤ 1 := by simpa only [β, μ] using hβle
  let α : ℝ := β / 3
  let C : ℝ := Cbound + Cstep * max (2 * Cbound) K
  have hαpos : 0 < α := by dsimp [α]; positivity
  have hαlt : α < 1 := by
    dsimp [α]
    linarith [hβle']
  have hCpos : 0 < C := by
    dsimp [C]
    have hK : 0 < K := by
      dsimp [K, μ]
      exact div_pos (by norm_num) (Classical.choose_spec hDδ).1
    positivity
  refine ⟨α, C, hαpos, hαlt, hCpos, ?_⟩
  intro A B S f hcoef hf hH
  have hData := hBoundAll A B S f hcoef hf hH
  let M : ℝ := Classical.choose hData
  have hM := Classical.choose_spec hData
  dsimp only at hM
  rcases hM with ⟨hMnonneg, hMbound, hMestimate, _⟩
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let Q₂ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (d := d) 2 (by norm_num)
      (0, GKEK.Phase.mk 0 0)
  let sourceNorm : ℝ := (eLpNorm S ⊤ (volume.restrict Q₂)).toReal
  let fNorm : ℝ := (eLpNorm f 2 (volume.restrict Q₂)).toReal
  let N : ℝ := fNorm + sourceNorm
  have hsourceNorm : 0 ≤ sourceNorm := by positivity
  have hfNorm : 0 ≤ fNorm := by positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hMestimate' : M ≤ Cbound * N := by
    change M ≤ Cbound *
      ((eLpNorm f 2 (volume.restrict Q₂)).toReal +
        (eLpNorm S ⊤ (volume.restrict Q₂)).toReal) at hMestimate
    simpa [N, Q₂] using hMestimate
  have hCboundle : Cbound ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ Cstep * max (2 * Cbound) K := by positivity
    linarith
  have hCscale : Cstep * max (2 * Cbound) K ≤ C := by
    dsimp [C]
    have hnonneg : 0 ≤ Cbound := le_of_lt hCbound
    linarith
  have hKpos : 0 < K := by
    dsimp [K, μ]
    exact div_pos (by norm_num) (Classical.choose_spec hDδ).1
  have hMrep := hRepresentativeAll A B S f hcoef hf hH
  dsimp only at hMrep
  rcases hMrep with ⟨hβposRep, hβleRep, hA₀, hBound32Rep, hRepExists⟩
  have hA₀nonneg : 0 ≤ max (2 * M) (K * sourceNorm) := by
    apply le_max_of_le_left
    exact mul_nonneg (by norm_num) hMnonneg
  have h2M : 2 * M ≤ max (2 * M) (K * sourceNorm) := le_max_left _ _
  have hKnonneg : 0 ≤ K := le_of_lt hKpos
  have hSourceLe : sourceNorm ≤ N := by dsimp [N]; linarith [hfNorm]
  have hA₀bound : max (2 * M) (K * sourceNorm) ≤
      max (2 * Cbound) K * N := by
    apply max_le_iff.mpr
    constructor
    · calc
        2 * M ≤ 2 * (Cbound * N) :=
          mul_le_mul_of_nonneg_left hMestimate' (by norm_num)
        _ = (2 * Cbound) * N := by ring
        _ ≤ max (2 * Cbound) K * N :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hN
    · calc
        K * sourceNorm ≤ K * N :=
          mul_le_mul_of_nonneg_left hSourceLe hKnonneg
        _ ≤ max (2 * Cbound) K * N :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hN
  rcases hRepExists with ⟨fRep, hRepData⟩
  have hOsc : ∀ z₀, z₀ ∈ Q₁ → ∀ j : ℕ,
      let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
      let Qj : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder ρ (by positivity) z₀
      Qj ⊆ GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∧
        ∃ a b : ℝ,
          (∀ᵐ y ∂volume.restrict Qj, a ≤ f y ∧ f y ≤ b) ∧
          sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} -
            sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤
            max (2 * M) (K * sourceNorm) * (2 * ρ) ^ β := by
    intro z₀ hz₀ j
    dsimp only
    have h := hRepData z₀ hz₀ j
    rcases h with ⟨hQ, hExists⟩
    rcases hExists with ⟨a, b, hProps⟩
    rcases hProps with ⟨hab, hRest⟩
    rcases hRest with ⟨hosc, _⟩
    exact ⟨hQ, ⟨a, b, hab, hosc⟩⟩
  have hRange : ∀ z₀, z₀ ∈ Q₁ → ∀ j : ℕ,
      let ρ : ℝ := (1 / 2 : ℝ) * (1 / 40 : ℝ) ^ j
      let Qj : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder ρ (by positivity) z₀
      sSup {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, a ≤ f y} ≤ fRep z₀ ∧
        fRep z₀ ≤ sInf {a : ℝ | ∀ᵐ y ∂volume.restrict Qj, f y ≤ a} := by
    intro z₀ hz₀ j
    dsimp only
    have h := hRepData z₀ hz₀ j
    rcases h with ⟨_, hExists⟩
    rcases hExists with ⟨_, _, hProps⟩
    rcases hProps with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨hlow, hRest⟩
    rcases hRest with ⟨hhigh, _⟩
    exact ⟨hlow, hhigh⟩
  let A₀ : ℝ := max (2 * M) (K * sourceNorm)
  have hEuclidean := hEuclideanAll A B S f hcoef hf hH M hMnonneg
    hMbound A₀ β hA₀nonneg hβpos' hβle' h2M hOsc fRep hRange
  dsimp only at hEuclidean
  have hAe := GKEK.Internal.Regularity.holderRepresentativeAe
    A B S f hf hH M hMnonneg hMbound A₀ β hA₀nonneg hβpos' hβle'
    fRep hOsc hRange
  have hEuclideanScaled : ∀ z₁ z₂, z₁ ∈ Q₁ → z₂ ∈ Q₁ → z₁ ≠ z₂ →
      |fRep z₁ - fRep z₂| ≤ C *
        Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
          ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α * N := by
    intro z₁ z₂ hz₁ hz₂ hne
    have h := hEuclidean z₁ z₂ hz₁ hz₂ hne
    have hcoeff : Cstep * A₀ ≤ C * N := by
      calc
        Cstep * A₀ ≤ Cstep * (max (2 * Cbound) K * N) :=
          mul_le_mul_of_nonneg_left (by simpa [A₀] using hA₀bound) hCstep.le
        _ = (Cstep * max (2 * Cbound) K) * N := by ring
        _ ≤ C * N := mul_le_mul_of_nonneg_right hCscale hN
    have hpow : 0 ≤ Real.sqrt
        (|z₁.1 - z₂.1| ^ 2 +
          ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α := by
      exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
    calc
      |fRep z₁ - fRep z₂| ≤ Cstep * A₀ *
          Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
            ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α := h
      _ ≤ C * N * Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
          ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α :=
        mul_le_mul_of_nonneg_right hcoeff hpow
      _ = C * Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
          ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α * N := by ring
  have hContinuous : ContinuousOn fRep Q₁ := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    let D : ℝ × GKEK.Phase d → ℝ := fun y => Real.sqrt
      (|y.1 - z.1| ^ 2 + ‖y.2.q - z.2.q‖ ^ 2 + ‖y.2.p - z.2.p‖ ^ 2)
    let modulus : ℝ × GKEK.Phase d → ℝ := fun y =>
      C * D y ^ α * N
    have hDcont : Continuous D := by
      dsimp [D]
      have htime : Continuous (fun y : ℝ × GKEK.Phase d => y.1 - z.1) :=
        continuous_fst.sub continuous_const
      have hq : Continuous (fun y : ℝ × GKEK.Phase d => y.2.q) :=
        (WithLp.continuous_fst 2 _ _).comp continuous_snd
      have hp : Continuous (fun y : ℝ × GKEK.Phase d => y.2.p) :=
        (WithLp.continuous_snd 2 _ _).comp continuous_snd
      have htimepow := (continuous_abs.comp htime).pow 2
      have hqDiff : Continuous (fun y : ℝ × GKEK.Phase d => y.2.q - z.2.q) :=
        hq.sub (continuous_const :
          Continuous (fun _ : ℝ × GKEK.Phase d => z.2.q))
      have hpDiff : Continuous (fun y : ℝ × GKEK.Phase d => y.2.p - z.2.p) :=
        hp.sub (continuous_const :
          Continuous (fun _ : ℝ × GKEK.Phase d => z.2.p))
      have hqpow := hqDiff.norm.pow 2
      have hppow := hpDiff.norm.pow 2
      have hsum : Continuous (fun y : ℝ × GKEK.Phase d =>
          |y.1 - z.1| ^ 2 + ‖y.2.q - z.2.q‖ ^ 2 +
            ‖y.2.p - z.2.p‖ ^ 2) := by
        exact (htimepow.add hqpow).add hppow
      exact Real.continuous_sqrt.comp hsum
    have hmodulusCont : Continuous modulus := by
      dsimp [modulus]
      exact (continuous_const.mul
        ((Real.continuous_rpow_const hαpos.le).comp hDcont)).mul continuous_const
    have hmodulusZero : modulus z = 0 := by
      simp [modulus, D, hαpos.ne']
    have hmodulusContAt : ContinuousAt modulus z := hmodulusCont.continuousAt
    have hmodulusAt := (Metric.continuousAt_iff.mp hmodulusContAt) ε hε
    rcases hmodulusAt with ⟨δ, hδ, hnear⟩
    refine ⟨δ, hδ, ?_⟩
    intro y hy hdist
    by_cases hyz : y = z
    · subst y
      simpa using hε
    · have hbound := hEuclideanScaled y z hy hz hyz
      have hmodNonneg : 0 ≤ modulus y := by
        dsimp [modulus]
        positivity
      have hmodLt : modulus y < ε := by
        have h := hnear hdist
        simpa only [hmodulusZero, Real.dist_eq, sub_zero,
          abs_of_nonneg hmodNonneg] using h
      have hdistf : |fRep y - fRep z| < ε := lt_of_le_of_lt hbound (by
        simpa [modulus, D] using hmodLt)
      simpa [Real.dist_eq, abs_sub_comm] using hdistf
  have hPointwise : ∀ z ∈ Q₁, |fRep z| ≤ C * N := by
    intro z hz
    have h := hRepData z hz 0
    rcases h with ⟨_, hExists⟩
    rcases hExists with ⟨_, _, hProps⟩
    rcases hProps with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    rcases hRest with ⟨_, hRest⟩
    have habs := hRest
    calc
      |fRep z| ≤ M := habs
      _ ≤ Cbound * N := hMestimate'
      _ ≤ C * N := mul_le_mul_of_nonneg_right hCboundle hN
  have hCombined : ∀ z ∈ Q₁, |fRep z| ≤ C * N ∧
      ∀ z₁ z₂, z₁ ∈ Q₁ → z₂ ∈ Q₁ → z₁ ≠ z₂ →
        |fRep z₁ - fRep z₂| ≤ C *
          Real.sqrt (|z₁.1 - z₂.1| ^ 2 +
            ‖z₁.2.q - z₂.2.q‖ ^ 2 + ‖z₁.2.p - z₂.2.p‖ ^ 2) ^ α * N := by
    intro z hz
    exact ⟨hPointwise z hz, hEuclideanScaled⟩
  exact ⟨fRep, ⟨hContinuous, ⟨hAe, hCombined⟩⟩⟩

end GKEK.Internal.Regularity
