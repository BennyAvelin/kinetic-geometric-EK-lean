/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleSplit
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChartTransport
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Profile control on the full power-saddle rectangle -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

open Filter Set Topology
open scoped Asymptotics

private theorem powerAbsRpowConvex {m : ℝ} (hm : 1 ≤ m) :
    ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ m) := by
  have hnorm : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
  have himage : (fun x : ℝ => |x|) '' Set.univ = Set.Ici 0 := by
    ext x
    constructor
    · rintro ⟨y, -, rfl⟩
      exact abs_nonneg y
    · intro hx
      exact ⟨x, Set.mem_univ _, abs_of_nonneg hx⟩
  have houter : ConvexOn ℝ ((fun x : ℝ => |x|) '' Set.univ)
      (fun x : ℝ => x ^ m) := by
    rw [himage]
    exact convexOn_rpow hm
  have hmono : MonotoneOn (fun x : ℝ => x ^ m)
      ((fun x : ℝ => |x|) '' Set.univ) := by
    rw [himage]
    exact Real.monotoneOn_rpow_Ici_of_exponent_nonneg (le_trans zero_le_one hm)
  exact houter.comp hnorm hmono

private theorem powerNormSqConvex {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    ConvexOn ℝ Set.univ (fun x : V => ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsum : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  have hsq := (sq_le_sq₀ (norm_nonneg _) hsum).2 hnorm
  have hmix : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hiden : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
        (a * ‖x‖ + b * ‖y‖) ^ 2 = a * b * (‖x‖ - ‖y‖) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    rw [← sub_nonneg, hiden]
    positivity
  exact hsq.trans hmix

private theorem powerBoundedConvexSublevel {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (hconv : ConvexOn ℝ Set.univ f)
    (hzero : f 0 = 0)
    (hknown : ∃ ρ > 0, Bornology.IsBounded {x | f x < ρ})
    {R : ℝ} (hR : 0 < R) : Bornology.IsBounded {x | f x < R} := by
  obtain ⟨ρ, hρ, hb⟩ := hknown
  let c : ℝ := min 1 (ρ / (2 * R))
  have hc : 0 < c := by
    dsimp [c]
    exact lt_min zero_lt_one (div_pos hρ (by positivity))
  have hc_le_one : c ≤ 1 := min_le_left _ _
  have hc_le : c ≤ ρ / (2 * R) := min_le_right _ _
  have hcr : c * R < ρ := by
    have hcr' : c * R ≤ ρ / 2 := by
      calc
        c * R ≤ (ρ / (2 * R)) * R := mul_le_mul_of_nonneg_right hc_le hR.le
        _ = ρ / 2 := by field_simp
    linarith
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_ball (0 : V)).mp hb
  have hBpos : 0 < B := by
    have hzeroρ : 0 < ρ := hρ
    have hmem : (0 : V) ∈ {x | f x < ρ} := by simpa [hzero] using hρ
    have hball := hB hmem
    simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hball
  refine (Metric.isBounded_iff_subset_ball (0 : V)).mpr ⟨B / c + 1, ?_⟩
  intro x hx
  have hscaled : f (c • x) < ρ := by
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ (0 : V))
      (le_of_lt hc) (sub_nonneg.mpr hc_le_one) (by ring)
    have hcv' : f (c • x) ≤ c * f x := by simpa [hzero] using hcv
    exact lt_of_le_of_lt hcv' (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (le_of_lt hx) hc.le) hcr)
  have hscaledBall : c • x ∈ Metric.ball 0 B := hB hscaled
  have hnorm : c * ‖x‖ < B := by
    calc
      c * ‖x‖ = ‖c • x‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ < B := by simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hscaledBall
  have hxnorm : ‖x‖ < B / c := (lt_div_iff₀ hc).2 (by simpa [mul_comm] using hnorm)
  rw [Metric.mem_ball, dist_zero_right]
  linarith

private theorem powerWithLpPairNormLe {V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]
    (x : V) (y : W) :
    ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  have hdecomp : WithLp.toLp 2 (x, y) =
      WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y) := by
    apply WithLp.ofLp_injective
    simp
  calc
    ‖WithLp.toLp 2 (x, y)‖ =
        ‖WithLp.toLp 2 (x, 0) + WithLp.toLp 2 (0, y)‖ := by rw [hdecomp]
    _ ≤ ‖WithLp.toLp 2 (x, 0)‖ + ‖WithLp.toLp 2 (0, y)‖ := norm_add_le _ _
    _ = ‖x‖ + ‖y‖ := by simp

private noncomputable def powerProfileChartTailMap {d : ℕ} :
    GKEK.Chart (d - 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
    (WithLp.linearEquiv 2 ℝ
      (ℝ × EuclideanSpace ℝ (Fin (d - 1)))).toLinearMap

private noncomputable def powerProfilePhaseQMap {d : ℕ} :
    GKEK.Phase d →ₗ[ℝ] GKEK.Pos d :=
  (LinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

private noncomputable def powerProfilePhasePMap {d : ℕ} :
    GKEK.Phase d →ₗ[ℝ] GKEK.Pos d :=
  (LinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).toLinearMap

private noncomputable def powerProfileQMap {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
  (powerProfileChartTailMap (d := d)).comp
    ((Ψ.linearIsometryEquiv.toLinearEquiv.toLinearMap).comp
      ((powerProfilePhaseQMap (d := d)).comp E.toLinearMap))

private noncomputable def powerProfilePMap {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d - 1)) :=
  (powerProfileChartTailMap (d := d)).comp
    ((Ψ.linearIsometryEquiv.toLinearEquiv.toLinearMap).comp
      ((powerProfilePhasePMap (d := d)).comp E.toLinearMap))

private noncomputable def powerProfileTMap {d : ℕ}
    (γ : ℝ) (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗ[ℝ] ℝ :=
  ((innerSL ℝ (GKEK.psTransverse γ (GKEK.psDir Ψ))).toLinearMap).comp
    E.toLinearMap

private theorem powerProfileQMap_apply {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (y) :
    powerProfileQMap Ψ E y =
      (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 := by
  simp [powerProfileQMap, powerProfileChartTailMap, powerProfilePhaseQMap,
    GKEK.Phase.q]

private theorem powerProfilePMap_apply {d : ℕ}
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (y) :
    powerProfilePMap Ψ E y =
      (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2 := by
  simp [powerProfilePMap, powerProfileChartTailMap, powerProfilePhasePMap,
    GKEK.Phase.p]

private theorem powerProfileTMap_apply {d : ℕ}
    (γ : ℝ) (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) (y) :
    powerProfileTMap γ Ψ E y =
      inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ)) := by
  simp [powerProfileTMap, real_inner_comm]

private theorem powerProfileCoordinateNorm {d : ℕ}
    (γ : ℝ) (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ‖y‖ = ‖WithLp.toLp 2
      (powerProfileTMap γ Ψ E y,
        WithLp.toLp 2 (powerProfileQMap Ψ E y, powerProfilePMap Ψ E y))‖ := by
  let qFull := Ψ.linearIsometryEquiv (E y).q
  let pFull := Ψ.linearIsometryEquiv (E y).p
  let q₁ := (WithLp.ofLp qFull).1
  let p₁ := (WithLp.ofLp pFull).1
  have htrans := powerChartTransverseCoordinates γ Ψ E hE y
  have hLpos : 0 < GKEK.psL γ := by
    dsimp [GKEK.psL]
    positivity
  have hLsq : GKEK.psL γ ^ 2 = 1 + γ ^ 2 := by
    rw [GKEK.psL, Real.sq_sqrt (by positivity)]
  have hq₁ : q₁ = -powerProfileTMap γ Ψ E y / GKEK.psL γ := by
    simpa [q₁, qFull, powerProfileTMap_apply] using htrans.1
  have hp₁ : p₁ = γ * powerProfileTMap γ Ψ E y / GKEK.psL γ := by
    simpa [p₁, pFull, powerProfileTMap_apply] using htrans.2
  have hscalar : q₁ ^ 2 + p₁ ^ 2 = (powerProfileTMap γ Ψ E y) ^ 2 := by
    rw [hq₁, hp₁]
    field_simp [hLpos.ne']
    rw [hLsq]
  have hqinner : inner ℝ (E y).q (E y).q =
      q₁ ^ 2 + ‖powerProfileQMap Ψ E y‖ ^ 2 := by
    calc
      inner ℝ (E y).q (E y).q = inner ℝ qFull qFull :=
        (Ψ.linearIsometryEquiv.inner_map_map (E y).q (E y).q).symm
      _ = q₁ ^ 2 + ‖powerProfileQMap Ψ E y‖ ^ 2 := by
        rw [WithLp.prod_inner_apply]
        simp [q₁, qFull, powerProfileQMap_apply]
  have hpinner : inner ℝ (E y).p (E y).p =
      p₁ ^ 2 + ‖powerProfilePMap Ψ E y‖ ^ 2 := by
    calc
      inner ℝ (E y).p (E y).p = inner ℝ pFull pFull :=
        (Ψ.linearIsometryEquiv.inner_map_map (E y).p (E y).p).symm
      _ = p₁ ^ 2 + ‖powerProfilePMap Ψ E y‖ ^ 2 := by
        rw [WithLp.prod_inner_apply]
        simp [p₁, pFull, powerProfilePMap_apply]
  have hphase : inner ℝ (E y) (E y) =
      inner ℝ (E y).q (E y).q + inner ℝ (E y).p (E y).p := by
    rw [WithLp.prod_inner_apply]
    rfl
  have hout : inner ℝ
      (WithLp.toLp 2 (powerProfileTMap γ Ψ E y,
        WithLp.toLp 2 (powerProfileQMap Ψ E y, powerProfilePMap Ψ E y)))
      (WithLp.toLp 2 (powerProfileTMap γ Ψ E y,
        WithLp.toLp 2 (powerProfileQMap Ψ E y, powerProfilePMap Ψ E y))) =
      (powerProfileTMap γ Ψ E y) ^ 2 +
        ‖powerProfileQMap Ψ E y‖ ^ 2 + ‖powerProfilePMap Ψ E y‖ ^ 2 := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    ring
  have hsq : ‖WithLp.toLp 2
      (powerProfileTMap γ Ψ E y,
        WithLp.toLp 2 (powerProfileQMap Ψ E y, powerProfilePMap Ψ E y))‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    calc
      _ = (powerProfileTMap γ Ψ E y) ^ 2 +
          ‖powerProfileQMap Ψ E y‖ ^ 2 + ‖powerProfilePMap Ψ E y‖ ^ 2 := hout
      _ = (q₁ ^ 2 + ‖powerProfileQMap Ψ E y‖ ^ 2) +
          (p₁ ^ 2 + ‖powerProfilePMap Ψ E y‖ ^ 2) := by rw [← hscalar]; ring
      _ = inner ℝ (E y).q (E y).q + inner ℝ (E y).p (E y).p := by
        rw [hqinner, hpinner]
      _ = inner ℝ (E y) (E y) := hphase.symm
      _ = inner ℝ y y := E.inner_map_map y y
  nlinarith [norm_nonneg y,
    norm_nonneg (WithLp.toLp 2
      (powerProfileTMap γ Ψ E y,
        WithLp.toLp 2 (powerProfileQMap Ψ E y, powerProfilePMap Ψ E y)))]

/-- The profiles on r0 step in the proof of Corollary (cor:ek-power-saddle). One fixed modulus and
bridge range give the full `DiffProfiles` contract on each smaller bridge. -/
theorem powerProfilesOnR0 {d : ℕ} (hd0 : 0 < d) (U : GKEK.Pos d → ℝ)
    (γ Λ m Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUconv : ConvexOn ℝ Set.univ Uperp)
    (hUnonneg : ∀ y, 0 ≤ Uperp y) (hUzero : Uperp 0 = 0)
    (hUbounded : ∃ ρ > 0, Bornology.IsBounded {y | Uperp y < ρ})
    (O : Set (GKEK.Pos d)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ q)).2) O)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hchart : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ →
      (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
      ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
        ∀ rs ∈ Set.Ioc 0 rs₀,
          GKEK.DiffProfiles U z P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (3 / 2 - 1 / m)) := by
  dsimp only
  intro r₀ hr₀ hprojection
  let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  let t : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := powerProfileTMap γ Ψ E
  let q : EuclideanSpace ℝ (Fin (2 * d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    powerProfileQMap Ψ E
  let p : EuclideanSpace ℝ (Fin (2 * d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    powerProfilePMap Ψ E
  let L : ℝ := GKEK.psL γ
  let A : ℝ := Λ * (L / γ) ^ m
  let c : ℝ := γ ^ 2 / (2 * L ^ 2)
  let α : ℝ := 3 / 2 - 1 / m
  have hL : 0 < L := by dsimp [L, GKEK.psL]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hmpos : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hαone : 1 < α := by
    have hinv : 1 / m < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hm
    dsimp [α]
    linarith
  have hαpos : 0 < α := lt_trans zero_lt_one hαone
  have hβpos : 0 < α - 1 := by linarith
  have hgform (s : ℝ) : g s = A * |s| ^ m := by
    rfl
  have hGform (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      G y = c * (t y) ^ 2 + Uperp (q y) + ‖p y‖ ^ 2 / 2 := by
    change (GKEK.psProfiles γ Λ m Ψ Uperp E).2 y =
      c * (powerProfileTMap γ Ψ E y) ^ 2 +
        Uperp (powerProfileQMap Ψ E y) + ‖powerProfilePMap Ψ E y‖ ^ 2 / 2
    dsimp only [GKEK.psProfiles]
    rw [powerProfileTMap_apply, powerProfileQMap_apply, powerProfilePMap_apply]
  have htConvex : ConvexOn ℝ Set.univ (fun y => (t y) ^ 2) := by
    have h := (Even.convexOn_pow (n := 2) (by norm_num : Even 2)).comp_linearMap
      (powerProfileTMap γ Ψ E)
    convert h using 1 <;> rfl
  have hqConvex : ConvexOn ℝ Set.univ (fun y => Uperp (q y)) := by
    have h := hUconv.comp_linearMap (powerProfileQMap Ψ E)
    convert h using 1 <;> rfl
  have hpConvex : ConvexOn ℝ Set.univ (fun y => ‖p y‖ ^ 2) := by
    have h := (powerNormSqConvex (V := EuclideanSpace ℝ (Fin (d - 1)))).comp_linearMap
      (powerProfilePMap Ψ E)
    convert h using 1 <;> rfl
  have hGconvex : ConvexOn ℝ Set.univ G := by
    have htc : ConvexOn ℝ Set.univ (fun y => c * (t y) ^ 2) := by
      change ConvexOn ℝ Set.univ (fun y => c • (t y) ^ 2)
      exact htConvex.smul hc.le
    have hpc : ConvexOn ℝ Set.univ (fun y => (1 / 2) * ‖p y‖ ^ 2) := by
      have hhalf : 0 ≤ (1 / 2 : ℝ) := by positivity
      convert hpConvex.smul hhalf using 1
    have hsum : ConvexOn ℝ Set.univ
        (fun y => c * (t y) ^ 2 + Uperp (q y) + (1 / 2) * ‖p y‖ ^ 2) := by
      exact (htc.add hqConvex).add hpc
    have hEq : (fun y => c * (t y) ^ 2 + Uperp (q y) + (1 / 2) * ‖p y‖ ^ 2) = G := by
      funext y
      rw [hGform y]
      ring
    rw [← hEq]
    exact hsum
  have hgconvex : ConvexOn ℝ Set.univ g := by
    have h := (powerAbsRpowConvex hm1).smul hA.le
    have hEq : (fun s : ℝ => A • |s| ^ m) = g := by
      funext s
      rw [hgform s]
      simp only [smul_eq_mul]
    rw [← hEq]
    exact h
  have hgNonneg : ∀ s, 0 ≤ g s := by
    intro s
    rw [hgform]
    exact mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg s) m)
  have hGnonneg : ∀ y, 0 ≤ G y := by
    intro y
    rw [hGform y]
    have hp0 : 0 ≤ ‖p y‖ ^ 2 / 2 := by positivity
    exact add_nonneg (add_nonneg (mul_nonneg hc.le (sq_nonneg (t y)))
      (hUnonneg (q y))) hp0
  have hgZero : g 0 = 0 := by
    rw [hgform]
    simp [Real.zero_rpow hmpos.ne']
  have hGzero : G 0 = 0 := by
    rw [hGform]
    simp [t, q, p, powerProfileTMap, powerProfileQMap, powerProfilePMap, hUzero]
  have hgBound : Bornology.IsBounded {s : ℝ | g s < r₀} := by
    let S : ℝ := max 1 (r₀ / A)
    have hsBound : ∀ s, g s < r₀ → |s| ≤ S := by
      intro s hs
      by_cases hsone : 1 ≤ |s|
      · have hpow : |s| ≤ |s| ^ m := Real.self_le_rpow_of_one_le hsone hm1
        have hAs : A * |s| ≤ g s := by
          rw [hgform]
          exact mul_le_mul_of_nonneg_left hpow hA.le
        have hslt : |s| < r₀ / A := (lt_div_iff₀ hA).2
          (lt_of_le_of_lt (by simpa [mul_comm] using hAs) hs)
        exact le_trans hslt.le (le_max_right 1 (r₀ / A))
      · exact le_trans (le_of_not_ge hsone) (le_max_left 1 (r₀ / A))
    refine (Metric.isBounded_iff_subset_ball (0 : ℝ)).mpr ⟨S + 1, ?_⟩
    intro s hs
    have hs' := hsBound s hs
    have hsball : |s| < S + 1 := by dsimp [S] at hs' ⊢; linarith
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hsball
  have hqBounded : Bornology.IsBounded {x | Uperp x < r₀} :=
    powerBoundedConvexSublevel Uperp hUconv hUzero hUbounded hr₀
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_ball
    (0 : EuclideanSpace ℝ (Fin (d - 1)))).mp hqBounded
  have hBpos : 0 < B := by
    have hzeroMem : (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ {x | Uperp x < r₀} := by
      simpa [hUzero] using hr₀
    have hball := hB hzeroMem
    simpa only [Metric.mem_ball, dist_zero_right, norm_zero] using hball
  let T : ℝ := max 1 (r₀ / c)
  let Q : ℝ := B
  let M : ℝ := max 1 (2 * r₀)
  have hcoordBounds (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (hGy : G y < r₀) :
      |t y| ≤ T ∧ ‖q y‖ < Q ∧ ‖p y‖ ≤ M := by
    have hct : c * (t y) ^ 2 ≤ G y := by
      rw [hGform]
      have hq0 := hUnonneg (q y)
      have hp0 : 0 ≤ ‖p y‖ ^ 2 / 2 := by positivity
      linarith
    have hqpart : Uperp (q y) ≤ G y := by
      rw [hGform]
      have hct0 : 0 ≤ c * (t y) ^ 2 := by positivity
      have hp0 : 0 ≤ ‖p y‖ ^ 2 / 2 := by positivity
      linarith
    have hppart : ‖p y‖ ^ 2 / 2 ≤ G y := by
      rw [hGform]
      have hct0 : 0 ≤ c * (t y) ^ 2 := by positivity
      have hq0 := hUnonneg (q y)
      linarith
    have htBound : |t y| ≤ T := by
      by_cases htone : 1 ≤ |t y|
      · have htSq : |t y| ≤ (t y) ^ 2 := by
          nlinarith only [sq_nonneg (|t y| - 1), htone, sq_abs (t y)]
        have htc : c * |t y| < r₀ := by
          have := mul_le_mul_of_nonneg_left htSq hc.le
          linarith
        have htlt : |t y| < r₀ / c := (lt_div_iff₀ hc).2 (by simpa [mul_comm] using htc)
        exact le_trans htlt.le (le_max_right 1 (r₀ / c))
      · exact le_trans (le_of_not_ge htone) (le_max_left 1 (r₀ / c))
    have hqnorm : ‖q y‖ < Q := by
      have hqmem : Uperp (q y) < r₀ := lt_of_le_of_lt hqpart hGy
      have hqball := hB hqmem
      simpa [Metric.mem_ball, dist_zero_right] using hqball
    have hpBound : ‖p y‖ ≤ M := by
      by_cases hpone : 1 ≤ ‖p y‖
      · have hpSq : ‖p y‖ ≤ ‖p y‖ ^ 2 := by nlinarith only [sq_nonneg (‖p y‖ - 1), hpone]
        have hpTwice : ‖p y‖ ≤ 2 * G y := by
          have := hppart
          nlinarith only [hpSq, hppart]
        have hplt : ‖p y‖ < 2 * r₀ := by linarith
        exact le_trans hplt.le (le_max_right 1 (2 * r₀))
      · exact le_trans (le_of_not_ge hpone) (le_max_left 1 (2 * r₀))
    exact ⟨htBound, hqnorm, hpBound⟩
  have hEorth : ∀ y, inner ℝ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) (E y) = 0 := hchart.2.2.1
  have hGBound : Bornology.IsBounded {y : EuclideanSpace ℝ (Fin (2 * d - 1)) | G y < r₀} := by
    let W : ℝ := T + Q + M
    refine (Metric.isBounded_iff_subset_ball
      (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))).mpr ⟨W + 1, ?_⟩
    intro y hy
    rw [Metric.mem_ball, dist_zero_right]
    have hb := hcoordBounds y hy
    have hyNorm : ‖y‖ = ‖WithLp.toLp 2 (t y, WithLp.toLp 2 (q y, p y))‖ :=
      powerProfileCoordinateNorm γ Ψ E hEorth y
    have hnormLe : ‖WithLp.toLp 2 (t y, WithLp.toLp 2 (q y, p y))‖ ≤
        |t y| + (‖q y‖ + ‖p y‖) := by
      calc
        _ ≤ ‖t y‖ + ‖WithLp.toLp 2 (q y, p y)‖ := powerWithLpPairNormLe _ _
        _ = |t y| + ‖WithLp.toLp 2 (q y, p y)‖ := by rw [Real.norm_eq_abs]
        _ ≤ |t y| + (‖q y‖ + ‖p y‖) :=
          add_le_add_right (powerWithLpPairNormLe _ _) _
    change ‖y‖ < W + 1
    have hle : ‖y‖ ≤ T + Q + M := by
      rw [hyNorm]
      calc
        _ ≤ |t y| + (‖q y‖ + ‖p y‖) := hnormLe
        _ ≤ T + Q + M := by
          rcases hb with ⟨ht, hq, hp⟩
          dsimp [Q]
          linarith
    dsimp [W]
    linarith
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
      Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) *
        inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
  obtain ⟨rstar, Cs, hrstar, hCs, hglobal, hsmall⟩ :=
    powerSplit hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp hUnonneg E P O hO hcenter hloc hchart
  let S : ℝ := max 1 (r₀ / A)
  have hsBound (s : ℝ) (hgs : g s < r₀) : |s| ≤ S := by
    by_cases hsone : 1 ≤ |s|
    · have hpow : |s| ≤ |s| ^ m := Real.self_le_rpow_of_one_le hsone hm1
      have hAs : A * |s| ≤ g s := by
        rw [hgform]
        exact mul_le_mul_of_nonneg_left hpow hA.le
      have hslt : |s| < r₀ / A := (lt_div_iff₀ hA).2
        (lt_of_le_of_lt (by simpa [mul_comm] using hAs) hgs)
      exact le_trans hslt.le (le_max_right 1 (r₀ / A))
    · exact le_trans (le_of_not_ge hsone) (le_max_left 1 (r₀ / A))
  let K : ℝ := Cs * (S ^ (m - 1) * T + T ^ m)
  have hKnonneg : 0 ≤ K := by
    dsimp [K, S, T]
    positivity
  have htNonneg : 0 ≤ T := le_trans zero_le_one (le_max_left 1 (r₀ / c))
  have hSNonneg : 0 ≤ S := le_trans zero_le_one (le_max_left 1 (r₀ / A))
  have hglobalR (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      |R s y| ≤ Cs * (|s| ^ (m - 1) * |t y| + |t y| ^ m) := by
    simpa [R, t, powerProfileTMap_apply] using hglobal s y
  have hRbound (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hgs : g s < r₀) (hGy : G y < r₀) : |R s y| ≤ K := by
    have ht := (hcoordBounds y hGy).1
    have hpowS : |s| ^ (m - 1) ≤ S ^ (m - 1) :=
      Real.rpow_le_rpow (abs_nonneg s) (hsBound s hgs) (by linarith)
    have hpowT : |t y| ^ m ≤ T ^ m :=
      Real.rpow_le_rpow (abs_nonneg (t y)) ht (by linarith)
    have hpowSnonneg : 0 ≤ S ^ (m - 1) := Real.rpow_nonneg hSNonneg _
    have hcross : |s| ^ (m - 1) * |t y| ≤ S ^ (m - 1) * T :=
      mul_le_mul hpowS ht (abs_nonneg _) hpowSnonneg
    have hsum := add_le_add hcross hpowT
    calc
      |R s y| ≤ Cs * (|s| ^ (m - 1) * |t y| + |t y| ^ m) := hglobalR s y
      _ ≤ K := by
        dsimp [K]
        exact mul_le_mul_of_nonneg_left hsum hCs
  let C : ℝ := Cs + (K + 1) / (rstar ^ α)
  have hdelta : 0 < rstar ^ α := Real.rpow_pos_of_pos hrstar α
  have hCge : Cs ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_right (div_nonneg (by positivity) hdelta.le)
  have hCratio : (K + 1) / (rstar ^ α) ≤ C := by
    dsimp [C]
    exact le_add_of_nonneg_left hCs
  have hCnonneg : 0 ≤ C := le_trans hCs hCge
  have hKbound : K ≤ C * (rstar ^ α) := by
    have hdiv := (div_le_iff₀ hdelta).1 hCratio
    exact le_trans (le_of_lt (lt_add_of_pos_right K zero_lt_one)) hdiv
  have hprofileBound (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hgs : g s < r₀) (hGy : G y < r₀) :
      |R s y| ≤ C * (g s ^ α + G y ^ α) := by
    by_cases hgsSmall : g s < 4 * rstar
    · by_cases hGySmall : G y < rstar
      · have hsml := hsmall s y hgsSmall hGySmall
        have hsml' : |R s y| ≤ Cs * (g s ^ α + G y ^ α) := by
          simpa [R, g, G, α] using hsml
        have hpowNonneg : 0 ≤ g s ^ α + G y ^ α :=
          add_nonneg (Real.rpow_nonneg (hgNonneg s) α)
            (Real.rpow_nonneg (hGnonneg y) α)
        exact hsml'.trans (mul_le_mul_of_nonneg_right hCge hpowNonneg)
      · have hbig : rstar ≤ G y := le_of_not_gt hGySmall
        have hpow : rstar ^ α ≤ G y ^ α :=
          Real.rpow_le_rpow hrstar.le hbig hαpos.le
        have hsum : rstar ^ α ≤ g s ^ α + G y ^ α := by
          exact le_trans hpow (le_add_of_nonneg_left
            (Real.rpow_nonneg (hgNonneg s) α))
        have hscale := mul_le_mul_of_nonneg_left hsum hCnonneg
        exact (hRbound s y hgs hGy).trans (hKbound.trans hscale)
    · have hbig : rstar ≤ g s := by
        have h4 : 4 * rstar ≤ g s := le_of_not_gt hgsSmall
        linarith
      have hpow : rstar ^ α ≤ g s ^ α :=
        Real.rpow_le_rpow hrstar.le hbig hαpos.le
      have hsum : rstar ^ α ≤ g s ^ α + G y ^ α := by
        exact le_trans hpow (le_add_of_nonneg_right
          (Real.rpow_nonneg (hGnonneg y) α))
      have hscale := mul_le_mul_of_nonneg_left hsum hCnonneg
      exact (hRbound s y hgs hGy).trans (hKbound.trans hscale)
  have hidentity (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
      (hqO : (z + P (WithLp.toLp 2 (s, y))).q ∈ O) :
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hs - g s + G y + R s y := by
    have htransport := powerChartTransport hd0 γ hγ Λ m hΛ hm Ψ Uperp E P hchart
    rcases htransport with ⟨E₀, P₀, _, _, _, Φ₀, _, F, hrest⟩
    rcases hrest with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hham⟩
    exact hham U Hs O hO hcenter hloc s y hqO
  have hUcenter : U (Ψ.symm 0) = Hs := by
    rw [hloc hcenter]
    simp [hUzero, Real.zero_rpow hmpos.ne']
  have hHs : Hs = GKEK.ham U z := by
    change Hs = U z.q + ‖z.p‖ ^ 2 / 2
    have hzq : z.q = Ψ.symm 0 := by simp [z, GKEK.Phase.q, GKEK.Phase.mk]
    have hzp : z.p = 0 := by simp [z, GKEK.Phase.p, GKEK.Phase.mk]
    rw [hzq, hzp]
    simp [hUcenter]
  let δ : ℝ := (1 / (8 * (C + 1))) ^ ((α - 1)⁻¹)
  have hbase : 0 < 1 / (8 * (C + 1)) := by positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.rpow_pos_of_pos hbase _
  have hδpow : δ ^ (α - 1) = 1 / (8 * (C + 1)) := by
    dsimp [δ]
    exact Real.rpow_inv_rpow (le_of_lt hbase) hβpos.ne'
  let rs₀ : ℝ := min (r₀ / 8) (δ / 8)
  have hrs₀ : 0 < rs₀ := by
    dsimp [rs₀]
    exact lt_min (by positivity) (by positivity)
  have hrs₀Bridge : 4 * rs₀ < r₀ := by
    dsimp [rs₀]
    linarith [min_le_left (r₀ / 8) (δ / 8)]
  have hrs₀δ : 4 * rs₀ ≤ δ := by
    dsimp [rs₀]
    linarith [min_le_right (r₀ / 8) (δ / 8)]
  let ω : ℝ → ℝ := fun u => C * u ^ α
  have hωsmall (u : ℝ) (hu : 0 ≤ u) (huδ : u ≤ δ) : ω u ≤ u / 8 := by
    by_cases hu0 : u = 0
    · simp [ω, hu0, Real.zero_rpow hαpos.ne']
    have huPos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have huPow : u ^ (α - 1) ≤ δ ^ (α - 1) :=
      Real.rpow_le_rpow hu huδ hβpos.le
    have hcoef : C * u ^ (α - 1) ≤ 1 / 8 := by
      calc
        C * u ^ (α - 1) ≤ C * δ ^ (α - 1) := mul_le_mul_of_nonneg_left huPow hCnonneg
        _ = C / (8 * (C + 1)) := by rw [hδpow]; ring
        _ ≤ 1 / 8 := by rw [div_le_iff₀ (by positivity)]; nlinarith [hCnonneg]
    have hfactor : u ^ α = u * u ^ (α - 1) := by
      have hdiv := (Real.rpow_sub_one huPos.ne' α).symm
      field_simp [huPos.ne'] at hdiv ⊢
      nlinarith [hdiv]
    calc
      ω u = u * (C * u ^ (α - 1)) := by dsimp [ω]; rw [hfactor]; ring
      _ ≤ u * (1 / 8) := mul_le_mul_of_nonneg_left hcoef hu
      _ = u / 8 := by ring
  have hωmono : MonotoneOn ω (Icc 0 r₀) := by
    intro x hx y hy hxy
    dsimp [ω]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hxy hαpos.le) hCnonneg
  have hωnonneg : ∀ t ∈ Icc 0 r₀, 0 ≤ ω t := by
    intro t ht
    exact mul_nonneg hCnonneg (Real.rpow_nonneg ht.1 α)
  have hωzero : ω 0 = 0 := by
    simp [ω, Real.zero_rpow hαpos.ne']
  have hpowTendsto : Tendsto (fun u : ℝ => u ^ (α - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hβpos
  have hratioEq : ∀ᶠ u in 𝓝[>] (0 : ℝ), ω u / u = C * u ^ (α - 1) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have huPos : 0 < u := hu
    calc
      ω u / u = C * (u ^ α / u) := by simp [ω, div_eq_mul_inv]; ring
      _ = C * u ^ (α - 1) := by rw [← Real.rpow_sub_one huPos.ne' α]
  have hωtendsto : Tendsto (fun u => ω u / u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun u => C * u ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hpowTendsto)
    exact (tendsto_congr' hratioEq).mpr hlim
  have hUmod : ∀ u, u ∈ Icc 0 r₀ → 0 ≤ ω u := hωnonneg
  have hsmallBridge (rs : ℝ) (hrs : rs ∈ Ioc 0 rs₀) : 4 * rs < r₀ := by
    have hrsle : rs ≤ rs₀ := hrs.2
    linarith
  refine ⟨rs₀, hrs₀, C, hrs₀Bridge, hCnonneg, ?_⟩
  intro rs hrs
  have hrsBridge : 4 * rs < r₀ := hsmallBridge rs hrs
  have hrsδ : 4 * rs ≤ δ := by
    have hrsle : rs ≤ rs₀ := hrs.2
    linarith
  have hmod : ∀ u ∈ Icc 0 (4 * rs), ω u ≤ u / 8 := by
    intro u hu
    exact hωsmall u hu.1 (le_trans hu.2 hrsδ)
  have hfull : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        ω (g s) + ω (G y) := by
    intro s y hgs hGy
    have hqO := hprojection s y hgs hGy
    have hid := hidentity s y hqO
    calc
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)|
          = |R s y| := by rw [hid]; congr 1; ring
      _ ≤ C * (g s ^ α + G y ^ α) := hprofileBound s y hgs hGy
      _ = ω (g s) + ω (G y) := by simp [ω]; ring
  unfold GKEK.DiffProfiles
  refine ⟨hr₀, hgconvex, hGconvex, hgNonneg, hGnonneg, hgZero, hGzero,
    hgBound, hGBound, hHs, hωmono, hωnonneg, hωzero, hωtendsto,
    hfull, hrs.1, hrsBridge, hmod, rfl⟩
end GKEK.Internal.Examples.Power

end
