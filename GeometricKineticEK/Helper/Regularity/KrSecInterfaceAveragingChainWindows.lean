/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingAdmissibleExteriorCurves

/-!
# Kinetic windows along an admissible curve
-/

@[expose] public section

open Set Metric

namespace GKEK.Internal.Regularity

private theorem phase_norm_le_components {d : ℕ} (x : GKEK.Phase d) :
    ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖x.ofLp.1‖ ^ 2 + ‖x.ofLp.2‖ ^ 2) ≤
    ‖x.ofLp.1‖ + ‖x.ofLp.2‖
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · have ha : 0 ≤ ‖x.ofLp.1‖ := norm_nonneg _
    have hb : 0 ≤ ‖x.ofLp.2‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖x.ofLp.1‖ - ‖x.ofLp.2‖)]

private theorem averagingTaylorBound {d : ℕ} (L M : ℝ) (hM : 0 ≤ M)
    (p y : ℝ → GKEK.Pos d)
    (hy : ∀ t, HasDerivAt y (p t) t)
    (hp : LipschitzOnWith (Real.toNNReal M) p (Set.Icc 0 L))
    {t h : ℝ} (ht : t ∈ Set.Icc 0 L) (ht' : t + h ∈ Set.Icc 0 L)
    (hh : 0 < h) :
    ‖y (t + h) - y t - h • p t‖ ≤ M * h ^ 2 := by
  let f : ℝ → GKEK.Pos d := y - (fun s => (s - t) • p t)
  have hf : ∀ s ∈ Set.Icc t (t + h), HasDerivWithinAt f (p s - p t)
      (Set.Icc t (t + h)) s := by
    intro s hs
    have hl : HasDerivAt (fun x : ℝ => (x - t) • p t) (p t) s := by
      convert (hasDerivAt_id s).sub_const t |>.smul_const (p t) using 1 <;> simp
    have hsub := (hy s).sub hl
    exact hsub.hasDerivWithinAt
  have hbound : ∀ s ∈ Set.Icc t (t + h), ‖p s - p t‖ ≤ M * h := by
    intro s hs
    have hts : s ∈ Set.Icc 0 L := ⟨le_trans ht.1 hs.1, le_trans hs.2 ht'.2⟩
    have hdiff := hp.dist_le_mul s hts t ht
    rw [dist_eq_norm, Real.coe_toNNReal M hM] at hdiff
    have hst : 0 ≤ s - t := sub_nonneg.mpr hs.1
    have hsh : s - t ≤ h := by
      calc
        s - t ≤ (t + h) - t := sub_le_sub_right hs.2 t
        _ = h := by ring
    calc
      ‖p s - p t‖ = dist (p s) (p t) := by rw [dist_eq_norm]
      _ ≤ M * dist s t := hdiff
      _ = M * (s - t) := by rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hst]
      _ ≤ M * h := mul_le_mul_of_nonneg_left hsh hM
  have hmv := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hf hbound (⟨le_rfl, by linarith⟩ : t ∈ Set.Icc t (t + h))
      (⟨by linarith, le_rfl⟩ : t + h ∈ Set.Icc t (t + h))
  have hend : f (t + h) - f t = y (t + h) - y t - h • p t := by
    dsimp [f]
    module
  calc
    ‖y (t + h) - y t - h • p t‖ = ‖f (t + h) - f t‖ := by rw [hend]
    _ ≤ M * h * ‖(t + h) - t‖ := hmv
    _ = M * h ^ 2 := by
      have hnorm : ‖(t + h) - t‖ = h := by
        rw [Real.norm_eq_abs]
        have heq : (t + h) - t = h := by ring
        rw [heq, abs_of_pos hh]
      rw [hnorm]
      ring

private theorem sameCenterCylinderSubset {d : ℕ} {r R : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hrr : r ^ 2 < R ^ 2) (hqq : r ^ 3 < R ^ 3)
    (hpp : r < R) (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticCylinder r hr z₀ ⊆ GKEK.kineticCylinder R hR z₀ := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  exact ⟨by nlinarith, htop, lt_of_lt_of_le hq (le_of_lt hqq),
    lt_of_lt_of_le hp (le_of_lt hpp)⟩

private theorem earlierCylinderSubset {d : ℕ} {r R t h : ℝ} (hr : 0 < r)
    (hR : 0 < R) (hh : 0 < h) (hwindow : h + r ^ 2 < R ^ 2)
    (hqq : r ^ 3 < R ^ 3) (hpp : r < R)
    (q v : GKEK.Pos d) :
    GKEK.kineticCylinder r hr (t, GKEK.Phase.mk q v) ⊆
      GKEK.kineticCylinder R hR (t + h, GKEK.Phase.mk (q + h • v) v) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq, GKEK.Phase.mk] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · linarith
  · have hcancel :
        z.2.ofLp.1 - (q + h • v) - (z.1 - (t + h)) • v =
          z.2.ofLp.1 - q - (z.1 - t) • v := by module
    rw [hcancel]
    exact lt_trans hq hqq
  · simpa using lt_trans hp hpp

private theorem sqrt_lt_of_lt_sq {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a)
    (hxa : x < a ^ 2) : Real.sqrt x < a := by
  have hs : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx
  have hn := Real.sqrt_nonneg x
  nlinarith [sq_nonneg (Real.sqrt x - a)]

private theorem ambientCylinderSubsetThickening {d : ℕ}
    (L δ ell h t M H : ℝ) (p y : ℝ → GKEK.Pos d)
    (_hδ : 0 < δ) (hell : 0 < ell) (_hh : 0 < h)
    (hTimeSmall : ell ^ 2 < δ / 16)
    (hMomentumSmall : ell + M * h < δ / 16)
    (hPositionSmall : ell ^ 3 + H * ell ^ 2 + M * h ^ 2 < δ / 16)
    (_hM : 0 ≤ M) (_hH : 0 ≤ H)
    (hpBound : ‖p t‖ ≤ H)
    (hpStep : ‖p (t + h) - p t‖ ≤ M * h)
    (hyStep : ‖y (t + h) - y t - h • p t‖ ≤ M * h ^ 2)
    (htCurve : t + h ∈ Set.Icc 0 L)
    (_hcompact : IsCompact (Set.range fun s : Set.Icc 0 L =>
      (s.1, GKEK.Phase.mk (y s.1) (p s.1))))
    (z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder ell hell
      (t + h, GKEK.Phase.mk (y t + h • p t) (p t))) :
    z ∈ Metric.thickening δ
      (Set.range fun s : Set.Icc 0 L =>
        (s.1, GKEK.Phase.mk (y s.1) (p s.1))) := by
  change (t + h - ell ^ 2 < z.1 ∧ z.1 ≤ t + h ∧
    ‖z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t‖ < ell ^ 3 ∧
    ‖z.2.p - p t‖ < ell) at hz
  have htime : ‖z.1 - (t + h)‖ < ell ^ 2 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [hz.1, hz.2.1]
  have hqerr : ‖z.2.q - y (t + h)‖ < δ / 16 := by
    have heq : z.2.q - y (t + h) =
        (z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t) +
          (z.1 - (t + h)) • p t + ((y t + h • p t) - y (t + h)) := by
      module
    rw [heq]
    calc
      ‖(z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t) +
          (z.1 - (t + h)) • p t + ((y t + h • p t) - y (t + h))‖
          ≤ ‖z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t‖ +
            ‖(z.1 - (t + h)) • p t‖ + ‖(y t + h • p t) - y (t + h)‖ := by
              calc
                ‖(z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t) +
                    (z.1 - (t + h)) • p t + ((y t + h • p t) - y (t + h))‖
                    ≤ ‖(z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t) +
                        (z.1 - (t + h)) • p t‖ + ‖(y t + h • p t) - y (t + h)‖ :=
                      norm_add_le _ _
                _ ≤ (‖z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t‖ +
                    ‖(z.1 - (t + h)) • p t‖) + ‖(y t + h • p t) - y (t + h)‖ :=
                      add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ ell ^ 3 + H * ell ^ 2 + M * h ^ 2 := by
        have hsmul : ‖(z.1 - (t + h)) • p t‖ ≤ ell ^ 2 * H := by
          rw [norm_smul, Real.norm_eq_abs]
          have htime' : |z.1 - (t + h)| ≤ ell ^ 2 := by
            simpa [Real.norm_eq_abs] using htime.le
          exact mul_le_mul htime' hpBound (norm_nonneg _) (sq_nonneg ell)
        have hreverse : ‖(y t + h • p t) - y (t + h)‖ =
            ‖y (t + h) - y t - h • p t‖ := by
          calc
            ‖(y t + h • p t) - y (t + h)‖ =
                ‖y (t + h) - (y t + h • p t)‖ := norm_sub_rev _ _
            _ = ‖y (t + h) - y t - h • p t‖ := by congr 1; module
        rw [hreverse]
        calc
          ‖z.2.q - (y t + h • p t) - (z.1 - (t + h)) • p t‖ +
              ‖(z.1 - (t + h)) • p t‖ + ‖y (t + h) - y t - h • p t‖
              ≤ ell ^ 3 + ell ^ 2 * H + M * h ^ 2 := by
                exact add_le_add (add_le_add (le_of_lt hz.2.2.1) hsmul) hyStep
          _ = ell ^ 3 + H * ell ^ 2 + M * h ^ 2 := by ring
      _ < δ / 16 := hPositionSmall
  have hpErr : ‖z.2.p - p (t + h)‖ < δ / 16 := by
    calc
      ‖z.2.p - p (t + h)‖ = ‖(z.2.p - p t) + (p t - p (t + h))‖ := by congr 1; module
      _ ≤ ‖z.2.p - p t‖ + ‖p t - p (t + h)‖ := norm_add_le _ _
      _ = ‖z.2.p - p t‖ + ‖p (t + h) - p t‖ := by
        congr 1
        exact norm_sub_rev _ _
      _ < ell + M * h := add_lt_add_of_lt_of_le hz.2.2.2 hpStep
      _ < δ / 16 := hMomentumSmall
  have hphase : ‖z.2 - GKEK.Phase.mk (y (t + h)) (p (t + h))‖ < δ / 8 := by
    have hle := phase_norm_le_components
      (z.2 - GKEK.Phase.mk (y (t + h)) (p (t + h)))
    have hcoords :
        ‖(z.2 - GKEK.Phase.mk (y (t + h)) (p (t + h))).q‖ +
          ‖(z.2 - GKEK.Phase.mk (y (t + h)) (p (t + h))).p‖ < δ / 8 := by
      have hsum : ‖z.2.q - y (t + h)‖ + ‖z.2.p - p (t + h)‖ < δ / 8 := by
        linarith
      simpa [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using hsum
    exact lt_of_le_of_lt hle hcoords
  have hdist : dist z (t + h, GKEK.Phase.mk (y (t + h)) (p (t + h))) < δ := by
    rw [dist_eq_norm, Prod.norm_def]
    apply max_lt_iff.mpr
    constructor
    · exact lt_of_lt_of_le (by simpa [Real.norm_eq_abs] using htime) (by linarith [hTimeSmall, _hδ])
    · have hphaseProd : ‖(z - (t + h, GKEK.Phase.mk (y (t + h)) (p (t + h)))).2‖ < δ / 8 := by
        simpa using hphase
      exact lt_trans hphaseProd (by nlinarith [_hδ])
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(t + h, GKEK.Phase.mk (y (t + h)) (p (t + h))), ?_, hdist⟩
  exact ⟨⟨t + h, htCurve⟩, rfl⟩

-- The statement has three dependent cylinder lets with proof-valued radius guards; reducing
-- those nested centers at the export boundary exceeds Lean's default heartbeat budget.
set_option maxHeartbeats 400000 in
/-- The fitting of admissible-curve points into fixed kinetic windows: for all sufficiently fine
equal subdivisions, consecutive curve points fit the fixed kinetic cylinders and their enclosing
cylinder lies in the open exterior. -/
theorem averagingChainWindows {d : ℕ} (L τ₀ M : ℝ) (hL : 0 < L) (hτ₀ : 0 < τ₀)
    (hτeq : τ₀ = (19 / 8 : ℝ) * (1 / 20 : ℝ) ^ 2) (hM : 0 ≤ M)
    (O : Set (ℝ × GKEK.Phase d)) (hOopen : IsOpen O)
    (y p : ℝ → GKEK.Pos d) (hy : ∀ t, HasDerivAt y (p t) t)
    (hp : LipschitzOnWith (Real.toNNReal M) p (Set.Icc 0 L))
    (hcompact : IsCompact (Set.range fun t : Set.Icc 0 L =>
      (t.1, GKEK.Phase.mk (y t.1) (p t.1))))
    (hExterior : ∀ t ∈ Set.Icc 0 L,
      (t, GKEK.Phase.mk (y t) (p t)) ∈ O) :
    ∃ N₀ : ℕ, ∀ N : ℕ, (hN : N₀ ≤ N) → (hNpos : 0 < N) →
      let h : ℝ := L / N
      let ℓ : ℝ := Real.sqrt (h / τ₀)
      ∀ j : ℕ, j < N →
        let zⱼ : ℝ × GKEK.Phase d :=
          (j * h, GKEK.Phase.mk (y (j * h)) (p (j * h)))
        let zNext : ℝ × GKEK.Phase d :=
          ((j + 1) * h, GKEK.Phase.mk (y ((j + 1) * h)) (p ((j + 1) * h)))
        let zplus : ℝ × GKEK.Phase d := GKEK.kolmogorovMul zⱼ (h, GKEK.Phase.mk 0 0)
        let r₀ : ℝ := 1 / 20
        ‖p ((j + 1) * h) - p (j * h)‖ ≤ M * h ∧
        ‖y ((j + 1) * h) - y (j * h) - h • p (j * h)‖ ≤ M * h ^ 2 ∧
        M * h < r₀ * ℓ / 4 ∧ M * h ^ 2 < (r₀ * ℓ / 4) ^ 3 ∧
        let Qambient : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder ℓ (by positivity) zplus
        let Qminus : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (r₀ * ℓ / 4) (by positivity) zⱼ
        let Qplus : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder (r₀ * ℓ / 4) (by positivity) zplus
        Qambient ⊆ O ∧ Qminus ⊆ Qambient ∧ Qplus ⊆ Qambient ∧ zNext ∈ Qplus := by
  classical
  let K : Set (ℝ × GKEK.Phase d) :=
    Set.range fun t : Set.Icc 0 L => (t.1, GKEK.Phase.mk (y t.1) (p t.1))
  have hKcompact : IsCompact K := by simpa [K] using hcompact
  have hKsubO : K ⊆ O := by
    rintro z ⟨t, rfl⟩
    exact hExterior t.1 t.2
  obtain ⟨δ, hδ, hδO⟩ := hKcompact.exists_thickening_subset_open hOopen hKsubO
  obtain ⟨R, hRball⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : ℝ × GKEK.Phase d)).mp hKcompact.isBounded
  have hRpos : 0 < R := by
    have hzero : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, le_of_lt hL⟩
    have hzK : (0, GKEK.Phase.mk (y 0) (p 0)) ∈ K := ⟨⟨0, hzero⟩, rfl⟩
    have hzPhase : ‖GKEK.Phase.mk (y 0) (p 0)‖ < R := by
      simpa [Metric.mem_ball] using hRball hzK
    exact lt_of_le_of_lt (norm_nonneg _) hzPhase
  have hMomentumBound : ∀ t ∈ Set.Icc 0 L, ‖p t‖ ≤ R := by
    intro t ht
    let z : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk (y t) (p t))
    have hzK : z ∈ K := ⟨⟨t, ht⟩, rfl⟩
    have hzball : dist z 0 < R := by simpa [Metric.mem_ball] using hRball hzK
    have hzNorm : ‖z‖ < R := by simpa [dist_eq_norm] using hzball
    have hpPhase : ‖z.2.p‖ ≤ ‖z.2‖ := WithLp.norm_snd_le (GKEK.Pos d) z.2
    have hphaseOuter : ‖z.2‖ ≤ ‖z‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    have hpz : ‖z.2.p‖ < R := lt_of_le_of_lt (hpPhase.trans hphaseOuter) hzNorm
    simpa [z, GKEK.Phase.mk, GKEK.Phase.p] using hpz.le
  let r₀ : ℝ := 1 / 20
  let c : ℝ := r₀ / 4
  let a : ℝ := c / (2 * (M * τ₀ + 1))
  let b : ℝ := c ^ 3 / (2 * (M * τ₀ ^ 2 + 1))
  let q : ℝ := δ / (16 * (R + M * τ₀ ^ 2 + 1))
  let v : ℝ := δ / (16 * (M * τ₀ + 1))
  let w : ℝ := δ / 16
  let ell₀ : ℝ := min 1 (min a (min b (min q (min v w))))
  have hcpos : 0 < c := by norm_num [c, r₀]
  have hc_lt_one : c < 1 := by norm_num [c, r₀]
  have haPos : 0 < a := by dsimp [a]; positivity
  have hbPos : 0 < b := by dsimp [b]; positivity
  have hqPos : 0 < q := by dsimp [q]; positivity
  have hvPos : 0 < v := by dsimp [v]; positivity
  have hwPos : 0 < w := by dsimp [w]; positivity
  have hell₀ : 0 < ell₀ := by dsimp [ell₀]; positivity
  have hell₀One : ell₀ ≤ 1 := by dsimp [ell₀]; exact min_le_left _ _
  have hell₀a : ell₀ ≤ a := by
    dsimp [ell₀]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hell₀b : ell₀ ≤ b := by
    dsimp [ell₀]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hell₀q : ell₀ ≤ q := by
    dsimp [ell₀]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hell₀v : ell₀ ≤ v := by
    dsimp [ell₀]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hell₀w : ell₀ ≤ w := by
    dsimp [ell₀]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  let A : ℝ := τ₀ * ell₀ ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / A)
  have hN₀pos : 0 < (N₀ : ℝ) := by
    have : 0 < L / A := div_pos hL hA
    linarith
  refine ⟨N₀, ?_⟩
  intro N hN hNpos
  dsimp only
  let h : ℝ := L / (N : ℝ)
  let ell : ℝ := Real.sqrt (h / τ₀)
  have hNposReal : 0 < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hN0le : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hLsmall : h < A := by
    have hLltN₀ : L < A * (N₀ : ℝ) := by
      have := (div_lt_iff₀ hA).mp hN₀
      nlinarith
    have hLltN : L < A * (N : ℝ) :=
      lt_of_lt_of_le hLltN₀ (mul_le_mul_of_nonneg_left hN0le (le_of_lt hA))
    dsimp [h]
    exact (div_lt_iff₀ hNposReal).2 hLltN
  have hh : 0 < h := by dsimp [h]; exact div_pos hL hNposReal
  have hArg : 0 < h / τ₀ := div_pos hh hτ₀
  have hEllSq : ell ^ 2 = h / τ₀ := by
    dsimp [ell]
    exact Real.sq_sqrt (le_of_lt hArg)
  have hEllLt : ell < ell₀ := by
    apply sqrt_lt_of_lt_sq (le_of_lt hArg) hell₀
    apply (div_lt_iff₀ hτ₀).2
    dsimp [A] at hLsmall ⊢
    simpa [mul_comm] using hLsmall
  have hRelation : h = τ₀ * ell ^ 2 := by
    rw [hEllSq]
    dsimp [h]
    field_simp [ne_of_gt hτ₀]
  have hell : 0 < ell := by dsimp [ell]; exact Real.sqrt_pos.2 hArg
  have hEllNonneg : 0 ≤ ell := le_of_lt hell
  have hEllSqLe : ell ^ 2 ≤ ell := by
    nlinarith [sq_nonneg (ell - 1)]
  have hEll3Le : ell ^ 3 ≤ ell := by
    calc
      ell ^ 3 = ell ^ 2 * ell := by ring
      _ ≤ ell * ell := mul_le_mul_of_nonneg_right hEllSqLe hEllNonneg
      _ = ell ^ 2 := by ring
      _ ≤ ell := hEllSqLe
  have hEll4Le : ell ^ 4 ≤ ell := by
    calc
      ell ^ 4 = ell ^ 3 * ell := by ring
      _ ≤ ell * ell := mul_le_mul_of_nonneg_right hEll3Le hEllNonneg
      _ = ell ^ 2 := by ring
      _ ≤ ell := hEllSqLe
  have hMT : 0 ≤ M * τ₀ := mul_nonneg hM (le_of_lt hτ₀)
  have hMT2 : 0 ≤ M * τ₀ ^ 2 := mul_nonneg hM (sq_nonneg τ₀)
  have hMTEll : M * τ₀ * ell < c := by
    have hratio : ell < c / (2 * (M * τ₀ + 1)) := lt_of_lt_of_le hEllLt hell₀a
    have hmul := mul_lt_mul_of_pos_right hratio (by positivity : 0 < 2 * (M * τ₀ + 1))
    have hmul' : ell * (2 * (M * τ₀ + 1)) < c := by
      calc
        ell * (2 * (M * τ₀ + 1)) < (c / (2 * (M * τ₀ + 1))) * (2 * (M * τ₀ + 1)) := hmul
        _ = c := by field_simp [ne_of_gt (by positivity : 0 < 2 * (M * τ₀ + 1))]
    nlinarith [hMT, hEllNonneg, hmul']
  have hMT2Ell : M * τ₀ ^ 2 * ell < c ^ 3 := by
    have hratio : ell < c ^ 3 / (2 * (M * τ₀ ^ 2 + 1)) := lt_of_lt_of_le hEllLt hell₀b
    have hmul := mul_lt_mul_of_pos_right hratio (by positivity : 0 < 2 * (M * τ₀ ^ 2 + 1))
    have hmul' : ell * (2 * (M * τ₀ ^ 2 + 1)) < c ^ 3 := by
      calc
        ell * (2 * (M * τ₀ ^ 2 + 1)) < (c ^ 3 / (2 * (M * τ₀ ^ 2 + 1))) *
            (2 * (M * τ₀ ^ 2 + 1)) := hmul
        _ = c ^ 3 := by field_simp [ne_of_gt (by positivity : 0 < 2 * (M * τ₀ ^ 2 + 1))]
    nlinarith [hMT2, hEllNonneg, hmul']
  have hHEll : (R + M * τ₀ ^ 2 + 1) * ell < δ / 16 := by
    have hratio : ell < δ / (16 * (R + M * τ₀ ^ 2 + 1)) := lt_of_lt_of_le hEllLt hell₀q
    have hmul := mul_lt_mul_of_pos_right hratio (by positivity : 0 < 16 * (R + M * τ₀ ^ 2 + 1))
    have hmul' : ell * (16 * (R + M * τ₀ ^ 2 + 1)) < δ := by
      calc
        ell * (16 * (R + M * τ₀ ^ 2 + 1)) <
            (δ / (16 * (R + M * τ₀ ^ 2 + 1))) * (16 * (R + M * τ₀ ^ 2 + 1)) := hmul
        _ = δ := by field_simp [ne_of_gt (by positivity : 0 < 16 * (R + M * τ₀ ^ 2 + 1))]
    have hmul'' : ((R + M * τ₀ ^ 2 + 1) * ell) * 16 < δ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul'
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2 hmul''
  have hMEll : (M * τ₀ + 1) * ell < δ / 16 := by
    have hratio : ell < δ / (16 * (M * τ₀ + 1)) := lt_of_lt_of_le hEllLt hell₀v
    have hmul := mul_lt_mul_of_pos_right hratio (by positivity : 0 < 16 * (M * τ₀ + 1))
    have hmul' : ell * (16 * (M * τ₀ + 1)) < δ := by
      calc
        ell * (16 * (M * τ₀ + 1)) < (δ / (16 * (M * τ₀ + 1))) *
            (16 * (M * τ₀ + 1)) := hmul
        _ = δ := by field_simp [ne_of_gt (by positivity : 0 < 16 * (M * τ₀ + 1))]
    have hmul'' : ((M * τ₀ + 1) * ell) * 16 < δ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hmul'
    exact (lt_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2 hmul''
  have hTimeSmall : ell ^ 2 < δ / 16 := by
    have hEllW : ell < δ / 16 := lt_of_lt_of_le hEllLt hell₀w
    exact lt_of_le_of_lt hEllSqLe hEllW
  have hMomentumSmall : ell + M * h < δ / 16 := by
    rw [hRelation]
    have hMul : M * (τ₀ * ell ^ 2) ≤ M * τ₀ * ell := by
      calc
        M * (τ₀ * ell ^ 2) = (M * τ₀) * ell ^ 2 := by ring
        _ ≤ (M * τ₀) * ell := mul_le_mul_of_nonneg_left hEllSqLe hMT
    calc
      ell + M * (τ₀ * ell ^ 2) ≤ ell + M * τ₀ * ell := add_le_add (le_refl _) hMul
      _ = (M * τ₀ + 1) * ell := by ring
      _ < δ / 16 := hMEll
  have hPositionSmall : ell ^ 3 + R * ell ^ 2 + M * h ^ 2 < δ / 16 := by
    rw [hRelation]
    have hSquare : M * (τ₀ * ell ^ 2) ^ 2 = M * τ₀ ^ 2 * ell ^ 4 := by ring
    rw [hSquare]
    have hMulH : R * ell ^ 2 ≤ R * ell := mul_le_mul_of_nonneg_left hEllSqLe (le_of_lt hRpos)
    have hMulM : M * τ₀ ^ 2 * ell ^ 4 ≤ M * τ₀ ^ 2 * ell :=
      mul_le_mul_of_nonneg_left hEll4Le hMT2
    calc
      ell ^ 3 + R * ell ^ 2 + M * τ₀ ^ 2 * ell ^ 4 ≤
          ell + R * ell + M * τ₀ ^ 2 * ell := by
            exact add_le_add (add_le_add hEll3Le hMulH) hMulM
      _ = (R + M * τ₀ ^ 2 + 1) * ell := by ring
      _ < δ / 16 := hHEll
  have hWinMom : M * h < c * ell := by
    rw [hRelation]
    have hEq : M * (τ₀ * ell ^ 2) = (M * τ₀ * ell) * ell := by ring
    rw [hEq]
    exact mul_lt_mul_of_pos_right hMTEll hell
  have hWinPos : M * h ^ 2 < (c * ell) ^ 3 := by
    rw [hRelation]
    calc
      M * (τ₀ * ell ^ 2) ^ 2 = (M * τ₀ ^ 2 * ell) * ell ^ 3 := by ring
      _ < c ^ 3 * ell ^ 3 := mul_lt_mul_of_pos_right hMT2Ell (pow_pos hell 3)
      _ = (c * ell) ^ 3 := by ring
  have hLagWindow : h + (c * ell) ^ 2 < ell ^ 2 := by
    rw [hRelation]
    have hcoef : τ₀ + c ^ 2 < 1 := by
      rw [hτeq]
      norm_num [c, r₀]
    calc
      τ₀ * ell ^ 2 + (c * ell) ^ 2 = (τ₀ + c ^ 2) * ell ^ 2 := by ring
      _ < 1 * ell ^ 2 := mul_lt_mul_of_pos_right hcoef (sq_pos_of_pos hell)
      _ = ell ^ 2 := by ring
  have hcEllLt : c * ell < ell := by
    calc
      c * ell < 1 * ell := mul_lt_mul_of_pos_right hc_lt_one hell
      _ = ell := by ring
  have hcEll2Lt : (c * ell) ^ 2 < ell ^ 2 := by
    have hc2 : c ^ 2 < 1 := by norm_num [c, r₀]
    calc
      (c * ell) ^ 2 = c ^ 2 * ell ^ 2 := by ring
      _ < 1 * ell ^ 2 := mul_lt_mul_of_pos_right hc2 (sq_pos_of_pos hell)
      _ = ell ^ 2 := by ring
  have hcEll3Lt : (c * ell) ^ 3 < ell ^ 3 := by
    have hc3 : c ^ 3 < 1 := by norm_num [c, r₀]
    calc
      (c * ell) ^ 3 = c ^ 3 * ell ^ 3 := by ring
      _ < 1 * ell ^ 3 := mul_lt_mul_of_pos_right hc3 (pow_pos hell 3)
      _ = ell ^ 3 := by ring
  intro j hj
  let t : ℝ := (j : ℝ) * h
  have hjN : (j : ℝ) < (N : ℝ) := by exact_mod_cast hj
  have hj1N : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hj)
  have hmulN : (N : ℝ) * h = L := by
    dsimp [h]
    field_simp [ne_of_gt hNposReal]
  have hsum : t + h = ((j + 1 : ℕ) : ℝ) * h := by
    change (j : ℝ) * h + h = ((j + 1 : ℕ) : ℝ) * h
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have htStart : t ∈ Set.Icc 0 L := by
    constructor
    · dsimp [t]
      exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hh)
    · dsimp [t]
      calc
        (j : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hjN.le (le_of_lt hh)
        _ = L := hmulN
  have htNext : t + h ∈ Set.Icc 0 L := by
    refine ⟨add_nonneg htStart.1 (le_of_lt hh), ?_⟩
    have hj1 : ((j + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right hj1N (le_of_lt hh)
    rw [hsum]
    exact le_trans hj1 hmulN.le
  have hMomRaw := hp.dist_le_mul (t + h) htNext t htStart
  have htimeDist : dist (t + h) t = h := by
    rw [dist_eq_norm, Real.norm_eq_abs, show (t + h) - t = h by ring, abs_of_pos hh]
  have hMom : ‖p (t + h) - p t‖ ≤ M * h := by
    rw [dist_eq_norm] at hMomRaw
    rw [Real.coe_toNNReal M hM] at hMomRaw
    rw [htimeDist] at hMomRaw
    exact hMomRaw
  have hTaylorRaw := averagingTaylorBound L M hM p y hy hp htStart htNext hh
  have hTaylor : ‖y (t + h) - y t - h • p t‖ ≤ M * h ^ 2 := by
    exact hTaylorRaw
  have hpBound := hMomentumBound t htStart
  have hzplus : GKEK.kolmogorovMul
      (t, GKEK.Phase.mk (y t) (p t)) (h, GKEK.Phase.mk 0 0) =
        (t + h, GKEK.Phase.mk (y t + h • p t) (p t)) := by
    ext
    · simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
    · apply WithLp.ofLp_injective 2
      simp [GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hAmbientThin : GKEK.kineticCylinder ell (by positivity)
      (GKEK.kolmogorovMul (t, GKEK.Phase.mk (y t) (p t)) (h, GKEK.Phase.mk 0 0)) ⊆
      Metric.thickening δ K := by
    rw [hzplus]
    intro z hz
    exact ambientCylinderSubsetThickening L δ ell h t M R p y hδ
      (Real.sqrt_pos.2 hArg) hh hTimeSmall hMomentumSmall hPositionSmall hM
      (le_of_lt hRpos) hpBound hMom hTaylor htNext hKcompact z hz
  have hQminus : GKEK.kineticCylinder (c * ell) (mul_pos hcpos (Real.sqrt_pos.2 hArg))
      (t, GKEK.Phase.mk (y t) (p t)) ⊆
      GKEK.kineticCylinder ell (Real.sqrt_pos.2 hArg)
        (GKEK.kolmogorovMul (t, GKEK.Phase.mk (y t) (p t)) (h, GKEK.Phase.mk 0 0)) := by
    rw [hzplus]
    exact earlierCylinderSubset (mul_pos hcpos (Real.sqrt_pos.2 hArg))
      (Real.sqrt_pos.2 hArg) hh hLagWindow hcEll3Lt hcEllLt
      (y t) (p t)
  have hQplus : GKEK.kineticCylinder (c * ell) (mul_pos hcpos (Real.sqrt_pos.2 hArg))
      (GKEK.kolmogorovMul (t, GKEK.Phase.mk (y t) (p t)) (h, GKEK.Phase.mk 0 0)) ⊆
      GKEK.kineticCylinder ell (Real.sqrt_pos.2 hArg)
        (GKEK.kolmogorovMul (t, GKEK.Phase.mk (y t) (p t)) (h, GKEK.Phase.mk 0 0)) := by
    rw [hzplus]
    exact sameCenterCylinderSubset (mul_pos hcpos (Real.sqrt_pos.2 hArg))
      (Real.sqrt_pos.2 hArg) hcEll2Lt hcEll3Lt hcEllLt
      (t + h, GKEK.Phase.mk (y t + h • p t) (p t))
  have hNextQ : (t + h, GKEK.Phase.mk (y (t + h)) (p (t + h))) ∈
      GKEK.kineticCylinder (c * ell) (mul_pos hcpos (Real.sqrt_pos.2 hArg))
        (t + h, GKEK.Phase.mk (y t + h • p t) (p t)) := by
    change ((t + h) - (c * ell) ^ 2 < t + h ∧ (t + h) ≤ t + h ∧
      ‖y (t + h) - (y t + h • p t) - ((t + h) - (t + h)) • p t‖ < (c * ell) ^ 3 ∧
      ‖p (t + h) - p t‖ < c * ell)
    refine ⟨by nlinarith [sq_pos_of_pos (mul_pos hcpos (Real.sqrt_pos.2 hArg))], le_rfl, ?_, ?_⟩
    · have hq : ‖y (t + h) - (y t + h • p t)‖ ≤ M * h ^ 2 := by
        have heq : y (t + h) - (y t + h • p t) = y (t + h) - y t - h • p t := by module
        rw [heq]
        exact hTaylor
      simpa using lt_of_le_of_lt hq hWinPos
    · exact lt_of_le_of_lt hMom hWinMom
  have hRadius : c * ell = r₀ * ell / 4 := by dsimp [c]; ring
  have hMomExact :
      ‖p (((j + 1 : ℕ) : ℝ) * h) - p ((j : ℝ) * h)‖ ≤ M * h := by
    simpa [hsum, t, Nat.cast_add, Nat.cast_one] using hMom
  have hTaylorExact :
      ‖y (((j + 1 : ℕ) : ℝ) * h) - y ((j : ℝ) * h) - h • p ((j : ℝ) * h)‖ ≤ M * h ^ 2 := by
    simpa [hsum, t, Nat.cast_add, Nat.cast_one] using hTaylor
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [h, Nat.cast_add, Nat.cast_one] using hMomExact
  · simpa [h, Nat.cast_add, Nat.cast_one] using hTaylorExact
  · simpa [hRadius, r₀, h, ell] using hWinMom
  · simpa [hRadius, r₀, h, ell] using hWinPos
  · refine ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · intro z hz
      exact hδO (hAmbientThin hz)
    · simpa [hRadius, r₀, t, h, ell, hsum] using hQminus
    · simpa [hRadius, r₀, t, h, ell, hsum] using hQplus
    · simpa [hRadius, r₀, t, h, ell, hsum, hzplus] using hNextQ

end GKEK.Internal.Regularity

end
