/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Fixed neighborhood for relative exponential leveling
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Assembly

open Set Topology

private theorem ekUniform_posNorm_coordBound {d : ℕ} (hd : 0 < d)
    (v : GKEK.Pos d) (r : ℝ) (hr : 0 ≤ r)
    (hcoord : ∀ i : Fin d, ‖v i‖ ≤ r) :
    ‖v‖ ≤ (d : ℝ) * r := by
  rw [EuclideanSpace.norm_eq]
  have hsum : (∑ i : Fin d, ‖v.ofLp i‖ ^ 2) ≤ (d : ℝ) ^ 2 * r ^ 2 := by
    calc
      (∑ i : Fin d, ‖v.ofLp i‖ ^ 2) ≤ ∑ i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hc := hcoord i
        have hc' : ‖v.ofLp i‖ ≤ r := by simpa using hc
        have hn : 0 ≤ ‖v.ofLp i‖ := norm_nonneg _
        have hfac : 0 ≤ (r - ‖v.ofLp i‖) * (r + ‖v.ofLp i‖) :=
          mul_nonneg (sub_nonneg.mpr hc') (add_nonneg hr hn)
        nlinarith
      _ = (d : ℝ) * r ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * r ^ 2 := by
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        have hd2 : 0 ≤ (d : ℝ) ^ 2 - (d : ℝ) := by
          nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by positivity)
            (sub_nonneg.mpr hd')]
        have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
        have hprod := mul_nonneg hd2 hr2
        nlinarith
  calc
    Real.sqrt (∑ i : Fin d, ‖v.ofLp i‖ ^ 2) ≤
        Real.sqrt ((d : ℝ) ^ 2 * r ^ 2) := Real.sqrt_le_sqrt hsum
    _ = (d : ℝ) * r := by
      have harg : (d : ℝ) ^ 2 * r ^ 2 = ((d : ℝ) * r) ^ 2 := by ring
      rw [harg, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hr)]

private theorem ekUniform_phaseCube_dist_le {d : ℕ} (hd : 0 < d)
    (x₀ x : GKEK.Phase d) (r : ℝ) (hr : 0 ≤ r)
    (hx : x ∈ GKEK.Internal.Wells.phaseProductCube x₀ r r) :
    dist x x₀ ≤ 2 * (d : ℝ) * r := by
  have hcoords := (GKEK.Internal.Wells.mem_phaseProductCube x₀ x r r).mp hx
  have hqcoord : ∀ i : Fin d, ‖(x.q - x₀.q) i‖ ≤ r := by
    intro i
    have h' : |(x.q - x₀.q) i| < r := by simpa using hcoords.1 i
    rw [Real.norm_eq_abs]
    exact le_of_lt h'
  have hpcoord : ∀ i : Fin d, ‖(x.p - x₀.p) i‖ ≤ r := by
    intro i
    have h' : |(x.p - x₀.p) i| < r := by simpa using hcoords.2 i
    rw [Real.norm_eq_abs]
    exact le_of_lt h'
  have hqnorm := ekUniform_posNorm_coordBound hd (x.q - x₀.q) r hr hqcoord
  have hpnorm := ekUniform_posNorm_coordBound hd (x.p - x₀.p) r hr hpcoord
  have hqdist : dist x.q x₀.q ≤ (d : ℝ) * r := by
    simpa [dist_eq_norm] using hqnorm
  have hpdist : dist x.p x₀.p ≤ (d : ℝ) * r := by
    simpa [dist_eq_norm] using hpnorm
  have hformula : dist x x₀ =
      Real.sqrt (dist x.q x₀.q ^ 2 + dist x.p x₀.p ^ 2) := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_dist_eq_of_L2 x x₀
  have hprod : dist x x₀ ≤ dist x.q x₀.q + dist x.p x₀.p := by
    rw [hformula]
    have ha : 0 ≤ dist x.q x₀.q := dist_nonneg
    have hb : 0 ≤ dist x.p x₀.p := dist_nonneg
    have hs : (Real.sqrt (dist x.q x₀.q ^ 2 + dist x.p x₀.p ^ 2)) ^ 2 =
        dist x.q x₀.q ^ 2 + dist x.p x₀.p ^ 2 :=
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith [sq_nonneg (dist x.q x₀.q - dist x.p x₀.p)]
  calc
    dist x x₀ ≤ dist x.q x₀.q + dist x.p x₀.p := hprod
    _ ≤ (d : ℝ) * r + (d : ℝ) * r := add_le_add hqdist hpdist
    _ = 2 * (d : ℝ) * r := by ring

private theorem ekUniform_isOpenPhaseProductCube {d : ℕ}
    (x₀ : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (GKEK.Internal.Wells.phaseProductCube x₀ rq rp) := by
  have hqCont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.q i) := by
    change Continuous (fun x : GKEK.Phase d => ((EuclideanSpace.equiv (Fin d) ℝ) x.q) i)
    exact (continuous_apply i).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)))
  have hpCont (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
    change Continuous (fun x : GKEK.Phase d => ((EuclideanSpace.equiv (Fin d) ℝ) x.p) i)
    exact (continuous_apply i).comp ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp
      (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)))
  have hq (i : Fin d) : IsOpen {x : GKEK.Phase d | |x.q i - x₀.q i| < rq} :=
    isOpen_lt (continuous_abs.comp ((hqCont i).sub continuous_const)) continuous_const
  have hp (i : Fin d) : IsOpen {x : GKEK.Phase d | |x.p i - x₀.p i| < rp} :=
    isOpen_lt (continuous_abs.comp ((hpCont i).sub continuous_const)) continuous_const
  have hset : GKEK.Internal.Wells.phaseProductCube x₀ rq rp =
      (⋂ i : Fin d, {x : GKEK.Phase d | |x.q i - x₀.q i| < rq}) ∩
      (⋂ i : Fin d, {x : GKEK.Phase d | |x.p i - x₀.p i| < rp}) := by
    ext x
    simp [GKEK.Internal.Wells.phaseProductCube]
  rw [hset]
  exact (isOpen_iInter_of_finite hq).inter (isOpen_iInter_of_finite hp)

private theorem ekUniform_sphere_nonempty {d : ℕ} (hd : 0 < d)
    (x₀ : GKEK.Phase d) (r : ℝ) (hr : 0 < r) :
    (Metric.sphere x₀ r).Nonempty := by
  let i : Fin d := ⟨0, by omega⟩
  let e : GKEK.Pos d := EuclideanSpace.single i (1 : ℝ)
  let v : GKEK.Phase d := GKEK.Phase.mk e 0
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e, EuclideanSpace.single]
  have hv2 : ‖v‖ ^ 2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [v, GKEK.Phase.mk, he]
  have hv : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  refine ⟨x₀ + r • v, Metric.mem_sphere.mpr ?_⟩
  rw [dist_eq_norm]
  simp [v, norm_smul, hv, Real.norm_eq_abs, abs_of_pos hr]

/-- Choose the fixed ball, levels, product cube, and smaller neighborhood used by the
relative-leveling corollary (the choose neighborhood step in the proof of Corollary
(cor:ek-uniform)). -/
theorem ekUniform_chooseNeighborhood {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (B : Set (GKEK.Phase d)) (hBclosed : IsClosed B)
    (hBavoid : GKEK.Phase.mk qa 0 ∉ B) :
    ∃ ρ b₁ b₂ b₃ rq rp : ℝ, ∃ Q₀ V₀ : Set (GKEK.Phase d), ∃ Δ₀ : ℝ,
      0 < ρ ∧
      Disjoint (Metric.closedBall (GKEK.Phase.mk qa 0) ρ) B ∧
      (∀ x ∈ Metric.closedBall (GKEK.Phase.mk qa 0) ρ,
        GKEK.ham U (GKEK.Phase.mk qa 0) ≤ GKEK.ham U x ∧
          (GKEK.ham U x = GKEK.ham U (GKEK.Phase.mk qa 0) →
            x = GKEK.Phase.mk qa 0)) ∧
      GKEK.ham U (GKEK.Phase.mk qa 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      b₃ < sInf (GKEK.ham U '' Metric.sphere (GKEK.Phase.mk qa 0) ρ) ∧
      0 < rq ∧ 0 < rp ∧
      Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk qa 0) rq rp ∧
      IsOpen Q₀ ∧ IsOpen V₀ ∧ GKEK.Phase.mk qa 0 ∈ V₀ ∧
      closure V₀ ⊆ Q₀ ∧
      closure Q₀ ⊆ {x | GKEK.ham U x < b₁} ∧
      Δ₀ = b₁ - sSup (GKEK.ham U '' Q₀) ∧ 0 < Δ₀ := by
  let xa : GKEK.Phase d := GKEK.Phase.mk qa 0
  have hUcont : Continuous U := LocallyLipschitz.continuous hU.lip
  have hqCont : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hpCont : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hHamCont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    have hUcomp : Continuous (fun x : GKEK.Phase d => U x.q) := hUcont.comp hqCont
    have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
      continuous_norm.comp hpCont
    have hpow : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := hnorm.pow 2
    have hterm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
      convert hpow.div_const 2 using 1
    exact hUcomp.add hterm
  have hqaLocal : IsLocalMin U qa := by
    have hmem : qa ∈ {q : GKEK.Pos d | IsLocalMin U q} := by
      rw [hU.minima]
      simp
    exact hmem
  change ∀ᶠ q in 𝓝 qa, U qa ≤ U q at hqaLocal
  obtain ⟨δU, hδUpos, hUlocal⟩ := Metric.eventually_nhds_iff.mp hqaLocal
  have havoid : xa ∈ Bᶜ := by simpa [xa] using hBavoid
  obtain ⟨δB, hδBpos, hBball⟩ :=
    Metric.mem_nhds_iff.mp (hBclosed.isOpen_compl.mem_nhds havoid)
  have hqa_qb_dist : 0 < dist qa qb := dist_pos.mpr hU.ne
  let t : ℝ := min δU (min (dist qa qb) δB)
  let ρ : ℝ := t / 4
  have htpos : 0 < t := by dsimp [t]; positivity
  have hρpos : 0 < ρ := by dsimp [ρ]; positivity
  have htU : t ≤ δU := min_le_left _ _
  have htsep : t ≤ dist qa qb := le_trans (min_le_right _ _) (min_le_left _ _)
  have htB : t ≤ δB := le_trans (min_le_right _ _) (min_le_right _ _)
  have hρU : 2 * ρ < δU := by dsimp [ρ]; linarith
  have hρltU : ρ < δU := by linarith [hρU, hρpos]
  have hρsep : ρ < dist qa qb := by dsimp [ρ]; linarith
  have hρB : ρ < δB := by dsimp [ρ]; linarith
  have hminBall : ∀ x ∈ Metric.closedBall xa ρ,
      GKEK.ham U xa ≤ GKEK.ham U x ∧
        (GKEK.ham U x = GKEK.ham U xa → x = xa) := by
    intro x hx
    have hxball : dist x xa ≤ ρ := Metric.mem_closedBall.mp hx
    have hqdist : dist x.q qa ≤ ρ := by
      calc
        dist x.q qa = dist x.q xa.q := by simp [xa, GKEK.Phase.q, GKEK.Phase.mk]
        _ ≤ dist x xa := by
          simpa [GKEK.Phase.q] using WithLp.dist_fst_le x xa
        _ ≤ ρ := hxball
    have hUqx : U qa ≤ U x.q := hUlocal (lt_of_le_of_lt hqdist hρltU)
    have hcenterHam : GKEK.ham U xa = U qa := by
      simp [GKEK.ham, xa, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    constructor
    · rw [hcenterHam, GKEK.ham]
      linarith [sq_nonneg (‖x.p‖)]
    · intro heq
      have heq' : U x.q + ‖x.p‖ ^ 2 / 2 = U qa := by
        simpa [GKEK.ham, xa, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using heq
      have hUeq : U x.q = U qa := by nlinarith [sq_nonneg (‖x.p‖)]
      have hp : x.p = 0 := by
        apply norm_eq_zero.mp
        nlinarith [sq_nonneg (‖x.p‖)]
      have hmargin : 0 < δU - ρ := by linarith [hρU]
      have hxqLocal : IsLocalMin U x.q := by
        change ∀ᶠ y in 𝓝 x.q, U x.q ≤ U y
        rw [Metric.eventually_nhds_iff]
        refine ⟨δU - ρ, hmargin, ?_⟩
        intro y hy
        have hyqa : dist y qa < δU := by
          have htri := dist_triangle y x.q qa
          linarith
        calc
          U x.q = U qa := hUeq
          _ ≤ U y := hUlocal hyqa
      have hxqmem : x.q ∈ {q : GKEK.Pos d | IsLocalMin U q} := hxqLocal
      rw [hU.minima] at hxqmem
      have hxqcases : x.q = qa ∨ x.q = qb := by simpa using hxqmem
      rcases hxqcases with hqa | hqb
      · apply (WithLp.ext_iff (p := 2)).2
        have hpair : x.ofLp = (qa, 0) :=
          Prod.ext (by simpa [GKEK.Phase.q] using hqa)
            (by simpa [GKEK.Phase.p] using hp)
        simpa [xa, GKEK.Phase.mk] using hpair
      · have hqbDist : dist qa qb ≤ ρ := by
          simpa [dist_comm, hqb] using hqdist
        linarith [hρsep]
  have hdisj : Disjoint (Metric.closedBall xa ρ) B := by
    rw [Set.disjoint_left]
    intro x hx hxB
    have hxcompl : x ∈ Bᶜ := hBball (Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hρB))
    exact hxcompl hxB
  let yM : GKEK.Phase d := Classical.choose
    ((isCompact_sphere xa ρ).exists_isMinOn
      (ekUniform_sphere_nonempty hd xa ρ hρpos) hHamCont.continuousOn)
  have hyM : yM ∈ Metric.sphere xa ρ :=
    (Classical.choose_spec ((isCompact_sphere xa ρ).exists_isMinOn
      (ekUniform_sphere_nonempty hd xa ρ hρpos) hHamCont.continuousOn)).1
  have hyMmin : IsMinOn (GKEK.ham U) (Metric.sphere xa ρ) yM :=
    (Classical.choose_spec ((isCompact_sphere xa ρ).exists_isMinOn
      (ekUniform_sphere_nonempty hd xa ρ hρpos) hHamCont.continuousOn)).2
  have hyMball : yM ∈ Metric.closedBall xa ρ :=
    Metric.mem_closedBall.mpr (le_of_eq (Metric.mem_sphere.mp hyM))
  have hxa_lt_yM : GKEK.ham U xa < GKEK.ham U yM := by
    apply lt_of_le_of_ne (hminBall yM hyMball).1
    intro heq
    have hpoint : yM = xa := (hminBall yM hyMball).2 heq.symm
    have hsphere : dist xa xa = ρ := by
      simpa [hpoint] using Metric.mem_sphere.mp hyM
    exact hρpos.ne' (by simpa using hsphere.symm)
  let S : Set ℝ := GKEK.ham U '' Metric.sphere xa ρ
  have hSnonempty : S.Nonempty := Set.image_nonempty.mpr (ekUniform_sphere_nonempty hd xa ρ hρpos)
  have hSbelow : BddBelow S := by
    refine ⟨GKEK.ham U yM, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    exact hyMmin hx
  have hyMmem : GKEK.ham U yM ∈ S := ⟨yM, hyM, rfl⟩
  have hsInf : sInf S = GKEK.ham U yM := by
    apply le_antisymm
    · exact csInf_le hSbelow hyMmem
    · apply le_csInf hSnonempty
      rintro z ⟨x, hx, rfl⟩
      exact hyMmin hx
  have hsInf' : sInf (GKEK.ham U '' Metric.sphere xa ρ) = GKEK.ham U yM := by
    simpa [S] using hsInf
  have hxa_lt_sphereInf : GKEK.ham U xa < sInf (GKEK.ham U '' Metric.sphere xa ρ) := by
    simpa [hsInf'] using hxa_lt_yM
  let b₁ : ℝ := (GKEK.ham U xa + GKEK.ham U yM) / 2
  let b₂ : ℝ := (b₁ + GKEK.ham U yM) / 2
  let b₃ : ℝ := (b₂ + GKEK.ham U yM) / 2
  have hxa_b₁ : GKEK.ham U xa < b₁ := by dsimp [b₁]; linarith [hxa_lt_yM]
  have hb₁_b₂ : b₁ < b₂ := by dsimp [b₂, b₁]; linarith [hxa_lt_yM]
  have hb₂_b₃ : b₂ < b₃ := by dsimp [b₃, b₂, b₁]; linarith [hxa_lt_yM]
  have hb₃_sphere : b₃ < sInf (GKEK.ham U '' Metric.sphere xa ρ) := by
    rw [hsInf']
    dsimp [b₃, b₂, b₁]
    linarith [hxa_lt_yM]
  let c : ℝ := (GKEK.ham U xa + b₁) / 2
  have hxa_c : GKEK.ham U xa < c := by dsimp [c]; linarith [hxa_b₁]
  have hc_b₁ : c < b₁ := by dsimp [c]; linarith [hxa_b₁]
  have hSublevelOpen : IsOpen {x : GKEK.Phase d | GKEK.ham U x < c} :=
    isOpen_lt hHamCont continuous_const
  obtain ⟨δQ, hδQpos, hOpenBallQ⟩ :=
    Metric.mem_nhds_iff.mp (hSublevelOpen.mem_nhds (by simpa [xa] using hxa_c))
  let r : ℝ := δQ / (8 * (d : ℝ))
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrmul : 2 * (d : ℝ) * r = δQ / 4 := by
    dsimp [r]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp [hd0]
    ring
  let Q₀ := GKEK.Internal.Wells.phaseProductCube xa r r
  let V₀ := Metric.ball xa (r / 2)
  let Δ₀ := b₁ - sSup (GKEK.ham U '' Q₀)
  have hQclosedBall : Q₀ ⊆ Metric.closedBall xa (δQ / 4) := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    calc
      dist x xa ≤ 2 * (d : ℝ) * r := ekUniform_phaseCube_dist_le hd xa x r hrpos.le hx
      _ = δQ / 4 := hrmul
  have hQclosureBall : closure Q₀ ⊆ Metric.closedBall xa (δQ / 4) :=
    closure_minimal hQclosedBall Metric.isClosed_closedBall
  have hQsublevel : ∀ x ∈ Q₀, GKEK.ham U x < c := by
    intro x hx
    have hxclosedball := Metric.mem_closedBall.mp (hQclosedBall hx)
    have hsmall : δQ / 4 < δQ := by linarith [hδQpos]
    exact hOpenBallQ (Metric.mem_ball.mpr (lt_of_le_of_lt hxclosedball hsmall))
  have hQnonempty : Q₀.Nonempty := by
    refine ⟨xa, ?_⟩
    simp [Q₀, GKEK.Internal.Wells.phaseProductCube, hrpos]
  have hsup_le : sSup (GKEK.ham U '' Q₀) ≤ c := by
    apply csSup_le (Set.image_nonempty.mpr hQnonempty)
    rintro z ⟨x, hx, rfl⟩
    exact le_of_lt (hQsublevel x hx)
  have hΔpos : 0 < Δ₀ := by
    dsimp [Δ₀]
    linarith [hc_b₁, hsup_le]
  have hQopen : IsOpen Q₀ := by
    exact ekUniform_isOpenPhaseProductCube xa r r
  have hVopen : IsOpen V₀ := Metric.isOpen_ball
  have hxaV : xa ∈ V₀ := Metric.mem_ball_self (by linarith [hrpos])
  have hVclosureBall : closure V₀ ⊆ Metric.closedBall xa (r / 2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hVclosureQ : closure V₀ ⊆ Q₀ := by
    intro x hx
    have hxball : dist x xa ≤ r / 2 :=
      Metric.mem_closedBall.mp (hVclosureBall hx)
    change x ∈ GKEK.Internal.Wells.phaseProductCube xa r r
    rw [GKEK.Internal.Wells.mem_phaseProductCube]
    constructor
    · intro i
      have hcoord : ‖(x.q - xa.q).ofLp i‖ ≤ ‖x.q - xa.q‖ :=
        PiLp.norm_apply_le (x.q - xa.q) i
      have hqdist : dist x.q xa.q ≤ dist x xa := by
        simpa [GKEK.Phase.q] using WithLp.dist_fst_le x xa
      have hstrict : ‖(x.q - xa.q) i‖ < r := by
        calc
          ‖(x.q - xa.q) i‖ ≤ ‖x.q - xa.q‖ := hcoord
          _ = dist x.q xa.q := by rw [dist_eq_norm]
          _ ≤ dist x xa := hqdist
          _ ≤ r / 2 := hxball
          _ < r := by linarith [hrpos]
      simpa [Real.norm_eq_abs] using hstrict
    · intro i
      have hcoord : ‖(x.p - xa.p).ofLp i‖ ≤ ‖x.p - xa.p‖ :=
        PiLp.norm_apply_le (x.p - xa.p) i
      have hpdist : dist x.p xa.p ≤ dist x xa := by
        simpa [GKEK.Phase.p] using WithLp.dist_snd_le x xa
      have hstrict : ‖(x.p - xa.p) i‖ < r := by
        calc
          ‖(x.p - xa.p) i‖ ≤ ‖x.p - xa.p‖ := hcoord
          _ = dist x.p xa.p := by rw [dist_eq_norm]
          _ ≤ dist x xa := hpdist
          _ ≤ r / 2 := hxball
          _ < r := by linarith [hrpos]
      simpa [Real.norm_eq_abs] using hstrict
  have hQclosureSublevel : closure Q₀ ⊆ {x | GKEK.ham U x < b₁} := by
    intro x hx
    have hxclosedball := Metric.mem_closedBall.mp (hQclosureBall hx)
    have hsmall : δQ / 4 < δQ := by linarith [hδQpos]
    have hxball : x ∈ Metric.ball xa δQ := Metric.mem_ball.mpr
      (lt_of_le_of_lt hxclosedball hsmall)
    exact lt_trans (hOpenBallQ hxball) hc_b₁
  refine ⟨ρ, b₁, b₂, b₃, r, r, Q₀, V₀, Δ₀, ?_⟩
  refine ⟨hρpos, ?_, ?_, hxa_b₁, hb₁_b₂, hb₂_b₃, hb₃_sphere,
    hrpos, hrpos, rfl, hQopen, hVopen, ?_, hVclosureQ, hQclosureSublevel, rfl, hΔpos⟩
  · simpa [xa] using hdisj
  · simpa [xa] using hminBall
  · simpa [xa, V₀] using hxaV

end GKEK.Internal.Assembly

end
