/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.LemSublevelAccess
public import GeometricKineticEK.Helper.Standing.AssmStandingHamiltonianSublevels
public import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite low-energy chains for the weighted control estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace GKEK.Internal.Wells

private theorem continuous_phase_q_coord {d : ℕ} (i : Fin d) :
    Continuous (fun z : GKEK.Phase d => z.q i) := by
  change Continuous (fun z : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.fst z) i)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem continuous_phase_p_coord {d : ℕ} (i : Fin d) :
    Continuous (fun z : GKEK.Phase d => z.p i) := by
  change Continuous (fun z : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
    (WithLp.snd z) i)
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp
    (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem phaseProductCube_isOpen {d : ℕ} (x : GKEK.Phase d) (rq rp : ℝ) :
    IsOpen (phaseProductCube x rq rp) := by
  unfold phaseProductCube
  rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => ?_).inter (isOpen_iInter_of_finite fun i => ?_)
  · have h : Continuous (fun y : GKEK.Phase d => y.q i - x.q i) := by
      exact (continuous_phase_q_coord i).sub continuous_const
    exact isOpen_lt (continuous_abs.comp h) continuous_const
  · have h : Continuous (fun y : GKEK.Phase d => y.p i - x.p i) := by
      exact (continuous_phase_p_coord i).sub continuous_const
    exact isOpen_lt (continuous_abs.comp h) continuous_const

private theorem euclidean_norm_le_card_mul_of_coord_le {d : ℕ} (x : GKEK.Pos d)
    {r : ℝ} (hr : 0 ≤ r) (hcoord : ∀ i : Fin d, |x i| ≤ r) :
    ‖x‖ ≤ (d : ℝ) * r := by
  have hsquare : ‖x‖ ^ 2 ≤ ((d : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ i : Fin d, x i ^ 2 ≤ ∑ _i : Fin d, r ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have habs : |x i| ^ 2 ≤ r ^ 2 :=
          (sq_le_sq₀ (a := |x i|) (b := r) (abs_nonneg _) hr).mpr (hcoord i)
        nlinarith [sq_abs (x i), habs]
      _ = (d : ℝ) * r ^ 2 := by simp
      _ ≤ ((d : ℝ) * r) ^ 2 := by
        by_cases hdz : d = 0
        · simp [hdz]
        · have hd : (1 : ℝ) ≤ d := by
            exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hdz)
          nlinarith [sq_nonneg ((d : ℝ) * r), sq_nonneg r]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hr)).mp hsquare

private theorem phase_dist_le_of_coords {d : ℕ} (x y : GKEK.Phase d)
    (rq rp : ℝ) (hrq : 0 ≤ rq) (hrp : 0 ≤ rp)
    (hq : ∀ i : Fin d, |y.q i - x.q i| ≤ rq)
    (hp : ∀ i : Fin d, |y.p i - x.p i| ≤ rp) :
    dist y x ≤ (d : ℝ) * (rq + rp) := by
  have hqnorm : ‖y.q - x.q‖ ≤ (d : ℝ) * rq :=
    euclidean_norm_le_card_mul_of_coord_le (y.q - x.q) hrq (by
      intro i
      simpa using hq i)
  have hpnorm : ‖y.p - x.p‖ ≤ (d : ℝ) * rp :=
    euclidean_norm_le_card_mul_of_coord_le (y.p - x.p) hrp (by
      intro i
      simpa using hp i)
  have hnormsq : ‖y - x‖ ^ 2 = ‖y.q - x.q‖ ^ 2 + ‖y.p - x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (WithLp.prod_norm_sq_eq_of_L2 (y - x))
  rw [dist_eq_norm]
  have hqSq : ‖y.q - x.q‖ ^ 2 ≤ ((d : ℝ) * rq) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hrq)).2 hqnorm
  have hpSq : ‖y.p - x.p‖ ^ 2 ≤ ((d : ℝ) * rp) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hrp)).2 hpnorm
  have hcross : 0 ≤ 2 * ((d : ℝ) * rq) * ((d : ℝ) * rp) := by positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hrq hrp))).mp
  rw [hnormsq]
  nlinarith [hqSq, hpSq, hcross]

private theorem ball_subset_phaseProductCube {d : ℕ} (x : GKEK.Phase d)
    (ρ rq rp : ℝ) (hρq : ρ ≤ rq) (hρp : ρ ≤ rp) :
    Metric.ball x ρ ⊆ phaseProductCube x rq rp := by
  intro y hy
  have hyx : dist y x < ρ := Metric.mem_ball.mp hy
  rw [mem_phaseProductCube]
  constructor
  · intro i
    have hcoord : |(y - x).q i| ≤ ‖(y - x).q‖ := by
      calc
        |(y - x).q i| = |inner ℝ ((y - x).q) (EuclideanSpace.single i 1)| := by
          simp [EuclideanSpace.inner_single_right]
        _ ≤ ‖(y - x).q‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖(y - x).q‖ := by simp
    have hproj : ‖(y - x).q‖ ≤ ‖y - x‖ := by
      change ‖WithLp.fst (y - x)‖ ≤ ‖y - x‖
      exact WithLp.norm_fst_le (GKEK.Pos d) (y - x)
    have h : |y.q i - x.q i| < rq := by
      calc
        |y.q i - x.q i| = |(y - x).q i| := by
          simp [GKEK.Phase.q, sub_eq_add_neg]
        _ ≤ ‖(y - x).q‖ := hcoord
        _ ≤ ‖y - x‖ := hproj
        _ = dist y x := by rw [dist_eq_norm]
        _ < ρ := hyx
        _ ≤ rq := hρq
    exact h
  · intro i
    have hcoord : |(y - x).p i| ≤ ‖(y - x).p‖ := by
      calc
        |(y - x).p i| = |inner ℝ ((y - x).p) (EuclideanSpace.single i 1)| := by
          simp [EuclideanSpace.inner_single_right]
        _ ≤ ‖(y - x).p‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖(y - x).p‖ := by simp
    have hproj : ‖(y - x).p‖ ≤ ‖y - x‖ := by
      change ‖WithLp.snd (y - x)‖ ≤ ‖y - x‖
      exact WithLp.norm_snd_le (GKEK.Pos d) (y - x)
    have h : |y.p i - x.p i| < rp := by
      calc
        |y.p i - x.p i| = |(y - x).p i| := by
          simp [GKEK.Phase.p, sub_eq_add_neg]
        _ ≤ ‖(y - x).p‖ := hcoord
        _ ≤ ‖y - x‖ := hproj
        _ = dist y x := by rw [dist_eq_norm]
        _ < ρ := hyx
        _ ≤ rp := hρp
    exact h

private theorem phaseProductCube_subset_ball {d : ℕ} (x : GKEK.Phase d)
    (rq rp δ : ℝ) (hrq : 0 ≤ rq) (hrp : 0 ≤ rp)
    (hsize : (d : ℝ) * (rq + rp) < δ) :
    phaseProductCube x rq rp ⊆ Metric.ball x δ := by
  intro y hy
  have hy' : (∀ i : Fin d, |y.q i - x.q i| < rq) ∧
      (∀ i : Fin d, |y.p i - x.p i| < rp) := by
    simpa [phaseProductCube] using hy
  have hdist := phase_dist_le_of_coords x y rq rp hrq hrp
    (fun i => (hy'.1 i).le) (fun i => (hy'.2 i).le)
  apply Metric.mem_ball.mpr
  simpa [dist_comm] using (lt_of_le_of_lt hdist hsize)

private theorem volume_pos_of_open_nonempty {d : ℕ} {S : Set (GKEK.Phase d)}
    (hSopen : IsOpen S) (hSnonempty : S.Nonempty) : 0 < volume S := by
  obtain ⟨x, hx⟩ := hSnonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hSopen x hx
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume x hr) (measure_mono hball)

private theorem phaseQ_continuous {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst x)
  exact WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem gradient_bound_on_compact {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) {K : Set (GKEK.Pos d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  have hcover : ∀ i : K, ∃ c : ℝ≥0, ∃ V : Set (GKEK.Pos d),
      IsOpen V ∧ i.1 ∈ V ∧ LipschitzOnWith c U V := by
    intro i
    obtain ⟨c, t, ht, hLip'⟩ := hLip i.1
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨c, Metric.ball i.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr,
      hLip'.mono hball⟩
  choose c V hVopen hxV hVlip using hcover
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hVopen (by
    intro q hq
    exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxV ⟨q, hq⟩⟩)
  let C : ℝ := ∑ i ∈ s, (c i : ℝ)
  refine ⟨C, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i hi => (c i).2
  · intro q hq
    have hqcover : q ∈ ⋃ i ∈ s, V i := hs hq
    simp only [mem_iUnion, mem_iUnion] at hqcover
    obtain ⟨i, hi, hqi⟩ := hqcover
    have hgrad : ‖gradient U q‖ ≤ (c i : ℝ) := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitzOn ℝ ((hVopen i).mem_nhds hqi) (hVlip i)
    have hle : (c i : ℝ) ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun j hj => (c j).2) hi
    exact hgrad.trans hle

private structure WeightedControlLocalChain {d : ℕ}
    (H : GKEK.Phase d → ℝ) (x_a x_b : GKEK.Phase d)
    (A B : Set (GKEK.Phase d)) (η : ℝ) (x : GKEK.Phase d) where
  radiiQ : ℝ
  radiiP : ℝ
  pathRadius : ℝ
  hRadii : 0 < radiiQ ∧ 0 < radiiP ∧ 0 < pathRadius
  length : ℕ
  centers : Fin (length + 1) → GKEK.Phase d
  endpoint : GKEK.Phase d
  hstart : centers ⟨0, by omega⟩ = x
  hend : centers ⟨length, by omega⟩ = endpoint
  hendpoint : endpoint = x_a ∨ endpoint = x_b
  hinitial : ∀ y ∈ phaseProductCube x radiiQ radiiP,
    |H y - H x| < η / 8
  hpath : ∀ k y, y ∈ phaseProductCube (centers k) pathRadius pathRadius →
    H y < H x + η / 4
  hoverlap₀ : volume (phaseProductCube x radiiQ radiiP ∩
    phaseProductCube (centers ⟨0, by omega⟩) pathRadius pathRadius) > 0
  hoverlap : ∀ k : Fin length,
    volume (phaseProductCube (centers k.castSucc) pathRadius pathRadius ∩
      phaseProductCube (centers k.succ) pathRadius pathRadius) > 0
  hterminal : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball endpoint ρ ⊆
    phaseProductCube (centers ⟨length, by omega⟩) pathRadius pathRadius ∩
      (interior A ∪ interior B)

-- The finite interval subdivision and compact path thickening require extra heartbeats.
set_option maxHeartbeats 400000 in
private theorem weightedControlLocalChain {d : ℕ} (hd : 0 < d)
    (H : GKEK.Phase d → ℝ) (hHcontinuous : Continuous H)
    (hHsublevels : ∀ t : ℝ, IsCompact {y | H y ≤ t})
    (x_a x_b : GKEK.Phase d) (hxa : IsLocalMin H x_a) (hxb : IsLocalMin H x_b)
    (hxab : x_a ≠ x_b) (honly : ∀ y, IsLocalMin H y → y = x_a ∨ y = x_b)
    (A B : Set (GKEK.Phase d))
    (hA_ball : ∃ r : ℝ, 0 < r ∧ Metric.ball x_a r ⊆ interior A)
    (hB_ball : ∃ r : ℝ, 0 < r ∧ Metric.ball x_b r ⊆ interior B)
    (η : ℝ) (hη : 0 < η) (x : GKEK.Phase d) :
    ∃ D : WeightedControlLocalChain H x_a x_b A B η x,
      IsOpen (phaseProductCube x D.radiiQ D.radiiP) ∧
      Metric.ball x D.radiiQ ⊆ phaseProductCube x D.radiiQ D.radiiP := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let Oinitial : Set (GKEK.Phase d) := {y | |H y - H x| < η / 8}
  have hOinitial : IsOpen Oinitial := by
    exact isOpen_lt (continuous_abs.comp (hHcontinuous.sub continuous_const))
      continuous_const
  have hxOinitial : x ∈ Oinitial := by
    simp [Oinitial, hη]
  obtain ⟨δinitial, hδinitial, hballinitial⟩ :=
    Metric.isOpen_iff.mp hOinitial x hxOinitial
  let rinitial : ℝ := δinitial / (4 * (d : ℝ))
  have hrinitial : 0 < rinitial := by
    dsimp [rinitial]
    positivity
  have hinitial_size : (d : ℝ) * (rinitial + rinitial) < δinitial := by
    dsimp [rinitial]
    have : (0 : ℝ) < (d : ℝ) := hdR
    field_simp
    nlinarith [hδinitial]
  have hinitial_cube_ball :
      phaseProductCube x rinitial rinitial ⊆ Metric.ball x δinitial :=
    phaseProductCube_subset_ball x rinitial rinitial δinitial hrinitial.le hrinitial.le
      hinitial_size
  have hinitial_cube_open := phaseProductCube_isOpen x rinitial rinitial
  have hinitial_ball_cube := ball_subset_phaseProductCube x rinitial rinitial rinitial
    le_rfl le_rfl

  -- Use sublevel access to choose an endpoint at one of the listed minima.
  let haccess := sublevel_access H hHcontinuous hHsublevels x_a x_b hxa hxb hxab honly
  obtain ⟨y, hyC, hyend⟩ := haccess.1 (H x + η / 8) x (by linarith)
  let V : Set (GKEK.Phase d) := {z | H z < H x + η / 8}
  let C : Set (GKEK.Phase d) := connectedComponentIn V x
  have hxV : x ∈ V := by dsimp [V]; linarith
  have hxC : x ∈ C := mem_connectedComponentIn hxV
  have hCsubset : C ⊆ V := connectedComponentIn_subset V x
  have hyC' : y ∈ C := by simpa [V, C] using hyC
  have hVopen : IsOpen V := isOpen_lt hHcontinuous continuous_const
  have hCopen : IsOpen C := by simpa [C] using hVopen.connectedComponentIn
  have hCconnected : IsConnected C :=
    (isConnected_connectedComponentIn_iff).2 (hCsubset hxC)
  have hPathConnected : IsPathConnected C := hCopen.isConnected_iff_isPathConnected.mp hCconnected
  let pathIn : JoinedIn C x y := hPathConnected.joinedIn x hxC y hyC'
  let γ : Path x y := pathIn.somePath
  have hpathLow : ∀ t : ↑unitInterval, H (γ t) < H x + η / 8 :=
    fun t => hCsubset (pathIn.somePath_mem t)
  have hpathImage : Set.range γ ⊆ {z | H z < H x + η / 4} := by
    rintro z ⟨t, rfl⟩
    exact (hpathLow t).trans (by linarith [hη])
  have hpathImageCompact : IsCompact (Set.range γ) := isCompact_range γ.continuous
  have hpathEnergyOpen : IsOpen {z | H z < H x + η / 4} :=
    isOpen_lt hHcontinuous continuous_const
  obtain ⟨δpath, hδpath, hpathThick⟩ :=
    hpathImageCompact.exists_cthickening_subset_open hpathEnergyOpen hpathImage
  let rpath : ℝ := δpath / (4 * (d : ℝ))
  have hrpath : 0 < rpath := by dsimp [rpath]; positivity
  have hpath_size : (d : ℝ) * (rpath + rpath) < δpath := by
    dsimp [rpath]
    field_simp
    nlinarith [hδpath]

  -- Thicken the compact path while retaining the strict energy bound.
  have hpathBallThick (t : ↑unitInterval) :
      Metric.ball (γ t) δpath ⊆ Metric.cthickening δpath (Set.range γ) := by
    intro z hz
    rw [Metric.mem_cthickening_iff]
    have hdist : dist z (γ t) < δpath := Metric.mem_ball.mp hz
    have hed : edist z (γ t) < ENNReal.ofReal δpath := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hδpath).2 hdist
    have hmem : γ t ∈ Set.range γ := ⟨t, rfl⟩
    exact (Metric.infEDist_le_edist_of_mem (x := z) (y := γ t)
      (s := Set.range γ) hmem).trans hed.le

  -- Subdivide the unit interval so consecutive path centers remain close.
  let cover : ↑unitInterval → Set (↑unitInterval) :=
    fun t => γ ⁻¹' Metric.ball (γ t) (rpath / 4)
  have hcoverOpen : ∀ t : ↑unitInterval, IsOpen (cover t) := by
    intro t
    exact Metric.isOpen_ball.preimage γ.continuous
  have hcover : (Set.univ : Set (↑unitInterval)) ⊆ ⋃ t : ↑unitInterval, cover t := by
    intro t ht
    rw [mem_iUnion]
    refine ⟨t, ?_⟩
    change γ t ∈ Metric.ball (γ t) (rpath / 4)
    exact Metric.mem_ball_self (by linarith [hrpath])
  obtain ⟨τ, hτ0, hτmono, hτend, hτcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcoverOpen hcover
  obtain ⟨N, hN⟩ := hτend
  let chain : Fin (N + 1) → GKEK.Phase d := fun k => γ (τ k.val)
  have hchain_start : chain ⟨0, by omega⟩ = x := by
    change γ (τ 0) = x
    rw [hτ0]
    exact γ.source'
  have hchain_end : chain ⟨N, by omega⟩ = y := by
    change γ (τ N) = y
    rw [hN N le_rfl]
    exact γ.target'
  have hstep : ∀ k : Fin N, dist (chain k.castSucc) (chain k.succ) < rpath := by
    intro k
    obtain ⟨t, ht⟩ := hτcover k.val
    have hτstep : τ k.val ≤ τ (k.val + 1) := hτmono (Nat.le_succ k.val)
    have hleft : τ k.val ∈ cover t := ht ⟨le_rfl, hτstep⟩
    have hright : τ (k.val + 1) ∈ cover t := ht ⟨hτstep, le_rfl⟩
    change γ (τ k.val) ∈ Metric.ball (γ t) (rpath / 4) at hleft
    change γ (τ (k.val + 1)) ∈ Metric.ball (γ t) (rpath / 4) at hright
    change dist (γ (τ k.val)) (γ (τ (k.val + 1))) < rpath
    calc
      dist (γ (τ k.val)) (γ (τ (k.val + 1))) ≤
          dist (γ (τ k.val)) (γ t) + dist (γ t) (γ (τ (k.val + 1))) := dist_triangle _ _ _
      _ < rpath / 4 + rpath / 4 := add_lt_add
        (Metric.mem_ball.mp hleft) (by simpa [dist_comm] using Metric.mem_ball.mp hright)
      _ < rpath := by linarith [hrpath]
  have hcenterThick (k : Fin (N + 1)) (z : GKEK.Phase d)
      (hz : z ∈ phaseProductCube (chain k) rpath rpath) :
      z ∈ Metric.cthickening δpath (Set.range γ) := by
    have hcubeball : z ∈ Metric.ball (γ (τ k.val)) δpath := by
      have h := phaseProductCube_subset_ball (chain k) rpath rpath δpath
        hrpath.le hrpath.le hpath_size hz
      simpa [chain] using h
    exact hpathBallThick (τ k.val) hcubeball
  have hchain_height : ∀ k (z : GKEK.Phase d),
      z ∈ phaseProductCube (chain k) rpath rpath → H z < H x + η / 4 := by
    intro k z hz
    exact hpathThick (hcenterThick k z hz)

  -- Keep the initial cube's energy close to its center and overlap the first path cube.
  have hinitial_variation : ∀ z ∈ phaseProductCube x rinitial rinitial,
      |H z - H x| < η / 8 := by
    intro z hz
    exact hballinitial (hinitial_cube_ball hz)
  have hbaseball : Metric.ball x rinitial ⊆ phaseProductCube x rinitial rinitial :=
    ball_subset_phaseProductCube x rinitial rinitial rinitial le_rfl le_rfl

  -- Adjacent cubes overlap in open sets of positive volume.
  have hfirstCenter : chain ⟨0, by omega⟩ = x := hchain_start
  have hfirstOverlapOpen : IsOpen
      (phaseProductCube x rinitial rinitial ∩
        phaseProductCube (chain ⟨0, by omega⟩) rpath rpath) :=
    hinitial_cube_open.inter (phaseProductCube_isOpen _ _ _)
  have hfirstOverlapNonempty :
      (phaseProductCube x rinitial rinitial ∩
        phaseProductCube (chain ⟨0, by omega⟩) rpath rpath).Nonempty := by
    refine ⟨x, ?_⟩
    constructor
    · simp [phaseProductCube, hrinitial]
    · rw [hfirstCenter]
      simp [phaseProductCube, hrpath]
  have hfirstOverlap :
      volume (phaseProductCube x rinitial rinitial ∩
        phaseProductCube (chain ⟨0, by omega⟩) rpath rpath) > 0 :=
    volume_pos_of_open_nonempty hfirstOverlapOpen hfirstOverlapNonempty
  have hadjacentOverlap : ∀ k : Fin N,
      (phaseProductCube (chain k.castSucc) rpath rpath ∩
        phaseProductCube (chain k.succ) rpath rpath).Nonempty := by
    intro k
    let z := midpoint ℝ (chain k.castSucc) (chain k.succ)
    have hzleft : dist z (chain k.castSucc) < rpath / 2 := by
      rw [dist_midpoint_left]
      norm_num
      have hdistnonneg : 0 ≤ dist (chain k.castSucc) (chain k.succ) := dist_nonneg
      nlinarith [hstep k, hdistnonneg]
    have hzright : dist z (chain k.succ) < rpath / 2 := by
      rw [dist_midpoint_right]
      norm_num
      have hdistnonneg : 0 ≤ dist (chain k.castSucc) (chain k.succ) := dist_nonneg
      nlinarith [hstep k, hdistnonneg]
    have hballleft : z ∈ Metric.ball (chain k.castSucc) (rpath / 2) := by
      rw [Metric.mem_ball]
      exact hzleft
    have hballright : z ∈ Metric.ball (chain k.succ) (rpath / 2) := by
      rw [Metric.mem_ball]
      exact hzright
    have hleft := ball_subset_phaseProductCube (chain k.castSucc) (rpath / 2)
      rpath rpath (by linarith [hrpath]) (by linarith [hrpath]) hballleft
    have hright := ball_subset_phaseProductCube (chain k.succ) (rpath / 2)
      rpath rpath (by linarith [hrpath]) (by linarith [hrpath]) hballright
    exact ⟨z, hleft, hright⟩
  have hadjacentOverlapVolume : ∀ k : Fin N,
      volume (phaseProductCube (chain k.castSucc) rpath rpath ∩
        phaseProductCube (chain k.succ) rpath rpath) > 0 := by
    intro k
    apply volume_pos_of_open_nonempty
    · exact (phaseProductCube_isOpen _ _ _).inter (phaseProductCube_isOpen _ _ _)
    · exact hadjacentOverlap k

  -- The final ball lies inside the well selected by the endpoint.
  have hterminalBall : ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball y ρ ⊆
      phaseProductCube (chain ⟨N, by omega⟩) rpath rpath ∩ (interior A ∪ interior B) := by
    rcases hyend with hya | hyb
    · rcases hA_ball with ⟨rA, hrA, hA⟩
      let ρ : ℝ := min (rA / 2) (rpath / 2)
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hρA : ρ ≤ rA := (min_le_left _ _).trans (by linarith [hrA])
      have hρpath : ρ ≤ rpath := (min_le_right _ _).trans (by linarith [hrpath])
      refine ⟨ρ, hρ, ?_⟩
      intro z hz
      have hcube := ball_subset_phaseProductCube y ρ rpath rpath hρpath hρpath hz
      constructor
      · simpa [hchain_end] using hcube
      · left
        exact hA (by
          rw [Metric.mem_ball] at hz ⊢
          simpa [hya] using (lt_of_lt_of_le hz hρA))
    · rcases hB_ball with ⟨rB, hrB, hB⟩
      let ρ : ℝ := min (rB / 2) (rpath / 2)
      have hρ : 0 < ρ := by dsimp [ρ]; positivity
      have hρB : ρ ≤ rB := (min_le_left _ _).trans (by linarith [hrB])
      have hρpath : ρ ≤ rpath := (min_le_right _ _).trans (by linarith [hrB, hrpath])
      refine ⟨ρ, hρ, ?_⟩
      intro z hz
      have hcube := ball_subset_phaseProductCube y ρ rpath rpath hρpath hρpath hz
      constructor
      · simpa [hchain_end] using hcube
      · right
        exact hB (by
          rw [Metric.mem_ball] at hz ⊢
          simpa [hyb] using (lt_of_lt_of_le hz hρB))

  refine ⟨⟨rinitial, rinitial, rpath, ⟨hrinitial, hrinitial, hrpath⟩,
      N, chain, y, hchain_start, hchain_end, hyend, hinitial_variation,
      hchain_height, hfirstOverlap, hadjacentOverlapVolume, hterminalBall⟩,
    hinitial_cube_open, hbaseball⟩



-- The compact sublevel cover and force projection use the maximum permitted heartbeat budget.
set_option maxHeartbeats 400000 in
/-- Finite chains with a uniform energy-rise allowance for equation (eq:weighted-control-height). -/
theorem weighted_control_height {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (q_a q_b : GKEK.Pos d)
    (hStanding : GKEK.Standing U q_a q_b) (A B : Set (GKEK.Phase d)) (hA_ball : ∃ r : ℝ, 0 < r ∧
    Metric.ball (GKEK.Phase.mk q_a 0) r ⊆ interior A) (hB_ball : ∃ r : ℝ, 0 < r ∧ Metric.ball
    (GKEK.Phase.mk q_b 0) r ⊆ interior B) (R η : ℝ) (hR : max (U q_a) (U q_b) < R) (hη : 0 < η)
    : ∃ J : ℕ, 0 < J ∧ ∃ centers : Fin J → GKEK.Phase d, ∃ radiiQ radiiP pathRadii : Fin J → ℝ,
    (∀ j, 0 < radiiQ j ∧ 0 < radiiP j ∧ 0 < pathRadii j) ∧ ∃ lengths : Fin J → ℕ, ∃ chainCenters
    : ∀ j, Fin (lengths j + 1) → GKEK.Phase d, ∃ endpoints : Fin J → GKEK.Phase d, (∀ j,
    chainCenters j ⟨0, by omega⟩ = centers j ∧ chainCenters j ⟨lengths j, by omega⟩ = endpoints
    j ∧ (endpoints j = GKEK.Phase.mk q_a 0 ∨ endpoints j = GKEK.Phase.mk q_b 0)) ∧ (∀ x,
    GKEK.ham U x ≤ R → ∃ j, x ∈ GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ j)
    (radiiP j)) ∧ (∀ j, (GKEK.ham U '' GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ
    j) (radiiP j)).Nonempty ∧ BddBelow (GKEK.ham U '' GKEK.Internal.Wells.phaseProductCube
    (centers j) (radiiQ j) (radiiP j))) ∧ (∀ j, volume (GKEK.Internal.Wells.phaseProductCube
    (centers j) (radiiQ j) (radiiP j) ∩ GKEK.Internal.Wells.phaseProductCube (chainCenters j ⟨0,
    by omega⟩) (pathRadii j) (pathRadii j)) > 0) ∧ (∀ j (k : Fin (lengths j)), volume
    (GKEK.Internal.Wells.phaseProductCube (chainCenters j (Fin.castSucc k)) (pathRadii j)
    (pathRadii j) ∩ GKEK.Internal.Wells.phaseProductCube (chainCenters j (Fin.succ k))
    (pathRadii j) (pathRadii j)) > 0) ∧ (∀ j, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (endpoints j) ρ ⊆
    GKEK.Internal.Wells.phaseProductCube (chainCenters j ⟨lengths j, by omega⟩) (pathRadii j)
    (pathRadii j) ∩ (interior A ∪ interior B)) ∧ (∀ j y, y ∈
    GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ j) (radiiP j) → GKEK.ham U y ≤ sInf
    (GKEK.ham U '' GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ j) (radiiP j)) + η /
    2) ∧ (∀ j (k : Fin (lengths j + 1)) y, y ∈ GKEK.Internal.Wells.phaseProductCube
    (chainCenters j k) (pathRadii j) (pathRadii j) → GKEK.ham U y ≤ sInf (GKEK.ham U ''
    GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ j) (radiiP j)) + η / 2) ∧ ∃ C : ℝ,
    0 ≤ C ∧ GKEK.EssentiallyBoundedVectorOn volume {q : GKEK.Pos d | (∃ j, ∃ p : GKEK.Pos d,
    GKEK.Phase.mk q p ∈ GKEK.Internal.Wells.phaseProductCube (centers j) (radiiQ j) (radiiP j))
    ∨ ∃ j : Fin J, ∃ k : Fin (lengths j + 1), ∃ p : GKEK.Pos d, GKEK.Phase.mk q p ∈
    GKEK.Internal.Wells.phaseProductCube (chainCenters j k) (pathRadii j) (pathRadii j)}
    (gradient U) := by
  classical
  let H : GKEK.Phase d → ℝ := GKEK.ham U
  let x_a : GKEK.Phase d := GKEK.Phase.mk q_a 0
  let x_b : GKEK.Phase d := GKEK.Phase.mk q_b 0
  have hgeometry := GKEK.Internal.Standing.hamiltonianSublevels hd U q_a q_b hStanding
  have hHcontinuous : Continuous H := by simpa [H] using hgeometry.1
  have hHsublevels : ∀ t : ℝ, IsCompact {x | H x ≤ t} := by
    intro t
    simpa [H] using hgeometry.2.1 t
  have hminset : {x : GKEK.Phase d | IsLocalMin H x} = {x_a, x_b} := by
    simpa [H, x_a, x_b] using hgeometry.2.2.1
  have hxa : IsLocalMin H x_a := by
    have hx : x_a ∈ {x : GKEK.Phase d | IsLocalMin H x} := by
      rw [hminset]
      simp [x_a, x_b]
    exact hx
  have hxb : IsLocalMin H x_b := by
    have hx : x_b ∈ {x : GKEK.Phase d | IsLocalMin H x} := by
      rw [hminset]
      simp [x_a, x_b]
    exact hx
  have hxab : x_a ≠ x_b := by
    intro h
    exact hStanding.ne (congrArg GKEK.Phase.q h)
  have honly : ∀ y, IsLocalMin H y → y = x_a ∨ y = x_b := by
    intro y hy
    have hy' : y ∈ ({x_a, x_b} : Set (GKEK.Phase d)) := by
      rw [← hminset]
      exact hy
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy'
  obtain ⟨rA, hrA, hA⟩ := hA_ball
  obtain ⟨rB, hrB, hB⟩ := hB_ball
  have hA_local : ∃ r : ℝ, 0 < r ∧ Metric.ball x_a r ⊆ interior A := by
    exact ⟨rA, hrA, by simpa [x_a] using hA⟩
  have hB_local : ∃ r : ℝ, 0 < r ∧ Metric.ball x_b r ⊆ interior B := by
    exact ⟨rB, hrB, by simpa [x_b] using hB⟩
  have hUaR : U q_a < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hUbR : U q_b < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hHamA : H x_a = U q_a := by
    simp [H, x_a, GKEK.ham, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]
  have hHamB : H x_b = U q_b := by
    simp [H, x_b, GKEK.ham, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk]
  have hxaR : H x_a < R := by
    rw [hHamA]
    exact hUaR
  have hxbR : H x_b < R := by
    rw [hHamB]
    exact hUbR

  -- Select a local chain at each point of the compact sublevel.
  let K : Set (GKEK.Phase d) := {x | H x ≤ R}
  have hKcompact : IsCompact K := by simpa [K] using hHsublevels R
  have hxaK : x_a ∈ K := by dsimp [K]; exact hxaR.le
  let getLocal : ∀ x : K, WeightedControlLocalChain H x_a x_b A B η x.1 :=
    fun x => Classical.choose (weightedControlLocalChain hd H hHcontinuous hHsublevels
      x_a x_b hxa hxb hxab honly A B hA_local hB_local η hη x.1)
  have hgetLocal (x : K) :
      IsOpen (phaseProductCube x.1 (getLocal x).radiiQ (getLocal x).radiiP) ∧
      Metric.ball x.1 (getLocal x).radiiQ ⊆
        phaseProductCube x.1 (getLocal x).radiiQ (getLocal x).radiiP := by
    exact Classical.choose_spec (weightedControlLocalChain hd H hHcontinuous hHsublevels
      x_a x_b hxa hxb hxab honly A B hA_local hB_local η hη x.1)
  let cover : K → Set (GKEK.Phase d) :=
    fun x => Metric.ball x.1 (getLocal x).radiiQ
  have hcoverOpen : ∀ x : K, IsOpen (cover x) := fun _ => Metric.isOpen_ball
  obtain ⟨s, hs⟩ := hKcompact.elim_finite_subcover cover hcoverOpen (by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩,
      Metric.mem_ball_self (getLocal ⟨z, hz⟩).hRadii.1⟩)
  have hsNonempty : s.Nonempty := by
    by_contra hne
    have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hxaCover := hs hxaK
    simp [hs0] at hxaCover
  let J : ℕ := s.card
  have hJ : 0 < J := by
    dsimp [J]
    exact Finset.card_pos.mpr hsNonempty
  let enum : Fin J → K := fun j => s.equivFin.symm j
  have hcoverEnum (x : K) : ∃ j : Fin J, x.1 ∈ cover (enum j) := by
    have hx := hs x.2
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi, hxi⟩
    let j : Fin J := s.equivFin ⟨i, hi⟩
    refine ⟨j, ?_⟩
    simpa [cover, enum, j] using hxi
  let localData : ∀ j : Fin J,
      WeightedControlLocalChain H x_a x_b A B η (enum j).1 :=
    fun j => getLocal (enum j)
  let centers : Fin J → GKEK.Phase d := fun j => (enum j).1
  let radiiQ : Fin J → ℝ := fun j => (localData j).radiiQ
  let radiiP : Fin J → ℝ := fun j => (localData j).radiiP
  let pathRadii : Fin J → ℝ := fun j => (localData j).pathRadius
  let lengths : Fin J → ℕ := fun j => (localData j).length
  let chainCenters : ∀ j, Fin (lengths j + 1) → GKEK.Phase d :=
    fun j => (localData j).centers
  let endpoints : Fin J → GKEK.Phase d := fun j => (localData j).endpoint
  have hRadii : ∀ j, 0 < radiiQ j ∧ 0 < radiiP j ∧ 0 < pathRadii j := by
    intro j
    exact (localData j).hRadii
  have hEndpoints : ∀ j,
      chainCenters j ⟨0, by omega⟩ = centers j ∧
      chainCenters j ⟨lengths j, by omega⟩ = endpoints j ∧
      (endpoints j = GKEK.Phase.mk q_a 0 ∨ endpoints j = GKEK.Phase.mk q_b 0) := by
    intro j
    refine ⟨?_, ?_, ?_⟩
    · change (localData j).centers ⟨0, by omega⟩ = (enum j).1
      exact (localData j).hstart
    · change (localData j).centers ⟨(localData j).length, by omega⟩ =
        (localData j).endpoint
      exact (localData j).hend
    · simpa [endpoints, x_a, x_b] using (localData j).hendpoint
  have hselectedBallCube (j : Fin J) :
      Metric.ball (centers j) (radiiQ j) ⊆
        phaseProductCube (centers j) (radiiQ j) (radiiP j) := by
    simpa [centers, radiiQ, radiiP, localData] using (hgetLocal (enum j)).2
  have hCover : ∀ x, H x ≤ R →
      ∃ j, x ∈ phaseProductCube (centers j) (radiiQ j) (radiiP j) := by
    intro x hx
    obtain ⟨j, hj⟩ := hcoverEnum ⟨x, hx⟩
    have hj' : x ∈ Metric.ball (centers j) (radiiQ j) := by
      simpa [cover, centers, radiiQ, localData] using hj
    exact ⟨j, hselectedBallCube j hj'⟩
  have hCenterCube (j : Fin J) :
      centers j ∈ phaseProductCube (centers j) (radiiQ j) (radiiP j) := by
    rw [mem_phaseProductCube]
    constructor
    · intro i
      simpa using (hRadii j).1
    · intro i
      simpa using (hRadii j).2.1
  have hImageNonempty (j : Fin J) :
      (H '' phaseProductCube (centers j) (radiiQ j) (radiiP j)).Nonempty :=
    ⟨H (centers j), ⟨centers j, hCenterCube j, rfl⟩⟩
  have hImageBddBelow (j : Fin J) :
      BddBelow (H '' phaseProductCube (centers j) (radiiQ j) (radiiP j)) := by
    refine ⟨H (centers j) - η / 8, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    have hv : |H y - H (centers j)| < η / 8 := by
      simpa [centers] using (localData j).hinitial y hy
    rcases abs_lt.mp hv with ⟨hlo, hhi⟩
    linarith
  have hImageLower (j : Fin J) :
      H (centers j) - η / 8 ≤
        sInf (H '' phaseProductCube (centers j) (radiiQ j) (radiiP j)) := by
    apply le_csInf (hImageNonempty j)
    intro z hz
    rcases hz with ⟨y, hy, rfl⟩
    have hv : |H y - H (centers j)| < η / 8 := by
      simpa [centers] using (localData j).hinitial y hy
    rcases abs_lt.mp hv with ⟨hlo, hhi⟩
    linarith
  have hInitialHeight (j : Fin J) (y : GKEK.Phase d)
      (hy : y ∈ phaseProductCube (centers j) (radiiQ j) (radiiP j)) :
      H y ≤ sInf (H '' phaseProductCube (centers j) (radiiQ j) (radiiP j)) + η / 2 := by
    have hv : |H y - H (centers j)| < η / 8 := by
      simpa [centers] using (localData j).hinitial y hy
    have hInf := hImageLower j
    rcases abs_lt.mp hv with ⟨hlo, hhi⟩
    linarith [hη]
  have hPathHeight (j : Fin J) (k : Fin (lengths j + 1))
      (y : GKEK.Phase d)
      (hy : y ∈ phaseProductCube (chainCenters j k) (pathRadii j) (pathRadii j)) :
      H y ≤ sInf (H '' phaseProductCube (centers j) (radiiQ j) (radiiP j)) + η / 2 := by
    have hv := (localData j).hpath k y hy
    have hv' : H y < H (centers j) + η / 4 := by
      simpa [centers] using hv
    have hInf := hImageLower j
    linarith [hη, hv']
  have hTerminal (j : Fin J) : ∃ ρ : ℝ, 0 < ρ ∧
      Metric.ball (endpoints j) ρ ⊆
        phaseProductCube (chainCenters j ⟨lengths j, by omega⟩)
          (pathRadii j) (pathRadii j) ∩ (interior A ∪ interior B) := by
    exact (localData j).hterminal

  -- Project a slightly larger compact energy sublevel to configuration space.
  let Klarge : Set (GKEK.Phase d) := {x | H x ≤ R + η / 2}
  have hKlarge : IsCompact Klarge := by
    simpa [Klarge] using hHsublevels (R + η / 2)
  let Kq : Set (GKEK.Pos d) := GKEK.Phase.q '' Klarge
  have hKq : IsCompact Kq := hKlarge.image phaseQ_continuous
  let forceDomain : Set (GKEK.Pos d) := {q |
    (∃ j, ∃ p : GKEK.Pos d,
      GKEK.Phase.mk q p ∈ phaseProductCube (centers j) (radiiQ j) (radiiP j)) ∨
    ∃ j : Fin J, ∃ k : Fin (lengths j + 1), ∃ p : GKEK.Pos d,
      GKEK.Phase.mk q p ∈ phaseProductCube (chainCenters j k)
        (pathRadii j) (pathRadii j)}
  have hforceSubset : forceDomain ⊆ Kq := by
    intro q hq
    change q ∈ GKEK.Phase.q '' Klarge
    rcases hq with hinitial | hpath
    · rcases hinitial with ⟨j, p, hp⟩
      have hEnergy : H (GKEK.Phase.mk q p) ≤ R + η / 2 := by
        have hv : |H (GKEK.Phase.mk q p) - H (centers j)| < η / 8 := by
          simpa [centers] using (localData j).hinitial (GKEK.Phase.mk q p) hp
        have hv' := (abs_lt.mp hv).2
        have hRcenter : H (centers j) ≤ R := (enum j).2
        linarith [hη, hv']
      refine ⟨GKEK.Phase.mk q p, hEnergy, ?_⟩
      simp [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
    · rcases hpath with ⟨j, k, p, hp⟩
      have hEnergy : H (GKEK.Phase.mk q p) ≤ R + η / 2 := by
        have hv := (localData j).hpath k (GKEK.Phase.mk q p) hp
        have hv' : H (GKEK.Phase.mk q p) < H (centers j) + η / 4 := by
          simpa [centers] using hv
        have hRcenter : H (centers j) ≤ R := (enum j).2
        linarith [hη, hv']
      refine ⟨GKEK.Phase.mk q p, hEnergy, ?_⟩
      simp [GKEK.Phase.q, GKEK.Phase.mk, WithLp.ofLp_toLp]
  obtain ⟨C, hC, hgradBound⟩ :=
    gradient_bound_on_compact U hStanding.lip hKq
  set_option linter.style.haveILetI false in
  haveI instWellsWeightedControlHeightFiniteMeasure :
      IsFiniteMeasure (volume.restrict Kq) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hKq.measure_lt_top⟩
  have hgradAE : ∀ᵐ q ∂(volume.restrict Kq), ‖gradient U q‖ ≤ C := by
    rw [MeasureTheory.ae_restrict_iff' hKq.measurableSet]
    filter_upwards [] with q hq
    exact hgradBound q hq
  have hgradMem : MemLp (gradient U) (⊤ : ℝ≥0∞) (volume.restrict Kq) :=
    MemLp.of_bound (TauCeti.measurable_gradient U).aestronglyMeasurable C hgradAE
  have hgradForce : MemLp (gradient U) (⊤ : ℝ≥0∞)
      (volume.restrict forceDomain) := by
    apply hgradMem.mono_measure
    exact Measure.restrict_mono hforceSubset le_rfl

  -- Assemble the cover, chains, energy estimates, and force bound.
  refine ⟨J, hJ, centers, radiiQ, radiiP, pathRadii, hRadii,
    lengths, chainCenters, endpoints, hEndpoints, hCover, ?_⟩
  refine ⟨?_, ?_, ?_, hTerminal, ?_, ?_, ?_⟩
  · intro j
    constructor
    · simpa [H] using hImageNonempty j
    · simpa [H] using hImageBddBelow j
  · intro j
    exact (localData j).hoverlap₀
  · intro j k
    exact (localData j).hoverlap k
  · intro j y hy
    simpa [H] using hInitialHeight j y hy
  · intro j k y hy
    simpa [H] using hPathHeight j k y hy
  · refine ⟨C, hC, ?_⟩
    change GKEK.EssentiallyBoundedVectorOn volume forceDomain (gradient U)
    simpa [GKEK.EssentiallyBoundedVectorOn] using hgradForce

end GKEK.Internal.Wells

end
