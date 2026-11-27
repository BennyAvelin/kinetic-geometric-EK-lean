/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitNonnegativeSubsolution
public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyKilledEnergy
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticLocalUpper
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-! # The penalized killed evolution vanishes on the interior of the target -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Assembly

private theorem zotPositiveDimension {d : ℕ} {U : GKEK.Pos d → ℝ}
    {qa qb : GKEK.Pos d} (hU : GKEK.Standing U qa qb) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst d
  exact hU.ne (Subsingleton.elim _ _)

private theorem zotQuadraticConfinement {d : ℕ} {U : GKEK.Pos d → ℝ}
    {qa qb : GKEK.Pos d} (hU : GKEK.Standing U qa qb) :
    GKEK.Internal.Cauchy.QuadraticallyConfined U := by
  rcases hU.coercive with ⟨c, hc, C, hC⟩
  refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
  intro q
  have hC' : C ≤ max C 0 := le_max_left _ _
  linarith [hC q]

/-- The momentum-preserving position reflection of phase space. -/
private def zotReflectionIso (d : ℕ) : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.neg ℝ) (LinearIsometryEquiv.refl ℝ (GKEK.Pos d))

private theorem zotReflectionIso_apply {d : ℕ} (x : GKEK.Phase d) :
    zotReflectionIso d x = GKEK.Phase.mk (-x.q) x.p := by
  unfold zotReflectionIso
  rw [LinearIsometryEquiv.withLpProdCongr_apply]
  rfl

private theorem zotReflect_involutive {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q) (GKEK.Phase.mk (-x.q) x.p).p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;> simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply]

private theorem zotReflect_continuous (d : ℕ) :
    Continuous (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) :=
  (zotReflectionIso d).continuous.congr (fun x => (zotReflectionIso_apply x).symm)

private theorem zotReflect_measurePreserving (d : ℕ) :
    MeasurePreserving (fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p)
      volume volume := by
  have h := LinearIsometryEquiv.measurePreserving (zotReflectionIso d)
  convert h using 1
  exact funext fun x => zotReflectionIso_apply x

private theorem zotReflect_q {d : ℕ} (x : GKEK.Phase d) :
    (GKEK.Phase.mk (-x.q) x.p).q = -x.q := rfl

private theorem zotReflect_p {d : ℕ} (x : GKEK.Phase d) :
    (GKEK.Phase.mk (-x.q) x.p).p = x.p := rfl

private theorem zotOpenCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  let Fq : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p
  let Fp : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => z.2.p - z₀.2.p
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
  have hFq : Continuous Fq := by
    dsimp [Fq]
    exact (hq.sub continuous_const).sub
      ((continuous_fst.sub continuous_const).smul continuous_const)
  have hFp : Continuous Fp := by dsimp [Fp]; exact hp.sub continuous_const
  have htimeLow : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have htimeHigh : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fq z‖ < r ^ 3} :=
    isOpen_lt (continuous_norm.comp hFq) continuous_const
  have hpOpen : IsOpen {z : ℝ × GKEK.Phase d | ‖Fp z‖ < r} :=
    isOpen_lt (continuous_norm.comp hFp) continuous_const
  simpa [GKEK.kineticOpenCylinder, Fq, Fp, Set.ofPred_and] using
    htimeLow.inter (htimeHigh.inter (hqOpen.inter hpOpen))

private theorem zotOpenCylinder_subset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    GKEK.kineticOpenCylinder r hr z₀ ⊆ GKEK.kineticCylinder r hr z₀ :=
  fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩

/-- An almost-everywhere upper bound on an open cylinder holds everywhere there, if the
function is continuous. -/
private theorem zotOpenCylinderPointwise {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) (u : ℝ × GKEK.Phase d → ℝ) (c : ℝ)
    (hcont : ContinuousOn u (GKEK.kineticOpenCylinder r hr z₀))
    (hae : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), u z ≤ c) :
    ∀ z ∈ GKEK.kineticOpenCylinder r hr z₀, u z ≤ c := by
  have hO := zotOpenCylinder r hr z₀
  have hae' : ∀ᵐ z ∂volume.restrict (GKEK.kineticOpenCylinder r hr z₀), u z ≤ c :=
    ae_restrict_of_ae_restrict_of_subset (zotOpenCylinder_subset r hr z₀) hae
  have hae'' := (ae_restrict_iff' hO.measurableSet).1 hae'
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  have hS : IsOpen (GKEK.kineticOpenCylinder r hr z₀ ∩ u ⁻¹' Set.Ioi c) :=
    hcont.isOpen_inter_preimage hO isOpen_Ioi
  have hpos : 0 < volume (GKEK.kineticOpenCylinder r hr z₀ ∩ u ⁻¹' Set.Ioi c) :=
    hS.measure_pos volume ⟨z, hz, hlt⟩
  have hnull : volume (GKEK.kineticOpenCylinder r hr z₀ ∩ u ⁻¹' Set.Ioi c) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hae''] with y hy hyS
    exact absurd (hy hyS.1) (not_le.2 hyS.2)
  exact hpos.ne' hnull

/-- Points of the half-closed cylinder (including the top face) are approached from the open
cylinder, along backward time shifts. -/
private theorem zotCylinderPointwise {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) (u : ℝ × GKEK.Phase d → ℝ) (c : ℝ)
    (hcont : ContinuousOn u (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (hpos : GKEK.kineticCylinder r hr z₀ ⊆
      Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (hae : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr z₀), u z ≤ c) :
    ∀ z ∈ GKEK.kineticCylinder r hr z₀, u z ≤ c := by
  have hopen : ∀ y ∈ GKEK.kineticOpenCylinder r hr z₀, u y ≤ c :=
    zotOpenCylinderPointwise r hr z₀ u c
      (hcont.mono fun y hy => hpos (zotOpenCylinder_subset r hr z₀ hy)) hae
  intro z hz
  have hz1 : 0 < z.1 := (hpos hz).1
  have hopenpos : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) :=
    isOpen_Ioi.prod isOpen_univ
  have hcz : ContinuousAt u z :=
    hcont.continuousAt (hopenpos.mem_nhds ⟨hz1, trivial⟩)
  let γ : ℝ → ℝ × GKEK.Phase d := fun η => (z.1 - η, z.2)
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have : Continuous γ := (continuous_const.sub continuous_id).prodMk continuous_const
    have h0 : γ 0 = z := by simp [γ]
    exact (h0 ▸ this.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlimit : Tendsto (fun η => u (γ η)) (𝓝[>] (0 : ℝ)) (𝓝 (u z)) :=
    hcz.tendsto.comp hγ
  have hevent : ∀ᶠ η in 𝓝[>] (0 : ℝ), u (γ η) ≤ c := by
    have hzlow : z₀.1 - r ^ 2 < z.1 := hz.1
    have hztop : z.1 ≤ z₀.1 := hz.2.1
    have hzq : ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 := hz.2.2.1
    have hmargin : 0 < r ^ 3 - ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by
      linarith
    have hA : ∀ᶠ η in 𝓝[>] (0 : ℝ), η < z.1 - (z₀.1 - r ^ 2) :=
      mem_nhdsGT_iff_exists_Ioo_subset.2 ⟨z.1 - (z₀.1 - r ^ 2), Set.mem_Ioi.2 (by linarith),
        fun η hη => hη.2⟩
    have hB : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * ‖z₀.2.p‖ <
        r ^ 3 - ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by
      have hcontη : Continuous (fun η : ℝ => η * ‖z₀.2.p‖) := continuous_id.mul continuous_const
      have hlt : (fun η : ℝ => η * ‖z₀.2.p‖) 0 <
          r ^ 3 - ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by simpa using hmargin
      exact (hcontη.continuousAt.eventually (gt_mem_nhds hlt)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hA, hB, self_mem_nhdsWithin] with η hη1 hη2 hη3
    have hη3' : 0 < η := hη3
    apply hopen
    refine ⟨by simp only [γ]; linarith, by simp only [γ]; linarith, ?_, hz.2.2.2⟩
    have hrewrite : z.2.q - z₀.2.q - ((γ η).1 - z₀.1) • z₀.2.p =
        (z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) + η • z₀.2.p := by
      simp only [γ]; module
    change ‖z.2.q - z₀.2.q - ((γ η).1 - z₀.1) • z₀.2.p‖ < r ^ 3
    rw [hrewrite]
    calc ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) + η • z₀.2.p‖
        ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ + ‖η • z₀.2.p‖ := norm_add_le _ _
      _ < r ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη3']
        linarith
  exact le_of_tendsto hlimit hevent

private theorem zotCenter_mem {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    z₀ ∈ GKEK.kineticCylinder r hr z₀ := by
  refine ⟨by nlinarith, le_rfl, ?_, ?_⟩
  · simpa using pow_pos hr 3
  · simpa using hr

private theorem zotCylinder_pos {d : ℕ} (r t : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hrt : r ≤ t)
    (y : GKEK.Phase d) :
    GKEK.kineticCylinder r hr (t, y) ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
  intro z hz
  have h1 : (t, y).1 - r ^ 2 < z.1 := hz.1
  have h2 : r ^ 2 ≤ r := by nlinarith
  exact ⟨by simp only [mem_Ioi]; simp only at h1; linarith, trivial⟩

private theorem zotReflectedContinuousOn {d : ℕ} (f : ℝ → GKEK.Phase d → ℝ)
    (hf : ContinuousOn (Function.uncurry f) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ContinuousOn (fun z : ℝ × GKEK.Phase d => f z.1 (GKEK.Phase.mk (-z.2.q) z.2.p))
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have hR : Continuous (fun z : ℝ × GKEK.Phase d => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)) :=
    continuous_fst.prodMk ((zotReflect_continuous d).comp continuous_snd)
  exact hf.comp hR.continuousOn (fun z hz => ⟨hz.1, trivial⟩)

/-- Every penalized solution is pointwise nonnegative at positive times. -/
private theorem zotNonneg {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (k : ℝ) (hk : 0 < k) (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) : 0 ≤ w ε k t x := by
  let r : ℝ := min 1 t
  have hr : 0 < r := lt_min one_pos ht
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrt : r ≤ t := min_le_right _ _
  let y : GKEK.Phase d := GKEK.Phase.mk (-x.q) x.p
  have hpos := zotCylinder_pos r t hr hr1 hrt y
  have hsub := penaltyLimitNonnegativeSubsolution U qa qb hU γ ε hγ hε lam hlevel B hB w hw
    k hk r hr (t, y) hpos
  have hcont := zotReflectedContinuousOn (w ε k) (hw k hk).cont
  have hae : ∀ᵐ z ∂volume.restrict (GKEK.kineticCylinder r hr (t, y)),
      (fun z : ℝ × GKEK.Phase d => -w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)) z ≤ 0 := by
    filter_upwards [hsub.1] with z hz
    simpa using hz
  have := zotCylinderPointwise r hr (t, y)
    (fun z : ℝ × GKEK.Phase d => -w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)) 0 hcont.neg hpos
    hae (t, y) (zotCenter_mem r hr (t, y))
  have hxy : GKEK.Phase.mk (-y.q) y.p = x := zotReflect_involutive x
  simp only [hxy] at this
  linarith

/-- The penalty energy identity bounds the time-integrated `L²(μ_ε)` mass on `B`. -/
private theorem zotPenaltyMass {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (k : ℝ) (hk : 0 < k) (T : ℝ) (hT : 0 < T) :
    k * ∫ t in Set.Icc (0 : ℝ) T, ∫ x in B, (w ε k t x) ^ 2 ∂GKEK.gibbs U ε ∂volume ≤
      (1 / 2 : ℝ) * ((GKEK.gibbs U ε) Bᶜ).toReal := by
  obtain ⟨-, hen⟩ := penaltyKilledEnergy U qa qb hU γ ε hγ hε lam hlevel B hB k T hk hT
    (w ε k) (hw k hk)
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∫ x, (w ε k T x) ^ 2 ∂GKEK.gibbs U ε :=
    mul_nonneg (by norm_num) (integral_nonneg fun x => sq_nonneg _)
  have h2 : 0 ≤ (γ * ε) * ∫ t in Set.Icc (0 : ℝ) T, ∫ x,
      ‖Classical.choose (hw k hk).grad t x‖ ^ 2 ∂GKEK.gibbs U ε :=
    mul_nonneg (mul_pos hγ hε).le
      (integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _)
  linarith

private theorem zotVolumeLeGibbs {d : ℕ} (U : GKEK.Pos d → ℝ) (ε a : ℝ)
    (P B : Set (GKEK.Phase d)) (ha : 0 < a) (hP : IsCompact P) (hPB : P ⊆ B)
    (hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict P ≤ (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict B := by
  have hPmeas : MeasurableSet P := hP.isClosed.measurableSet
  have ha0 : ENNReal.ofReal a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr ha
  have hratio : P.indicator (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume]
      fun x => (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    filter_upwards with x
    by_cases hx : x ∈ P
    · have hle : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
        ENNReal.ofReal_le_ofReal (hρ x hx)
      have hdiv : 1 ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) / ENNReal.ofReal a :=
        (ENNReal.le_div_iff_mul_le (Or.inl ha0)
          (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa using hle)
      simpa [ENNReal.div_eq_inv_mul, Set.indicator_of_mem hx] using hdiv
    · simp [Set.indicator_of_notMem hx]
  have h1 : volume.restrict P ≤ (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
    calc
      volume.restrict P = volume.withDensity (P.indicator (fun _ => (1 : ℝ≥0∞))) := by
        symm
        exact withDensity_indicator_one hPmeas
      _ ≤ volume.withDensity (fun x =>
          (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
        withDensity_mono hratio
      _ = (ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε := by
        rw [show (fun x => (ENNReal.ofReal a)⁻¹ *
            ENNReal.ofReal (GKEK.gibbsDensity U ε x)) =
            (ENNReal.ofReal a)⁻¹ • (fun x =>
              ENNReal.ofReal (GKEK.gibbsDensity U ε x)) by
          funext x
          simp [smul_eq_mul]]
        rw [withDensity_smul' (ENNReal.ofReal a)⁻¹
          (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))
          (ENNReal.inv_ne_top.mpr ha0)]
        rfl
  calc
    volume.restrict P = (volume.restrict P).restrict P := by
      rw [Measure.restrict_restrict hPmeas, Set.inter_self]
    _ ≤ ((ENNReal.ofReal a)⁻¹ • GKEK.gibbs U ε).restrict B :=
      Measure.restrict_mono hPB h1
    _ = (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict B := by
      rw [Measure.restrict_smul]

/-- `L²` bound for the penalized solution on a space-time set over a compact subset of `B`. -/
private theorem zotL2Bound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (T : ℝ) (hT : 0 < T) (P : Set (GKEK.Phase d)) (hP : IsCompact P) (hPB : P ⊆ B)
    (a : ℝ) (ha : 0 < a) (hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x)
    (k : ℝ) (hk : 0 < k) (S : Set (ℝ × GKEK.Phase d))
    (hS : S ⊆ Set.Icc (0 : ℝ) T ×ˢ P) :
    (eLpNorm (Function.uncurry (w ε k)) 2 (volume.restrict S)).toReal ≤
      Real.sqrt (a⁻¹ * (((GKEK.gibbs U ε) Bᶜ).toReal / (2 * k))) := by
  classical
  have hd := zotPositiveDimension hU
  have hConf := zotQuadraticConfinement hU
  have hfin := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hU.lip
    hU.nonneg hConf).1
  have instZotGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using hfin⟩
  let ν : Measure (ℝ × GKEK.Phase d) :=
    (volume.restrict (Set.Icc (0 : ℝ) T)).prod ((GKEK.gibbs U ε).restrict B)
  let f : ℝ × GKEK.Phase d → ℝ := Function.uncurry (w ε k)
  have hpen := hw k hk
  have hfmeas : Measurable f := hpen.meas
  obtain ⟨Cb, hCb⟩ := hpen.bdd
  have hdom : volume.restrict S ≤ (ENNReal.ofReal a)⁻¹ • ν := by
    have hprod : volume.restrict (Set.Icc (0 : ℝ) T ×ˢ P) =
        (volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume.restrict P) := by
      have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (GKEK.Phase d))) (Set.Icc (0 : ℝ) T) P
      simpa only [← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using h.symm
    calc
      volume.restrict S ≤ volume.restrict (Set.Icc (0 : ℝ) T ×ˢ P) :=
        Measure.restrict_mono_set volume hS
      _ = (volume.restrict (Set.Icc (0 : ℝ) T)).prod (volume.restrict P) := hprod
      _ ≤ (volume.restrict (Set.Icc (0 : ℝ) T)).prod
          ((ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict B) :=
        Measure.prod_mono le_rfl (zotVolumeLeGibbs U ε a P B ha hP hPB hρ)
      _ = (ENNReal.ofReal a)⁻¹ • ν := Measure.prod_smul_right _
  have hsq_int : Integrable (fun z => f z ^ 2) ν := by
    refine Integrable.of_bound (C := Cb ^ 2) (hfmeas.pow_const 2).aestronglyMeasurable ?_
    have hfst : QuasiMeasurePreserving Prod.fst ν (volume.restrict (Set.Icc (0 : ℝ) T)) :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae (ae_restrict_mem measurableSet_Icc)] with z hz
    have h1 : |f z| ≤ Cb := hCb z.1 hz.1 z.2
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hI : ∫ z, f z ^ 2 ∂ν =
      ∫ t in Set.Icc (0 : ℝ) T, ∫ x in B, (w ε k t x) ^ 2 ∂GKEK.gibbs U ε ∂volume :=
    integral_prod _ hsq_int
  have hlint : ∫⁻ z, ‖f z‖ₑ ^ (2 : ℝ) ∂ν = ENNReal.ofReal (∫ z, f z ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (ae_of_all _ fun z => sq_nonneg _)]
    refine lintegral_congr fun z => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [Real.rpow_two, sq_abs]
  have hInonneg : 0 ≤ ∫ z, f z ^ 2 ∂ν := integral_nonneg fun z => sq_nonneg _
  have hLp : eLpNorm f 2 ν = ENNReal.ofReal (Real.sqrt (∫ z, f z ^ 2 ∂ν)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      hfmeas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    rw [hlint, ENNReal.ofReal_rpow_of_nonneg hInonneg (by norm_num), Real.sqrt_eq_rpow]
  have hmass := zotPenaltyMass U qa qb hU γ ε hγ hε lam hlevel B hB w hw k hk T hT
  have hIle : ∫ z, f z ^ 2 ∂ν ≤ ((GKEK.gibbs U ε) Bᶜ).toReal / (2 * k) := by
    rw [hI, le_div_iff₀ (by positivity)]
    linarith
  have hle : eLpNorm f 2 (volume.restrict S) ≤
      ENNReal.ofReal (Real.sqrt (a⁻¹ * (((GKEK.gibbs U ε) Bᶜ).toReal / (2 * k)))) := by
    calc
      eLpNorm f 2 (volume.restrict S) ≤ eLpNorm f 2 ((ENNReal.ofReal a)⁻¹ • ν) :=
        eLpNorm_mono_measure f hdom
      _ = ((ENNReal.ofReal a)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm f 2 ν :=
        eLpNorm_smul_measure_of_ne_top (p := 2) (by simp) f _ hfmeas.aestronglyMeasurable
      _ = ENNReal.ofReal (Real.sqrt a⁻¹) * ENNReal.ofReal (Real.sqrt (∫ z, f z ^ 2 ∂ν)) := by
        have hexp : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
          rw [ENNReal.toReal_div]; norm_num
        rw [hLp, smul_eq_mul, ← ENNReal.ofReal_inv_of_pos ha, hexp,
          ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ha.le) (by norm_num)]
        simp only [Real.sqrt_eq_rpow]
      _ = ENNReal.ofReal (Real.sqrt (a⁻¹ * ∫ z, f z ^ 2 ∂ν)) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← Real.sqrt_mul (inv_nonneg.2 ha.le)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hIle (inv_nonneg.2 ha.le)))
  exact ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hle

private theorem zotNorm_q_le {d : ℕ} (x : GKEK.Phase d) : ‖x.q‖ ≤ ‖x‖ :=
  WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d) x

private theorem zotNorm_p_le {d : ℕ} (x : GKEK.Phase d) : ‖x.p‖ ≤ ‖x‖ :=
  WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d) x

private theorem zotNorm_le_add {d : ℕ} (x : GKEK.Phase d) : ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have h : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  have h2 : ‖x‖ ^ 2 ≤ (‖x.q‖ + ‖x.p‖) ^ 2 := by
    nlinarith [norm_nonneg x.q, norm_nonneg x.p, mul_nonneg (norm_nonneg x.q) (norm_nonneg x.p)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h2

private theorem zotCylinderQBound {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ z : ℝ × GKEK.Phase d)
    (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2.q - z₀.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
  have htime : |z.1 - z₀.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.1, hz.2.1]
  calc
    ‖z.2.q - z₀.2.q‖ =
        ‖(z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) +
          (z.1 - z₀.1) • z₀.2.p‖ := by congr 1; module
    _ ≤ ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ +
        ‖(z.1 - z₀.1) • z₀.2.p‖ := norm_add_le _ _
    _ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hz.2.2.1.le
        (mul_le_mul_of_nonneg_right htime (norm_nonneg _))

private theorem zotCylinderPhaseBound {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ z : ℝ × GKEK.Phase d) (hz : z ∈ GKEK.kineticCylinder r hr z₀) :
    ‖z.2 - z₀.2‖ ≤ r ^ 3 + r ^ 2 * ‖z₀.2.p‖ + r := by
  have hq := zotCylinderQBound r hr z₀ z hz
  have hp : ‖z.2.p - z₀.2.p‖ ≤ r := hz.2.2.2.le
  calc ‖z.2 - z₀.2‖ ≤ ‖(z.2 - z₀.2).q‖ + ‖(z.2 - z₀.2).p‖ := zotNorm_le_add _
    _ = ‖z.2.q - z₀.2.q‖ + ‖z.2.p - z₀.2.p‖ := rfl
    _ ≤ _ := by linarith

private theorem zotCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  have hq : Measurable (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Measurable (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).1)
    exact (continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
      continuous_snd)).measurable
  have hp : Measurable (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Measurable (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
    exact (continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp
      continuous_snd)).measurable
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt ((hq.sub measurable_const).sub
          ((measurable_fst.sub measurable_const).smul measurable_const)).norm
          measurable_const).inter
        (measurableSet_lt ((hp.sub measurable_const).norm) measurable_const)))

/-- The space-time reflection `(s, x) ↦ (s, (-q, p))`. -/
private def zotSpacetimeReflect (d : ℕ) : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
  fun z => (z.1, GKEK.Phase.mk (-z.2.q) z.2.p)

private theorem zotSpacetimeReflect_involutive {d : ℕ} (z : ℝ × GKEK.Phase d) :
    zotSpacetimeReflect d (zotSpacetimeReflect d z) = z := by
  apply Prod.ext
  · rfl
  · exact zotReflect_involutive z.2

private theorem zotSpacetimeReflect_measurePreserving (d : ℕ) :
    MeasurePreserving (zotSpacetimeReflect d) volume volume := by
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (zotReflect_measurePreserving d)
  rw [← Measure.volume_eq_prod] at h
  exact h

private theorem zotSpacetimeReflect_measurable (d : ℕ) : Measurable (zotSpacetimeReflect d) :=
  (zotSpacetimeReflect_measurePreserving d).measurable

/-- `L²` norms on a cylinder of a reflected function. -/
private theorem zotReflectedENorm {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ) (hf : Measurable f)
    (S : Set (ℝ × GKEK.Phase d)) (hS : MeasurableSet S) :
    eLpNorm (fun z : ℝ × GKEK.Phase d => f (zotSpacetimeReflect d z)) 2 (volume.restrict S) =
      eLpNorm f 2 (volume.restrict (zotSpacetimeReflect d ⁻¹' S)) := by
  have hmp := (zotSpacetimeReflect_measurePreserving d).restrict_preimage
    (zotSpacetimeReflect_measurable d hS)
  have hpre : zotSpacetimeReflect d ⁻¹' (zotSpacetimeReflect d ⁻¹' S) = S := by
    ext z; simp [zotSpacetimeReflect_involutive]
  rw [hpre] at hmp
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp

private theorem zotReflect_dist {d : ℕ} (a b : GKEK.Phase d) :
    dist (GKEK.Phase.mk (-a.q) a.p) (GKEK.Phase.mk (-b.q) b.p) = dist a b := by
  rw [← zotReflectionIso_apply, ← zotReflectionIso_apply]
  exact (zotReflectionIso d).dist_map _ _

/-- The reflected `L²` mass of `w ε k` on a cylinder around `(t, Rx₀)` is `O(k^{-1/2})`. -/
private theorem zotCylinderL2 {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t) (x₀ : GKEK.Phase d) (R₀ : ℝ) (hR₀ : ‖x₀‖ ≤ R₀)
    (δ : ℝ) (P : Set (GKEK.Phase d)) (hP : IsCompact P) (hPB : P ⊆ B)
    (hPδ : ∀ x, dist x x₀ ≤ δ → x ∈ P)
    (a : ℝ) (ha : 0 < a) (hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hr₀t : r₀ ≤ t) (hr₀δ : r₀ * (R₀ + 2) ≤ δ)
    (k : ℝ) (hk : 0 < k) :
    GKEK.Internal.Cauchy.localLpNorm
      (fun z : ℝ × GKEK.Phase d => w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)) 2
      (GKEK.kineticCylinder r₀ hr₀ (t, GKEK.Phase.mk (-x₀.q) x₀.p)) ≤
      Real.sqrt (a⁻¹ * (((GKEK.gibbs U ε) Bᶜ).toReal / (2 * k))) := by
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans hR₀
  let y₀ : GKEK.Phase d := GKEK.Phase.mk (-x₀.q) x₀.p
  have hy₀p : ‖y₀.p‖ ≤ R₀ := (zotNorm_p_le x₀).trans hR₀
  have hsq : r₀ ^ 2 ≤ r₀ := by nlinarith
  have hcube : r₀ ^ 3 ≤ r₀ := by nlinarith [pow_nonneg hr₀.le 2]
  have hsubset : zotSpacetimeReflect d ⁻¹' GKEK.kineticCylinder r₀ hr₀ (t, y₀) ⊆
      Set.Icc (0 : ℝ) t ×ˢ P := by
    intro z hz
    have hz' : zotSpacetimeReflect d z ∈ GKEK.kineticCylinder r₀ hr₀ (t, y₀) := hz
    have hlow : t - r₀ ^ 2 < z.1 := hz'.1
    have htop : z.1 ≤ t := hz'.2.1
    refine ⟨⟨by linarith, htop⟩, hPδ _ ?_⟩
    have hb := zotCylinderPhaseBound r₀ hr₀ (t, y₀) _ hz'
    have hd : dist z.2 x₀ = ‖(zotSpacetimeReflect d z).2 - (t, y₀).2‖ := by
      rw [← dist_eq_norm, ← zotReflect_dist z.2 x₀]
      rfl
    rw [hd]
    refine hb.trans ?_
    have h1 : r₀ ^ 2 * ‖(t, y₀).2.p‖ ≤ r₀ * R₀ :=
      mul_le_mul hsq hy₀p (norm_nonneg _) hr₀.le
    nlinarith
  have hmeas : Measurable (fun z : ℝ × GKEK.Phase d => w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)) :=
    (hw k hk).meas.comp (zotSpacetimeReflect_measurable d)
  unfold GKEK.Internal.Cauchy.localLpNorm
  have hrefl := zotReflectedENorm (Function.uncurry (w ε k)) (hw k hk).meas
    (GKEK.kineticCylinder r₀ hr₀ (t, y₀)) (zotCylinderMeasurable r₀ hr₀ _)
  refine Eq.trans_le (congrArg ENNReal.toReal hrefl) ?_
  exact zotL2Bound U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht P hP hPB a ha hρ k hk _ hsubset

/-- Local `O(k^{-1/2})` bound near a point of `K`, from the local upper estimate. -/
private theorem zotLocalBound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t) (x₀ : GKEK.Phase d) (R₀ : ℝ) (hR₀ : ‖x₀‖ ≤ R₀)
    (δ : ℝ) (P : Set (GKEK.Phase d)) (hP : IsCompact P) (hPB : P ⊆ B)
    (hPδ : ∀ x, dist x x₀ ≤ δ → x ∈ P)
    (a : ℝ) (ha : 0 < a) (hρ : ∀ x ∈ P, a ≤ GKEK.gibbsDensity U ε x)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1) (hr₀t : r₀ ≤ t) (hr₀δ : r₀ * (R₀ + 2) ≤ δ)
    (Mg : ℝ) (hMg : ∀ q : GKEK.Pos d, ‖q‖ ≤ 2 * R₀ + 1 → ‖gradient U q‖ ≤ Mg) :
    ∃ V ∈ 𝓝 x₀, ∃ C : ℝ, 0 < C ∧ ∀ k, 0 < k → ∀ x ∈ V, w ε k t x ≤ C / Real.sqrt k := by
  classical
  have hd := zotPositiveDimension hU
  have hR₀0 : 0 ≤ R₀ := (norm_nonneg _).trans hR₀
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0 (by simpa using by positivity))
  let y₀ : GKEK.Phase d := GKEK.Phase.mk (-x₀.q) x₀.p
  have hy₀q : ‖y₀.q‖ ≤ R₀ := by
    have : y₀.q = -x₀.q := rfl
    rw [this, norm_neg]
    exact (zotNorm_q_le x₀).trans hR₀
  have hy₀p : ‖y₀.p‖ ≤ R₀ := (zotNorm_p_le x₀).trans hR₀
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := by positivity
  have hr₁lt : r₁ < r₀ := by simp only [r₁]; linarith
  let Bf : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => -gradient U (-z.2.q) - γ • z.2.p
  let M : ℝ := Mg + γ * (2 * R₀ + 1)
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨C₀, hC₀, hupper⟩ := GKEK.Internal.Cauchy.kineticLocalUpper hd r₁ r₀ γ ε M hr₁ hr₀
    hr₁lt (mul_pos hγ hε) hM0 ((0 : ℝ), y₀)
  let E : ℝ := ((GKEK.gibbs U ε) Bᶜ).toReal
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  let c₁ : ℝ := Real.sqrt (a⁻¹ * (E / 2))
  have hc₁ : 0 ≤ c₁ := Real.sqrt_nonneg _
  have hqc : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 _ _
  have hpc : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 _ _
  have hVopen : IsOpen ((fun x : GKEK.Phase d => GKEK.Phase.mk (-x.q) x.p) ⁻¹'
      {y : GKEK.Phase d | ‖y.q - y₀.q‖ < r₁ ^ 3 ∧ ‖y.p - y₀.p‖ < r₁}) := by
    refine IsOpen.preimage (zotReflect_continuous d) ?_
    exact (isOpen_lt (continuous_norm.comp (hqc.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (hpc.sub continuous_const)) continuous_const)
  refine ⟨_, hVopen.mem_nhds ?_, C₀ * c₁ + 1, by positivity, ?_⟩
  · change ‖y₀.q - y₀.q‖ < r₁ ^ 3 ∧ ‖y₀.p - y₀.p‖ < r₁
    simp [hr₁]
  intro k hk x hx
  have hx' : ‖(GKEK.Phase.mk (-x.q) x.p).q - y₀.q‖ < r₁ ^ 3 ∧
      ‖(GKEK.Phase.mk (-x.q) x.p).p - y₀.p‖ < r₁ := hx
  let u : ℝ × GKEK.Phase d → ℝ := fun z => w ε k z.1 (GKEK.Phase.mk (-z.2.q) z.2.p)
  have hpos₀ := zotCylinder_pos r₀ t hr₀ hr₀1 hr₀t y₀
  have hpos₁ := zotCylinder_pos r₁ t hr₁ (by simp only [r₁]; linarith)
    (by simp only [r₁]; linarith) y₀
  have hcont := zotReflectedContinuousOn (w ε k) (hw k hk).cont
  have hsub := penaltyLimitNonnegativeSubsolution U qa qb hU γ ε hγ hε lam hlevel B hB w hw
    k hk r₀ hr₀ (t, y₀) hpos₀
  have hz0 : ((0 : ℝ), y₀) + (t, (0 : GKEK.Phase d)) = (t, y₀) := by
    apply Prod.ext <;> simp
  have hsq : r₀ ^ 2 ≤ 1 := by nlinarith
  have hcube : r₀ ^ 3 ≤ 1 := by nlinarith [pow_nonneg hr₀.le 2]
  have hbound : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder r₀ hr₀ (((0 : ℝ), y₀) + (t, (0 : GKEK.Phase d)))),
      ‖Bf z‖ ≤ M := by
    rw [hz0]
    refine (ae_restrict_iff' (zotCylinderMeasurable r₀ hr₀ _)).2 (ae_of_all _ fun z hz => ?_)
    have hq : ‖z.2.q - y₀.q‖ ≤ r₀ ^ 3 + r₀ ^ 2 * ‖y₀.p‖ :=
      zotCylinderQBound r₀ hr₀ (t, y₀) z hz
    have hp : ‖z.2.p - y₀.p‖ ≤ r₀ := hz.2.2.2.le
    have hqn : ‖z.2.q‖ ≤ 2 * R₀ + 1 := by
      calc ‖z.2.q‖ = ‖(z.2.q - y₀.q) + y₀.q‖ := by congr 1; abel
        _ ≤ ‖z.2.q - y₀.q‖ + ‖y₀.q‖ := norm_add_le _ _
        _ ≤ (r₀ ^ 3 + r₀ ^ 2 * ‖y₀.p‖) + R₀ := add_le_add hq hy₀q
        _ ≤ 2 * R₀ + 1 := by nlinarith [norm_nonneg y₀.p]
    have hpn : ‖z.2.p‖ ≤ 2 * R₀ + 1 := by
      calc ‖z.2.p‖ = ‖(z.2.p - y₀.p) + y₀.p‖ := by congr 1; abel
        _ ≤ ‖z.2.p - y₀.p‖ + ‖y₀.p‖ := norm_add_le _ _
        _ ≤ r₀ + R₀ := add_le_add hp hy₀p
        _ ≤ 2 * R₀ + 1 := by linarith
    calc ‖Bf z‖ = ‖-gradient U (-z.2.q) - γ • z.2.p‖ := rfl
      _ ≤ ‖-gradient U (-z.2.q)‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
      _ = ‖gradient U (-z.2.q)‖ + γ * ‖z.2.p‖ := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      _ ≤ Mg + γ * (2 * R₀ + 1) :=
        add_le_add (hMg _ (by rwa [norm_neg])) (mul_le_mul_of_nonneg_left hpn hγ.le)
  have hup := hupper t Bf u hbound (by rw [hz0]; exact hsub)
  rw [hz0] at hup
  have hpt := zotCylinderPointwise r₁ hr₁ (t, y₀) u _ hcont hpos₁ hup
  have hmem : ((t : ℝ), GKEK.Phase.mk (-x.q) x.p) ∈ GKEK.kineticCylinder r₁ hr₁ (t, y₀) := by
    refine ⟨?_, le_rfl, ?_, ?_⟩
    · change t - r₁ ^ 2 < t
      have : 0 < r₁ ^ 2 := by positivity
      linarith
    · change ‖(GKEK.Phase.mk (-x.q) x.p).q - y₀.q - (t - t) • y₀.p‖ < r₁ ^ 3
      simpa using hx'.1
    · exact hx'.2
  have h1 := hpt _ hmem
  have hu : u (t, GKEK.Phase.mk (-x.q) x.p) = w ε k t x := by
    change w ε k t (GKEK.Phase.mk (-(GKEK.Phase.mk (-x.q) x.p).q)
      (GKEK.Phase.mk (-x.q) x.p).p) = w ε k t x
    rw [zotReflect_involutive]
  have hL2 := zotCylinderL2 U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht x₀ R₀ hR₀ δ P hP hPB
    hPδ a ha hρ r₀ hr₀ hr₀1 hr₀t hr₀δ k hk
  have hsqrt : Real.sqrt (a⁻¹ * (E / (2 * k))) = c₁ / Real.sqrt k := by
    have : a⁻¹ * (E / (2 * k)) = (a⁻¹ * (E / 2)) / k := by field_simp
    rw [this, Real.sqrt_div (by positivity)]
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  calc w ε k t x = u (t, GKEK.Phase.mk (-x.q) x.p) := hu.symm
    _ ≤ C₀ * GKEK.Internal.Cauchy.localLpNorm u 2 (GKEK.kineticCylinder r₀ hr₀ (t, y₀)) := h1
    _ ≤ C₀ * Real.sqrt (a⁻¹ * (E / (2 * k))) := mul_le_mul_of_nonneg_left hL2 hC₀.le
    _ = C₀ * c₁ / Real.sqrt k := by rw [hsqrt, mul_div_assoc]
    _ ≤ (C₀ * c₁ + 1) / Real.sqrt k := by
      apply div_le_div_of_nonneg_right _ hsk.le
      linarith

/-- Compactness assembly of the local bounds: the uniform `O(k^{-1/2})` bound on `K ⊆ B°`. -/
private theorem zotInteriorBound {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hKB : K ⊆ interior B) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, 0 < k → ∀ x ∈ K, w ε k t x ≤ C / Real.sqrt k := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open isOpen_interior hKB
  have hP : IsCompact (Metric.cthickening δ K) := hK.cthickening
  have hPB : Metric.cthickening δ K ⊆ B := hthick.trans interior_subset
  obtain ⟨a, b, ha, -, hab⟩ := GKEK.Internal.Cauchy.gibbsDensityLocalBounds U ε hε hU.lip _ hP
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let R₀ : ℝ := max R 0
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  have hR₀ : ∀ x ∈ K, ‖x‖ ≤ R₀ := fun x hx => (hR x hx).trans (le_max_left _ _)
  obtain ⟨Mg, hMg⟩ := GKEK.Internal.Cauchy.exists_norm_gradient_le_on_compact U Set.univ
    (Metric.closedBall 0 (2 * R₀ + 1)) isOpen_univ (isCompact_closedBall _ _)
    (Set.subset_univ _) hU.lip.locallyLipschitzOn
  let r₀ : ℝ := min (min 1 t) (δ / (R₀ + 2))
  have hr₀ : 0 < r₀ := lt_min (lt_min one_pos ht) (by positivity)
  have hr₀1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀t : r₀ ≤ t := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀δ : r₀ * (R₀ + 2) ≤ δ := by
    have h : r₀ ≤ δ / (R₀ + 2) := min_le_right _ _
    exact (le_div_iff₀ (by positivity)).1 h
  have hfin : ∃ C : ℝ, 0 < C ∧ ∀ k, 0 < k → ∀ x ∈ K, w ε k t x ≤ C / Real.sqrt k := by
    refine IsCompact.induction_on hK (p := fun S => ∃ C : ℝ, 0 < C ∧ ∀ k, 0 < k → ∀ x ∈ S,
      w ε k t x ≤ C / Real.sqrt k) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro S S' hSS' ⟨C, hC, h⟩
      exact ⟨C, hC, fun k hk x hx => h k hk x (hSS' hx)⟩
    · rintro S S' ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨max C C', lt_max_of_lt_left hC, fun k hk x hx => ?_⟩
      have hsk : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
      rcases hx with hx | hx
      · exact (h k hk x hx).trans (div_le_div_of_nonneg_right (le_max_left _ _) hsk)
      · exact (h' k hk x hx).trans (div_le_div_of_nonneg_right (le_max_right _ _) hsk)
    · intro x₀ hx₀
      obtain ⟨V, hV, C, hC, hVC⟩ := zotLocalBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
        x₀ R₀ (hR₀ x₀ hx₀) δ (Metric.cthickening δ K) hP hPB
        (fun x hx => Metric.mem_cthickening_of_dist_le x x₀ δ K hx₀ hx) a ha
        (fun x hx => (hab x hx).1) r₀ hr₀ hr₀1 hr₀t hr₀δ (Mg : ℝ)
        (fun q hq => hMg q (by simpa using hq))
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, C, hC, fun k hk x hx => hVC k hk x hx⟩
  exact hfin

private theorem zotTiltedEllipsoid_convex {d : ℕ} (qb : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    Convex ℝ (GKEK.tiltedEllipsoid qb θ r) := by
  intro x hx y hy a b ha hb hab
  let T : GKEK.Phase d → GKEK.Phase d := fun x =>
    GKEK.Phase.mk (x.q - qb) (x.p + θ • (x.q - qb))
  have hT : ∀ x, x ∈ GKEK.tiltedEllipsoid qb θ r ↔ ‖T x‖ ≤ r := by
    intro x
    have h : ‖T x‖ ^ 2 = ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2 := by
      simpa [T, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
        WithLp.prod_norm_sq_eq_of_L2 (T x)
    change ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2 ≤ r ^ 2 ↔ _
    rw [← h]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (by norm_num)
  have hTcomb : T (a • x + b • y) = a • T x + b • T y := by
    obtain rfl : b = 1 - a := by linarith
    apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
    apply Prod.ext <;> simp [T, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply] <;>
      module
  rw [hT] at hx hy ⊢
  rw [hTcomb]
  calc ‖a • T x + b • T y‖ ≤ ‖a • T x‖ + ‖b • T y‖ := norm_add_le _ _
    _ = a * ‖T x‖ + b * ‖T y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * r + b * r := by gcongr
    _ = r := by rw [← add_mul, hab, one_mul]

/-- Almost every point of `B` (for the Gibbs measure) is an interior point of `B`. -/
private theorem zotAEInterior {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) :
    ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → x ∈ interior B := by
  obtain ⟨θ, r, -, hr, hBeq⟩ := hB.1
  have hconv : Convex ℝ B := hBeq ▸ zotTiltedEllipsoid_convex qb θ r hr
  have hnull : volume (frontier B) = 0 := hconv.addHaar_frontier volume
  have hnullG : GKEK.gibbs U ε (frontier B) = 0 :=
    withDensity_absolutelyContinuous _ _ hnull
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnullG] with x hx hxB
  by_contra hxi
  exact hx ⟨subset_closure hxB, hxi⟩

/-- Pointwise vanishing of the penalty limit on the interior of the target. -/
private theorem zotLimitZero {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) (hx : x ∈ interior B) :
    (⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) = 0 := by
  obtain ⟨C, hC, hCk⟩ := zotInteriorBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht {x}
    isCompact_singleton (by simpa using hx)
  have hnonneg : ∀ k : {k : ℝ // 0 < k}, 0 ≤ w ε k.1 t x :=
    fun k => zotNonneg U qa qb hU γ ε hγ hε lam hlevel B hB w hw k.1 k.2 t ht x
  have hbdd : BddBelow (Set.range fun k : {k : ℝ // 0 < k} => w ε k.1 t x) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hnonneg k⟩
  refine le_antisymm ?_ (Real.iInf_nonneg hnonneg)
  refine le_of_forall_pos_le_add fun η hη => ?_
  let k : ℝ := (C / η) ^ 2
  have hk : 0 < k := by positivity
  have hsk : Real.sqrt k = C / η := Real.sqrt_sq (by positivity)
  calc (⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) ≤ w ε k t x := ciInf_le hbdd ⟨k, hk⟩
    _ ≤ C / Real.sqrt k := hCk k hk x rfl
    _ = η := by rw [hsk]; field_simp
    _ = 0 + η := by ring

/-- The zero on target step in the proof of Proposition (prop:ek-penalty-limit). Each penalized
solution is bounded by `C k^{-1/2}` on compact subsets of the interior of the target at positive
time, with `C` independent of `k`; hence the killed limit vanishes almost everywhere on the target
at every positive time, and so does its finite-time occupation integral. -/
theorem penaltyLimitZeroOnTarget {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (B : Set (GKEK.Phase d))
    (hB : GKEK.IsTerminal U lam qb B) (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    (∀ t, 0 < t → ∀ K, IsCompact K → K ⊆ interior B →
      ∃ C, 0 < C ∧ ∀ k, 0 < k → ∀ x ∈ K, w ε k t x ≤ C / Real.sqrt k) ∧
    (∀ t, 0 < t → ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B →
      (⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) = 0) ∧
    (∀ T, 0 < T → ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B →
      GKEK.Internal.Assembly.killedTimeIntegral
        (fun t x => ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) T x = 0) := by
  refine ⟨fun t ht K hK hKB =>
    zotInteriorBound U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht K hK hKB, ?_, ?_⟩
  · intro t ht
    filter_upwards [zotAEInterior U ε lam qb B hB] with x hx hxB
    exact zotLimitZero U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht x (hx hxB)
  · intro T hT
    filter_upwards [zotAEInterior U ε lam qb B hB] with x hx hxB
    have hxi := hx hxB
    unfold GKEK.Internal.Assembly.killedTimeIntegral
    have hzero : ∫ t in (0 : ℝ)..T, (⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x) =
        ∫ t in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
      rw [Set.uIoc_of_le hT.le] at ht
      exact zotLimitZero U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht.1 x hxi
    rw [hzero, intervalIntegral.integral_zero]

end GKEK.Internal.Assembly

end
