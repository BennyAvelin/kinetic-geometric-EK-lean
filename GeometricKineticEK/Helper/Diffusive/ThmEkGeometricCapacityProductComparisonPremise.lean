/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-! # Fixed comparison hypotheses on the reduced diffusive bridge -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Topology

set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
-- Keep the original source premise `hγ` although this verification of comparison hypotheses
-- does not need positivity of γ. The nested chart-coordinate target needs the permitted budget.
/-- The product comparison premise step in the proof of Theorem (thm:ek-geometric-capacity). -/
theorem productComparisonPremise {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ : ℝ) (hγ : 0 < γ)
    (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar r₀ : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ)
    (hProfiles : GKEK.Internal.Diffusive.DiffusiveProfileSource hd U γ qa qb z n E P
      Hstar a rstar r₀ IY g G omegaMod)
    (rtilde : ℝ) (hScale : 0 < rtilde ∧ rtilde < rstar) :
    let Kpair : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
      {s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde}
    let K : Set (GKEK.Chart (2 * d - 1)) := WithLp.toLp 2 '' Kpair
    let fPair : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun p => g p.1 + G p.2
    let RPair : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun p => GKEK.ham U (z + P (WithLp.toLp 2 (p.1, p.2))) -
        (Hstar - g p.1 + G p.2)
    let f : GKEK.Chart (2 * d - 1) → ℝ := fun c => fPair (WithLp.ofLp c)
    let R : GKEK.Chart (2 * d - 1) → ℝ := fun c => RPair (WithLp.ofLp c)
    IsOpen K ∧ Bornology.IsBounded K ∧ Convex ℝ K ∧
      (0 : GKEK.Chart (2 * d - 1)) ∈ K ∧ ConvexOn ℝ Set.univ f ∧
      (∀ c ∈ K, 0 ≤ f c) ∧ f 0 = 0 ∧ Measurable R ∧
      (∀ c ∈ K, |R c| ≤ f c / 8) ∧
      (∀ eta : ℝ, 0 < eta → ∃ teta : ℝ, 0 < teta ∧
        ∀ c ∈ K, f c ≤ teta → |R c| ≤ eta * f c) ∧
      ∃ e : GKEK.Chart (2 * d - 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)),
        Measure.map e volume = volume ∧
          let Kcoord := e '' K
          let fcoord : EuclideanSpace ℝ (Fin (2 * d)) → ℝ := fun x => f (e.symm x)
          let Rcoord : EuclideanSpace ℝ (Fin (2 * d)) → ℝ := fun x => R (e.symm x)
          IsOpen Kcoord ∧ Bornology.IsBounded Kcoord ∧ Convex ℝ Kcoord ∧
            (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ Kcoord ∧
            ConvexOn ℝ Set.univ fcoord ∧ (∀ x ∈ Kcoord, 0 ≤ fcoord x) ∧
            fcoord 0 = 0 ∧ Measurable Rcoord ∧
            (∀ x ∈ Kcoord, |Rcoord x| ≤ fcoord x / 8) ∧
            ∀ eta : ℝ, 0 < eta → ∃ teta : ℝ, 0 < teta ∧
              ∀ x ∈ Kcoord, fcoord x ≤ teta → |Rcoord x| ≤ eta * fcoord x := by
  classical
  let E₀ := EuclideanSpace ℝ (Fin (2 * d - 1))
  let C := GKEK.Chart (2 * d - 1)
  let I : Set ℝ := {s | g s < 4 * rtilde}
  let Y : Set E₀ := {y | G y < rtilde}
  let Kpair : Set (ℝ × E₀) := I ×ˢ Y
  let K : Set C := WithLp.toLp 2 '' Kpair
  let fPair : ℝ × E₀ → ℝ := fun p => g p.1 + G p.2
  let RPair : ℝ × E₀ → ℝ := fun p =>
    GKEK.ham U (z + P (WithLp.toLp 2 (p.1, p.2))) - (Hstar - g p.1 + G p.2)
  let f : C → ℝ := fun c => fPair (WithLp.ofLp c)
  let R : C → ℝ := fun c => RPair (WithLp.ofLp c)
  rcases hProfiles.profiles1 with ⟨hr₀, hgconv, hGconv, hgnonneg⟩
  rcases hProfiles.profiles2 with ⟨hGnonneg, hgzero, hGzero, hgbounded⟩
  rcases hProfiles.profiles3 with ⟨hGBounded, hHstar, hωmono, hωnonneg⟩
  rcases hProfiles.profiles4 with ⟨hωzero, hωtendsto, hsplit, hposr⟩
  rcases hProfiles.profiles5 with ⟨h4r, hωeighth, hIY⟩
  have hrstar₀ : 4 * rstar < r₀ := h4r
  have hrtilde₀ : 4 * rtilde < r₀ := by nlinarith [hScale.2, hrstar₀]
  have hrtildeBound : rtilde < r₀ := by nlinarith [hScale.2, hrstar₀]
  have hgcont : Continuous g :=
    continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
  have hGcont : Continuous G :=
    continuousOn_univ.mp (hGconv.continuousOn isOpen_univ)
  have hIopen : IsOpen I := by
    simpa [I] using isOpen_lt hgcont continuous_const
  have hYopen : IsOpen Y := by
    simpa [Y] using isOpen_lt hGcont continuous_const
  have hIbounded : Bornology.IsBounded I := by
    apply hgbounded.subset
    intro s hs
    change g s < r₀
    exact lt_trans hs hrtilde₀
  have hYbounded : Bornology.IsBounded Y := by
    apply hGBounded.subset
    intro y hy
    change G y < r₀
    exact lt_trans hy hrtildeBound
  have hIconvex : Convex ℝ I := by
    simpa [I] using hgconv.quasiconvexOn.convex_lt (4 * rtilde)
  have hYconvex : Convex ℝ Y := by
    simpa [Y] using hGconv.quasiconvexOn.convex_lt rtilde
  have hKpairOpen : IsOpen Kpair := hIopen.prod hYopen
  have hKpairBounded : Bornology.IsBounded Kpair := hIbounded.prod hYbounded
  have hKpairConvex : Convex ℝ Kpair := hIconvex.prod hYconvex
  let L : C ≃ₗ[ℝ] (ℝ × E₀) :=
    WithLp.linearEquiv 2 ℝ (ℝ × E₀)
  have hKopen : IsOpen K := by
    change IsOpen ((L.symm : (ℝ × E₀) → C) '' Kpair)
    exact L.symm.toContinuousLinearEquiv.isOpenMap _ hKpairOpen
  have hKbounded : Bornology.IsBounded K := by
    change Bornology.IsBounded ((L.symm : (ℝ × E₀) → C) '' Kpair)
    exact L.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hKpairBounded
  have hKconvex : Convex ℝ K := by
    change Convex ℝ ((L.symm : (ℝ × E₀) → C) '' Kpair)
    exact hKpairConvex.linear_image L.symm.toLinearMap
  have hKzero : (0 : C) ∈ K := by
    change (0 : C) ∈ (WithLp.toLp 2 : (ℝ × E₀) → C) '' Kpair
    refine ⟨(0, 0), ?_, ?_⟩
    · exact ⟨by simpa [I, hgzero] using hScale.1, by simpa [Y, hGzero] using hScale.1⟩
    · simp
  have hfPairConvex : ConvexOn ℝ Set.univ fPair := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a₁ a₂ ha₁ ha₂ hsum
    have hgineq := hgconv.2 (Set.mem_univ x.1) (Set.mem_univ y.1) ha₁ ha₂ hsum
    have hGineq := hGconv.2 (Set.mem_univ x.2) (Set.mem_univ y.2) ha₁ ha₂ hsum
    have hfirst : (a₁ • x + a₂ • y).1 = a₁ • x.1 + a₂ • y.1 := rfl
    have hsecond : (a₁ • x + a₂ • y).2 = a₁ • x.2 + a₂ • y.2 := rfl
    change g ((a₁ • x + a₂ • y).1) + G ((a₁ • x + a₂ • y).2) ≤
      a₁ • (g x.1 + G x.2) + a₂ • (g y.1 + G y.2)
    rw [hfirst, hsecond]
    calc
      g (a₁ • x.1 + a₂ • y.1) + G (a₁ • x.2 + a₂ • y.2) ≤
          a₁ • g x.1 + a₂ • g y.1 + (a₁ • G x.2 + a₂ • G y.2) :=
        add_le_add hgineq hGineq
      _ = a₁ • (g x.1 + G x.2) + a₂ • (g y.1 + G y.2) := by
        ring
  have hfconvex : ConvexOn ℝ Set.univ f := by
    change ConvexOn ℝ Set.univ (fPair ∘ (L : C →ₗ[ℝ] (ℝ × E₀)))
    simpa using hfPairConvex.comp_linearMap L.toLinearMap
  have hfnonneg : ∀ c ∈ K, 0 ≤ f c := by
    intro c hc
    rcases hc with ⟨p, hp, rfl⟩
    rcases hp with ⟨hs, hy⟩
    exact add_nonneg (hgnonneg p.1) (hGnonneg p.2)
  have hfzero : f 0 = 0 := by
    simp [f, fPair, hgzero, hGzero]
  have hUcont : Continuous U := hUlip.continuous
  have hqcont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hhamcont : Continuous (GKEK.ham U) := by
    change Continuous (fun x : GKEK.Phase d => U (GKEK.Phase.q x) +
      ‖GKEK.Phase.p x‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add ((continuous_norm.comp hpcont).pow 2 |>.div_const 2)
  have hpairChart : Continuous (fun p : ℝ × E₀ => WithLp.toLp 2 p) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × E₀)).symm.toContinuousLinearEquiv.continuous
  have henergy : Continuous (fun p : ℝ × E₀ =>
      GKEK.ham U (z + P (WithLp.toLp 2 p))) := by
    exact hhamcont.comp (continuous_const.add (P.continuous.comp hpairChart))
  have hbaseline : Continuous (fun p : ℝ × E₀ => Hstar - g p.1 + G p.2) :=
    (continuous_const.sub (hgcont.comp continuous_fst)).add (hGcont.comp continuous_snd)
  have hRpaircont : Continuous RPair := by
    change Continuous (fun p : ℝ × E₀ =>
      GKEK.ham U (z + P (WithLp.toLp 2 p)) - (Hstar - g p.1 + G p.2))
    exact henergy.sub hbaseline
  have hRcont : Continuous R := by
    change Continuous (RPair ∘ (L : C → ℝ × E₀))
    exact hRpaircont.comp L.toContinuousLinearEquiv.continuous
  have hRmeas : Measurable R := hRcont.measurable
  have hKmember (c : C) (hc : c ∈ K) : (L c).1 ∈ I ∧ (L c).2 ∈ Y := by
    rcases hc with ⟨p, hp, hpc⟩
    have hLp : L c = p := by
      rw [← hpc]
      change WithLp.ofLp (WithLp.toLp 2 p) = p
      exact WithLp.ofLp_toLp 2 p
    rw [hLp]
    exact hp
  have hRbound : ∀ c ∈ K, |R c| ≤ f c / 8 := by
    intro c hc
    obtain ⟨hs, hy⟩ := hKmember c hc
    change g (L c).1 < 4 * rtilde at hs
    change G (L c).2 < rtilde at hy
    have hgsr₀ : g (L c).1 < r₀ := lt_trans hs hrtilde₀
    have hGyr₀ : G (L c).2 < r₀ := lt_trans hy hrtildeBound
    have hrem := hsplit (L c).1 (L c).2 hgsr₀ hGyr₀
    have hgUpper : g (L c).1 < 4 * rstar := lt_trans hs (by nlinarith [hScale.2])
    have hGUpper : G (L c).2 < 4 * rstar := lt_trans hy (by nlinarith [hScale.2, hposr])
    have hωg := hωeighth (g (L c).1) ⟨hgnonneg _, le_of_lt hgUpper⟩
    have hωG := hωeighth (G (L c).2) ⟨hGnonneg _, le_of_lt hGUpper⟩
    change |RPair (L c)| ≤ fPair (L c) / 8
    dsimp [RPair, fPair]
    nlinarith [hrem, hωg, hωG]
  have hRsmall : ∀ eta : ℝ, 0 < eta → ∃ teta : ℝ, 0 < teta ∧
      ∀ c ∈ K, f c ≤ teta → |R c| ≤ eta * f c := by
    intro eta heta
    have hset : {t : ℝ | omegaMod t / t < eta} ∈ 𝓝[>] (0 : ℝ) :=
      hωtendsto.eventually (Iio_mem_nhds heta)
    rcases (nhdsGT_basis (0 : ℝ)).mem_iff.mp hset with ⟨b, hb, hinterval⟩
    refine ⟨b / 2, half_pos hb, ?_⟩
    intro c hc hfc
    obtain ⟨hs, hy⟩ := hKmember c hc
    change g (L c).1 < 4 * rtilde at hs
    change G (L c).2 < rtilde at hy
    have hgs : 0 ≤ g (L c).1 := hgnonneg _
    have hGy : 0 ≤ G (L c).2 := hGnonneg _
    have hsum : g (L c).1 + G (L c).2 = f c := by rfl
    have hmod (t : ℝ) (ht : 0 ≤ t) (htb : t ≤ b / 2) : omegaMod t ≤ eta * t := by
      by_cases ht0 : t = 0
      · simp [ht0, hωzero]
      · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        have htlt : t < b := by linarith [htb, hb]
        have hratiob := hinterval ⟨htpos, htlt⟩
        have hmul := (div_lt_iff₀ htpos).mp hratiob
        linarith
    have hgb : g (L c).1 ≤ b / 2 := by linarith
    have hGb : G (L c).2 ≤ b / 2 := by linarith
    have hωgb := hmod (g (L c).1) hgs hgb
    have hωGb := hmod (G (L c).2) hGy hGb
    have hrem := hsplit (L c).1 (L c).2 (lt_trans hs hrtilde₀)
      (lt_trans hy hrtildeBound)
    change |RPair (L c)| ≤ eta * fPair (L c)
    dsimp [RPair, fPair]
    nlinarith [hrem, hωgb, hωGb]
  have hphaseFin : Module.finrank ℝ (GKEK.Phase d) = d + d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) =
          Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
  have hdpos : 0 < d := by
    rw [hphaseFin] at hd
    omega
  have hdimPhase : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1 := hd
      _ = 2 * d := by omega
  have hdimChart : Module.finrank ℝ C = 2 * d := by
    calc
      Module.finrank ℝ C = Module.finrank ℝ (ℝ × E₀) :=
        (WithLp.linearEquiv 2 ℝ (ℝ × E₀)).finrank_eq
      _ = 1 + (2 * d - 1) := by simp [E₀]
      _ = Module.finrank ℝ (GKEK.Phase d) := by rw [hd]; omega
      _ = 2 * d := hdimPhase
  let b : OrthonormalBasis (Fin (2 * d)) ℝ C :=
    (stdOrthonormalBasis ℝ C).reindex (finCongr hdimChart)
  let e : C ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * d)) := b.repr
  have hvol : MeasurePreserving e (volume : Measure C) volume :=
    LinearIsometryEquiv.measurePreserving e
  refine ⟨hKopen, hKbounded, hKconvex, hKzero, hfconvex, hfnonneg, hfzero,
    hRmeas, hRbound, hRsmall, e, hvol.map_eq, ?_⟩
  dsimp only
  refine ⟨e.toContinuousLinearEquiv.isOpenMap _ hKopen,
    e.toContinuousLinearMap.lipschitzWith.isBounded_image hKbounded,
    hKconvex.linear_image e.toLinearEquiv.toLinearMap, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨0, hKzero, by simp [e]⟩
  · change ConvexOn ℝ Set.univ (f ∘ (e.symm : EuclideanSpace ℝ (Fin (2 * d)) → C))
    simpa using hfconvex.comp_linearMap e.symm.toLinearMap
  · intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    rw [hec]
    change 0 ≤ f c
    exact hfnonneg c hc
  · simpa only [LinearIsometryEquiv.map_zero, hfzero]
  · exact hRmeas.comp e.symm.continuous.measurable
  · intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    rw [hec]
    change |R c| ≤ f c / 8
    exact hRbound c hc
  · intro eta heta
    obtain ⟨teta, hteta, hbound⟩ := hRsmall eta heta
    refine ⟨teta, hteta, ?_⟩
    intro x hx hfx
    rcases hx with ⟨c, hc, rfl⟩
    have hec : e.symm (e c) = c := e.symm_apply_apply c
    rw [hec] at hfx
    rw [hec]
    change |R c| ≤ eta * f c
    exact hbound c hc hfx

end GKEK.Internal.Diffusive
