/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShLemProfilePositiveIncreasing

/-!
# Force integral limsup decomposition

The split limsup step in the proof of Lemma (sh:lem:force-split). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cusp

private lemma forceProfile_positive (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {a₁ t : ℝ} (ha₁ : 0 < a₁) (ht : t ∈ Ioo 0 a₁) : 0 < f t := by
  have hnear : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), 0 < f s := by
    filter_upwards
      [hsharp.eventually_gt_atTop 1 |>.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self),
        self_mem_nhdsWithin] with s hratio hs
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs.1
    have hratio' : 0 < f s / s ^ 2 := by linarith
    exact (div_pos_iff_of_pos_right hs2).mp hratio'
  have hltNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
  have hlt : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), s < t :=
    hltNhds.filter_mono nhdsWithin_le_nhds
  have hmem : ∀ᶠ s in 𝓝[Ioo 0 a₁] (0 : ℝ), s ∈ Ioo 0 a₁ := self_mem_nhdsWithin
  have hne : NeBot (𝓝[Ioo 0 a₁] (0 : ℝ)) := left_nhdsWithin_Ioo_neBot ha₁
  obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ _ _ hne (hnear.and (hlt.and hmem))
  have hspos : 0 < s := hs.2.2.1
  have hsval : 0 < f s := hs.1
  have hst : s < t := hs.2.1
  have hsecant := hconvex.secant_mono (a := 0) (x := s) (y := t)
    (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hspos) (ne_of_gt ht.1) hst.le
  have hsecant' : f s / s ≤ f t / t := by simpa [hzero] using hsecant
  have hratio : 0 < f s / s := div_pos hsval hspos
  have hratio' : 0 < f t / t := hratio.trans_le hsecant'
  exact (div_pos_iff_of_pos_right ht.1).mp hratio'

private lemma forceProfile_mono (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) : f x ≤ f y := by
  have hsecant := hconvex.secant_mono (a := 0) (x := x) (y := y)
    (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y) (ne_of_gt hx)
    (ne_of_gt (lt_trans hx hxy)) hxy.le
  have hsecant' : f x / x ≤ f y / y := by simpa [hzero] using hsecant
  have hcross : f x * y ≤ f y * x := (div_le_div_iff₀ hx (lt_trans hx hxy)).mp hsecant'
  have hupper : f x * (y / x) ≤ f y := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx).2 hcross
  have hfx : 0 ≤ f x := hnonneg x
  have hfactor : 1 ≤ y / x := (one_le_div hx).2 hxy.le
  calc
    f x = f x * 1 := by ring
    _ ≤ f x * (y / x) := mul_le_mul_of_nonneg_left hfactor hfx
    _ ≤ f y := hupper

private lemma forceK_nonneg {a₀ : ℝ} {f D : ℝ → ℝ} {a₁ : ℝ}
    (hc : CuspForceControls a₀ f D)
    {t : ℝ} (ht : t ∈ Ico 0 a₁) (ha : a₁ ≤ hc.a₁) : 0 ≤ hc.k t := by
  have hzero : (0 : ℝ) ∈ Ico 0 hc.a₁ := ⟨le_rfl, hc.a₁_pos⟩
  have hmono := hc.k_monotone hzero
    (show t ∈ Ico 0 hc.a₁ from ⟨ht.1, lt_of_lt_of_le ht.2 ha⟩) ht.1
  simpa [hc.k_zero] using hmono

private theorem forceLimsup_add_of_tendsto_left {ι : Type*} {F : Filter ι} [NeBot F]
    (u v : ι → ENNReal) (a : ENNReal)
    (hu : Tendsto u F (𝓝 a)) :
    limsup (fun x => u x + v x) F = a + limsup v F := by
  let S : ENNReal := limsup (fun x => u x + v x) F
  let L : ENNReal := limsup v F
  have hvUpper : F.IsBoundedUnder (· ≤ ·) v :=
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  have hvLower : F.IsCoboundedUnder (· ≤ ·) v :=
    Filter.isCoboundedUnder_le_of_le (l := F) (f := v) (x := 0)
      (fun x => (zero_le : (0 : ENNReal) ≤ v x))
  have hsumUpper : F.IsBoundedUnder (· ≤ ·) (fun x => u x + v x) :=
    ⟨⊤, Eventually.of_forall fun _ => le_top⟩
  have hsumLower : F.IsCoboundedUnder (· ≤ ·) (fun x => u x + v x) :=
    Filter.isCoboundedUnder_le_of_le (l := F) (f := fun x => u x + v x) (x := 0)
      (fun x => zero_le)
  have hLS : L ≤ S := by
    dsimp [L, S]
    exact limsup_le_limsup (Eventually.of_forall fun x => by simp) hvLower hsumUpper
  by_cases ha : a = ⊤
  · have hS : S = ⊤ := by
      subst a
      by_contra hne
      have hStop : S < ⊤ := lt_top_iff_ne_top.mpr hne
      obtain ⟨b, hSb, hb⟩ := exists_between hStop
      have hbu : ∀ᶠ x in F, b ≤ u x :=
        ((tendsto_order.mp hu).1 b hb).mono fun _ hx => hx.le
      have hle : limsup (fun _ : ι => b) F ≤ S := by
        dsimp [S]
        apply limsup_le_limsup _
          (Filter.isCoboundedUnder_le_of_le (l := F) (f := fun _ : ι => b) (x := 0)
            (fun _ => zero_le)) hsumUpper
        filter_upwards [hbu] with x hx
        exact le_trans hx (by simp)
      have : b ≤ S := by simpa using hle
      exact (not_le_of_gt hSb) this
    simp [S, ha, hS]
  · by_cases hLtop : L = ⊤
    · have hS : S = ⊤ := by
        rw [hLtop] at hLS
        exact top_unique hLS
      simp [S, L, hLtop, hS]
    · by_cases ha0 : a = 0
      · have hu0 : Tendsto u F (𝓝 (0 : ENNReal)) := by simpa [ha0] using hu
        simp only [ha0, zero_add]
        change limsup (u + v) F = limsup v F
        exact ENNReal.limsup_add_of_left_tendsto_zero hu0 v
      · have haTop : a ≠ ⊤ := ha
        have hLTop : L ≠ ⊤ := hLtop
        have hLower : a + L ≤ S := by
          by_contra hnot
          have hlt : S < a + L := lt_of_not_ge hnot
          obtain ⟨t, hSt, ht⟩ := exists_between hlt
          have hLt : L ≤ t := le_trans hLS hSt.le
          let c : ENNReal := t - L
          have hct : c + L = t := by
            dsimp [c]
            exact tsub_add_cancel_of_le hLt
          have hca : c < a := by
            by_contra hca
            have hac : a ≤ c := le_of_not_gt hca
            have hat : a + L ≤ t := by
              have hac' : a + L ≤ c + L := by
                simpa [add_comm] using add_le_add_right hac L
              exact hac'.trans_eq hct
            exact (not_le_of_gt ht) hat
          have hcu : ∀ᶠ x in F, c ≤ u x :=
            ((tendsto_order.mp hu).1 c hca).mono fun _ hx => hx.le
          have hcvLower : F.IsCoboundedUnder (· ≤ ·) (fun x => c + v x) :=
            Filter.isCoboundedUnder_le_of_le (l := F) (f := fun x => c + v x) (x := 0)
              (fun x => (zero_le : (0 : ENNReal) ≤ c + v x))
          have hle : limsup (fun x => c + v x) F ≤ S := by
            dsimp [S]
            apply limsup_le_limsup _ hcvLower hsumUpper
            filter_upwards [hcu] with x hx
            exact add_le_add hx le_rfl
          have hconst := limsup_const_add F v c hvUpper hvLower
          rw [hconst] at hle
          have htS : t ≤ S := by rw [← hct]; exact hle
          exact (not_le_of_gt hSt) htS
        have hUpper : S ≤ a + L := by
          by_contra hnot
          have hlt : a + L < S := lt_of_not_ge hnot
          obtain ⟨t, ht, htS⟩ := exists_between hlt
          have hLt : L ≤ t := by
            have hLa : L ≤ a + L := by
              calc
                L ≤ L + a := le_add_of_nonneg_right (zero_le : (0 : ENNReal) ≤ a)
                _ = a + L := by rw [add_comm]
            exact le_trans hLa ht.le
          let d : ENNReal := t - L
          have hdt : d + L = t := by
            dsimp [d]
            exact tsub_add_cancel_of_le hLt
          have had : a < d := by
            by_contra had
            have hda : d ≤ a := le_of_not_gt had
            have hta : t ≤ a + L := by
              calc
                t = d + L := hdt.symm
                _ ≤ a + L := add_le_add_left hda L
            exact (not_le_of_gt ht) hta
          have hud : ∀ᶠ x in F, u x ≤ d :=
            ((tendsto_order.mp hu).2 d had).mono fun _ hx => hx.le
          have hdvUpper : F.IsBoundedUnder (· ≤ ·) (fun x => d + v x) :=
            ⟨⊤, Eventually.of_forall fun _ => le_top⟩
          have hle : S ≤ limsup (fun x => d + v x) F := by
            dsimp [S]
            apply limsup_le_limsup _ hsumLower hdvUpper
            filter_upwards [hud] with x hx
            simpa [add_comm] using add_le_add_right hx (v x)
          have hconst := limsup_const_add F v d hvUpper hvLower
          rw [hconst] at hle
          have hSt : S ≤ t := by rw [← hdt]; exact hle
          exact (not_le_of_gt htS) hSt
        exact le_antisymm hUpper hLower

private noncomputable def forceEpsSeq (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem forceTendsto_of_antitone_seq (A : ℝ → ENNReal) (L : ENNReal)
    (hbound : ∀ ε, 0 < ε → A ε ≤ L)
    (hmono : ∀ ε η, 0 < ε → ε ≤ η → A η ≤ A ε)
    (hseq : Tendsto (fun n : ℕ => A (forceEpsSeq n)) atTop (𝓝 L)) :
    Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    have hev := (tendsto_order.mp hseq).1 b hb
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    let e : ℝ := forceEpsSeq N
    have he : 0 < e := by dsimp [e, forceEpsSeq]; positivity
    have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < e := by
      have hm : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ε < e := Iio_mem_nhds he
      exact hm.filter_mono nhdsWithin_le_nhds
    filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hεpos
    have hN' : b < A e := by simpa [e] using hN N le_rfl
    exact hN'.trans_le (hmono ε e hεpos hε.le)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hbound ε hε).trans_lt hb

private lemma forceIoc_subset {a₁ δ : ℝ} (hδ : δ < a₁) :
    Ioc 0 δ ⊆ Ico 0 a₁ := by
  rintro t ⟨ht0, htδ⟩
  exact ⟨le_of_lt ht0, lt_of_le_of_lt htδ hδ⟩

private lemma forceConvex_continuous {f : ℝ → ℝ}
    (hconvex : ConvexOn ℝ Set.univ f) : Continuous f := by
  simpa using hconvex.continuousOn isOpen_univ

private lemma forceControl_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => hc.F t) ∧
    Measurable (fun t : Ioc 0 δ => hc.J t) ∧
    Measurable (fun t : Ioc 0 δ => hc.k t) := by
  have hsub := forceIoc_subset hδ
  have hinc : Measurable (Set.inclusion hsub) := measurable_inclusion hsub
  constructor
  · exact hc.F_measurable.comp hinc
  constructor
  · exact hc.J_measurable.comp hinc
  · have hkcont : Continuous (fun t : Ico 0 hc.a₁ => hc.k t) := by
      change Continuous ((Ico 0 hc.a₁).domRestrict hc.k)
      exact (continuousOn_iff_continuous_domRestrict).mp hc.k_locally_lipschitz.continuousOn
    change Measurable (fun t : Ioc 0 δ => hc.k t.val)
    exact hkcont.measurable.comp (continuous_inclusion hsub).measurable

private lemma forceControl_interval_bounds {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) :
    ∃ MF MJ : ℝ, 0 ≤ MF ∧ 0 ≤ MJ ∧
      ∀ t ∈ Ioc 0 δ,
        0 ≤ hc.F t ∧ hc.F t ≤ MF ∧ 0 ≤ hc.J t ∧ hc.J t ≤ MJ ∧
          0 ≤ hc.k t ∧ hc.k t ≤ hc.k δ := by
  let K : Set ℝ := Icc 0 δ
  have hKcompact : IsCompact K := isCompact_Icc
  have hKsub : K ⊆ Ico 0 hc.a₁ := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  obtain ⟨MF, hMF⟩ := hc.F_locally_bounded K hKcompact hKsub
  obtain ⟨MJ, hMJ⟩ := hc.J_locally_bounded K hKcompact hKsub
  have hMFnonneg : 0 ≤ MF := by
    have h0 := hMF 0 (show (0 : ℝ) ∈ K by simp [K, hδ0.le])
    exact (hc.F_nonneg 0 (by simpa using hc.a₁_pos)).trans h0
  have hMJnonneg : 0 ≤ MJ := by
    have h0 := hMJ 0 (show (0 : ℝ) ∈ K by simp [K, hδ0.le])
    exact (hc.J_nonneg 0 (by simpa using hc.a₁_pos)).trans h0
  refine ⟨MF, MJ, hMFnonneg, hMJnonneg, ?_⟩
  intro t ht
  have htK : t ∈ K := ⟨le_of_lt ht.1, ht.2⟩
  have htIco : t ∈ Ico 0 hc.a₁ := hKsub htK
  have hδIco : δ ∈ Ico 0 hc.a₁ := ⟨hδ0.le, hδ⟩
  have hkt0 : 0 ≤ hc.k t := by
    have h := hc.k_monotone (by simpa using hc.a₁_pos) htIco ht.1.le
    simpa [hc.k_zero] using h
  have hktδ : hc.k t ≤ hc.k δ := hc.k_monotone htIco hδIco ht.2
  exact ⟨hc.F_nonneg t htIco, hMF t htK, hc.J_nonneg t htIco, hMJ t htK,
    hkt0, hktδ⟩

private lemma force_integrableOn_of_bound {δ : ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hg : Measurable (fun t : Ioc 0 δ => g t))
    (hbound : ∀ t ∈ Ioc 0 δ, 0 ≤ g t ∧ g t ≤ C) :
    IntegrableOn g (Ioc 0 δ) volume := by
  apply IntegrableOn.of_bound measure_Ioc_lt_top
    ((aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc hg).aestronglyMeasurable)
    C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hbound t ht).1]
  exact hbound t ht |>.2

private noncomputable def forceLongFixed {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  (hc.F t + hc.C_R * hc.k t ^ hc.b) / (ε + f t)

private noncomputable def forceLongThermal {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  hc.C_R * ε ^ hc.b / (ε + f t)

private noncomputable def forceTransFixed {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  hc.J t ^ 2 / (Real.sqrt (ε + f t) * (ε + hc.k t))

private noncomputable def forceTransThermal {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  ε / (Real.sqrt (ε + f t) * (ε + hc.k t))

private noncomputable def forceLongTotal {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t)

private noncomputable def forceTransTotal {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) : ℝ :=
  (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t))

private lemma forceLongFixed_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => forceLongFixed hc ε t) := by
  have hdata := forceControl_measurable hc hδ
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (forceConvex_continuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hkpow : Measurable (fun t : Ioc 0 δ => hc.k t ^ hc.b) := by
    exact (Real.continuous_rpow_const hc.b_pos.le).measurable.comp hdata.2.2
  exact (hdata.1.add (measurable_const.mul hkpow)).div (measurable_const.add hf)

private lemma forceLongThermal_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε : ℝ} :
    Measurable (fun t : Ioc 0 δ => forceLongThermal hc ε t) := by
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (forceConvex_continuous hconvex).measurable.comp continuous_subtype_val.measurable
  exact measurable_const.div (measurable_const.add hf)

private lemma forceTransFixed_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => forceTransFixed hc ε t) := by
  have hdata := forceControl_measurable hc hδ
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (forceConvex_continuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hroot : Measurable (fun t : Ioc 0 δ => Real.sqrt (ε + f t)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add hf)
  exact (hdata.2.1.pow_const 2).div (hroot.mul (measurable_const.add hdata.2.2))

private lemma forceTransThermal_measurable {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    {δ ε : ℝ} (hδ : δ < hc.a₁) :
    Measurable (fun t : Ioc 0 δ => forceTransThermal hc ε t) := by
  have hf : Measurable (fun t : Ioc 0 δ => f t) :=
    (forceConvex_continuous hconvex).measurable.comp continuous_subtype_val.measurable
  have hk := (forceControl_measurable hc hδ).2.2
  have hroot : Measurable (fun t : Ioc 0 δ => Real.sqrt (ε + f t)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.add hf)
  exact measurable_const.div (hroot.mul (measurable_const.add hk))

private lemma forceLongFixed_integrableOn {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) : IntegrableOn (forceLongFixed hc ε) (Ioc 0 δ) volume := by
  obtain ⟨MF, MJ, hMF, hMJ, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  let N : ℝ := MF + hc.C_R * hc.k δ ^ hc.b
  let C : ℝ := N / ε
  have hpowδ : 0 ≤ hc.k δ ^ hc.b := Real.rpow_nonneg (by
    have := hbounds δ ⟨hδ0, le_rfl⟩
    exact this.2.2.2.2.1) hc.b
  have hN : 0 ≤ N := by
    dsimp [N]
    exact add_nonneg hMF (mul_nonneg hc.C_R_nonneg hpowδ)
  have hC : 0 ≤ C := div_nonneg hN (le_of_lt hε)
  have hN' : 0 ≤ MF + hc.C_R * hc.k δ ^ hc.b := by simpa [N] using hN
  apply force_integrableOn_of_bound (C := C) (forceLongFixed_measurable hc hconvex hδ)
  intro t ht
  rcases hbounds t ht with ⟨hF0, hFle, _, _, hk0, hkle⟩
  have hkpow0 : 0 ≤ hc.k t ^ hc.b := Real.rpow_nonneg hk0 hc.b
  have hkpowle : hc.k t ^ hc.b ≤ hc.k δ ^ hc.b :=
    Real.rpow_le_rpow hk0 hkle hc.b_pos.le
  have hnum0 : 0 ≤ hc.F t + hc.C_R * hc.k t ^ hc.b :=
    add_nonneg hF0 (mul_nonneg hc.C_R_nonneg hkpow0)
  have hnumle : hc.F t + hc.C_R * hc.k t ^ hc.b ≤ N := by
    dsimp [N]
    exact add_le_add hFle (mul_le_mul_of_nonneg_left hkpowle hc.C_R_nonneg)
  have hden : 0 < ε + f t := lt_of_lt_of_le hε (by linarith [hnonneg t])
  have hdenle : ε ≤ ε + f t := le_add_of_nonneg_right (hnonneg t)
  have hdiv0 : 0 ≤ forceLongFixed hc ε t := div_nonneg hnum0 hden.le
  have hdivle : forceLongFixed hc ε t ≤ C := by
    dsimp [forceLongFixed, C, N]
    apply (div_le_div_iff₀ hden hε).2
    calc
      (hc.F t + hc.C_R * hc.k t ^ hc.b) * ε ≤
          (MF + hc.C_R * hc.k δ ^ hc.b) * ε :=
        mul_le_mul_of_nonneg_right hnumle (le_of_lt hε)
      _ ≤ (MF + hc.C_R * hc.k δ ^ hc.b) * (ε + f t) :=
        mul_le_mul_of_nonneg_left hdenle hN'
  exact ⟨hdiv0, hdivle⟩

private lemma forceLongThermal_integrableOn {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (forceLongThermal hc ε) (Ioc 0 δ) volume := by
  let N : ℝ := hc.C_R * ε ^ hc.b
  let C : ℝ := N / ε
  have hN : 0 ≤ N := mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg (le_of_lt hε) hc.b)
  apply force_integrableOn_of_bound (C := C) (forceLongThermal_measurable hc hconvex)
  intro t ht
  have hden : 0 < ε + f t := lt_of_lt_of_le hε (by linarith [hnonneg t])
  have hdenle : ε ≤ ε + f t := le_add_of_nonneg_right (hnonneg t)
  have hdiv0 : 0 ≤ forceLongThermal hc ε t :=
    div_nonneg hN (le_of_lt hden)
  have hdivle : forceLongThermal hc ε t ≤ C := by
    dsimp [forceLongThermal, C, N]
    apply (div_le_div_iff₀ hden hε).2
    exact mul_le_mul_of_nonneg_left hdenle hN
  exact ⟨hdiv0, hdivle⟩

private lemma forceTransFixed_integrableOn {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) : IntegrableOn (forceTransFixed hc ε) (Ioc 0 δ) volume := by
  obtain ⟨MF, MJ, hMF, hMJ, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  let N : ℝ := MJ ^ 2
  let d₀ : ℝ := Real.sqrt ε * ε
  let C : ℝ := N / d₀
  have hN : 0 ≤ N := sq_nonneg _
  have hd₀ : 0 < d₀ := mul_pos (Real.sqrt_pos.mpr hε) hε
  apply force_integrableOn_of_bound (C := C) (forceTransFixed_measurable hc hconvex hδ)
  intro t ht
  rcases hbounds t ht with ⟨_, _, hJ0, hJle, hk0, _⟩
  have hroot0 : 0 < Real.sqrt (ε + f t) := Real.sqrt_pos.mpr (by linarith [hnonneg t])
  have hrootε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + f t) :=
    Real.sqrt_le_sqrt (by linarith [hnonneg t])
  have hkden : ε ≤ ε + hc.k t := le_add_of_nonneg_right hk0
  have hdenle : d₀ ≤ Real.sqrt (ε + f t) * (ε + hc.k t) := by
    dsimp [d₀]
    exact mul_le_mul hrootle hkden (le_of_lt hε) (le_of_lt hroot0)
  have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_pos hroot0 (by linarith [hε, hk0])
  have hnumle : hc.J t ^ 2 ≤ N := by
    dsimp [N]
    nlinarith [hJ0, hJle, hMJ]
  have hdiv0 : 0 ≤ forceTransFixed hc ε t := div_nonneg (sq_nonneg _) hden.le
  have hdivle : forceTransFixed hc ε t ≤ C := by
    dsimp [forceTransFixed, C, N, d₀]
    apply (div_le_div_iff₀ hden hd₀).2
    calc
      hc.J t ^ 2 * (Real.sqrt ε * ε) ≤ MJ ^ 2 * (Real.sqrt ε * ε) :=
        mul_le_mul_of_nonneg_right hnumle (le_of_lt hd₀)
      _ ≤ MJ ^ 2 * (Real.sqrt (ε + f t) * (ε + hc.k t)) :=
        mul_le_mul_of_nonneg_left hdenle (sq_nonneg _)
  exact ⟨hdiv0, hdivle⟩

private lemma forceTransThermal_integrableOn {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) : IntegrableOn (forceTransThermal hc ε) (Ioc 0 δ) volume := by
  let d₀ : ℝ := Real.sqrt ε * ε
  let C : ℝ := 1 / Real.sqrt ε
  have hd₀ : 0 < d₀ := mul_pos (Real.sqrt_pos.mpr hε) hε
  have hrootε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  apply force_integrableOn_of_bound (C := C) (forceTransThermal_measurable hc hconvex hδ)
  intro t ht
  have hk0 : 0 ≤ hc.k t := (hbounds t ht).2.2.2.2.1
  have hroot0 : 0 < Real.sqrt (ε + f t) := Real.sqrt_pos.mpr (by linarith [hnonneg t])
  have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + f t) :=
    Real.sqrt_le_sqrt (by linarith [hnonneg t])
  have hkden : ε ≤ ε + hc.k t := le_add_of_nonneg_right hk0
  have hdenle : d₀ ≤ Real.sqrt (ε + f t) * (ε + hc.k t) := by
    dsimp [d₀]
    exact mul_le_mul hrootle hkden (le_of_lt hε) (le_of_lt hroot0)
  have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_pos hroot0 (by linarith [hε, hk0])
  have hdiv0 : 0 ≤ forceTransThermal hc ε t := div_nonneg (le_of_lt hε) hden.le
  have hdivle : forceTransThermal hc ε t ≤ C := by
    change ε / (Real.sqrt (ε + f t) * (ε + hc.k t)) ≤ 1 / Real.sqrt ε
    rw [div_le_div_iff₀ hden hrootε]
    have hx : ε * Real.sqrt ε ≤ Real.sqrt (ε + f t) * (ε + hc.k t) := by
      calc
        ε * Real.sqrt ε = d₀ := by dsimp [d₀]; ring
        _ ≤ Real.sqrt (ε + f t) * (ε + hc.k t) := hdenle
    simpa using hx
  exact ⟨hdiv0, hdivle⟩

private lemma forceLongFixed_antitone {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hnonneg : ∀ t, 0 ≤ f t)
    {δ t ε η : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ)
    (hε : 0 < ε) (hεη : ε ≤ η) :
    forceLongFixed hc η t ≤ forceLongFixed hc ε t := by
  have ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  rcases hbounds t ht with ⟨hF0, hFle, _, _, hk0, hkle⟩
  have hpow0 : 0 ≤ hc.k t ^ hc.b := Real.rpow_nonneg hk0 hc.b
  have hnum0 : 0 ≤ hc.F t + hc.C_R * hc.k t ^ hc.b :=
    add_nonneg hF0 (mul_nonneg hc.C_R_nonneg hpow0)
  have hdenε : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
  have hdenη : 0 < η + f t := lt_of_lt_of_le hε (by linarith [hεη, hnonneg t])
  rw [forceLongFixed]
  apply (div_le_div_iff₀ hdenη hdenε).2
  exact mul_le_mul_of_nonneg_left (by linarith [hεη]) hnum0

private lemma forceTransFixed_antitone {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hnonneg : ∀ t, 0 ≤ f t)
    {δ t ε η : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ)
    (hε : 0 < ε) (hεη : ε ≤ η) :
    forceTransFixed hc η t ≤ forceTransFixed hc ε t := by
  have ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  rcases hbounds t ht with ⟨_, _, hJ0, _, hk0, _⟩
  have hdenε : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith [hnonneg t])) (by linarith [hε, hk0])
  have hdenη : 0 < Real.sqrt (η + f t) * (η + hc.k t) :=
    mul_pos (Real.sqrt_pos.mpr (by linarith [hεη, hnonneg t])) (by linarith [hε, hεη, hk0])
  have hroot : Real.sqrt (ε + f t) ≤ Real.sqrt (η + f t) :=
    Real.sqrt_le_sqrt (by linarith [hεη])
  have hk : ε + hc.k t ≤ η + hc.k t := by linarith
  have hdenle : Real.sqrt (ε + f t) * (ε + hc.k t) ≤
      Real.sqrt (η + f t) * (η + hc.k t) :=
    mul_le_mul hroot hk (by positivity) (Real.sqrt_nonneg _)
  have hnum0 : 0 ≤ hc.J t ^ 2 := sq_nonneg _
  rw [forceTransFixed]
  apply (div_le_div_iff₀ hdenη hdenε).2
  exact mul_le_mul_of_nonneg_left hdenle hnum0

private lemma forceEpsSeq_tendsto :
    Tendsto forceEpsSeq atTop (𝓝 (0 : ℝ)) := by
  change Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

private lemma forceLongFixed_tendsto_seq {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ t : ℝ} (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ) :
    Tendsto (fun n : ℕ => forceLongFixed hc (forceEpsSeq n) t) atTop
      (𝓝 ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t)) := by
  have hfpos := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos
    ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hden : Tendsto (fun n : ℕ => forceEpsSeq n + f t) atTop (𝓝 (f t)) := by
    simpa only [zero_add] using forceEpsSeq_tendsto.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f t) atTop (𝓝 (f t)))
  have hinv := hden.inv₀ (ne_of_gt hfpos)
  simpa [forceLongFixed, div_eq_mul_inv] using
    (tendsto_const_nhds.mul hinv : Tendsto
      (fun n : ℕ => (hc.F t + hc.C_R * hc.k t ^ hc.b) *
        (forceEpsSeq n + f t)⁻¹) atTop
      (𝓝 ((hc.F t + hc.C_R * hc.k t ^ hc.b) * (f t)⁻¹)))

private lemma forceTransFixed_tendsto_seq {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ t : ℝ} (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ) :
    Tendsto (fun n : ℕ => forceTransFixed hc (forceEpsSeq n) t) atTop
      (𝓝 (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t))) := by
  have hfpos := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos
    ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hkpos := hc.k_pos t ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have heps := forceEpsSeq_tendsto
  have harg : Tendsto (fun n : ℕ => forceEpsSeq n + f t) atTop (𝓝 (f t)) := by
    simpa only [zero_add] using heps.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => f t) atTop (𝓝 (f t)))
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (forceEpsSeq n + f t)) atTop
      (𝓝 (Real.sqrt (f t))) := Real.continuous_sqrt.continuousAt.tendsto.comp harg
  have hk : Tendsto (fun n : ℕ => forceEpsSeq n + hc.k t) atTop (𝓝 (hc.k t)) := by
    simpa only [zero_add] using heps.add
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => hc.k t) atTop (𝓝 (hc.k t)))
  have hden : Tendsto (fun n : ℕ =>
      Real.sqrt (forceEpsSeq n + f t) * (forceEpsSeq n + hc.k t)) atTop
      (𝓝 (Real.sqrt (f t) * hc.k t)) := hroot.mul hk
  have hdenpos : Real.sqrt (f t) * hc.k t ≠ 0 := by
    exact ne_of_gt (mul_pos (Real.sqrt_pos.mpr hfpos) hkpos)
  have hinv := hden.inv₀ hdenpos
  simpa [forceTransFixed, div_eq_mul_inv] using
    (tendsto_const_nhds.mul hinv : Tendsto
      (fun n : ℕ => hc.J t ^ 2 *
        (Real.sqrt (forceEpsSeq n + f t) * (forceEpsSeq n + hc.k t))⁻¹)
      atTop (𝓝 (hc.J t ^ 2 * (Real.sqrt (f t) * hc.k t)⁻¹)))

private lemma force_ofReal_integral_eq_lintegral {δ : ℝ} {g : ℝ → ℝ}
    (hgint : IntegrableOn g (Ioc 0 δ) volume)
    (hgnonneg : ∀ t ∈ Ioc 0 δ, 0 ≤ g t) :
    ENNReal.ofReal (∫ t in Ioc 0 δ, g t ∂volume) =
      ∫⁻ t in Ioc 0 δ, ENNReal.ofReal (g t) ∂volume := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 δ)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hgnonneg t ht
  exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgint hnn

private theorem force_seq_integrals_tendsto {δ : ℝ}
    (g : ℕ → ℝ → ℝ) (gLimit : ℝ → ℝ)
    (hmeas : ∀ n, Measurable (fun t : Ioc 0 δ => g n t))
    (hgint : ∀ n, IntegrableOn (g n) (Ioc 0 δ) volume)
    (hgnonneg : ∀ n t, t ∈ Ioc 0 δ → 0 ≤ g n t)
    (hgmono : ∀ t, t ∈ Ioc 0 δ → Monotone (fun n => g n t))
    (hgtendsto : ∀ t, t ∈ Ioc 0 δ → Tendsto (fun n => g n t) atTop (𝓝 (gLimit t))) :
    Tendsto (fun n => ENNReal.ofReal (∫ t in Ioc 0 δ, g n t ∂volume)) atTop
      (𝓝 (∫⁻ t in Ioc 0 δ, ENNReal.ofReal (gLimit t) ∂volume)) := by
  let μ := volume.restrict (Ioc 0 δ)
  have hmeas' : ∀ n, AEMeasurable (fun t => ENNReal.ofReal (g n t)) μ := by
    intro n
    apply aemeasurable_restrict_of_measurable_subtype measurableSet_Ioc
    exact ENNReal.continuous_ofReal.measurable.comp (hmeas n)
  have hgmono' : ∀ᵐ t ∂μ, Monotone (fun n => ENNReal.ofReal (g n t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    intro n m hnm
    exact ENNReal.ofReal_le_ofReal ((hgmono t ht) hnm)
  have hgtendsto' : ∀ᵐ t ∂μ,
      Tendsto (fun n => ENNReal.ofReal (g n t)) atTop (𝓝 (ENNReal.ofReal (gLimit t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hgtendsto t ht)
  have hMCT : Tendsto (fun n => ∫⁻ t, ENNReal.ofReal (g n t) ∂μ) atTop
      (𝓝 (∫⁻ t, ENNReal.ofReal (gLimit t) ∂μ)) :=
    MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone hmeas' hgmono' hgtendsto'
  have hEq : ∀ n, ENNReal.ofReal (∫ t in Ioc 0 δ, g n t ∂volume) =
      ∫⁻ t in Ioc 0 δ, ENNReal.ofReal (g n t) ∂volume := by
    intro n
    exact force_ofReal_integral_eq_lintegral (hgint n) (hgnonneg n)
  convert hMCT using 1
  funext n
  exact hEq n

private lemma forceEpsSeq_pos (n : ℕ) : 0 < forceEpsSeq n := by
  dsimp [forceEpsSeq]
  positivity

private lemma forceEpsSeq_antitone {n m : ℕ} (hnm : n ≤ m) :
    forceEpsSeq m ≤ forceEpsSeq n := by
  change 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hnm 1

private lemma forceLongFixed_nonneg {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hnonneg : ∀ t, 0 ≤ f t)
    {δ ε t : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ)
    (hε : 0 < ε) : 0 ≤ forceLongFixed hc ε t := by
  have ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  rcases hbounds t ht with ⟨hF0, _, _, _, hk0, _⟩
  have hnum : 0 ≤ hc.F t + hc.C_R * hc.k t ^ hc.b :=
    add_nonneg hF0 (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hk0 hc.b))
  have hden : 0 < ε + f t := lt_of_lt_of_le hε (by linarith [hnonneg t])
  exact div_nonneg hnum hden.le

private lemma forceLongFixed_le_limit {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ ε t : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ)
    (hε : 0 < ε) :
    forceLongFixed hc ε t ≤ (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t := by
  have ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  rcases hbounds t ht with ⟨hF0, _, _, _, hk0, _⟩
  have hfpos := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos
    ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hnum0 : 0 ≤ hc.F t + hc.C_R * hc.k t ^ hc.b :=
    add_nonneg hF0 (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hk0 hc.b))
  have hdenε : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
  rw [forceLongFixed]
  apply (div_le_div_iff₀ hdenε hfpos).2
  exact mul_le_mul_of_nonneg_left (by linarith) hnum0

private lemma forceLongFixed_integral_tendsto {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) :
    Tendsto (fun ε => ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume))
      (𝓝[>] 0)
      (𝓝 (∫⁻ t in Ioc 0 δ,
        ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume)) := by
  let A : ℝ → ENNReal := fun ε =>
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume)
  let L : ENNReal := ∫⁻ t in Ioc 0 δ,
    ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume
  have hseq : Tendsto (fun n : ℕ => A (forceEpsSeq n)) atTop (𝓝 L) := by
    simpa [A, L] using
      (force_seq_integrals_tendsto
        (fun n t => forceLongFixed hc (forceEpsSeq n) t)
        (fun t => (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t)
        (fun _ => forceLongFixed_measurable hc hconvex hδ)
        (fun n => forceLongFixed_integrableOn hc hconvex hnonneg hδ0 hδ
          (forceEpsSeq_pos n))
        (fun n t ht => forceLongFixed_nonneg hc hnonneg hδ0 hδ ht
          (forceEpsSeq_pos n))
        (fun t ht n m hnm =>
          forceLongFixed_antitone hc hnonneg hδ0 hδ ht
            (forceEpsSeq_pos m) (forceEpsSeq_antitone hnm))
        (fun t ht => forceLongFixed_tendsto_seq hc hconvex hzero hsharp hδ ht))
  have hbound : ∀ ε, 0 < ε → A ε ≤ L := by
    intro ε hε
    rw [show A ε = ∫⁻ t in Ioc 0 δ, ENNReal.ofReal (forceLongFixed hc ε t) ∂volume from ?_]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.ofReal_le_ofReal
        (forceLongFixed_le_limit hc hconvex hnonneg hzero hsharp hδ0 hδ ht hε)
    · exact force_ofReal_integral_eq_lintegral
        (forceLongFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
        (fun t ht => forceLongFixed_nonneg hc hnonneg hδ0 hδ ht hε)
  have hmono : ∀ ε η, 0 < ε → ε ≤ η → A η ≤ A ε := by
    intro ε η hε hεη
    have hη : 0 < η := lt_of_lt_of_le hε hεη
    rw [show A η = ∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal (forceLongFixed hc η t) ∂volume from ?_,
        show A ε = ∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal (forceLongFixed hc ε t) ∂volume from ?_]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.ofReal_le_ofReal
        (forceLongFixed_antitone hc hnonneg hδ0 hδ ht hε hεη)
    · exact force_ofReal_integral_eq_lintegral
        (forceLongFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
        (fun t ht => forceLongFixed_nonneg hc hnonneg hδ0 hδ ht hε)
    · exact force_ofReal_integral_eq_lintegral
        (forceLongFixed_integrableOn hc hconvex hnonneg hδ0 hδ hη)
        (fun t ht => forceLongFixed_nonneg hc hnonneg hδ0 hδ ht hη)
  simpa [A, L] using forceTendsto_of_antitone_seq A L hbound hmono hseq

private lemma forceTransFixed_nonneg {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hnonneg : ∀ t, 0 ≤ f t)
    {δ ε t : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ)
    (hε : 0 < ε) : 0 ≤ forceTransFixed hc ε t := by
  have ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
  rcases hbounds t ht with ⟨_, _, hJ0, _, hk0, _⟩
  have hroot : 0 < Real.sqrt (ε + f t) := Real.sqrt_pos.mpr
    (add_pos_of_pos_of_nonneg hε (hnonneg t))
  have hkden : 0 < ε + hc.k t := add_pos_of_pos_of_nonneg hε hk0
  exact div_nonneg (sq_nonneg _) (mul_pos hroot hkden).le

private lemma forceTransFixed_le_limit {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ ε t : ℝ} (hδ : δ < hc.a₁) (ht : t ∈ Ioc 0 δ) (hε : 0 < ε) :
    forceTransFixed hc ε t ≤ hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t) := by
  have hfpos := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos
    ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hkpos := hc.k_pos t ⟨ht.1, lt_of_le_of_lt ht.2 hδ⟩
  have hroot0 : 0 < Real.sqrt (f t) := Real.sqrt_pos.mpr hfpos
  have hden0 : 0 < Real.sqrt (f t) * hc.k t := mul_pos hroot0 hkpos
  have hrootle : Real.sqrt (f t) ≤ Real.sqrt (ε + f t) :=
    Real.sqrt_le_sqrt (by linarith [hε, hnonneg t])
  have hkden : hc.k t ≤ ε + hc.k t := le_add_of_nonneg_left (le_of_lt hε)
  have hdenle : Real.sqrt (f t) * hc.k t ≤
      Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_le_mul hrootle hkden (le_of_lt hkpos) (Real.sqrt_nonneg _)
  have hdenε : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
    mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
      (add_pos_of_pos_of_nonneg hε hkpos.le)
  have hnum0 : 0 ≤ hc.J t ^ 2 := sq_nonneg _
  rw [forceTransFixed]
  apply (div_le_div_iff₀ hdenε hden0).2
  exact mul_le_mul_of_nonneg_left hdenle hnum0

private lemma forceTransFixed_integral_tendsto {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁) :
    Tendsto (fun ε => ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransFixed hc ε t ∂volume))
      (𝓝[>] 0)
      (𝓝 (∫⁻ t in Ioc 0 δ,
        ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume)) := by
  let A : ℝ → ENNReal := fun ε =>
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransFixed hc ε t ∂volume)
  let L : ENNReal := ∫⁻ t in Ioc 0 δ,
    ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume
  have hseq : Tendsto (fun n : ℕ => A (forceEpsSeq n)) atTop (𝓝 L) := by
    simpa [A, L] using
      (force_seq_integrals_tendsto
        (fun n t => forceTransFixed hc (forceEpsSeq n) t)
        (fun t => hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t))
        (fun _ => forceTransFixed_measurable hc hconvex hδ)
        (fun n => forceTransFixed_integrableOn hc hconvex hnonneg hδ0 hδ
          (forceEpsSeq_pos n))
        (fun n t ht => forceTransFixed_nonneg hc hnonneg hδ0 hδ ht
          (forceEpsSeq_pos n))
        (fun t ht n m hnm =>
          forceTransFixed_antitone hc hnonneg hδ0 hδ ht
            (forceEpsSeq_pos m) (forceEpsSeq_antitone hnm))
        (fun t ht => forceTransFixed_tendsto_seq hc hconvex hzero hsharp hδ ht))
  have hbound : ∀ ε, 0 < ε → A ε ≤ L := by
    intro ε hε
    rw [show A ε = ∫⁻ t in Ioc 0 δ,
      ENNReal.ofReal (forceTransFixed hc ε t) ∂volume from ?_]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.ofReal_le_ofReal
        (forceTransFixed_le_limit hc hconvex hnonneg hzero hsharp hδ ht hε)
    · exact force_ofReal_integral_eq_lintegral
        (forceTransFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
        (fun t ht => forceTransFixed_nonneg hc hnonneg hδ0 hδ ht hε)
  have hmono : ∀ ε η, 0 < ε → ε ≤ η → A η ≤ A ε := by
    intro ε η hε hεη
    have hη : 0 < η := lt_of_lt_of_le hε hεη
    rw [show A η = ∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal (forceTransFixed hc η t) ∂volume from ?_,
        show A ε = ∫⁻ t in Ioc 0 δ,
          ENNReal.ofReal (forceTransFixed hc ε t) ∂volume from ?_]
    · apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ENNReal.ofReal_le_ofReal
        (forceTransFixed_antitone hc hnonneg hδ0 hδ ht hε hεη)
    · exact force_ofReal_integral_eq_lintegral
        (forceTransFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
        (fun t ht => forceTransFixed_nonneg hc hnonneg hδ0 hδ ht hε)
    · exact force_ofReal_integral_eq_lintegral
        (forceTransFixed_integrableOn hc hconvex hnonneg hδ0 hδ hη)
        (fun t ht => forceTransFixed_nonneg hc hnonneg hδ0 hδ ht hη)
  simpa [A, L] using forceTendsto_of_antitone_seq A L hbound hmono hseq

private lemma force_setIntegral_Ioc_eq_Ioc_add_Ioc {x y : ℝ} {g : ℝ → ℝ}
    (hx : 0 < x) (hxy : x < y) (hg : IntegrableOn g (Ioc 0 y) volume) :
    (∫ t in Ioc 0 y, g t ∂volume) =
      (∫ t in Ioc 0 x, g t ∂volume) + (∫ t in Ioc x y, g t ∂volume) := by
  have hsets : Ioc 0 x ∪ Ioc x y = Ioc 0 y := Ioc_union_Ioc_eq_Ioc hx.le hxy.le
  rw [← hsets]
  apply MeasureTheory.setIntegral_union
  · refine Set.disjoint_left.2 ?_
    intro t ht₁ ht₂
    exact (not_lt_of_ge ht₁.2) ht₂.1
  · exact measurableSet_Ioc
  · apply hg.mono_set
    intro t ht
    exact ⟨ht.1, (lt_of_le_of_lt ht.2 hxy).le⟩
  · apply hg.mono_set
    rintro t ⟨hxt, hty⟩
    exact ⟨lt_trans hx hxt, hty⟩

private lemma forceProfileAction_nonneg {f : ℝ → ℝ} {δ : ℝ} :
    0 ≤ cuspProfileAction f δ := by
  unfold cuspProfileAction
  apply setIntegral_nonneg measurableSet_Icc
  intro t ht
  exact Real.sqrt_nonneg _

private lemma forceLongTotal_eq_add {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) :
    forceLongTotal hc ε t = forceLongFixed hc ε t + forceLongThermal hc ε t := by
  simp only [forceLongTotal, forceLongFixed, forceLongThermal]
  ring

private lemma forceTransTotal_eq_add {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (ε t : ℝ) :
    forceTransTotal hc ε t = forceTransFixed hc ε t + forceTransThermal hc ε t := by
  simp only [forceTransTotal, forceTransFixed, forceTransThermal]
  ring

private lemma forceLongTotal_integral_eq_add {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) :
    (∫ t in Ioc 0 δ, forceLongTotal hc ε t ∂volume) =
      (∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume) +
        (∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume) := by
  rw [show forceLongTotal hc ε = fun t => forceLongFixed hc ε t + forceLongThermal hc ε t from
    funext (forceLongTotal_eq_add hc ε)]
  exact integral_add
    (forceLongFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
    (forceLongThermal_integrableOn hc hconvex hnonneg hε)

private lemma forceTransTotal_integral_eq_add {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) :
    (∫ t in Ioc 0 δ, forceTransTotal hc ε t ∂volume) =
      (∫ t in Ioc 0 δ, forceTransFixed hc ε t ∂volume) +
        (∫ t in Ioc 0 δ, forceTransThermal hc ε t ∂volume) := by
  rw [show forceTransTotal hc ε = fun t => forceTransFixed hc ε t + forceTransThermal hc ε t from
    funext (forceTransTotal_eq_add hc ε)]
  exact integral_add
    (forceTransFixed_integrableOn hc hconvex hnonneg hδ0 hδ hε)
    (forceTransThermal_integrableOn hc hconvex hnonneg hδ0 hδ hε)

private lemma forceLongThermal_annulus_bound {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y ε : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) (hε : 0 < ε) :
    (∫ t in Ioc x y, forceLongThermal hc ε t ∂volume) ≤
      (hc.C_R * (y - x) / f x) * ε ^ hc.b := by
  have hfx := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos ⟨hx, lt_trans hxy hy⟩
  have hN : 0 ≤ hc.C_R * ε ^ hc.b :=
    mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)
  have hbound : ∀ t ∈ Ioc x y,
      0 ≤ forceLongThermal hc ε t ∧
        forceLongThermal hc ε t ≤ hc.C_R * ε ^ hc.b / f x := by
    intro t ht
    have hft : f x ≤ f t := forceProfile_mono f hconvex hnonneg hzero hx ht.1
    have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
    have hdenx : 0 < f x := hfx
    have hdenle : f x ≤ ε + f t := le_trans hft (le_add_of_nonneg_left hε.le)
    constructor
    · exact div_nonneg hN hden.le
    · rw [forceLongThermal]
      exact (div_le_div_iff₀ hden hdenx).2
        (mul_le_mul_of_nonneg_left hdenle hN)
  have hInt := forceLongThermal_integrableOn (δ := y) hc hconvex hnonneg hε
  have hsub : Ioc x y ⊆ Ioc 0 y := by
    rintro t ⟨hxt, hty⟩
    exact ⟨lt_trans hx hxt, hty⟩
  have hIntAnn := hInt.mono_set hsub
  have hConst : IntegrableOn (fun _ : ℝ => hc.C_R * ε ^ hc.b / f x)
      (Ioc x y) volume := integrableOn_const (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
  have hmono : (∫ t in Ioc x y, forceLongThermal hc ε t ∂volume) ≤
      ∫ _ in Ioc x y, hc.C_R * ε ^ hc.b / f x ∂volume := by
    apply integral_mono_ae hIntAnn hConst
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hbound t ht).2
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
  have hvol : volume.real (Ioc x y) = y - x := Real.volume_real_Ioc_of_le hxy.le
  rw [hvol] at hmono
  convert hmono using 1
  ring

private lemma forceLongThermal_annulus_tendsto {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) :
    Tendsto (fun ε => ENNReal.ofReal
      (∫ t in Ioc x y, forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun ε : ℝ => ε ^ hc.b) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun ε : ℝ => ε ^ hc.b) 0 :=
      Real.continuousAt_rpow_const 0 hc.b (Or.inr hc.b_pos.le)
    simpa [Real.zero_rpow hc.b_pos.ne'] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  let B : ℝ → ℝ := fun ε => (hc.C_R * (y - x) / (f x)) * ε ^ hc.b
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using (tendsto_const_nhds.mul hpow)
  have hE : Tendsto (fun ε => ∫ t in Ioc x y, forceLongThermal hc ε t ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply setIntegral_nonneg measurableSet_Ioc
      intro t ht
      have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
      exact div_nonneg
        (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hden.le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact forceLongThermal_annulus_bound hc hconvex hnonneg hzero hsharp hx hxy hy hε
    · exact hB
  change Tendsto (ENNReal.ofReal ∘ fun ε =>
    ∫ t in Ioc x y, forceLongThermal hc ε t ∂volume) (𝓝[>] 0) (𝓝 0)
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE

private lemma forceLongThermal_limsup_eq_of_lt {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) :
    limsup (fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 y, forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) =
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 x, forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) := by
  let E : ℝ → ENNReal := fun ε => ENNReal.ofReal
    (∫ t in Ioc x y, forceLongThermal hc ε t ∂volume)
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) := by
    exact forceLongThermal_annulus_tendsto hc hconvex hnonneg hzero hsharp hx hxy hy
  have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ t in Ioc 0 y, forceLongThermal hc ε t ∂volume) =
        ENNReal.ofReal (∫ t in Ioc 0 x, forceLongThermal hc ε t ∂volume) + E ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [force_setIntegral_Ioc_eq_Ioc_add_Ioc hx hxy
      (forceLongThermal_integrableOn (δ := y) hc hconvex hnonneg hε)]
    rw [ENNReal.ofReal_add]
    · exact setIntegral_nonneg measurableSet_Ioc (by
        intro t ht
        have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
        exact div_nonneg
          (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hden.le)
    · exact setIntegral_nonneg measurableSet_Ioc (by
        intro t ht
        have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
        exact div_nonneg
          (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hden.le)
  have hsum' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ t in Ioc 0 x, forceLongThermal hc ε t ∂volume) + E ε =
        ENNReal.ofReal (∫ t in Ioc 0 y, forceLongThermal hc ε t ∂volume) :=
    hsum.mono fun ε hε => hε.symm
  exact (Filter.limsup_congr hsum').symm.trans
    (ENNReal.limsup_add_of_right_tendsto_zero hE
      (fun ε => ENNReal.ofReal (∫ t in Ioc 0 x, forceLongThermal hc ε t ∂volume)))

private lemma forceLongThermal_limsup_endpoint {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ₁ δ' : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁)
    (hδ' : δ' ∈ Ioo 0 hc.a₁) :
    limsup (fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) =
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ₁, forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) := by
  rcases lt_trichotomy δ' δ₁ with hlt | heq | hgt
  · exact (forceLongThermal_limsup_eq_of_lt hc hconvex hnonneg hzero hsharp
      hδ'.1 hlt hδ₁a).symm
  · subst δ'
    rfl
  · exact forceLongThermal_limsup_eq_of_lt hc hconvex hnonneg hzero hsharp
      hδ₁ hgt hδ'.2

private lemma forceLongThermal_integral_factor {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ ε : ℝ} :
    (∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume) =
      hc.C_R * ε ^ hc.b *
        (∫ t in Ioc 0 δ, 1 / (ε + f t) ∂volume) := by
  have hpoint : ∀ t ∈ Ioc 0 δ,
      forceLongThermal hc ε t = hc.C_R * ε ^ hc.b * (1 / (ε + f t)) := by
    intro t ht
    simp [forceLongThermal, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioc hpoint, integral_const_mul]

private lemma forceLongThermal_integral_cast_factor {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ ε : ℝ} :
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume) =
      ENNReal.ofReal (hc.C_R * ε ^ hc.b *
        (∫ t in Ioc 0 δ, 1 / (ε + f t) ∂volume)) := by
  rw [forceLongThermal_integral_factor hc]

private lemma forceTransThermal_annulus_bound {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y ε : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) (hε : 0 < ε) :
    (∫ t in Ioc x y, forceTransThermal hc ε t ∂volume) ≤
      ((y - x) / (Real.sqrt (f x) * hc.k x)) * ε := by
  have hfx := forceProfile_positive f hconvex hzero hsharp hc.a₁_pos ⟨hx, lt_trans hxy hy⟩
  have hkx := hc.k_pos x ⟨hx, lt_trans hxy hy⟩
  have hden0 : 0 < Real.sqrt (f x) * hc.k x :=
    mul_pos (Real.sqrt_pos.mpr hfx) hkx
  have hbound : ∀ t ∈ Ioc x y,
      0 ≤ forceTransThermal hc ε t ∧
        forceTransThermal hc ε t ≤ ε / (Real.sqrt (f x) * hc.k x) := by
    intro t ht
    have hft : f x ≤ f t := forceProfile_mono f hconvex hnonneg hzero hx ht.1
    have hxIco : x ∈ Ico 0 hc.a₁ := ⟨hx.le, lt_trans hxy hy⟩
    have htIco : t ∈ Ico 0 hc.a₁ :=
      ⟨le_trans hx.le ht.1.le, lt_of_le_of_lt ht.2 hy⟩
    have hkt : hc.k x ≤ hc.k t := hc.k_monotone hxIco htIco ht.1.le
    have hrootle : Real.sqrt (f x) ≤ Real.sqrt (ε + f t) :=
      Real.sqrt_le_sqrt (by linarith [hε, hft])
    have hkden : hc.k x ≤ ε + hc.k t := le_trans hkt (le_add_of_nonneg_left hε.le)
    have hdenle : Real.sqrt (f x) * hc.k x ≤
        Real.sqrt (ε + f t) * (ε + hc.k t) :=
      mul_le_mul hrootle hkden (le_of_lt hkx) (Real.sqrt_nonneg _)
    have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
      mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
        (add_pos_of_pos_of_nonneg hε (forceK_nonneg hc htIco le_rfl))
    constructor
    · exact div_nonneg hε.le hden.le
    · rw [forceTransThermal]
      exact (div_le_div_iff₀ hden hden0).2
        (mul_le_mul_of_nonneg_left hdenle hε.le)
  have hInt := forceTransThermal_integrableOn (δ := y) hc hconvex hnonneg
    (lt_trans hx hxy) hy hε
  have hsub : Ioc x y ⊆ Ioc 0 y := by
    rintro t ⟨hxt, hty⟩
    exact ⟨lt_trans hx hxt, hty⟩
  have hIntAnn := hInt.mono_set hsub
  have hConst : IntegrableOn (fun _ : ℝ => ε / (Real.sqrt (f x) * hc.k x))
      (Ioc x y) volume := integrableOn_const (by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top)
  have hmono : (∫ t in Ioc x y, forceTransThermal hc ε t ∂volume) ≤
      ∫ _ in Ioc x y, ε / (Real.sqrt (f x) * hc.k x) ∂volume := by
    apply integral_mono_ae hIntAnn hConst
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hbound t ht).2
  rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hmono
  rw [Real.volume_real_Ioc_of_le hxy.le] at hmono
  convert hmono using 1
  ring

private lemma forceTransThermal_annulus_tendsto {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) :
    Tendsto (fun ε => ENNReal.ofReal
      (∫ t in Ioc x y, forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) (𝓝 0) := by
  have hB : Tendsto (fun ε : ℝ => ((y - x) / (Real.sqrt (f x) * hc.k x)) * ε)
      (𝓝[>] 0) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => (y - x) / (Real.sqrt (f x) * hc.k x))
        (𝓝[>] 0) (𝓝 ((y - x) / (Real.sqrt (f x) * hc.k x))) := tendsto_const_nhds
    simpa using hconst.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hE : Tendsto (fun ε => ∫ t in Ioc x y, forceTransThermal hc ε t ∂volume)
      (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      apply setIntegral_nonneg measurableSet_Ioc
      intro t ht
      have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) := by
        have hIco : t ∈ Ico 0 hc.a₁ :=
          ⟨(lt_trans hx ht.1).le, lt_of_le_of_lt ht.2 hy⟩
        exact mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
          (add_pos_of_pos_of_nonneg hε (forceK_nonneg hc hIco le_rfl))
      exact div_nonneg hε.le hden.le
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact forceTransThermal_annulus_bound hc hconvex hnonneg hzero hsharp hx hxy hy hε
    · exact hB
  change Tendsto (ENNReal.ofReal ∘ fun ε =>
    ∫ t in Ioc x y, forceTransThermal hc ε t ∂volume) (𝓝[>] 0) (𝓝 0)
  simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hE

private lemma forceTransThermal_limsup_eq_of_lt {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < hc.a₁) :
    limsup (fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 y, forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) =
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 x, forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) := by
  let E : ℝ → ENNReal := fun ε => ENNReal.ofReal
    (∫ t in Ioc x y, forceTransThermal hc ε t ∂volume)
  have hE : Tendsto E (𝓝[>] 0) (𝓝 0) :=
    forceTransThermal_annulus_tendsto hc hconvex hnonneg hzero hsharp hx hxy hy
  have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ t in Ioc 0 y, forceTransThermal hc ε t ∂volume) =
        ENNReal.ofReal (∫ t in Ioc 0 x, forceTransThermal hc ε t ∂volume) + E ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [force_setIntegral_Ioc_eq_Ioc_add_Ioc hx hxy
      (forceTransThermal_integrableOn (δ := y) hc hconvex hnonneg
        (lt_trans hx hxy) hy hε)]
    rw [ENNReal.ofReal_add]
    · exact setIntegral_nonneg measurableSet_Ioc (by
        intro t ht
        have hIco : t ∈ Ico 0 hc.a₁ :=
          ⟨ht.1.le, lt_of_le_of_lt ht.2 (lt_trans hxy hy)⟩
        have hden := mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
          (add_pos_of_pos_of_nonneg hε (forceK_nonneg hc hIco le_rfl))
        exact div_nonneg hε.le hden.le)
    · exact setIntegral_nonneg measurableSet_Ioc (by
        intro t ht
        have hIco : t ∈ Ico 0 hc.a₁ :=
          ⟨(lt_trans hx ht.1).le, lt_of_le_of_lt ht.2 hy⟩
        have hden := mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
          (add_pos_of_pos_of_nonneg hε (forceK_nonneg hc hIco le_rfl))
        exact div_nonneg hε.le hden.le)
  have hsum' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (∫ t in Ioc 0 x, forceTransThermal hc ε t ∂volume) + E ε =
        ENNReal.ofReal (∫ t in Ioc 0 y, forceTransThermal hc ε t ∂volume) :=
    hsum.mono fun ε hε => hε.symm
  exact (Filter.limsup_congr hsum').symm.trans
    (ENNReal.limsup_add_of_right_tendsto_zero hE
      (fun ε => ENNReal.ofReal (∫ t in Ioc 0 x, forceTransThermal hc ε t ∂volume)))

private lemma forceTransThermal_limsup_endpoint {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    {δ₁ δ' : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁)
    (hδ' : δ' ∈ Ioo 0 hc.a₁) :
    limsup (fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) =
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ₁, forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) := by
  rcases lt_trichotomy δ' δ₁ with hlt | heq | hgt
  · exact (forceTransThermal_limsup_eq_of_lt hc hconvex hnonneg hzero hsharp
      hδ'.1 hlt hδ₁a).symm
  · subst δ'
    rfl
  · exact forceTransThermal_limsup_eq_of_lt hc hconvex hnonneg hzero hsharp
      hδ₁ hgt hδ'.2

private lemma forceTransThermal_integral_factor {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ ε : ℝ} :
    (∫ t in Ioc 0 δ, forceTransThermal hc ε t ∂volume) =
      ε * (∫ t in Ioc 0 δ,
        1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume) := by
  have hpoint : ∀ t ∈ Ioc 0 δ,
      forceTransThermal hc ε t = ε *
        (1 / (Real.sqrt (ε + f t) * (ε + hc.k t))) := by
    intro t ht
    simp [forceTransThermal, div_eq_mul_inv]
  rw [setIntegral_congr_fun measurableSet_Ioc hpoint, integral_const_mul]

private lemma forceTransThermal_integral_cast_factor {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) {δ ε : ℝ} :
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransThermal hc ε t ∂volume) =
      ENNReal.ofReal (ε * (∫ t in Ioc 0 δ,
        1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) := by
  rw [forceTransThermal_integral_factor hc]

private lemma forceLongTotal_cast_split {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) :
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongTotal hc ε t ∂volume) =
      ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume) +
        ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume) := by
  have hfix : 0 ≤ ∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      forceLongFixed_nonneg hc hnonneg hδ0 hδ ht hε)
  have hthermal : 0 ≤ ∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => by
      have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
      exact div_nonneg
        (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hden.le)
  rw [forceLongTotal_integral_eq_add hc hconvex hnonneg hδ0 hδ hε,
    ENNReal.ofReal_add hfix hthermal]

private lemma forceTransTotal_cast_split {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) :
    ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransTotal hc ε t ∂volume) =
      ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransFixed hc ε t ∂volume) +
        ENNReal.ofReal (∫ t in Ioc 0 δ, forceTransThermal hc ε t ∂volume) := by
  have hfix : 0 ≤ ∫ t in Ioc 0 δ, forceTransFixed hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      forceTransFixed_nonneg hc hnonneg hδ0 hδ ht hε)
  have hthermal : 0 ≤ ∫ t in Ioc 0 δ, forceTransThermal hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => by
      obtain ⟨_, _, _, _, hbounds⟩ := forceControl_interval_bounds hc hδ0 hδ
      rcases hbounds t ht with ⟨_, _, _, _, hk0, _⟩
      have hden : 0 < Real.sqrt (ε + f t) * (ε + hc.k t) :=
        mul_pos (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hε (hnonneg t)))
          (add_pos_of_pos_of_nonneg hε hk0)
      exact div_nonneg hε.le hden.le)
  rw [forceTransTotal_integral_eq_add hc hconvex hnonneg hδ0 hδ hε,
    ENNReal.ofReal_add hfix hthermal]

private lemma force_limsup_const_mul {ι : Type*} {F : Filter ι} [NeBot F]
    (c : ENNReal) (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (u : ι → ENNReal) :
    limsup ((fun _ : ι => c) * u) F = c * limsup u F := by
  have hconst0 : limsup (fun _ : ι => c) F ≠ 0 := by simpa using hc0
  have hconstTop : limsup (fun _ : ι => c) F ≠ ⊤ := by simpa using hctop
  have hupper : limsup ((fun _ : ι => c) * u) F ≤ c * limsup u F := by
    calc
      limsup ((fun _ : ι => c) * u) F ≤ limsup (fun _ : ι => c) F * limsup u F :=
        ENNReal.limsup_mul_le' (u := fun _ : ι => c) (v := u)
          (Or.inl hconst0) (Or.inl hconstTop)
      _ = c * limsup u F := by rw [Filter.limsup_const]
  let d : ENNReal := c⁻¹
  have hd0 : d ≠ 0 := by
    simpa [d] using (ENNReal.inv_ne_zero.mpr hctop)
  have hdTop : d ≠ ⊤ := by
    simpa [d] using (ENNReal.inv_ne_top.mpr hc0)
  have hdconst0 : limsup (fun _ : ι => d) F ≠ 0 := by simpa using hd0
  have hdconstTop : limsup (fun _ : ι => d) F ≠ ⊤ := by simpa using hdTop
  have hpoint : ∀ x, u x = d * (c * u x) := by
    intro x
    calc
      u x = 1 * u x := by simp
      _ = (d * c) * u x := by rw [ENNReal.inv_mul_cancel hc0 hctop]
      _ = d * (c * u x) := by simp [mul_assoc]
  have hrev0 : limsup ((fun _ : ι => d) * (fun x => c * u x)) F ≤
      d * limsup (fun x => c * u x) F := by
    calc
      limsup ((fun _ : ι => d) * (fun x => c * u x)) F ≤
          limsup (fun _ : ι => d) F * limsup (fun x => c * u x) F :=
        ENNReal.limsup_mul_le' (u := fun _ : ι => d) (v := fun x => c * u x)
          (Or.inl hdconst0) (Or.inl hdconstTop)
      _ = d * limsup (fun x => c * u x) F := by rw [Filter.limsup_const]
  have hrev : limsup u F ≤ d * limsup (fun x => c * u x) F := by
    calc
      limsup u F = limsup ((fun _ : ι => d) * (fun x => c * u x)) F :=
        Filter.limsup_congr (Eventually.of_forall hpoint)
      _ ≤ d * limsup (fun x => c * u x) F := hrev0
  apply le_antisymm hupper
  calc
    c * limsup u F ≤ c * (d * limsup (fun x => c * u x) F) := by gcongr
    _ = limsup (fun x => c * u x) F := by
      have hcd : c * d = 1 := by
        dsimp [d]
        simpa [mul_comm] using ENNReal.inv_mul_cancel hc0 hctop
      rw [← mul_assoc, hcd, one_mul]

private lemma forceLongTotal_cast_scaled {a₀ : ℝ} {f D : ℝ → ℝ}
    (hc : CuspForceControls a₀ f D) (hconvex : ConvexOn ℝ Set.univ f)
    (hnonneg : ∀ t, 0 ≤ f t) {δ ε r : ℝ} (hδ0 : 0 < δ) (hδ : δ < hc.a₁)
    (hε : 0 < ε) (hr : 0 ≤ r) :
    ENNReal.ofReal (r * ∫ t in Ioc 0 δ, forceLongTotal hc ε t ∂volume) =
      ENNReal.ofReal r *
        (ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume) +
          ENNReal.ofReal (∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume)) := by
  have hfix : 0 ≤ ∫ t in Ioc 0 δ, forceLongFixed hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht =>
      forceLongFixed_nonneg hc hnonneg hδ0 hδ ht hε)
  have hthermal : 0 ≤ ∫ t in Ioc 0 δ, forceLongThermal hc ε t ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun t ht => by
      have hden : 0 < ε + f t := add_pos_of_pos_of_nonneg hε (hnonneg t)
      exact div_nonneg
        (mul_nonneg hc.C_R_nonneg (Real.rpow_nonneg hε.le hc.b)) hden.le)
  have htotal : 0 ≤ ∫ t in Ioc 0 δ, forceLongTotal hc ε t ∂volume := by
    rw [forceLongTotal_integral_eq_add hc hconvex hnonneg hδ0 hδ hε]
    exact add_nonneg hfix hthermal
  rw [ENNReal.ofReal_mul hr,
    forceLongTotal_cast_split hc hconvex hnonneg hδ0 hδ hε]

/-- The split limsup step in the proof of Lemma (sh:lem:force-split): the two force limsups split
into fixed extended integrals and endpoint-independent thermal limsups. -/
theorem cuspForceSplitLimsup {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t)
    (hzero : f 0 = 0)
    (hsharp : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    {δ₁ δ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁)
    (_hδ : δ ∈ Ioo 0 hc.a₁) :
    let ellL : ENNReal := limsup (fun ε => ENNReal.ofReal
      (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)) (𝓝[>] 0)
    let ellT : ENNReal := limsup (fun ε => ENNReal.ofReal
      (ε * ∫ t in Ioc 0 δ₁,
        1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0)
    (∀ δ' ∈ Ioo 0 hc.a₁,
      limsup (fun ε => ENNReal.ofReal
        (f δ' / cuspProfileAction f δ' *
          ∫ t in Ioc 0 δ',
            (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume))
        (𝓝[>] 0) =
      ENNReal.ofReal (f δ' / cuspProfileAction f δ') *
        ((∫⁻ t in Ioc 0 δ', ENNReal.ofReal
          ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume) + ellL)) ∧
    (∀ δ' ∈ Ioo 0 hc.a₁,
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ',
          (ε + hc.J t ^ 2) /
            (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) =
      (∫⁻ t in Ioc 0 δ', ENNReal.ofReal
        (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume) + ellT) := by
  dsimp only
  constructor
  · intro δ' hδ'
    let A : ℝ → ENNReal := fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceLongFixed hc ε t ∂volume)
    let B : ℝ → ENNReal := fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceLongThermal hc ε t ∂volume)
    let I : ENNReal := ∫⁻ t in Ioc 0 δ', ENNReal.ofReal
      ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume
    let r : ℝ := f δ' / cuspProfileAction f δ'
    let c : ENNReal := ENNReal.ofReal r
    have hδ'0 : 0 < δ' := hδ'.1
    have hδ'a : δ' < hc.a₁ := hδ'.2
    have hr : 0 ≤ r := by
      dsimp [r]
      exact div_nonneg (forceProfile_positive f hconvex hzero hsharp hc.a₁_pos hδ').le
        (forceProfileAction_nonneg (f := f) (δ := δ'))
    have hA : Tendsto A (𝓝[>] 0) (𝓝 I) := by
      simpa [A, I] using forceLongFixed_integral_tendsto hc hconvex hnonneg
        hzero hsharp hδ'0 hδ'a
    have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (r * ∫ t in Ioc 0 δ', forceLongTotal hc ε t ∂volume) =
          c * (A ε + B ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [A, B, c, r] using
        forceLongTotal_cast_scaled hc hconvex hnonneg hδ'0 hδ'a hε hr
    have hthermal : limsup B (𝓝[>] 0) =
        limsup (fun ε => ENNReal.ofReal
          (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)) (𝓝[>] 0) := by
      calc
        limsup B (𝓝[>] 0) = limsup (fun ε => ENNReal.ofReal
            (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ', 1 / (ε + f t) ∂volume)) (𝓝[>] 0) :=
          Filter.limsup_congr (Eventually.of_forall fun ε => by
            simp [B, forceLongThermal_integral_cast_factor])
        _ = limsup (fun ε => ENNReal.ofReal
            (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)) (𝓝[>] 0) :=
          calc
            _ = limsup (fun ε => ENNReal.ofReal
                (∫ t in Ioc 0 δ', forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) :=
              (Filter.limsup_congr (Eventually.of_forall fun ε =>
                forceLongThermal_integral_cast_factor hc)).symm
            _ = limsup (fun ε => ENNReal.ofReal
                (∫ t in Ioc 0 δ₁, forceLongThermal hc ε t ∂volume)) (𝓝[>] 0) :=
              forceLongThermal_limsup_endpoint hc hconvex hnonneg hzero hsharp
                hδ₁ hδ₁a hδ'
            _ = limsup (fun ε => ENNReal.ofReal
                (hc.C_R * ε ^ hc.b *
                  ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)) (𝓝[>] 0) :=
              Filter.limsup_congr (Eventually.of_forall fun ε =>
                forceLongThermal_integral_cast_factor hc)
    have hcTop : c ≠ ⊤ := by simp [c]
    by_cases hc0 : c = 0
    · have hzeroEventually : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ENNReal.ofReal (r * ∫ t in Ioc 0 δ', forceLongTotal hc ε t ∂volume) = 0 :=
        hsum.mono fun ε hε => by simpa [hc0] using hε
      calc
        limsup (fun ε => ENNReal.ofReal
          (f δ' / cuspProfileAction f δ' *
            ∫ t in Ioc 0 δ',
              (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume))
            (𝓝[>] 0) = 0 := by
              apply (Filter.limsup_congr hzeroEventually).trans
              simp
        _ = ENNReal.ofReal r * (I +
            limsup (fun ε => ENNReal.ofReal
              (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume))
              (𝓝[>] 0)) := by simp [c, hc0]
    · have hscaled : limsup (fun ε => ENNReal.ofReal
          (r * ∫ t in Ioc 0 δ', forceLongTotal hc ε t ∂volume)) (𝓝[>] 0) =
          c * (I + limsup B (𝓝[>] 0)) := by
        calc
          _ = limsup (fun ε => c * (A ε + B ε)) (𝓝[>] 0) :=
            Filter.limsup_congr hsum
          _ = c * limsup (fun ε => A ε + B ε) (𝓝[>] 0) :=
            force_limsup_const_mul c hc0 hcTop (fun ε => A ε + B ε)
          _ = c * (I + limsup B (𝓝[>] 0)) := by
            rw [forceLimsup_add_of_tendsto_left A B I hA]
      calc
        limsup (fun ε => ENNReal.ofReal
          (f δ' / cuspProfileAction f δ' *
            ∫ t in Ioc 0 δ',
              (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume))
            (𝓝[>] 0) = c * (I + limsup B (𝓝[>] 0)) := by
              exact hscaled
        _ = ENNReal.ofReal r *
            (I + limsup (fun ε => ENNReal.ofReal
              (hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume))
              (𝓝[>] 0)) := by rw [hthermal]
  · intro δ' hδ'
    let A : ℝ → ENNReal := fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceTransFixed hc ε t ∂volume)
    let B : ℝ → ENNReal := fun ε => ENNReal.ofReal
      (∫ t in Ioc 0 δ', forceTransThermal hc ε t ∂volume)
    let I : ENNReal := ∫⁻ t in Ioc 0 δ', ENNReal.ofReal
      (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume
    have hδ'0 : 0 < δ' := hδ'.1
    have hδ'a : δ' < hc.a₁ := hδ'.2
    have hA : Tendsto A (𝓝[>] 0) (𝓝 I) := by
      simpa [A, I] using forceTransFixed_integral_tendsto hc hconvex hnonneg
        hzero hsharp hδ'0 hδ'a
    have hsum : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ENNReal.ofReal (∫ t in Ioc 0 δ', forceTransTotal hc ε t ∂volume) = A ε + B ε := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      simpa [A, B] using forceTransTotal_cast_split hc hconvex hnonneg hδ'0 hδ'a hε
    have hthermal : limsup B (𝓝[>] 0) =
        limsup (fun ε => ENNReal.ofReal
          (ε * ∫ t in Ioc 0 δ₁,
            1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) := by
      calc
        limsup B (𝓝[>] 0) = limsup (fun ε => ENNReal.ofReal
            (ε * ∫ t in Ioc 0 δ',
              1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) :=
          Filter.limsup_congr (Eventually.of_forall fun ε => by
            simp [B, forceTransThermal_integral_cast_factor])
        _ = limsup (fun ε => ENNReal.ofReal
            (ε * ∫ t in Ioc 0 δ₁,
              1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) :=
          calc
            _ = limsup (fun ε => ENNReal.ofReal
                (∫ t in Ioc 0 δ', forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) :=
              (Filter.limsup_congr (Eventually.of_forall fun ε =>
                forceTransThermal_integral_cast_factor hc)).symm
            _ = limsup (fun ε => ENNReal.ofReal
                (∫ t in Ioc 0 δ₁, forceTransThermal hc ε t ∂volume)) (𝓝[>] 0) :=
              forceTransThermal_limsup_endpoint hc hconvex hnonneg hzero hsharp
                hδ₁ hδ₁a hδ'
            _ = limsup (fun ε => ENNReal.ofReal
                (ε * ∫ t in Ioc 0 δ₁,
                  1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) :=
              Filter.limsup_congr (Eventually.of_forall fun ε =>
                forceTransThermal_integral_cast_factor hc)
    calc
      limsup (fun ε => ENNReal.ofReal
        (∫ t in Ioc 0 δ',
          (ε + hc.J t ^ 2) /
            (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) =
          I + limsup B (𝓝[>] 0) := by
            calc
              _ = limsup (fun ε => A ε + B ε) (𝓝[>] 0) := Filter.limsup_congr hsum
              _ = I + limsup B (𝓝[>] 0) := forceLimsup_add_of_tendsto_left A B I hA
      _ = I + limsup (fun ε => ENNReal.ofReal
          (ε * ∫ t in Ioc 0 δ₁,
            1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)) (𝓝[>] 0) := by
          rw [hthermal]

end GKEK.Internal.Cusp
