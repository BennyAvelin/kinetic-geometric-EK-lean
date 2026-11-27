/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Openness of the cusp tube

The tube is open under the continuity assumptions on its defining data, as used in the weak
comparison argument.
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Cusp

/-- The weak comparison step in the proof of Proposition (sh:prop:branches): the cusp tube is open
when its transverse domain is open and its defining functions have the stated continuity. -/
theorem cuspTubeIsOpen {d : ℕ} {Y : Set (EuclideanSpace ℝ (Fin (d - 1)))}
    {Q : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) → ℝ}
    {f k Ebar : ℝ → ℝ} {ε θ K δ : ℝ} (hY : IsOpen Y)
    (hQ : Continuous (fun z : _ × _ => Q z.1 z.2)) (hf : Continuous f)
    (hk : ContinuousOn k (Ioo 0 δ)) (hE : ContinuousOn Ebar (Ioo 0 δ)) :
    IsOpen (cuspTube (d := d) Y Q f k Ebar ε θ K δ) := by
  let q₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.1).1
  let q₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.1).2
  let p₁ : Chart (d - 1) × Chart (d - 1) → ℝ := fun z => (WithLp.ofLp z.2).1
  let p₂ : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun z => (WithLp.ofLp z.2).2
  have hq₁cont : Continuous q₁ := by fun_prop
  have hq₂cont : Continuous q₂ := by fun_prop
  have hp₁cont : Continuous p₁ := by fun_prop
  have hp₂cont : Continuous p₂ := by fun_prop
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change 0 < q₁ z ∧ q₁ z < δ ∧ 0 < p₁ z ∧
    |p₁ z ^ 2 / 2 - f (q₁ z) - Ebar (q₁ z)| < θ * (ε + f (q₁ z)) ∧
      q₂ z ∈ Y ∧ Q (q₂ z) (p₂ z) < K * (ε + k (q₁ z)) at hz
  rcases hz with ⟨hq₁pos, hq₁δ, hp₁pos, hwidth, hq₂Y, htrans⟩
  have hq₁ : q₁ z ∈ Ioo 0 δ := ⟨hq₁pos, hq₁δ⟩
  have hq₁At : ContinuousAt q₁ z := hq₁cont.continuousAt
  have hp₁At : ContinuousAt p₁ z := hp₁cont.continuousAt
  have hq₂At : ContinuousAt q₂ z := hq₂cont.continuousAt
  have hp₂At : ContinuousAt p₂ z := hp₂cont.continuousAt
  have hslab : ∀ᶠ w in 𝓝 z, q₁ w ∈ Ioo 0 δ :=
    hq₁At.eventually_mem (isOpen_Ioo.mem_nhds hq₁)
  have hp₁posEvent : ∀ᶠ w in 𝓝 z, 0 < p₁ w :=
    continuousAt_const.eventually_lt hp₁At hp₁pos
  have hfAt : ContinuousAt (fun w => f (q₁ w)) z := hf.continuousAt.comp hq₁At
  have hEAt : ContinuousAt (fun w => Ebar (q₁ w)) z :=
    (hE.continuousAt (isOpen_Ioo.mem_nhds hq₁)).comp hq₁At
  have hwidthLeftAt :
      ContinuousAt (fun w => |p₁ w ^ 2 / 2 - f (q₁ w) - Ebar (q₁ w)|) z := by
    exact (((hp₁At.pow 2).div_const 2).sub hfAt).sub hEAt |>.abs
  have hwidthRightAt :
      ContinuousAt (fun w => θ * (ε + f (q₁ w))) z :=
    (continuousAt_const.add hfAt).const_mul θ
  have hwidthEvent : ∀ᶠ w in 𝓝 z,
      |p₁ w ^ 2 / 2 - f (q₁ w) - Ebar (q₁ w)| < θ * (ε + f (q₁ w)) :=
    hwidthLeftAt.eventually_lt hwidthRightAt hwidth
  have hq₂Event : ∀ᶠ w in 𝓝 z, q₂ w ∈ Y :=
    hq₂At.eventually_mem (hY.mem_nhds hq₂Y)
  have hkAt : ContinuousAt (fun w => k (q₁ w)) z :=
    (hk.continuousAt (isOpen_Ioo.mem_nhds hq₁)).comp hq₁At
  have hQAt : ContinuousAt (fun w => Q (q₂ w) (p₂ w)) z :=
    hQ.continuousAt.comp (hq₂At.prodMk hp₂At)
  have htransRightAt : ContinuousAt (fun w => K * (ε + k (q₁ w))) z :=
    (continuousAt_const.add hkAt).const_mul K
  have htransEvent : ∀ᶠ w in 𝓝 z,
      Q (q₂ w) (p₂ w) < K * (ε + k (q₁ w)) :=
    hQAt.eventually_lt htransRightAt htrans
  filter_upwards [hslab, hp₁posEvent, hwidthEvent, hq₂Event, htransEvent] with w hwslab hwp₁
    hwwidth hwq₂ hwtrans
  change 0 < q₁ w ∧ q₁ w < δ ∧ 0 < p₁ w ∧
    |p₁ w ^ 2 / 2 - f (q₁ w) - Ebar (q₁ w)| < θ * (ε + f (q₁ w)) ∧
      q₂ w ∈ Y ∧ Q (q₂ w) (p₂ w) < K * (ε + k (q₁ w))
  exact ⟨hwslab.1, hwslab.2, hwp₁, hwwidth, hwq₂, hwtrans⟩

end GKEK.Internal.Cusp
