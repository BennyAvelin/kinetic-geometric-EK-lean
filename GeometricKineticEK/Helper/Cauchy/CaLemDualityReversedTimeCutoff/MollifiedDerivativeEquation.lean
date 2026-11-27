/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.SpatialKernelEquation

/-! # The spatial equation for the cutoff-duality mollifications -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private noncomputable def dualityCutoffOpenExhaustion {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) : CompactExhaustion U := by
  letI instDualityCutoffLocallyCompactU : LocallyCompactSpace U := hU.locallyCompactSpace
  exact CompactExhaustion.choice U

private noncomputable def dualityCutoffOpenCompactSeq {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) (n : ℕ) : Set X :=
  ((↑) : U → X) '' dualityCutoffOpenExhaustion U hU n

private theorem dualityCutoffOpenCompactSeq_isCompact {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) (n : ℕ) :
    IsCompact (dualityCutoffOpenCompactSeq U hU n) := by
  exact (dualityCutoffOpenExhaustion U hU).isCompact n |>.image continuous_subtype_val

private theorem dualityCutoffOpenCompactSeq_subset {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) (n : ℕ) :
    dualityCutoffOpenCompactSeq U hU n ⊆ U := by
  rintro x ⟨⟨y, hy⟩, -, rfl⟩
  exact hy

private theorem dualityCutoffOpenCompactSeq_iUnion {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) :
    ⋃ n, dualityCutoffOpenCompactSeq U hU n = U := by
  ext x
  simp only [Set.mem_iUnion, dualityCutoffOpenCompactSeq, Set.mem_image]
  constructor
  · rintro ⟨n, y, hy, rfl⟩
    exact y.property
  · intro hx
    obtain ⟨n, hn⟩ := (dualityCutoffOpenExhaustion U hU).exists_mem ⟨x, hx⟩
    exact ⟨n, ⟨x, hx⟩, hn, rfl⟩

private theorem dualityCutoffExistsOpenCompactSeqSuperset {X : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ n, K ⊆ dualityCutoffOpenCompactSeq U hU n := by
  let K' : Set U := Subtype.val ⁻¹' K
  have himage : ((↑) '' K' : Set X) = K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hx, rfl⟩
      exact hx
    · intro hx
      exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff, himage]
    exact hK
  obtain ⟨n, hn⟩ := (dualityCutoffOpenExhaustion U hU).exists_superset_of_isCompact hK'
  refine ⟨n, ?_⟩
  intro x hx
  have hx' : (⟨x, hKU hx⟩ : U) ∈ K' := hx
  exact ⟨⟨x, hKU hx⟩, hn hx', rfl⟩

private theorem dualityCutoffAeMemLpOnCompactRectangle {d : ℕ}
    {I : Set ℝ} {D : Set (Phase d)} {w : ℝ × Phase d → ℝ}
    (Kt : Set ℝ) (Kx : Set (Phase d)) (hKt : IsCompact Kt) (hKx : IsCompact Kx)
    (hsub : Kt ×ˢ Kx ⊆ I ×ˢ D)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ᵐ t ∂(volume.restrict Kt),
      MemLp (fun x => w (t,x)) 2 (volume.restrict Kx) := by
  letI instDualityCutoffKtFinite : Fact (volume Kt < (∞ : ℝ≥0∞)) := ⟨hKt.measure_lt_top⟩
  letI instDualityCutoffKxFinite : Fact (volume Kx < (∞ : ℝ≥0∞)) := ⟨hKx.measure_lt_top⟩
  have hmem := hw (Kt ×ˢ Kx) (hKt.prod hKx) hsub
  have hprod : MemLp w 2 ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    rw [Measure.prod_restrict]
    exact hmem
  have hsquare : Integrable (fun z => w z ^ 2)
      ((volume.restrict Kt).prod (volume.restrict Kx)) := hprod.integrable_sq
  letI instDualityCutoffProdFinite : IsFiniteMeasure
      ((volume.restrict Kt).prod (volume.restrict Kx)) := inferInstance
  have h1 : Integrable w ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    exact (memLp_one_iff_integrable.mp (hprod.mono_exponent (by norm_num)))
  filter_upwards [h1.prod_right_ae, hsquare.prod_right_ae] with t ht hs
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2 hs

private theorem dualityCutoffAeLocallyMemLpOnTimeSlice {d : ℕ} {I : Set ℝ}
    {D : Set (Phase d)} {w : ℝ × Phase d → ℝ}
    (hI : IsOpen I) (hD : IsOpen D)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ᵐ t ∂(volume.restrict I),
      LocallyMemLpOn volume D (fun x => w (t,x)) := by
  have hAll : ∀ᵐ t ∂volume, ∀ m n,
      t ∈ dualityCutoffOpenCompactSeq I hI m →
        MemLp (fun x => w (t,x)) 2
          (volume.restrict (dualityCutoffOpenCompactSeq D hD n)) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro n
    let Kt := dualityCutoffOpenCompactSeq I hI m
    let Kx := dualityCutoffOpenCompactSeq D hD n
    have hKt := dualityCutoffOpenCompactSeq_isCompact I hI m
    have hKx := dualityCutoffOpenCompactSeq_isCompact D hD n
    have hsub : Kt ×ˢ Kx ⊆ I ×ˢ D := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      exact ⟨dualityCutoffOpenCompactSeq_subset I hI m ht,
        dualityCutoffOpenCompactSeq_subset D hD n hx⟩
    have hrect := dualityCutoffAeMemLpOnCompactRectangle Kt Kx hKt hKx hsub hw
    rw [ae_restrict_iff' hKt.measurableSet] at hrect
    exact hrect
  apply (ae_restrict_iff' hI.measurableSet).2
  filter_upwards [hAll] with t ht hti
  intro K hK hKD
  have hti' : t ∈ ⋃ m : ℕ, dualityCutoffOpenCompactSeq I hI m := by
    rw [dualityCutoffOpenCompactSeq_iUnion I hI]
    exact hti
  obtain ⟨m, htm⟩ := Set.mem_iUnion.mp hti'
  obtain ⟨n, hKn⟩ := dualityCutoffExistsOpenCompactSeqSuperset D hD K hK hKD
  exact (ht m n htm).mono_measure (Measure.restrict_mono_set (μ := volume) hKn)

private theorem dualityCutoffLocallyIntegrableOnOfLocallyMemLpOn {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (f : Phase d → ℝ)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem : MemLp f 2 (volume.restrict K) := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) :=
    IsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
  letI instDualityCutoffRestrictFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality): almost every time slice of
the mollified solution satisfies the spatial adjoint-kernel equation, including its commutator and
force terms. -/
theorem dualityCutoffMollifiedDerivativeEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (direction : KineticOperatorDirection)
    (u : ℝ → Phase d → ℝ) (R : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn volume (Ioo 0 T ×ˢ univ) (Function.uncurry u))
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {a : ℝ // 0 < a})
    (v D : ℝ × Phase d → ℝ)
    (hv : ∀ τ ∈ Ioo 0 T, ∀ x, v (τ, x) = phaseMollify φ δ (u τ) x)
    (hD : ∀ᵐ τ ∂volume.restrict (Ioo 0 T), ∀ x,
      D (τ, x) =
        (∫ y, u τ y * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) + R (τ, x)) :
    ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      LocallyMemLpOn volume univ (u τ) ∧ ∀ x,
        D (τ, x) =
          (if direction = .forward then generator U γ ε else adjOp U γ ε)
            (fun z => v (τ, z.2)) (0, x) +
          (R (τ, x) - commutator (Function.uncurry u) direction γ φ δ τ x) +
          (if direction = .forward then 1 else -1) *
            momentumDivergence
              (fun z => forceCommutator U φ δ (Function.uncurry u) τ z.2) (0, x) := by
  have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn
  have hSlices := dualityCutoffAeLocallyMemLpOnTimeSlice isOpen_Ioo isOpen_univ hu
  filter_upwards [hSlices, hD, ae_restrict_mem measurableSet_Ioo] with
    τ hτSlice hτD hτ
  have huLocInt : LocallyIntegrableOn (u τ) univ volume :=
    dualityCutoffLocallyIntegrableOnOfLocallyMemLpOn univ isOpen_univ (u τ) hτSlice
  have hKernel := localChainAdjointKernelEquation U γ ε hγ hε direction univ isOpen_univ
    hUloc φ hφ δ (u τ) huLocInt
  have hvSlice : (fun z : ℝ × Phase d => v (τ,z.2)) =
      (fun z => phaseMollify φ δ (u τ) z.2) := by
    funext z
    exact hv τ hτ z.2
  refine ⟨hτSlice, ?_⟩
  intro x
  have hKernelX := hKernel x (by simp [phaseδInterior])
  rw [← hvSlice] at hKernelX
  have hcomm :
      commutator (fun z : ℝ × Phase d => u τ z.2) direction γ φ δ 0 x =
        commutator (Function.uncurry u) direction γ φ δ τ x := by
    rfl
  have hforce :
      (fun z : ℝ × Phase d =>
        forceCommutator U φ δ (fun y => u τ y.2) 0 z.2) =
      (fun z => forceCommutator U φ δ (Function.uncurry u) τ z.2) := by
    funext z
    rfl
  rw [hcomm, hforce] at hKernelX
  calc
    D (τ,x) =
        (∫ y, u τ y * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) + R (τ,x) := hτD x
    _ =
        (if direction = .forward then generator U γ ε else adjOp U γ ε)
          (fun z => v (τ,z.2)) (0,x) +
        (R (τ,x) - commutator (Function.uncurry u) direction γ φ δ τ x) +
        (if direction = .forward then 1 else -1) *
          momentumDivergence
            (fun z => forceCommutator U φ δ (Function.uncurry u) τ z.2) (0,x) := by
      rw [hKernelX]
      cases direction <;> simp <;> ring

end GKEK.Internal.Cauchy

end
