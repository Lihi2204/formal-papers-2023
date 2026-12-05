module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalibor Volny, "Martingale approximation of
   non-stationary stochastic processes", arXiv:2311.03134, https://arxiv.org/abs/2311.03134,
   DOI: https://doi.org/10.1142/S0219493706001694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_03134/README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.Process.DownwardCondExp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence
import TauCeti.Probability.Martingale.Convergence

/-!
# Distribution-Invariant Function Spaces and Two-Sided Filtrations

This module sets up the canonical Banach-space framework and two-sided `ℤ`-indexed filtration
operators for Dalibor Volný, *Martingale approximation of non-stationary stochastic processes*
(`arXiv:2311.03134`, Section 1):

1. `DistInvariantSpace μ`: a Banach space of almost-everywhere equivalence classes of integrable
   real-valued random variables on a probability space `(Ω, mΩ, μ)`, continuously and injectively
   embedded into `MeasureTheory.Lp ℝ 1 μ`, whose norm depends only on the pushforward law and
   which is closed under conditional expectation (`DistInvariantSpace.condExpOp`), together with
   its canonical instantiation `DistInvariantSpace.ofLp` on `MeasureTheory.Lp ℝ p μ` for
   `1 ≤ p ≤ ∞`.
2. Two-sided `ℤ`-indexed filtrations (`filtrationSup`, `filtrationInf`), martingale difference
   sequences (`IsMartingaleDiffSeq`), and martingale difference projections (`projDiff`).
3. Forward and backward $L^1$ and $L^p$ (`1 ≤ p < ∞`) conditional expectation convergence along
   `ℤ`-indexed filtrations (`tendsto_eLpNorm_one_condExp_atTop`,
   `tendsto_eLpNorm_one_condExp_atBot`, `tendsto_eLpNorm_condExp_atTop`,
   `tendsto_eLpNorm_condExp_atBot`).

## Main declarations

* `Papers.arxiv_2311_03134.DistInvariantSpace`,
  `Papers.arxiv_2311_03134.DistInvariantSpace.condExpOp`,
  `Papers.arxiv_2311_03134.DistInvariantSpace.ofLp`
* `Papers.arxiv_2311_03134.filtrationSup`,
  `Papers.arxiv_2311_03134.filtrationInf`,
  `Papers.arxiv_2311_03134.IsMartingaleDiffSeq`,
  `Papers.arxiv_2311_03134.projDiff`
* `Papers.arxiv_2311_03134.tendsto_eLpNorm_one_condExp_atTop`,
  `Papers.arxiv_2311_03134.tendsto_eLpNorm_one_condExp_atBot`,
  `Papers.arxiv_2311_03134.tendsto_eLpNorm_condExp_atTop`,
  `Papers.arxiv_2311_03134.tendsto_eLpNorm_condExp_atBot`

## Source correspondence

* `main.tex`, Section 1 (`1. Main result`, lines 106–155,
  212–258, 308–487).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_03134

/-! ### Banach spaces of distribution-invariant integrable random variables -/

section DistInvariant

/-- A Banach space `Carrier` of a.e.-equivalence classes of integrable real-valued functions on a
probability space `(Ω, mΩ, μ)`, continuously and injectively embedded into `MeasureTheory.Lp ℝ 1 μ`,
whose norm depends only on the pushforward distribution and which is closed under conditional
expectation. -/
structure DistInvariantSpace {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  /-- Underlying Banach space of integrable random variable classes. -/
  Carrier : Type*
  /-- Normed additive commutative group structure on `Carrier`. -/
  instNormedAddCommGroup : NormedAddCommGroup Carrier
  /-- Real normed vector space structure on `Carrier`. -/
  instNormedSpace : NormedSpace ℝ Carrier
  /-- Completeness of `Carrier`. -/
  instCompleteSpace : CompleteSpace Carrier
  /-- Continuous linear embedding identifying elements of `Carrier` with a.e. classes in `L¹(μ)`. -/
  toLp1 : Carrier →L[ℝ] MeasureTheory.Lp ℝ 1 μ
  /-- Two elements equal almost surely represent the same element of `Carrier`. -/
  injective_toLp1 : Function.Injective toLp1
  /-- The norm of `x` depends only on the distribution of `x` under `μ`. -/
  norm_eq_of_map_eq :
    ∀ x y : Carrier, Measure.map (toLp1 x) μ = Measure.map (toLp1 y) μ → ‖x‖ = ‖y‖
  /-- `Carrier` is closed under conditional expectation with respect to any sub-`σ`-algebra. -/
  exists_condExp :
    ∀ (m : MeasurableSpace Ω), m ≤ mΩ → ∀ x : Carrier,
      ∃ y : Carrier, (toLp1 y : Ω → ℝ) =ᵐ[μ] μ[(toLp1 x : Ω → ℝ) | m]

attribute [instance] DistInvariantSpace.instNormedAddCommGroup
  DistInvariantSpace.instNormedSpace DistInvariantSpace.instCompleteSpace

/-- Conditional expectation operator acting inside a distribution-invariant Banach space `L`. -/
noncomputable def DistInvariantSpace.condExpOp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x : L.Carrier) : L.Carrier :=
  Classical.choose (L.exists_condExp m hm x)

/-- Almost-everywhere agreement between `L.condExpOp hm x` and `μ[L.toLp1 x | m]`. -/
@[simp]
theorem DistInvariantSpace.toLp1_condExpOp_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x : L.Carrier) :
    (L.toLp1 (L.condExpOp hm x) : Ω → ℝ) =ᵐ[μ] μ[(L.toLp1 x : Ω → ℝ) | m] :=
  Classical.choose_spec (L.exists_condExp m hm x)

/-- Any element of `L.Carrier` agreeing almost surely with `μ[L.toLp1 x | m]` equals
`L.condExpOp hm x`. -/
theorem DistInvariantSpace.condExpOp_eq_of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (L : DistInvariantSpace μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (x y : L.Carrier)
    (hy : (L.toLp1 y : Ω → ℝ) =ᵐ[μ] μ[(L.toLp1 x : Ω → ℝ) | m]) :
    L.condExpOp hm x = y :=
  L.injective_toLp1 <| MeasureTheory.Lp.ext_iff.mpr <|
    (L.toLp1_condExpOp_ae_eq hm x).trans hy.symm

private noncomputable def lpToLp1LinearMap {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasureTheory.Lp ℝ p μ →ₗ[ℝ] MeasureTheory.Lp ℝ 1 μ where
  toFun x :=
    ((MeasureTheory.Lp.memLp x).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p)).toLp (x : Ω → ℝ)
  map_add' x y := by
    have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
    apply MeasureTheory.Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp (x + y)).mono_exponent hp),
      MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp x).mono_exponent hp),
      MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp y).mono_exponent hp),
      MeasureTheory.Lp.coeFn_add x y,
      MeasureTheory.Lp.coeFn_add
        (((MeasureTheory.Lp.memLp x).mono_exponent hp).toLp (x : Ω → ℝ))
        (((MeasureTheory.Lp.memLp y).mono_exponent hp).toLp (y : Ω → ℝ))] with ω h1 h2 h3 h4 h5
    rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
  map_smul' c x := by
    have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
    apply MeasureTheory.Lp.ext_iff.mpr
    filter_upwards [MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp (c • x)).mono_exponent hp),
      MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp x).mono_exponent hp),
      MeasureTheory.Lp.coeFn_smul c x,
      MeasureTheory.Lp.coeFn_smul c
        (((MeasureTheory.Lp.memLp x).mono_exponent hp).toLp (x : Ω → ℝ))] with ω h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2]

private lemma lpToLp1LinearMap_coeFn {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : MeasureTheory.Lp ℝ p μ) :
    (lpToLp1LinearMap μ p x : Ω → ℝ) =ᵐ[μ] (x : Ω → ℝ) :=
  MemLp.coeFn_toLp ((MeasureTheory.Lp.memLp x).mono_exponent (Fact.out : (1 : ℝ≥0∞) ≤ p))

private lemma norm_lpToLp1LinearMap_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : MeasureTheory.Lp ℝ p μ) :
    ‖lpToLp1LinearMap μ p x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul, MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
  refine ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top x) ?_
  rw [eLpNorm_congr_ae (lpToLp1LinearMap_coeFn μ p x)]
  simpa using eLpNorm_le_eLpNorm_of_exponent_le (Fact.out : (1 : ℝ≥0∞) ≤ p)

private lemma eLpNorm_eq_of_map_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) {f g : Ω → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hmap : Measure.map f μ = Measure.map g μ) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm g p μ := by
  have hmap_id (h : Ω → ℝ) (hh : AEMeasurable h μ) :
      eLpNorm h p μ = eLpNorm (id : ℝ → ℝ) p (Measure.map h μ) := by
    rw [eLpNorm_map_measure aestronglyMeasurable_id hh]; rfl
  rw [hmap_id f hf, hmap_id g hg, hmap]

/-- Canonical instantiation of `DistInvariantSpace μ` on `MeasureTheory.Lp ℝ p μ` for any
`1 ≤ p ≤ ∞` over a probability space `(Ω, mΩ, μ)`. -/
noncomputable def DistInvariantSpace.ofLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    DistInvariantSpace μ where
  Carrier := MeasureTheory.Lp ℝ p μ
  instNormedAddCommGroup := inferInstance
  instNormedSpace := inferInstance
  instCompleteSpace := inferInstance
  toLp1 := (lpToLp1LinearMap μ p).mkContinuous 1 (norm_lpToLp1LinearMap_le μ p)
  injective_toLp1 x y hxy := by
    apply MeasureTheory.Lp.ext_iff.mpr
    have h3 : (lpToLp1LinearMap μ p x : Ω → ℝ) =ᵐ[μ] (lpToLp1LinearMap μ p y : Ω → ℝ) :=
      MeasureTheory.Lp.ext_iff.mp hxy
    filter_upwards [lpToLp1LinearMap_coeFn μ p x, lpToLp1LinearMap_coeFn μ p y, h3] with
      ω hω1 hω2 hω3
    rw [← hω1, ← hω2, hω3]
  norm_eq_of_map_eq x y hmap := by
    have hmap' : Measure.map (x : Ω → ℝ) μ = Measure.map (y : Ω → ℝ) μ := by
      rw [← Measure.map_congr (lpToLp1LinearMap_coeFn μ p x),
        ← Measure.map_congr (lpToLp1LinearMap_coeFn μ p y)]
      exact hmap
    rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def,
      eLpNorm_eq_of_map_eq μ (MeasureTheory.Lp.memLp x).aestronglyMeasurable.aemeasurable
        (MeasureTheory.Lp.memLp y).aestronglyMeasurable.aemeasurable hmap' p]
  exists_condExp m _ x := by
    have hmem : MemLp (μ[(x : Ω → ℝ) | m]) p μ :=
      (MeasureTheory.Lp.memLp x).condExp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    refine ⟨hmem.toLp (μ[(x : Ω → ℝ) | m]), ?_⟩
    have hy_ae : (lpToLp1LinearMap μ p (hmem.toLp (μ[(x : Ω → ℝ) | m])) : Ω → ℝ) =ᵐ[μ]
        μ[(x : Ω → ℝ) | m] :=
      (lpToLp1LinearMap_coeFn μ p _).trans (MemLp.coeFn_toLp hmem)
    exact hy_ae.trans (condExp_congr_ae (lpToLp1LinearMap_coeFn μ p x)).symm

/-- Canonical linear isometric equivalence between `MeasureTheory.Lp ℝ p μ` and
`(DistInvariantSpace.ofLp μ p).Carrier`. -/
noncomputable def DistInvariantSpace.ofLpEquiv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MeasureTheory.Lp ℝ p μ ≃ₗᵢ[ℝ] (DistInvariantSpace.ofLp μ p).Carrier where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Almost-everywhere agreement of `(DistInvariantSpace.ofLp μ p).toLp1 (ofLpEquiv μ p x)` with
the underlying `L^p(μ)` function `(x : Ω → ℝ)`. -/
theorem DistInvariantSpace.ofLp_toLp1_ofLpEquiv_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : MeasureTheory.Lp ℝ p μ) :
    ((DistInvariantSpace.ofLp μ p).toLp1 (DistInvariantSpace.ofLpEquiv μ p x) : Ω → ℝ) =ᵐ[μ]
      (x : Ω → ℝ) :=
  lpToLp1LinearMap_coeFn μ p x

end DistInvariant

/-! ### Two-sided `ℤ`-indexed filtrations, martingale differences, and projections -/

section TwoSidedFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The supremum `σ`-algebra `ℱ_∞ = ⨆ i : ℤ, ℱ i` of a two-sided filtration. -/
abbrev filtrationSup (ℱ : MeasureTheory.Filtration ℤ mΩ) : MeasurableSpace Ω :=
  ⨆ i : ℤ, ℱ i

/-- Every `ℱ i` is bounded above by `filtrationSup ℱ`. -/
theorem le_filtrationSup (ℱ : MeasureTheory.Filtration ℤ mΩ) (i : ℤ) :
    ℱ i ≤ filtrationSup ℱ :=
  le_iSup (fun j : ℤ ↦ ℱ j) i

/-- `filtrationSup ℱ` is a sub-`σ`-algebra of the ambient `mΩ`. -/
theorem filtrationSup_le (ℱ : MeasureTheory.Filtration ℤ mΩ) :
    filtrationSup ℱ ≤ mΩ :=
  iSup_le fun i ↦ ℱ.le i

/-- The infimum `σ`-algebra `ℱ_{-∞} = ⨅ i : ℤ, ℱ i` of a two-sided filtration. -/
abbrev filtrationInf (ℱ : MeasureTheory.Filtration ℤ mΩ) : MeasurableSpace Ω :=
  ⨅ i : ℤ, ℱ i

/-- `filtrationInf ℱ` is bounded above by every `ℱ i`. -/
theorem filtrationInf_le (ℱ : MeasureTheory.Filtration ℤ mΩ) (i : ℤ) :
    filtrationInf ℱ ≤ ℱ i :=
  iInf_le (fun j : ℤ ↦ ℱ j) i

/-- `filtrationInf ℱ` is a sub-`σ`-algebra of the ambient `mΩ`. -/
theorem filtrationInf_le_ambient (ℱ : MeasureTheory.Filtration ℤ mΩ) :
    filtrationInf ℱ ≤ mΩ :=
  (filtrationInf_le ℱ 0).trans (ℱ.le 0)

/-- A `ℤ`-indexed sequence `Y : ℤ → Ω → ℝ` is a martingale difference sequence with respect to
`(ℱ, μ)` if each `Y i` is `ℱ i`-strongly measurable, `μ`-integrable, and satisfies
`μ[Y i | ℱ (i - 1)] =ᵐ[μ] 0`. -/
@[expose] def IsMartingaleDiffSeq (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω)
    (Y : ℤ → Ω → ℝ) : Prop :=
  (∀ i : ℤ, StronglyMeasurable[ℱ i] (Y i)) ∧
    (∀ i : ℤ, Integrable (Y i) μ) ∧
    (∀ i : ℤ, μ[Y i | ℱ (i - 1)] =ᵐ[μ] 0)

/-- Definitional unfolding of `IsMartingaleDiffSeq`. -/
theorem isMartingaleDiffSeq_def (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω)
    (Y : ℤ → Ω → ℝ) :
    IsMartingaleDiffSeq ℱ μ Y =
      ((∀ i : ℤ, StronglyMeasurable[ℱ i] (Y i)) ∧
        (∀ i : ℤ, Integrable (Y i) μ) ∧
        (∀ i : ℤ, μ[Y i | ℱ (i - 1)] =ᵐ[μ] 0)) :=
  rfl

/-- `simp` / `grind` characterization of `IsMartingaleDiffSeq`. -/
@[simp, grind =]
theorem isMartingaleDiffSeq_iff (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω)
    (Y : ℤ → Ω → ℝ) :
    IsMartingaleDiffSeq ℱ μ Y ↔
      (∀ i : ℤ, StronglyMeasurable[ℱ i] (Y i)) ∧
        (∀ i : ℤ, Integrable (Y i) μ) ∧
        (∀ i : ℤ, μ[Y i | ℱ (i - 1)] =ᵐ[μ] 0) :=
  Iff.rfl

/-- The `i`-th martingale difference projection operator `P_i X = E(X | ℱ_i) - E(X | ℱ_{i-1})`. -/
@[expose] noncomputable def projDiff (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω) (i : ℤ)
    (X : Ω → ℝ) : Ω → ℝ :=
  μ[X | ℱ i] - μ[X | ℱ (i - 1)]

/-- Definitional unfolding of `projDiff`. -/
theorem projDiff_def (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω) (i : ℤ)
    (X : Ω → ℝ) :
    projDiff ℱ μ i X = μ[X | ℱ i] - μ[X | ℱ (i - 1)] :=
  rfl

/-- Pointwise evaluation of `projDiff`. -/
@[simp, grind =]
theorem projDiff_apply (ℱ : MeasureTheory.Filtration ℤ mΩ) (μ : Measure Ω) (i : ℤ)
    (X : Ω → ℝ) (ω : Ω) :
    projDiff ℱ μ i X ω = μ[X | ℱ i] ω - μ[X | ℱ (i - 1)] ω :=
  rfl

/-- For a martingale difference sequence `Y`, conditional expectations `μ[Y j | ℱ m]` vanish a.s.
whenever `m ≤ j - 1`. -/
theorem IsMartingaleDiffSeq.condExp_ae_eq_zero_of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : MeasureTheory.Filtration ℤ mΩ} {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    {m j : ℤ} (hmj : m ≤ j - 1) :
    μ[Y j | ℱ m] =ᵐ[μ] 0 := by
  have hm_le : ℱ m ≤ ℱ (j - 1) := ℱ.mono hmj
  have h1 : μ[μ[Y j | ℱ (j - 1)] | ℱ m] =ᵐ[μ] μ[Y j | ℱ m] :=
    condExp_condExp_of_le hm_le (ℱ.le (j - 1))
  have h2 : μ[μ[Y j | ℱ (j - 1)] | ℱ m] =ᵐ[μ] μ[(0 : Ω → ℝ) | ℱ m] :=
    condExp_congr_ae (hY.2.2 j)
  rw [condExp_zero] at h2
  exact h1.symm.trans h2

/-- For a martingale difference sequence `Y`, `Y j` is `ℱ m`-measurable whenever `j ≤ m`, so
`Y j - μ[Y j | ℱ m] =ᵐ[μ] 0`. -/
theorem IsMartingaleDiffSeq.sub_condExp_ae_eq_zero_of_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : MeasureTheory.Filtration ℤ mΩ} {Y : ℤ → Ω → ℝ} (hY : IsMartingaleDiffSeq ℱ μ Y)
    {j m : ℤ} (hjm : j ≤ m) :
    Y j - μ[Y j | ℱ m] =ᵐ[μ] 0 := by
  have hsm : StronglyMeasurable[ℱ m] (Y j) := (hY.1 j).mono (ℱ.mono hjm)
  rw [condExp_of_stronglyMeasurable (ℱ.le m) hsm (hY.2.1 j)]
  exact EventuallyEq.of_eq (sub_self (Y j))

private def shiftNatFiltration (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) :
    MeasureTheory.Filtration ℕ mΩ where
  seq n := ℱ (k + (n : ℤ))
  mono' _ _ hmn := ℱ.mono (by omega)
  le' n := ℱ.le (k + (n : ℤ))

private lemma iSup_shiftNatFiltration (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) :
    (⨆ n : ℕ, (shiftNatFiltration ℱ k) n) = filtrationSup ℱ := by
  refine le_antisymm (iSup_le fun n ↦ le_filtrationSup ℱ _) (iSup_le fun i ↦ ?_)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i ≤ k + (n : ℤ) := ⟨(i - k).toNat, by omega⟩
  exact (ℱ.mono hn).trans (le_iSup (fun m : ℕ ↦ (shiftNatFiltration ℱ k) m) n)

private lemma iInf_antitoneShift (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) :
    (⨅ n : ℕ, ℱ (k - (n : ℤ))) = filtrationInf ℱ := by
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_iInf fun n ↦ filtrationInf_le ℱ _)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k - (n : ℤ) ≤ i := ⟨(k - i).toNat, by omega⟩
  exact (iInf_le (fun m : ℕ ↦ ℱ (k - (m : ℤ))) n).trans (ℱ.mono hn)

/-- **Forward $L^1$ martingale convergence** for a `ℤ`-indexed filtration: for any `f : Ω → ℝ`
and `k : ℤ`, `eLpNorm (μ[f | ℱ (k + n)] - μ[f | filtrationSup ℱ]) 1 μ → 0` as `n → ∞`. -/
theorem tendsto_eLpNorm_one_condExp_atTop {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) (f : Ω → ℝ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (μ[f | ℱ (k + (n : ℤ))] - μ[f | filtrationSup ℱ]) 1 μ)
      atTop (𝓝 0) := by
  have h := MeasureTheory.tendsto_eLpNorm_condExp (ℱ := shiftNatFiltration ℱ k) (μ := μ) f
  rw [iSup_shiftNatFiltration] at h
  exact h

/-- **Backward $L^1$ martingale convergence** for a `ℤ`-indexed filtration: for any integrable
`f : Ω → ℝ` and `k : ℤ`, `eLpNorm (μ[f | ℱ (k - n)] - μ[f | filtrationInf ℱ]) 1 μ → 0` as
`n → ∞`. -/
theorem tendsto_eLpNorm_one_condExp_atBot {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) {f : Ω → ℝ} (hf : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (μ[f | ℱ (k - (n : ℤ))] - μ[f | filtrationInf ℱ]) 1 μ)
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ ℱ (k - (n : ℤ))) := fun _ _ hmn ↦ ℱ.mono (by omega)
  have h := MeasureTheory.tendsto_eLpNorm_one_condExp_antitone hanti (fun n ↦ ℱ.le _) hf
  rw [iInf_antitoneShift] at h
  exact h

/-- **Forward $L^p$ martingale convergence** (`1 ≤ p < ∞`) for a `ℤ`-indexed filtration. -/
theorem tendsto_eLpNorm_condExp_atTop {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) {p : ℝ≥0∞} (hp_top : p ≠ ∞)
    {f : Ω → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (μ[f | ℱ (k + (n : ℤ))] - μ[f | filtrationSup ℱ]) p μ)
      atTop (𝓝 0) := by
  have h := hf.tendsto_eLpNorm_condExp (ℱ := shiftNatFiltration ℱ k) hp_top
  rw [iSup_shiftNatFiltration] at h
  exact h

/-- **Backward $L^p$ martingale convergence** (`1 ≤ p < ∞`) for a `ℤ`-indexed filtration. -/
theorem tendsto_eLpNorm_condExp_atBot {μ : Measure Ω} [IsFiniteMeasure μ]
    (ℱ : MeasureTheory.Filtration ℤ mΩ) (k : ℤ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : Ω → ℝ} (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (μ[f | ℱ (k - (n : ℤ))] - μ[f | filtrationInf ℱ]) p μ)
      atTop (𝓝 0) := by
  have hanti : Antitone (fun n : ℕ ↦ ℱ (k - (n : ℤ))) := fun _ _ hmn ↦ ℱ.mono (by omega)
  have h := MeasureTheory.tendsto_eLpNorm_condExp_antitone hanti (fun n ↦ ℱ.le _) hp1 hp_top hf
  rw [iInf_antitoneShift] at h
  exact h

end TwoSidedFiltration

end Papers.arxiv_2311_03134
