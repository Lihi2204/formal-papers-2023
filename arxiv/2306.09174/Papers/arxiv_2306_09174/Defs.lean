module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Potts, Pascal Schröter, "ANOVA
   approximation with mixed tensor product basis on scattered points", arXiv:2306.09174,
   https://arxiv.org/abs/2306.09174. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ProductAnova.AnovaDecomposition
public import PaperLib.Analysis.ProductAnova.UnitIntervalBases
public import PaperLib.Analysis.ProductAnova.WienerSpace

import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Definitions and Core API for Mixed Tensor Product Bases

Foundational definitions, typeclass instances, and basic evaluation/norm APIs for finite-mode
polynomial spaces, coordinate basis kinds `BasisKind` (`exp`, `cos`, `alg`), and mixed
tensor-product spaces, weights, probability measures, continuous modes, Hilbert bases, and
Wiener spaces from Sections 2.1 and 2.2 of Daniel Potts and Pascal Schröter,
*ANOVA approximation with mixed tensor product basis on scattered points*
(`NFMT.tex`, lines 185–255).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2306.09174»`:

* **Continuous finite-mode polynomial spans**:
  * `polySubmodule`, `polySubmodule_def`, `mem_polySubmodule_finset_iff`,
    `toLp_mem_modeSpanLp_of_mem_polySubmodule`, `map_toLp_polySubmodule_eq_modeSpanLp`.
* **Coordinate basis kinds and 1D orthonormal systems** (`BasisKind`):
  * `BasisKind`, `BasisKind.Domain`, `BasisKind.Index`, `BasisKind.conjIdx`, `BasisKind.oneIdx`,
    `BasisKind.refMeasure`, `BasisKind.weightReal`, `BasisKind.IsInterior`, `BasisKind.measure`,
    `BasisKind.modeFun`, `BasisKind.hilbertBasis`, together with domain/index typeclasses
    (`TopologicalSpace`, `CompactSpace`, `SecondCountableTopology`, `MeasurableSpace`,
    `BorelSpace`, `MetricSpace`, `Zero`, `DecidableEq`, `Countable`), evaluation lemmas, norm
    bounds, and `BasisKind.dense_span_modeFun`.
* **Mixed tensor-product domains, weights, measures, bases, and Wiener spaces**:
  * `MixedDomain`, `MixedIndex`, `mixedRefMeasure`, `mixedWeightReal`, `mixedMeasure`,
    `mixedMeasure_eq_withDensity`, `integral_mixedMeasure`, `mixedModeFun`, `mixedHilbertBasis`,
    `mixedWienerSubmodule`, `mixedWienerNorm`, `mixedWienerRep`, `mixedPolySubmodule`,
    `erratum_d1_chebyshev_weight_boundary`.

## Source correspondence

* `NFMT.tex` (lines 185–255):
  * Section `\label{sec:2.1}` (lines 185–218): `polySubmodule`, `mixedWienerSubmodule`,
    `mixedWienerNorm`, `mixedWienerRep`, `mixedPolySubmodule`.
  * Section `\label{sec:2.2}` (lines 219–255), Definition `\label{d:1}`: `BasisKind`,
    `BasisKind.modeFun`, `BasisKind.hilbertBasis`, `MixedDomain`, `MixedIndex`, `mixedModeFun`,
    `mixedWeightReal`, `mixedMeasure`, `mixedHilbertBasis`,
    `erratum_d1_chebyshev_weight_boundary`.

## Formalization notes

* **Boundary behavior of `\omega^{\mathbf{d}}` (line 247)**: `NFMT.tex` writes the codomain of
  `\omega^{\mathbf{d}}` as `(0, \infty)`, whereas the Chebyshev factor
  `(\pi \sqrt{x_j - x_j^2})^{-1}` is singular at `x_j \in \{0, 1\}` (formally refuted by
  `erratum_d1_chebyshev_weight_boundary`). We formalize `mixedWeightReal` as a total real-valued
  density that agrees with the formula on `(0, 1)` and is strictly positive
  `mixedRefMeasure`-almost everywhere (`ae_pos_mixedWeightReal`) and on every interior point
  (`mixedWeightReal_pos`).
-/

public section

namespace Papers.arxiv_2306_09174

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Finite-Mode Continuous Polynomial Submodules -/

section PolySubmodule

variable {α κ : Type*} [TopologicalSpace α]

/-- The `ℂ`-linear span in `C(α, ℂ)` of the continuous basis modes indexed by `I : Set κ`,
modeling the finite-mode polynomial space `\mathcal{T}_{\mathcal{I}}`. -/
noncomputable def polySubmodule (φ : κ → C(α, ℂ)) (I : Set κ) : Submodule ℂ C(α, ℂ) :=
  Submodule.span ℂ (φ '' I)

/-- Defining equation for `polySubmodule`. -/
theorem polySubmodule_def (φ : κ → C(α, ℂ)) (I : Set κ) :
    polySubmodule φ I = Submodule.span ℂ (φ '' I) := by
  unfold polySubmodule
  rfl

/-- Characterization of membership in `polySubmodule` for a finite index set `I : Finset κ`. -/
theorem mem_polySubmodule_finset_iff (φ : κ → C(α, ℂ)) (I : Finset κ) (g : C(α, ℂ)) :
    g ∈ polySubmodule φ (I : Set κ) ↔ ∃ c : κ → ℂ, g = ∑ k ∈ I, c k • φ k := by
  classical
  constructor
  · intro hg
    rw [polySubmodule_def] at hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro - ⟨k, hk, rfl⟩
      refine ⟨fun j ↦ if j = k then 1 else 0, ?_⟩
      simp [Finset.sum_ite_eq', Finset.mem_coe.mp hk]
    · exact ⟨fun _ ↦ 0, by simp⟩
    · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
      exact ⟨fun k ↦ c₁ k + c₂ k, by simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro a _ _ ⟨c, rfl⟩
      exact ⟨fun k ↦ a * c k, by simp [smul_smul, Finset.smul_sum]⟩
  · rintro ⟨c, rfl⟩
    rw [polySubmodule_def]
    exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)

variable [CompactSpace α] [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Under `hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)`, the `L²(μ)` image of any polynomial in
`polySubmodule φ I` lies in `modeSpanLp b I`. -/
theorem toLp_mem_modeSpanLp_of_mem_polySubmodule (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (φ : κ → C(α, ℂ)) (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) (I : Set κ)
    {g : C(α, ℂ)} (hg : g ∈ polySubmodule φ I) :
    ContinuousMap.toLp 2 μ ℂ g ∈ modeSpanLp b I := by
  rw [polySubmodule_def] at hg
  rw [modeSpanLp_def]
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ ?_)
    (fun c _ _ h1 ↦ ?_) hg
  · rintro _ ⟨k, hk, rfl⟩
    rw [← hφ k]
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  · rw [map_add]
    exact Submodule.add_mem _ h1 h2
  · rw [map_smul]
    exact Submodule.smul_mem _ c h1

/-- Mapping `polySubmodule φ I` into `L²(μ)` via `ContinuousMap.toLp 2 μ ℂ` yields
`modeSpanLp b I`. -/
theorem map_toLp_polySubmodule_eq_modeSpanLp (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (φ : κ → C(α, ℂ)) (hφ : ∀ k, b k = ContinuousMap.toLp 2 μ ℂ (φ k)) (I : Set κ) :
    Submodule.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap (polySubmodule φ I) = modeSpanLp b I := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact toLp_mem_modeSpanLp_of_mem_polySubmodule b φ hφ I hg
  · rw [modeSpanLp_def, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨φ k, ?_, (hφ k).symm⟩
    rw [polySubmodule_def]
    exact Submodule.subset_span ⟨k, hk, rfl⟩

end PolySubmodule

/-! ### 2. Coordinate Basis Kinds and Canonical One-Dimensional Bases -/

/-- The three one-dimensional orthonormal basis types combined in mixed ANOVA decompositions:
exponential Fourier modes (`exp`), half-period cosine modes (`cos`), and algebraic Chebyshev
modes (`alg`). -/
inductive BasisKind : Type
  | exp
  | cos
  | alg
  deriving DecidableEq, Repr

/-- `BasisKind` is finite with three constructors. -/
instance instFintypeBasisKind : Fintype BasisKind where
  elems := {.exp, .cos, .alg}
  complete
    | .exp => by simp
    | .cos => by simp
    | .alg => by simp

/-- Cardinality of `BasisKind`. -/
@[simp]
theorem card_basisKind : Fintype.card BasisKind = 3 := by
  decide

namespace BasisKind

/-- Underlying domain type of a coordinate basis kind: `AddCircle 1` for `.exp` and
`unitInterval` for `.cos` and `.alg`. -/
@[reducible, expose]
def Domain : BasisKind → Type
  | .exp => AddCircle (1 : ℝ)
  | .cos => unitInterval
  | .alg => unitInterval

/-- Frequency index type of a coordinate basis kind: `ℤ` for `.exp` and `ℕ` for `.cos` and
`.alg`. -/
@[reducible, expose]
def Index : BasisKind → Type
  | .exp => ℤ
  | .cos => ℕ
  | .alg => ℕ

/-- Topological space structure on `k.Domain`. -/
@[instance_reducible]
instance instTopologicalSpaceDomain (k : BasisKind) : TopologicalSpace k.Domain :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Compactness of `k.Domain`. -/
instance instCompactSpaceDomain (k : BasisKind) : CompactSpace k.Domain :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Second-countability of `k.Domain`. -/
instance instSecondCountableTopologyDomain (k : BasisKind) : SecondCountableTopology k.Domain :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Measurable space structure on `k.Domain`. -/
@[instance_reducible]
instance instMeasurableSpaceDomain (k : BasisKind) : MeasurableSpace k.Domain :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Borel measurability compatibility on `k.Domain`. -/
instance instBorelSpaceDomain (k : BasisKind) : BorelSpace k.Domain :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Zero frequency index on `k.Index`. -/
@[instance_reducible]
instance instZeroIndex (k : BasisKind) : Zero k.Index :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Decidable equality on `k.Index`. -/
@[instance_reducible]
instance instDecidableEqIndex (k : BasisKind) : DecidableEq k.Index :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Countability of `k.Index`. -/
instance instCountableIndex (k : BasisKind) : Countable k.Index :=
  match k with
  | .exp => inferInstance
  | .cos => inferInstance
  | .alg => inferInstance

/-- Conjugation involution on frequency indices: negation on `ℤ` for `.exp` and identity on `ℕ`
for `.cos` and `.alg`. -/
def conjIdx : (k : BasisKind) → k.Index → k.Index
  | .exp, n => -n
  | .cos, n => n
  | .alg, n => n

@[simp, grind =]
theorem conjIdx_exp (n : ℤ) : BasisKind.exp.conjIdx n = -n := by
  unfold conjIdx; rfl

@[simp, grind =]
theorem conjIdx_cos (n : ℕ) : BasisKind.cos.conjIdx n = n := by
  unfold conjIdx; rfl

@[simp, grind =]
theorem conjIdx_alg (n : ℕ) : BasisKind.alg.conjIdx n = n := by
  unfold conjIdx; rfl

/-- Conjugating the zero index yields zero for every basis kind. -/
@[simp]
theorem conjIdx_zero (k : BasisKind) : k.conjIdx 0 = 0 := by
  cases k <;> simp

/-- Canonical separating index (`1`) in `k.Index`. -/
def oneIdx : (k : BasisKind) → k.Index
  | .exp => (1 : ℤ)
  | .cos => (1 : ℕ)
  | .alg => (1 : ℕ)

@[simp, grind =]
theorem oneIdx_exp : BasisKind.exp.oneIdx = (1 : ℤ) := by
  unfold oneIdx; rfl

@[simp, grind =]
theorem oneIdx_cos : BasisKind.cos.oneIdx = (1 : ℕ) := by
  unfold oneIdx; rfl

@[simp, grind =]
theorem oneIdx_alg : BasisKind.alg.oneIdx = (1 : ℕ) := by
  unfold oneIdx; rfl

/-- The canonical separating index `k.oneIdx` is nonzero for every basis kind. -/
@[simp]
theorem oneIdx_ne_zero (k : BasisKind) : k.oneIdx ≠ 0 := by
  cases k <;> simp

noncomputable section

/-- Metric space structure on `k.Domain`, compatible with `instTopologicalSpaceDomain`. -/
@[instance_reducible]
instance instMetricSpaceDomain (k : BasisKind) : MetricSpace k.Domain :=
  let m : MetricSpace k.Domain :=
    match k with
    | .exp => inferInstance
    | .cos => inferInstance
    | .alg => inferInstance
  MetricSpace.replaceTopology (U := instTopologicalSpaceDomain k) m (by cases k <;> rfl)

/-- Unweighted reference probability measure on `k.Domain`: normalized Haar measure on
`AddCircle 1` for `.exp` and `unitInterval.unitUniformMeasure` for `.cos` and `.alg`. -/
def refMeasure : (k : BasisKind) → Measure k.Domain
  | .exp => @AddCircle.haarAddCircle 1 ⟨one_pos⟩
  | .cos => unitInterval.unitUniformMeasure
  | .alg => unitInterval.unitUniformMeasure

@[simp, grind =]
theorem refMeasure_exp : BasisKind.exp.refMeasure = @AddCircle.haarAddCircle 1 ⟨one_pos⟩ := by
  unfold refMeasure; rfl

@[simp, grind =]
theorem refMeasure_cos : BasisKind.cos.refMeasure = unitInterval.unitUniformMeasure := by
  unfold refMeasure; rfl

@[simp, grind =]
theorem refMeasure_alg : BasisKind.alg.refMeasure = unitInterval.unitUniformMeasure := by
  unfold refMeasure; rfl

/-- Every reference measure `k.refMeasure` is a probability measure. -/
instance instIsProbabilityMeasureRefMeasure (k : BasisKind) :
    IsProbabilityMeasure k.refMeasure := by
  cases k
  · have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [refMeasure_exp]
    infer_instance
  · rw [refMeasure_cos]
    exact unitInterval.isProbabilityMeasure_unitUniformMeasure
  · rw [refMeasure_alg]
    exact unitInterval.isProbabilityMeasure_unitUniformMeasure

/-- Every reference measure `k.refMeasure` assigns positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureRefMeasure (k : BasisKind) :
    Measure.IsOpenPosMeasure k.refMeasure := by
  cases k
  · have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [refMeasure_exp]
    infer_instance
  · rw [refMeasure_cos]
    exact unitInterval.isOpenPosMeasure_unitUniformMeasure
  · rw [refMeasure_alg]
    exact unitInterval.isOpenPosMeasure_unitUniformMeasure

/-- Coordinate weight function on `k.Domain`: constant `1` for `.exp` and `.cos`, and the
Chebyshev density `unitInterval.unitChebyshevWeightReal` for `.alg`. -/
def weightReal : (k : BasisKind) → k.Domain → ℝ
  | .exp => fun _ ↦ 1
  | .cos => fun _ ↦ 1
  | .alg => unitInterval.unitChebyshevWeightReal

@[simp, grind =]
theorem weightReal_exp (x : AddCircle (1 : ℝ)) : BasisKind.exp.weightReal x = 1 := by
  unfold weightReal; rfl

@[simp, grind =]
theorem weightReal_cos (x : unitInterval) : BasisKind.cos.weightReal x = 1 := by
  unfold weightReal; rfl

@[simp, grind =]
theorem weightReal_alg (x : unitInterval) :
    BasisKind.alg.weightReal x = unitInterval.unitChebyshevWeightReal x := by
  unfold weightReal; rfl

/-- The coordinate weight `k.weightReal` is everywhere nonnegative. -/
theorem weightReal_nonneg (k : BasisKind) (x : k.Domain) : 0 ≤ k.weightReal x := by
  cases k
  · rw [weightReal_exp]; exact zero_le_one
  · rw [weightReal_cos]; exact zero_le_one
  · rw [weightReal_alg]; exact unitInterval.unitChebyshevWeightReal_nonneg x

/-- The coordinate weight `k.weightReal` is measurable. -/
@[fun_prop]
theorem measurable_weightReal (k : BasisKind) : Measurable k.weightReal := by
  cases k
  · rw [show BasisKind.exp.weightReal = fun _ ↦ 1 from funext weightReal_exp]
    exact measurable_const
  · rw [show BasisKind.cos.weightReal = fun _ ↦ 1 from funext weightReal_cos]
    exact measurable_const
  · rw [show BasisKind.alg.weightReal = unitInterval.unitChebyshevWeightReal from
      funext weightReal_alg]
    exact unitInterval.measurable_unitChebyshevWeightReal

/-- The coordinate weight `k.weightReal` is strictly positive `k.refMeasure`-almost everywhere. -/
theorem ae_pos_weightReal (k : BasisKind) : ∀ᵐ x ∂k.refMeasure, 0 < k.weightReal x := by
  cases k
  · exact Filter.Eventually.of_forall fun _ ↦ by rw [weightReal_exp]; exact zero_lt_one
  · exact Filter.Eventually.of_forall fun _ ↦ by rw [weightReal_cos]; exact zero_lt_one
  · rw [refMeasure_alg]
    filter_upwards [unitInterval.ae_pos_unitChebyshevWeightReal] with x hx
    simpa [weightReal_alg] using hx

/-- Interior condition ensuring strict positivity of `k.weightReal`: always `True` for `.exp` and
`.cos`, and `0 < (x : ℝ) ∧ (x : ℝ) < 1` for `.alg`. -/
def IsInterior : (k : BasisKind) → k.Domain → Prop
  | .exp => fun _ ↦ True
  | .cos => fun _ ↦ True
  | .alg => fun x ↦ (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1

@[simp, grind =]
theorem isInterior_exp (x : AddCircle (1 : ℝ)) : BasisKind.exp.IsInterior x ↔ True := by
  unfold IsInterior; rfl

@[simp, grind =]
theorem isInterior_cos (x : unitInterval) : BasisKind.cos.IsInterior x ↔ True := by
  unfold IsInterior; rfl

@[simp, grind =]
theorem isInterior_alg (x : unitInterval) :
    BasisKind.alg.IsInterior x ↔ (0 : ℝ) < (x : ℝ) ∧ (x : ℝ) < 1 := by
  unfold IsInterior; rfl

/-- The coordinate weight `k.weightReal` is strictly positive whenever `k.IsInterior x` holds. -/
theorem weightReal_pos (k : BasisKind) {x : k.Domain} (hx : k.IsInterior x) :
    0 < k.weightReal x := by
  cases k
  · rw [weightReal_exp]; exact zero_lt_one
  · rw [weightReal_cos]; exact zero_lt_one
  · obtain ⟨h0, h1⟩ := (isInterior_alg x).mp hx
    rw [weightReal_alg, unitInterval.unitChebyshevWeightReal_apply]
    have hsub : 0 < (x : ℝ) - (x : ℝ) ^ 2 := by nlinarith
    exact div_pos one_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hsub))

/-- Orthonormality probability measure on `k.Domain`: normalized Haar measure for `.exp`, uniform
measure on `unitInterval` for `.cos`, and Chebyshev measure on `unitInterval` for `.alg`. -/
@[reducible, expose]
def measure : (k : BasisKind) → Measure k.Domain
  | .exp => @AddCircle.haarAddCircle 1 ⟨one_pos⟩
  | .cos => unitInterval.unitUniformMeasure
  | .alg => unitInterval.unitChebyshevMeasure

theorem measure_exp : BasisKind.exp.measure = @AddCircle.haarAddCircle 1 ⟨one_pos⟩ := by
  unfold measure; rfl

theorem measure_cos : BasisKind.cos.measure = unitInterval.unitUniformMeasure := by
  unfold measure; rfl

theorem measure_alg : BasisKind.alg.measure = unitInterval.unitChebyshevMeasure := by
  unfold measure; rfl

/-- Every coordinate measure `k.measure` is a probability measure. -/
instance instIsProbabilityMeasureMeasure (k : BasisKind) : IsProbabilityMeasure k.measure := by
  cases k
  · have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [measure_exp]
    infer_instance
  · rw [measure_cos]
    exact unitInterval.isProbabilityMeasure_unitUniformMeasure
  · rw [measure_alg]
    exact unitInterval.isProbabilityMeasure_unitChebyshevMeasure

/-- Every coordinate measure `k.measure` assigns positive measure to nonempty open sets. -/
instance instIsOpenPosMeasureMeasure (k : BasisKind) : Measure.IsOpenPosMeasure k.measure := by
  cases k
  · have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [measure_exp]
    infer_instance
  · rw [measure_cos]
    exact unitInterval.isOpenPosMeasure_unitUniformMeasure
  · rw [measure_alg]
    exact unitInterval.isOpenPosMeasure_unitChebyshevMeasure

/-- Each coordinate measure `k.measure` equals `k.refMeasure` weighted by `k.weightReal`. -/
theorem measure_eq_withDensity (k : BasisKind) :
    k.measure = k.refMeasure.withDensity (fun x ↦ ENNReal.ofReal (k.weightReal x)) := by
  cases k
  · simp
  · simp
  · rw [measure_alg, refMeasure_alg, unitInterval.unitChebyshevMeasure_def]
    simp

/-- Canonical continuous basis mode `k.modeFun n ∈ C(k.Domain, ℂ)`. -/
def modeFun : (k : BasisKind) → k.Index → C(k.Domain, ℂ)
  | .exp => @_root_.fourier (1 : ℝ)
  | .cos => unitInterval.unitCosineFun
  | .alg => unitInterval.unitChebyshevFun

@[simp, grind =]
theorem modeFun_exp (n : ℤ) : BasisKind.exp.modeFun n = _root_.fourier (T := (1 : ℝ)) n := by
  unfold modeFun; rfl

@[simp, grind =]
theorem modeFun_cos (n : ℕ) : BasisKind.cos.modeFun n = unitInterval.unitCosineFun n := by
  unfold modeFun; rfl

@[simp, grind =]
theorem modeFun_alg (n : ℕ) : BasisKind.alg.modeFun n = unitInterval.unitChebyshevFun n := by
  unfold modeFun; rfl

/-- The zeroth continuous basis mode is the constant function `1`. -/
@[simp]
theorem modeFun_zero (k : BasisKind) : k.modeFun 0 = 1 := by
  cases k
  · ext x; simp
  · rw [modeFun_cos]; exact unitInterval.unitCosineFun_zero
  · rw [modeFun_alg]; exact unitInterval.unitChebyshevFun_zero

/-- Conjugating a 1D basis mode corresponds to `BasisKind.conjIdx`. -/
theorem star_modeFun (k : BasisKind) (n : k.Index) :
    star (k.modeFun n) = k.modeFun (k.conjIdx n) := by
  cases k
  · ext x
    rw [ContinuousMap.coe_star, Pi.star_apply, modeFun_exp, conjIdx_exp, Complex.star_def,
      ← _root_.fourier_neg, modeFun_exp]
  · ext x
    rw [ContinuousMap.coe_star, Pi.star_apply, modeFun_cos, conjIdx_cos]
    exact unitInterval.star_unitCosineFun n x
  · ext x
    rw [ContinuousMap.coe_star, Pi.star_apply, modeFun_alg, conjIdx_alg]
    exact unitInterval.star_unitChebyshevFun n x

/-- Pointwise bound `‖k.modeFun n x‖ ≤ √2` for every 1D basis mode. -/
theorem norm_modeFun_apply_le (k : BasisKind) (n : k.Index) (x : k.Domain) :
    ‖k.modeFun n x‖ ≤ Real.sqrt 2 := by
  cases k
  · simp only [modeFun_exp, _root_.fourier_apply, Circle.norm_coe]
    exact Real.one_le_sqrt.mpr (by norm_num)
  · rw [modeFun_cos]; exact unitInterval.unitCosineFun_norm_apply_le n x
  · rw [modeFun_alg]; exact unitInterval.unitChebyshevFun_norm_apply_le n x

/-- Uniform norm bound `‖k.modeFun n‖ ≤ √2` for every 1D basis mode. -/
theorem norm_modeFun_le (k : BasisKind) (n : k.Index) : ‖k.modeFun n‖ ≤ Real.sqrt 2 :=
  (ContinuousMap.norm_le _ (Real.sqrt_nonneg 2)).2 (norm_modeFun_apply_le k n)

/-- Canonical `L²(k.measure)` Hilbert basis associated to a coordinate basis kind. -/
def hilbertBasis : (k : BasisKind) → HilbertBasis k.Index ℂ (Lp ℂ 2 k.measure)
  | .exp => @_root_.fourierBasis (1 : ℝ) ⟨one_pos⟩
  | .cos => unitInterval.unitCosineBasis
  | .alg => unitInterval.unitChebyshevBasis

@[simp, grind =]
theorem hilbertBasis_exp :
    BasisKind.exp.hilbertBasis = @_root_.fourierBasis (1 : ℝ) ⟨one_pos⟩ := by
  unfold hilbertBasis; rfl

@[simp, grind =]
theorem hilbertBasis_cos : BasisKind.cos.hilbertBasis = unitInterval.unitCosineBasis := by
  unfold hilbertBasis; rfl

@[simp, grind =]
theorem hilbertBasis_alg : BasisKind.alg.hilbertBasis = unitInterval.unitChebyshevBasis := by
  unfold hilbertBasis; rfl

/-- Each 1D Hilbert-basis vector equals the `L²(k.measure)` class of `k.modeFun n`. -/
theorem hilbertBasis_eq_toLp (k : BasisKind) (n : k.Index) :
    k.hilbertBasis n = ContinuousMap.toLp 2 k.measure ℂ (k.modeFun n) := by
  cases k
  · exact @AddCircle.fourierBasis_eq_toLp 1 ⟨one_pos⟩ n
  · exact unitInterval.unitCosineBasis_eq_toLp n
  · exact unitInterval.unitChebyshevBasis_eq_toLp n

/-- Almost-everywhere representative of `k.hilbertBasis n`. -/
theorem coeFn_hilbertBasis (k : BasisKind) (n : k.Index) :
    ⇑(k.hilbertBasis n) =ᵐ[k.measure] fun x ↦ k.modeFun n x := by
  rw [hilbertBasis_eq_toLp]
  exact ContinuousMap.coeFn_toLp k.measure (k.modeFun n)

/-- The zeroth vector of `k.hilbertBasis` is `1` almost everywhere. -/
theorem hilbertBasis_zero_ae_one (k : BasisKind) :
    ∀ᵐ x ∂k.measure, k.hilbertBasis 0 x = 1 := by
  cases k
  · exact @AddCircle.fourierBasis_zero_ae_one 1 ⟨one_pos⟩
  · exact unitInterval.unitCosineBasis_zero_ae_one
  · exact unitInterval.unitChebyshevBasis_zero_ae_one

/-- Integral formula for the `n`-th basis coefficient in `k.hilbertBasis`. -/
theorem hilbertBasis_repr_eq_integral (k : BasisKind) (f : Lp ℂ 2 k.measure) (n : k.Index) :
    k.hilbertBasis.repr f n = ∫ x, star (k.modeFun n x) * f x ∂k.measure := by
  rw [← basisCoeff_apply, basisCoeff_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hilbertBasis k n] with x hx
  rw [hx]

/-- The linear span of `k.modeFun` is uniformly dense in `C(k.Domain, ℂ)`. -/
theorem dense_span_modeFun (k : BasisKind) :
    Dense (Submodule.span ℂ (Set.range k.modeFun) : Set C(k.Domain, ℂ)) := by
  cases k
  · have h1 : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
    rw [show BasisKind.exp.modeFun = @_root_.fourier (1 : ℝ) from funext modeFun_exp]
    exact AddCircle.dense_span_fourier_addCircle 1
  · rw [show BasisKind.cos.modeFun = unitInterval.unitCosineFun from funext modeFun_cos]
    exact unitInterval.dense_span_unitCosineFun
  · rw [show BasisKind.alg.modeFun = unitInterval.unitChebyshevFun from funext modeFun_alg]
    exact unitInterval.dense_span_unitChebyshevFun

end

end BasisKind

/-! ### 3. Mixed Tensor Product Domains, Weights, Measures, Bases, and Wiener Spaces -/

section MixedTensorDefs

/-- Mixed Cartesian domain `\mathbb{D}^{\mathbf{d}}` associated to a coordinate signature
`sig : ι → BasisKind`. -/
@[reducible, expose]
def MixedDomain {ι : Type*} (sig : ι → BasisKind) : Type _ :=
  ∀ j : ι, (sig j).Domain

/-- Mixed frequency index set `\mathbb{K}^{\mathbf{d}}` associated to a coordinate signature
`sig : ι → BasisKind`. -/
@[reducible, expose]
def MixedIndex {ι : Type*} (sig : ι → BasisKind) : Type _ :=
  ∀ j : ι, (sig j).Index

noncomputable section

variable {ι : Type*} [Fintype ι] (sig : ι → BasisKind)

/-- Unweighted reference product measure on `MixedDomain sig`. -/
@[reducible, expose]
def mixedRefMeasure : Measure (MixedDomain sig) :=
  Measure.pi fun j ↦ (sig j).refMeasure

/-- Defining equation for `mixedRefMeasure`. -/
theorem mixedRefMeasure_def :
    mixedRefMeasure sig = Measure.pi fun j ↦ (sig j).refMeasure := by
  unfold mixedRefMeasure
  rfl

/-- `mixedRefMeasure sig` is a probability measure. -/
theorem isProbabilityMeasure_mixedRefMeasure : IsProbabilityMeasure (mixedRefMeasure sig) :=
  inferInstance

/-- `mixedRefMeasure sig` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_mixedRefMeasure : Measure.IsOpenPosMeasure (mixedRefMeasure sig) :=
  inferInstance

/-- Product density weight `\omega^{\mathbf{d}}(\mathbf{x})` on `MixedDomain sig`, matching `1`
on `.exp`/`.cos` factors and `unitInterval.unitChebyshevWeightReal` on `.alg` factors. -/
def mixedWeightReal (x : MixedDomain sig) : ℝ :=
  ∏ j : ι, (sig j).weightReal (x j)

/-- Defining equation for `mixedWeightReal`. -/
theorem mixedWeightReal_def :
    mixedWeightReal sig = fun x ↦ ∏ j : ι, (sig j).weightReal (x j) := by
  unfold mixedWeightReal
  rfl

/-- Pointwise evaluation of `mixedWeightReal`. -/
@[simp, grind =]
theorem mixedWeightReal_apply (x : MixedDomain sig) :
    mixedWeightReal sig x = ∏ j : ι, (sig j).weightReal (x j) := by
  unfold mixedWeightReal
  rfl

/-- `mixedWeightReal sig` is everywhere nonnegative. -/
theorem mixedWeightReal_nonneg (x : MixedDomain sig) : 0 ≤ mixedWeightReal sig x := by
  rw [mixedWeightReal_apply]
  exact Finset.prod_nonneg fun j _ ↦ (sig j).weightReal_nonneg (x j)

/-- `mixedWeightReal sig` is measurable. -/
@[fun_prop]
theorem measurable_mixedWeightReal : Measurable (mixedWeightReal sig) := by
  rw [mixedWeightReal_def]
  exact Finset.measurable_prod Finset.univ fun j _ ↦
    ((sig j).measurable_weightReal).comp (measurable_pi_apply j)

/-- `mixedWeightReal sig` is strictly positive `mixedRefMeasure sig`-almost everywhere. -/
theorem ae_pos_mixedWeightReal : ∀ᵐ x ∂mixedRefMeasure sig, 0 < mixedWeightReal sig x := by
  have hae : ∀ᵐ x ∂mixedRefMeasure sig, ∀ j : ι, 0 < (sig j).weightReal (x j) :=
    ae_all_iff.mpr fun j ↦
      (Measure.quasiMeasurePreserving_eval (fun i ↦ (sig i).refMeasure) j).tendsto_ae
        ((sig j).ae_pos_weightReal)
  filter_upwards [hae] with x hx
  rw [mixedWeightReal_apply]
  exact Finset.prod_pos fun j _ ↦ hx j

/-- `mixedWeightReal sig x` is strictly positive whenever every coordinate satisfies
`(sig j).IsInterior (x j)`. -/
theorem mixedWeightReal_pos (x : MixedDomain sig) (hx : ∀ j : ι, (sig j).IsInterior (x j)) :
    0 < mixedWeightReal sig x := by
  rw [mixedWeightReal_apply]
  exact Finset.prod_pos fun j _ ↦ (sig j).weightReal_pos (hx j)

/-- Boundary disproof for the `(0, ∞)` codomain of the mixed Chebyshev weight: `π √(x - x²)`
vanishes at `x = 0` and `x = 1`, so no real number is its multiplicative inverse there, and
`unitChebyshevWeightReal` and `mixedWeightReal ![.alg]` evaluate to `0` at the endpoints. -/
theorem erratum_d1_chebyshev_weight_boundary :
    let x0 : MixedDomain ![BasisKind.alg] :=
      fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => (0 : unitInterval)
    let x1 : MixedDomain ![BasisKind.alg] :=
      fun ⟨i, hi⟩ ↦ match i, hi with | 0, _ => (1 : unitInterval)
    unitInterval.unitChebyshevWeightReal 0 = 0 ∧
      ¬ (0 < unitInterval.unitChebyshevWeightReal 0) ∧
      unitInterval.unitChebyshevWeightReal 1 = 0 ∧
      ¬ (0 < unitInterval.unitChebyshevWeightReal 1) ∧
      (∀ y : ℝ, y * (Real.pi * Real.sqrt (((0 : unitInterval) : ℝ) -
        ((0 : unitInterval) : ℝ) ^ 2)) ≠ 1) ∧
      (∀ y : ℝ, y * (Real.pi * Real.sqrt (((1 : unitInterval) : ℝ) -
        ((1 : unitInterval) : ℝ) ^ 2)) ≠ 1) ∧
      mixedWeightReal ![BasisKind.alg] x0 = 0 ∧
      ¬ (0 < mixedWeightReal ![BasisKind.alg] x0) ∧
      mixedWeightReal ![BasisKind.alg] x1 = 0 ∧
      ¬ (0 < mixedWeightReal ![BasisKind.alg] x1) := by
  intro x0 x1
  refine ⟨by simp, by simp, by simp, by simp, fun y ↦ by simp, fun y ↦ by simp, ?_, ?_, ?_, ?_⟩
  · simp [mixedWeightReal_apply, x0]
  · simp [mixedWeightReal_apply, x0]
  · simp [mixedWeightReal_apply, x1]
  · simp [mixedWeightReal_apply, x1]

/-- Product orthonormality probability measure on `MixedDomain sig`. -/
@[reducible, expose]
def mixedMeasure : Measure (MixedDomain sig) :=
  Measure.pi fun j ↦ (sig j).measure

/-- Defining equation for `mixedMeasure`. -/
theorem mixedMeasure_def : mixedMeasure sig = Measure.pi fun j ↦ (sig j).measure := by
  unfold mixedMeasure
  rfl

/-- `mixedMeasure sig` is a probability measure. -/
theorem isProbabilityMeasure_mixedMeasure : IsProbabilityMeasure (mixedMeasure sig) :=
  inferInstance

/-- `mixedMeasure sig` assigns positive measure to every nonempty open set. -/
theorem isOpenPosMeasure_mixedMeasure : Measure.IsOpenPosMeasure (mixedMeasure sig) :=
  inferInstance

/-- Product weight identification: `mixedMeasure sig` equals `mixedRefMeasure sig` weighted by
`mixedWeightReal sig`. -/
theorem mixedMeasure_eq_withDensity :
    mixedMeasure sig =
      (mixedRefMeasure sig).withDensity (fun x ↦ ENNReal.ofReal (mixedWeightReal sig x)) := by
  have hmeas : ∀ j : ι,
      (sig j).measure =
        (sig j).refMeasure.withDensity (fun x ↦ ENNReal.ofReal ((sig j).weightReal x)) :=
    fun j ↦ (sig j).measure_eq_withDensity
  have hsigma : ∀ j : ι,
      SigmaFinite ((sig j).refMeasure.withDensity
        (fun x ↦ ENNReal.ofReal ((sig j).weightReal x))) := fun j ↦ by
    rw [← hmeas j]
    infer_instance
  rw [mixedMeasure_def, mixedRefMeasure_def]
  simp_rw [hmeas]
  rw [TauCeti.pi_withDensity (fun j ↦ (sig j).refMeasure)
    (fun j ↦ ((sig j).measurable_weightReal).ennreal_ofReal)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mixedWeightReal_apply, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
    (sig j).weightReal_nonneg (x j)]

/-- Bochner integration against `mixedMeasure sig` equals weighted integration against
`mixedRefMeasure sig` with density `mixedWeightReal sig`. -/
theorem integral_mixedMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : MixedDomain sig → E) :
    ∫ x, f x ∂mixedMeasure sig = ∫ x, mixedWeightReal sig x • f x ∂mixedRefMeasure sig := by
  rw [mixedMeasure_eq_withDensity sig,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_mixedWeightReal sig).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mixedWeightReal_nonneg sig x)]

/-- Continuous mixed tensor-product basis function `\phi_{\mathbf{k}}^{\mathbf{d}}` in
`C(MixedDomain sig, ℂ)`. -/
def mixedModeFun (k : MixedIndex sig) : C(MixedDomain sig, ℂ) :=
  piContinuousMap (fun j ↦ (sig j).modeFun) k

/-- Defining equation for `mixedModeFun`. -/
theorem mixedModeFun_def (k : MixedIndex sig) :
    ⇑(mixedModeFun sig k) = fun x ↦ ∏ j : ι, (sig j).modeFun (k j) (x j) := by
  unfold mixedModeFun
  exact piContinuousMap_def (fun j ↦ (sig j).modeFun) k

/-- Identification of `mixedModeFun sig` with `piContinuousMap`. -/
theorem mixedModeFun_eq_piContinuousMap :
    mixedModeFun sig = piContinuousMap (fun j ↦ (sig j).modeFun) := by
  ext k x
  rw [mixedModeFun_def, piContinuousMap_apply]

/-- Pointwise evaluation of `mixedModeFun`. -/
@[simp, grind =]
theorem mixedModeFun_apply (k : MixedIndex sig) (x : MixedDomain sig) :
    mixedModeFun sig k x = ∏ j : ι, (sig j).modeFun (k j) (x j) := by
  rw [mixedModeFun_def]

/-- The zeroth mixed basis function is the constant function `1`. -/
@[simp]
theorem mixedModeFun_zero : mixedModeFun sig 0 = 1 := by
  ext x
  simp

/-- Conjugating `mixedModeFun sig k` applies `BasisKind.conjIdx` coordinatewise. -/
theorem star_mixedModeFun (k : MixedIndex sig) :
    star (mixedModeFun sig k) = mixedModeFun sig (fun j ↦ (sig j).conjIdx (k j)) := by
  ext x
  simp only [ContinuousMap.coe_star, Pi.star_apply, mixedModeFun_apply, star_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hs := congrArg (fun f : C((sig j).Domain, ℂ) ↦ f (x j)) ((sig j).star_modeFun (k j))
  simpa using hs

/-- Pointwise norm bound `‖mixedModeFun sig k x‖ ≤ (√2) ^ Fintype.card ι`. -/
theorem norm_mixedModeFun_apply_le (k : MixedIndex sig) (x : MixedDomain sig) :
    ‖mixedModeFun sig k x‖ ≤ Real.sqrt 2 ^ Fintype.card ι := by
  rw [mixedModeFun_apply, norm_prod]
  calc
    ∏ j : ι, ‖(sig j).modeFun (k j) (x j)‖ ≤ ∏ _j : ι, Real.sqrt 2 :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        fun j _ ↦ (sig j).norm_modeFun_apply_le (k j) (x j)
    _ = Real.sqrt 2 ^ Fintype.card ι := by
      rw [Finset.prod_const, Finset.card_univ]

/-- Uniform norm bound `‖mixedModeFun sig k‖ ≤ (√2) ^ Fintype.card ι`. -/
theorem norm_mixedModeFun_le (k : MixedIndex sig) :
    ‖mixedModeFun sig k‖ ≤ Real.sqrt 2 ^ Fintype.card ι :=
  (ContinuousMap.norm_le _ (pow_nonneg (Real.sqrt_nonneg 2) _)).2
    (norm_mixedModeFun_apply_le sig k)

/-- The canonical mixed tensor-product Hilbert basis `\mathcal{B}^{\mathbf{d}}` of
`L²(mixedMeasure sig)`. -/
def mixedHilbertBasis :
    HilbertBasis (MixedIndex sig) ℂ (Lp ℂ 2 (mixedMeasure sig)) :=
  TauCeti.piHilbertBasis fun j ↦ (sig j).hilbertBasis

/-- Defining equation for `mixedHilbertBasis`. -/
theorem mixedHilbertBasis_def :
    mixedHilbertBasis sig = TauCeti.piHilbertBasis fun j ↦ (sig j).hilbertBasis := by
  unfold mixedHilbertBasis
  rfl

/-- Each vector of `mixedHilbertBasis sig` equals the `L²` class of `mixedModeFun sig k`. -/
theorem mixedHilbertBasis_eq_toLp (k : MixedIndex sig) :
    mixedHilbertBasis sig k =
      ContinuousMap.toLp 2 (mixedMeasure sig) ℂ (mixedModeFun sig k) := by
  rw [mixedHilbertBasis_def, mixedModeFun_eq_piContinuousMap]
  exact piHilbertBasis_eq_toLp_piContinuousMap (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).modeFun)
    (fun j n ↦ (sig j).hilbertBasis_eq_toLp n) k

/-- Almost-everywhere representative of `mixedHilbertBasis sig k`. -/
theorem coeFn_mixedHilbertBasis (k : MixedIndex sig) :
    ⇑(mixedHilbertBasis sig k) =ᵐ[mixedMeasure sig] fun x ↦ mixedModeFun sig k x := by
  rw [mixedHilbertBasis_eq_toLp]
  exact ContinuousMap.coeFn_toLp (mixedMeasure sig) (mixedModeFun sig k)

/-- The zeroth vector of `mixedHilbertBasis sig` is `1` almost everywhere. -/
theorem mixedHilbertBasis_zero_ae_one :
    ∀ᵐ x ∂mixedMeasure sig, mixedHilbertBasis sig 0 x = 1 := by
  rw [mixedHilbertBasis_def]
  exact piHilbertBasis_zero_ae_one (fun j ↦ (sig j).measure)
    (fun j ↦ (sig j).hilbertBasis) (fun j ↦ (sig j).hilbertBasis_zero_ae_one)

/-- Integral formula for the `k`-th basis coefficient in `mixedHilbertBasis sig`. -/
theorem mixedHilbertBasis_repr_eq_integral (f : Lp ℂ 2 (mixedMeasure sig))
    (k : MixedIndex sig) :
    (mixedHilbertBasis sig).repr f k =
      ∫ x, star (mixedModeFun sig k x) * f x ∂mixedMeasure sig := by
  rw [← basisCoeff_apply, basisCoeff_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mixedHilbertBasis sig k] with x hx
  rw [hx]

/-- The Hilbert-basis Wiener space `\mathcal{A}(\mathbb{D}^{\mathbf{d}}, \omega^{\mathbf{d}})`
associated to the mixed basis `mixedHilbertBasis sig`. -/
def mixedWienerSubmodule : Submodule ℂ (Lp ℂ 2 (mixedMeasure sig)) :=
  wienerSubmodule (mixedHilbertBasis sig)

/-- Defining equation for `mixedWienerSubmodule`. -/
theorem mixedWienerSubmodule_def :
    mixedWienerSubmodule sig = wienerSubmodule (mixedHilbertBasis sig) := by
  unfold mixedWienerSubmodule
  rfl

/-- Characterization of membership in `mixedWienerSubmodule sig`. -/
theorem mem_mixedWienerSubmodule_iff (f : Lp ℂ 2 (mixedMeasure sig)) :
    f ∈ mixedWienerSubmodule sig ↔
      Summable (fun k : MixedIndex sig ↦ ‖(mixedHilbertBasis sig).repr f k‖) := by
  rw [mixedWienerSubmodule_def, mem_wienerSubmodule_iff]

/-- Every mixed basis vector belongs to `mixedWienerSubmodule sig`. -/
theorem basis_mem_mixedWienerSubmodule (k : MixedIndex sig) :
    mixedHilbertBasis sig k ∈ mixedWienerSubmodule sig := by
  rw [mixedWienerSubmodule_def]
  exact basis_mem_wienerSubmodule (mixedHilbertBasis sig) k

/-- Every finite mixed mode span is contained in `mixedWienerSubmodule sig`. -/
theorem modeSpanLp_le_mixedWienerSubmodule (I : Finset (MixedIndex sig)) :
    modeSpanLp (mixedHilbertBasis sig) (I : Set (MixedIndex sig)) ≤ mixedWienerSubmodule sig := by
  rw [mixedWienerSubmodule_def]
  exact modeSpanLp_le_wienerSubmodule (mixedHilbertBasis sig) I

/-- The Wiener `ℓ¹` norm on `L²(mixedMeasure sig)` with respect to `mixedHilbertBasis sig`. -/
def mixedWienerNorm (f : Lp ℂ 2 (mixedMeasure sig)) : ℝ :=
  wienerNorm (mixedHilbertBasis sig) f

/-- Defining equation for `mixedWienerNorm`. -/
theorem mixedWienerNorm_def (f : Lp ℂ 2 (mixedMeasure sig)) :
    mixedWienerNorm sig f = wienerNorm (mixedHilbertBasis sig) f := by
  unfold mixedWienerNorm
  rfl

/-- `mixedWienerNorm sig` is always nonnegative. -/
theorem mixedWienerNorm_nonneg (f : Lp ℂ 2 (mixedMeasure sig)) : 0 ≤ mixedWienerNorm sig f := by
  rw [mixedWienerNorm_def]
  exact wienerNorm_nonneg (mixedHilbertBasis sig) f

@[simp]
theorem mixedWienerNorm_zero : mixedWienerNorm sig 0 = 0 := by
  rw [mixedWienerNorm_def, wienerNorm_zero]

@[simp]
theorem mixedWienerNorm_basis (k : MixedIndex sig) :
    mixedWienerNorm sig (mixedHilbertBasis sig k) = 1 := by
  rw [mixedWienerNorm_def, wienerNorm_basis]

/-- Triangle inequality for `mixedWienerNorm sig` on `mixedWienerSubmodule sig`. -/
theorem mixedWienerNorm_add_le {f g : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) (hg : g ∈ mixedWienerSubmodule sig) :
    mixedWienerNorm sig (f + g) ≤ mixedWienerNorm sig f + mixedWienerNorm sig g := by
  rw [mixedWienerSubmodule_def] at hf hg
  simp_rw [mixedWienerNorm_def]
  exact wienerNorm_add_le (mixedHilbertBasis sig) hf hg

/-- Positive homogeneity of `mixedWienerNorm sig`. -/
theorem mixedWienerNorm_smul (c : ℂ) (f : Lp ℂ 2 (mixedMeasure sig)) :
    mixedWienerNorm sig (c • f) = ‖c‖ * mixedWienerNorm sig f := by
  simp_rw [mixedWienerNorm_def]
  exact wienerNorm_smul (mixedHilbertBasis sig) c f

/-- On `mixedWienerSubmodule sig`, `mixedWienerNorm sig f = 0` characterizes `f = 0`. -/
theorem mixedWienerNorm_eq_zero_iff {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) :
    mixedWienerNorm sig f = 0 ↔ f = 0 := by
  rw [mixedWienerSubmodule_def] at hf
  rw [mixedWienerNorm_def]
  exact wienerNorm_eq_zero_iff (mixedHilbertBasis sig) hf

/-- The continuous representative of `f ∈ mixedWienerSubmodule sig` in
`C(MixedDomain sig, ℂ)`. -/
def mixedWienerRep (f : Lp ℂ 2 (mixedMeasure sig)) : C(MixedDomain sig, ℂ) :=
  wienerContinuousRep (mixedHilbertBasis sig) (mixedModeFun sig) f

/-- Defining equation for `mixedWienerRep`. -/
theorem mixedWienerRep_def (f : Lp ℂ 2 (mixedMeasure sig)) :
    mixedWienerRep sig f = wienerContinuousRep (mixedHilbertBasis sig) (mixedModeFun sig) f := by
  unfold mixedWienerRep
  rfl

@[simp]
theorem mixedWienerRep_basis (k : MixedIndex sig) :
    mixedWienerRep sig (mixedHilbertBasis sig k) = mixedModeFun sig k := by
  rw [mixedWienerRep_def, wienerContinuousRep_basis]

/-- Sup-norm bound `‖mixedWienerRep sig f‖ ≤ (√2) ^ Fintype.card ι * mixedWienerNorm sig f`
on `mixedWienerSubmodule sig`. -/
theorem norm_mixedWienerRep_le {f : Lp ℂ 2 (mixedMeasure sig)}
    (hf : f ∈ mixedWienerSubmodule sig) :
    ‖mixedWienerRep sig f‖ ≤ Real.sqrt 2 ^ Fintype.card ι * mixedWienerNorm sig f := by
  rw [mixedWienerSubmodule_def] at hf
  rw [mixedWienerRep_def, mixedWienerNorm_def]
  exact norm_wienerContinuousRep_le (mixedHilbertBasis sig) (mixedModeFun sig)
    (norm_mixedModeFun_le sig) hf

/-- Space of continuous mixed polynomials `\mathcal{T}_{\mathcal{I}}(\mathcal{B}^{\mathbf{d}})`
supported on `I : Set (MixedIndex sig)`. -/
def mixedPolySubmodule (I : Set (MixedIndex sig)) : Submodule ℂ C(MixedDomain sig, ℂ) :=
  polySubmodule (mixedModeFun sig) I

/-- Defining equation for `mixedPolySubmodule`. -/
theorem mixedPolySubmodule_def (I : Set (MixedIndex sig)) :
    mixedPolySubmodule sig I = polySubmodule (mixedModeFun sig) I := by
  unfold mixedPolySubmodule
  rfl

end

end MixedTensorDefs

end Papers.arxiv_2306_09174
