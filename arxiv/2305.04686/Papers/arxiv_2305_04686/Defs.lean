module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Fiedler, Michael Gnewuch, Christian
   Weiß, "New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices",
   arXiv:2305.04686v1, https://arxiv.org/abs/2305.04686v1, DOI:
   https://doi.org/10.1007/978-3-031-59762-6_11. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BracketingCover.Basic
public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.NumberTheory.BracketingCover.SharpUpperBound
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.RiemannZeta
import TauCeti.Probability.Independence.InfinitePi

/-!
# Core Definitions for Discrepancy of Double-Infinite Random Matrices

This module defines the probabilistic, combinatorial, and analytic objects used throughout the
formalization of extreme and star discrepancy bounds for double-infinite random matrices:

1. **Double-infinite random matrices and canonical probability space**: row projections `rowVec`,
   finite prefix matrices `prefixMatrix`, the uniform distribution `unitIntervalUniform` on
   `[0, 1)`, the i.i.d. uniform matrix predicate `IsDoubleInfiniteUniform` (with row independence,
   cube pushforward, indicator moment formulas, and almost-sure range in `[0, 1)`), and the
   canonical infinite-product probability space witness `doubleInfiniteUniformMeasure`.
2. **Dyadic chaining sequences and discrepancy constants**: the weight sequence `bSeq`, the
   dimension-dependent sequences `aExt`, `aStar`, and `aAW`, and the aggregated constants
   `constB`, `constAExt`, `constAStar`, and `constAAW`, together with positivity, monotonicity,
   summability, and initial-term lower bounds.
3. **Real Riemann zeta function and base-2 logarithm**: `realZeta` on `(1, ∞)` with Dirichlet
   series representations, strict antitonicity, continuity, unique solution `zetaInvTwo` of
   `realZeta α = 2`, and `log2` helpers.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_04686

open MeasureTheory ProbabilityTheory NumberTheory.BracketingCover

/-! ### 1. Double-Infinite Random Matrices & Canonical Probability Space -/

/-- The `n`-th row vector of length `s` extracted from a double-infinite random matrix `X`. -/
@[nolint defsWithUnderscore]
def rowVec {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n s : ℕ) (ω : Ω) : Fin s → ℝ :=
  fun j ↦ X n j.val ω

/-- Definitional equation for `rowVec`. -/
theorem rowVec_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n s : ℕ) :
    rowVec X n s = fun ω j ↦ X n j.val ω := by rfl

/-- Evaluation of `rowVec` at a sample point and coordinate index. -/
@[simp]
theorem rowVec_apply {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n s : ℕ) (ω : Ω) (j : Fin s) :
    rowVec X n s ω j = X n j.val ω := by rfl

/-- The `N × s` upper-left prefix matrix of a double-infinite random matrix `X`. -/
@[nolint defsWithUnderscore]
def prefixMatrix {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (N s : ℕ) (ω : Ω) : Fin N → Fin s → ℝ :=
  fun i j ↦ X i.val j.val ω

/-- Definitional equation for `prefixMatrix`. -/
theorem prefixMatrix_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (N s : ℕ) :
    prefixMatrix X N s = fun ω i j ↦ X i.val j.val ω := by rfl

/-- Entrywise evaluation of `prefixMatrix`. -/
@[simp]
theorem prefixMatrix_apply {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (N s : ℕ) (ω : Ω) (i : Fin N)
    (j : Fin s) : prefixMatrix X N s ω i j = X i.val j.val ω := by rfl

/-- Each row of `prefixMatrix` equals the corresponding `rowVec`. -/
theorem prefixMatrix_row_eq {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (N s : ℕ) (ω : Ω) (i : Fin N) :
    prefixMatrix X N s ω i = rowVec X i.val s ω := by rfl

/-- The uniform probability measure on `[0, 1)`, given by Lebesgue measure restricted to
`Set.Ico 0 1`. -/
@[nolint defsWithUnderscore]
noncomputable def unitIntervalUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

/-- Definitional equation for `unitIntervalUniform`. -/
theorem unitIntervalUniform_def :
    unitIntervalUniform = volume.restrict (Set.Ico (0 : ℝ) 1) := by rfl

/-- `unitIntervalUniform` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIntervalUniform :
    IsProbabilityMeasure unitIntervalUniform := by
  constructor
  rw [unitIntervalUniform_def, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num

/-- `unitIntervalUniform` agrees with Lebesgue measure restricted to `[0, 1]`. -/
theorem unitIntervalUniform_eq_Icc :
    unitIntervalUniform = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitIntervalUniform_def]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

/-- `unitIntervalUniform` assigns full mass `1` to `[0, 1)`. -/
theorem unitIntervalUniform_Ico : unitIntervalUniform (Set.Ico (0 : ℝ) 1) = 1 := by
  rw [unitIntervalUniform_def, Measure.restrict_apply measurableSet_Ico, Set.inter_self,
    Real.volume_Ico]
  norm_num

/-- `unitIntervalUniform` assigns full mass `1` to `[0, 1]`. -/
theorem unitIntervalUniform_Icc : unitIntervalUniform (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [unitIntervalUniform_eq_Icc, Measure.restrict_apply measurableSet_Icc, Set.inter_self,
    Real.volume_Icc]
  norm_num

/-- A double-infinite array `X` of real random variables is i.i.d. uniform on `[0, 1)` under `P`
when all entries are mutually independent, measurable, and distributed as `unitIntervalUniform`. -/
@[nolint defsWithUnderscore]
def IsDoubleInfiniteUniform {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → ℕ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P ∧
    ∀ n s, Measurable (X n s) ∧ P.map (X n s) = unitIntervalUniform

/-- Definitional equation for `IsDoubleInfiniteUniform`. -/
theorem isDoubleInfiniteUniform_def {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → ℕ → Ω → ℝ)
    (P : Measure Ω) :
    IsDoubleInfiniteUniform X P =
      (ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P ∧
        ∀ n s, Measurable (X n s) ∧ P.map (X n s) = unitIntervalUniform) := by rfl

/-- Characterization of `IsDoubleInfiniteUniform`. -/
@[simp]
theorem isDoubleInfiniteUniform_iff {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ}
    {P : Measure Ω} :
    IsDoubleInfiniteUniform X P ↔
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P ∧
        ∀ n s, Measurable (X n s) ∧ P.map (X n s) = unitIntervalUniform := by rfl

/-- Entries of an i.i.d. uniform double-infinite matrix are mutually independent. -/
theorem IsDoubleInfiniteUniform.iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) :
    ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P := (isDoubleInfiniteUniform_iff.1 h).1

/-- Each entry of an i.i.d. uniform double-infinite matrix is measurable. -/
theorem IsDoubleInfiniteUniform.measurable {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ) :
    Measurable (X n s) := ((isDoubleInfiniteUniform_iff.1 h).2 n s).1

/-- Each entry of an i.i.d. uniform double-infinite matrix has law `unitIntervalUniform`. -/
theorem IsDoubleInfiniteUniform.map_eq {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ) :
    P.map (X n s) = unitIntervalUniform := ((isDoubleInfiniteUniform_iff.1 h).2 n s).2

/-- Any measure supporting an i.i.d. uniform double-infinite matrix is a probability measure. -/
theorem IsDoubleInfiniteUniform.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) :
    IsProbabilityMeasure P := by
  constructor
  have hmap : P.map (X 0 0) Set.univ = 1 := by rw [h.map_eq 0 0, measure_univ]
  rwa [Measure.map_apply (h.measurable 0 0) MeasurableSet.univ, Set.preimage_univ] at hmap

/-- Each row vector `rowVec X n s` is measurable. -/
theorem IsDoubleInfiniteUniform.measurable_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ) :
    Measurable (rowVec X n s) :=
  measurable_pi_iff.2 fun j ↦ h.measurable n j.val

/-- Each finite prefix matrix `prefixMatrix X N s` is measurable. -/
theorem IsDoubleInfiniteUniform.measurable_prefixMatrix {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (N s : ℕ) :
    Measurable (prefixMatrix X N s) :=
  measurable_pi_iff.2 fun i ↦ h.measurable_rowVec i.val s

/-- The row vectors `(rowVec X n s)_{n ∈ ℕ}` of fixed length `s` are mutually independent. -/
theorem IsDoubleInfiniteUniform.iIndepFun_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (s : ℕ) :
    ProbabilityTheory.iIndepFun (fun n ↦ rowVec X n s) P := by
  classical
  have := h.isProbabilityMeasure
  let block (n : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (Fin s)).image (fun j ↦ (n, j.val))
  have hmem_block : ∀ (n : ℕ) (j : Fin s), (n, j.val) ∈ block n := fun n j ↦
    Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint block) := by
    intro m n hmn
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpm hpn
    rcases Finset.mem_image.1 hpm with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.1 hpn with ⟨j₂, _, hEq⟩
    exact hmn (Prod.mk.inj hEq).1.symm
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun F sets hsets ↦ ?_
  induction F using Finset.induction with
  | empty => simp
  | insert n₀ F' hn₀ ih =>
    have hdisj_union : Disjoint (block n₀) (F'.biUnion block) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun n hn ↦ hdisj fun hEq ↦ hn₀ (hEq ▸ hn)
    have hind_two := h.iIndepFun.indepFun_finset (block n₀) (F'.biUnion block) hdisj_union
      fun p ↦ h.measurable p.1 p.2
    let Φ₁ : ((p : block n₀) → ℝ) → (Fin s → ℝ) :=
      fun u j ↦ u ⟨(n₀, j.val), hmem_block n₀ j⟩
    let Φ₂ : ((p : F'.biUnion block) → ℝ) → ((n : F') → (Fin s → ℝ)) :=
      fun u n j ↦ u ⟨(n.1, j.val), Finset.mem_biUnion.2 ⟨n.1, n.2, hmem_block n.1 j⟩⟩
    have hΦ₁ : Measurable Φ₁ := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have hΦ₂ : Measurable Φ₂ :=
      measurable_pi_iff.2 fun _ ↦ measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    let E : Set ((n : F') → (Fin s → ℝ)) := Set.univ.pi fun n : F' ↦ sets n.1
    have hmul := (hind_two.comp hΦ₁ hΦ₂).measure_inter_preimage_eq_mul (sets n₀) E
      (hsets n₀ (Finset.mem_insert_self n₀ F'))
      (.univ_pi fun n ↦ hsets n.1 (Finset.mem_insert_of_mem n.2))
    have hcomp₁ : Φ₁ ∘ (fun ω (p : block n₀) ↦ X p.1.1 p.1.2 ω) = rowVec X n₀ s := by
      funext ω j; rfl
    have hcomp₂ :
        (Φ₂ ∘ (fun ω (p : F'.biUnion block) ↦ X p.1.1 p.1.2 ω)) ⁻¹' E =
          ⋂ n ∈ F', rowVec X n s ⁻¹' sets n := by
      ext ω; simp [E, Φ₂, rowVec_def]
    rw [hcomp₁, hcomp₂] at hmul
    rw [Finset.set_biInter_insert, hmul, Finset.prod_insert hn₀,
      ih fun n hn ↦ hsets n (Finset.mem_insert_of_mem hn)]

/-- Each row vector `rowVec X n s` has pushforward distribution `unitCubeMeasure s`. -/
theorem IsDoubleInfiniteUniform.map_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (s n : ℕ) :
    P.map (rowVec X n s) = unitCubeMeasure s := by
  have := h.isProbabilityMeasure
  have hinj : Function.Injective (fun j : Fin s ↦ (n, j.val)) := fun a b hEq ↦
    Fin.ext (Prod.mk.inj hEq).2
  have hrow_indep : ProbabilityTheory.iIndepFun (fun j : Fin s ↦ X n j.val) P :=
    h.iIndepFun.precomp hinj
  have hmap : P.map (rowVec X n s) = Measure.pi fun j : Fin s ↦ P.map (X n j.val) :=
    hrow_indep.map_fun_eq_pi_map fun j ↦ (h.measurable n j.val).aemeasurable
  rw [hmap]
  simp_rw [h.map_eq, unitIntervalUniform_eq_Icc]
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi, ← closedUnitCube_eq_pi_Icc,
    ← unitCubeMeasure_def]

/-- The probability that `rowVec X n s` lies in a measurable subset `I ⊆ [0, 1]^s` equals the
Lebesgue measure `volume I`. -/
theorem IsDoubleInfiniteUniform.measure_rowVec_preimage {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ)
    {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) (hsub : I ⊆ closedUnitCube s) :
    P (rowVec X n s ⁻¹' I) = volume I := by
  rw [← Measure.map_apply (h.measurable_rowVec n s) hI, h.map_rowVec s n,
    unitCubeMeasure_apply_of_subset hI hsub]

/-- The real-valued probability that `rowVec X n s` lies in a measurable subset `I ⊆ [0, 1]^s`
equals `volume.real I`. -/
theorem IsDoubleInfiniteUniform.measureReal_rowVec_preimage {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ)
    {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) (hsub : I ⊆ closedUnitCube s) :
    P.real (rowVec X n s ⁻¹' I) = volume.real I := by
  simp only [Measure.real, h.measure_rowVec_preimage n s hI hsub]

/-- Expectation of the indicator of a measurable subset `I ⊆ [0, 1]^s` evaluated at `rowVec`. -/
theorem IsDoubleInfiniteUniform.integral_indicator_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ)
    {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) (hsub : I ⊆ closedUnitCube s) :
    ∫ ω, I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) ∂P = volume.real I := by
  have hmeas : AEStronglyMeasurable (I.indicator (1 : (Fin s → ℝ) → ℝ)) (P.map (rowVec X n s)) :=
    (measurable_const.indicator hI).aestronglyMeasurable
  rw [← integral_map (h.measurable_rowVec n s).aemeasurable hmeas, h.map_rowVec s n,
    integral_indicator_one_unitCubeMeasure hI hsub]

private lemma integrable_indicator_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ)
    {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) :
    Integrable (fun ω ↦ I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω)) P := by
  have := h.isProbabilityMeasure
  refine Integrable.of_bound
    (((measurable_const.indicator hI).comp (h.measurable_rowVec n s)).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : rowVec X n s ω ∈ I <;> simp [hω]

/-- A centered indicator `1_I(rowVec X n s) - volume.real I` has zero expectation. -/
theorem IsDoubleInfiniteUniform.integral_centered_indicator_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ)
    {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) (hsub : I ⊆ closedUnitCube s) :
    ∫ ω, (I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) - volume.real I) ∂P = 0 := by
  have := h.isProbabilityMeasure
  rw [integral_sub (integrable_indicator_rowVec h n s hI) (integrable_const _),
    h.integral_indicator_rowVec n s hI hsub, integral_const, probReal_univ, one_smul, sub_self]

/-- The variance (second centered moment) of `1_I(rowVec X n s)` is
`volume.real I * (1 - volume.real I)`. -/
theorem IsDoubleInfiniteUniform.integral_sq_centered_indicator_rowVec {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P)
    (n s : ℕ) {I : Set (Fin s → ℝ)} (hI : MeasurableSet I) (hsub : I ⊆ closedUnitCube s) :
    ∫ ω, (I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) - volume.real I) ^ 2 ∂P =
      volume.real I * (1 - volume.real I) := by
  have := h.isProbabilityMeasure
  have hpoint :
      ∀ ω, (I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) - volume.real I) ^ 2 =
        (1 - 2 * volume.real I) * I.indicator (1 : (Fin s → ℝ) → ℝ) (rowVec X n s ω) +
          (volume.real I) ^ 2 := by
    intro ω
    by_cases hω : rowVec X n s ω ∈ I
    · simp [hω]; ring
    · simp [hω]
  simp_rw [hpoint]
  rw [integral_add ((integrable_indicator_rowVec h n s hI).const_mul _) (integrable_const _),
    integral_const_mul, h.integral_indicator_rowVec n s hI hsub, integral_const, probReal_univ,
    one_smul]
  ring

/-- Almost surely, every entry `X n s ω` of an i.i.d. uniform matrix lies in `[0, 1)`. -/
theorem IsDoubleInfiniteUniform.ae_mem_Ico {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) :
    ∀ᵐ ω ∂P, ∀ n s, X n s ω ∈ Set.Ico (0 : ℝ) 1 := by
  have := h.isProbabilityMeasure
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro s
  have hmeas : MeasurableSet (X n s ⁻¹' Set.Ico (0 : ℝ) 1) :=
    measurableSet_Ico.preimage (h.measurable n s)
  have hprob : P (X n s ⁻¹' Set.Ico (0 : ℝ) 1) = 1 := by
    rw [← Measure.map_apply (h.measurable n s) measurableSet_Ico, h.map_eq n s,
      unitIntervalUniform_Ico]
  rw [ae_iff]
  rw [show {ω | ¬X n s ω ∈ Set.Ico (0 : ℝ) 1} = (X n s ⁻¹' Set.Ico (0 : ℝ) 1)ᶜ from rfl,
    measure_compl hmeas (measure_ne_top P _), measure_univ, hprob, tsub_self]

/-- Almost surely, every coordinate of `rowVec X n s ω` lies in `[0, 1)`. -/
theorem IsDoubleInfiniteUniform.ae_mem_unitCube_rowVec {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} {P : Measure Ω} (h : IsDoubleInfiniteUniform X P) (n s : ℕ) :
    ∀ᵐ ω ∂P, ∀ i : Fin s, rowVec X n s ω i ∈ Set.Ico (0 : ℝ) 1 :=
  h.ae_mem_Ico.mono fun _ hω i ↦ hω n i.val

/-- The canonical infinite-product probability measure on `ℕ × ℕ → ℝ` with i.i.d. uniform `[0, 1)`
marginals. -/
@[nolint defsWithUnderscore]
noncomputable def doubleInfiniteUniformMeasure : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ unitIntervalUniform)

/-- Definitional equation for `doubleInfiniteUniformMeasure`. -/
theorem doubleInfiniteUniformMeasure_def :
    doubleInfiniteUniformMeasure =
      Measure.infinitePi (fun _ : ℕ × ℕ ↦ unitIntervalUniform) := by rfl

/-- `doubleInfiniteUniformMeasure` is a probability measure. -/
instance instIsProbabilityMeasureDoubleInfiniteUniformMeasure :
    IsProbabilityMeasure doubleInfiniteUniformMeasure := by
  rw [doubleInfiniteUniformMeasure_def]
  infer_instance

/-- The `(n, s)`-th coordinate evaluation map on the canonical infinite-product space
`ℕ × ℕ → ℝ`. -/
@[nolint defsWithUnderscore]
def doubleInfiniteUniformCoord (n s : ℕ) (ω : ℕ × ℕ → ℝ) : ℝ :=
  ω (n, s)

/-- Definitional equation for `doubleInfiniteUniformCoord`. -/
theorem doubleInfiniteUniformCoord_def (n s : ℕ) :
    doubleInfiniteUniformCoord n s = fun ω : ℕ × ℕ → ℝ ↦ ω (n, s) := by rfl

/-- Evaluation of `doubleInfiniteUniformCoord`. -/
@[simp]
theorem doubleInfiniteUniformCoord_apply (n s : ℕ) (ω : ℕ × ℕ → ℝ) :
    doubleInfiniteUniformCoord n s ω = ω (n, s) := by rfl

/-- Non-vacuity witness: the canonical coordinate projections on `doubleInfiniteUniformMeasure`
form an i.i.d. uniform double-infinite random matrix. -/
theorem isDoubleInfiniteUniform_doubleInfiniteUniformCoord :
    IsDoubleInfiniteUniform doubleInfiniteUniformCoord doubleInfiniteUniformMeasure := by
  refine ⟨?_, fun n s ↦ ⟨measurable_pi_apply (n, s), ?_⟩⟩
  · simpa [doubleInfiniteUniformMeasure_def, doubleInfiniteUniformCoord_def] using
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ × ℕ ↦ unitIntervalUniform)
  · simpa [doubleInfiniteUniformMeasure_def, doubleInfiniteUniformCoord_def] using
      (Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ ↦ unitIntervalUniform) (n, s))

/-! ### 2. Dyadic Chaining Sequences & Discrepancy Constants -/

/-- Sum of an integer-indexed sequence starting at `-1`: `f (-1) + ∑' k : ℕ, f k`. -/
@[nolint defsWithUnderscore]
noncomputable def sumFromNegOne (f : ℤ → ℝ) : ℝ :=
  f (-1) + ∑' k : ℕ, f (k : ℤ)

/-- Definitional equation for `sumFromNegOne`. -/
theorem sumFromNegOne_def (f : ℤ → ℝ) :
    sumFromNegOne f = f (-1) + ∑' k : ℕ, f (k : ℤ) := by rfl

/-- Nonnegativity of `sumFromNegOne` for nonnegative sequences. -/
theorem sumFromNegOne_nonneg {f : ℤ → ℝ} (hf : ∀ k : ℤ, 0 ≤ f k) :
    0 ≤ sumFromNegOne f :=
  add_nonneg (hf (-1)) (tsum_nonneg fun k ↦ hf k)

/-- Monotonicity of `sumFromNegOne` for summable sequences. -/
theorem sumFromNegOne_mono {f g : ℤ → ℝ} (hfg : ∀ k : ℤ, f k ≤ g k)
    (hf : Summable (fun k : ℕ ↦ f (k : ℤ))) (hg : Summable (fun k : ℕ ↦ g (k : ℤ))) :
    sumFromNegOne f ≤ sumFromNegOne g :=
  add_le_add (hfg (-1)) (hf.tsum_le_tsum (fun k ↦ hfg k) hg)

/-- Any finite prefix `f (-1) + ∑ k ∈ range m, f k` is bounded above by `sumFromNegOne f` when
`f` is nonnegative and summable on `ℕ`. -/
theorem partial_sum_le_sumFromNegOne {f : ℤ → ℝ} (hf : ∀ k : ℤ, 0 ≤ f k)
    (hsumm : Summable (fun k : ℕ ↦ f (k : ℤ))) (m : ℕ) :
    f (-1) + ∑ k ∈ Finset.range m, f (k : ℤ) ≤ sumFromNegOne f :=
  add_le_add_right (hsumm.sum_le_tsum (Finset.range m) fun k _ ↦ hf k) (f (-1))

/-- The universal weight sequence `b_k` for `k ≥ -1`: `b_{-1} = b_0 = 3` and
`b_k = 2^{-k+3} (1 - 2^{-k})` for `k > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def bSeq (k : ℤ) : ℝ :=
  if k ≤ 0 then 3 else (2 : ℝ) ^ (-k + 3) * (1 - (2 : ℝ) ^ (-k))

/-- Definitional equation for `bSeq`. -/
theorem bSeq_def (k : ℤ) :
    bSeq k = if k ≤ 0 then 3 else (2 : ℝ) ^ (-k + 3) * (1 - (2 : ℝ) ^ (-k)) := by rfl

/-- Value of `bSeq` at `k = -1`. -/
@[simp]
theorem bSeq_neg_one : bSeq (-1) = 3 := by simp [bSeq_def]

/-- Value of `bSeq` at `k = 0`. -/
@[simp]
theorem bSeq_zero : bSeq 0 = 3 := by simp [bSeq_def]

/-- Value of `bSeq` at `k = 1`. -/
@[simp]
theorem bSeq_one : bSeq 1 = 2 := by rw [bSeq_def]; norm_num

/-- Formula for `bSeq k` when `0 < k`. -/
theorem bSeq_of_pos {k : ℤ} (hk : 0 < k) :
    bSeq k = (2 : ℝ) ^ (-k + 3) * (1 - (2 : ℝ) ^ (-k)) := by
  rw [bSeq_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hk)

/-- Positivity of `bSeq k` for every integer `k`. -/
theorem bSeq_pos (k : ℤ) : 0 < bSeq k := by
  rw [bSeq_def]
  split_ifs with hk
  · positivity
  · have hlt : (2 : ℝ) ^ (-k) < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by omega)
    exact mul_pos (by positivity) (sub_pos.mpr hlt)

/-- Nonnegativity of `bSeq k` for every integer `k`. -/
theorem bSeq_nonneg (k : ℤ) : 0 ≤ bSeq k := (bSeq_pos k).le

private lemma bSeq_eq_eight_mul_of_pos {k : ℤ} (hk : 0 < k) :
    bSeq k = 8 * (2 : ℝ) ^ (-k) * (1 - (2 : ℝ) ^ (-k)) := by
  rw [bSeq_of_pos hk, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  ring

/-- Exponential upper bound `b_k ≤ 8 * 2^{-k}` for every integer `k`. -/
theorem bSeq_le_eight_mul_zpow (k : ℤ) : bSeq k ≤ 8 * (2 : ℝ) ^ (-k) := by
  by_cases hk : k ≤ 0
  · rw [bSeq_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-k) := one_le_zpow₀ (by norm_num) (by omega)
    linarith
  · rw [bSeq_eq_eight_mul_of_pos (not_le.mp hk)]
    nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (-k)]

private lemma bSeq_succ_eq_four_mul {k : ℕ} (hk : 1 ≤ k) :
    bSeq ((k + 1 : ℕ) : ℤ) = 4 * (2 : ℝ) ^ (-(k : ℤ)) * (1 - (2 : ℝ) ^ (-(k : ℤ)) / 2) := by
  rw [bSeq_eq_eight_mul_of_pos (by omega)]
  have hhalf : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) / 2 := by
    rw [show -((k + 1 : ℕ) : ℤ) = -(k : ℤ) + (-1) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [hhalf]; ring

private lemma four_mul_bSeq_succ_le_three_mul (k : ℕ) :
    4 * bSeq ((k + 1 : ℕ) : ℤ) ≤ 3 * bSeq (k : ℤ) := by
  rcases k with _ | k
  · simp [bSeq_zero, bSeq_one]; norm_num
  · rw [bSeq_succ_eq_four_mul (by omega), bSeq_eq_eight_mul_of_pos (by omega)]
    set u : ℝ := (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 2 :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega : -((k + 1 : ℕ) : ℤ) ≤ -1)).trans
        (by norm_num)
    nlinarith

private lemma twelve_mul_bSeq_succ_le_seven_mul {k : ℕ} (hk : 2 ≤ k) :
    12 * bSeq ((k + 1 : ℕ) : ℤ) ≤ 7 * bSeq (k : ℤ) := by
  rw [bSeq_succ_eq_four_mul (by omega), bSeq_eq_eight_mul_of_pos (by omega)]
  set u : ℝ := (2 : ℝ) ^ (-(k : ℤ))
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ 1 / 4 :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega : -(k : ℤ) ≤ -2)).trans (by norm_num)
  nlinarith

/-- The sequence `k ↦ bSeq k` is antitone on `ℕ`. -/
theorem bSeq_antitone_nat : Antitone (fun k : ℕ ↦ bSeq (k : ℤ)) :=
  antitone_nat_of_succ_le fun k ↦ by
    linarith [four_mul_bSeq_succ_le_three_mul k, bSeq_pos (k : ℤ)]

/-- Dimension-dependent sequence `a_{k,s}` for the extreme discrepancy bound. -/
@[nolint defsWithUnderscore]
noncomputable def aExt (k : ℤ) (s : ℕ) : ℝ :=
  bSeq k *
    (Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2)) / (s : ℝ) +
      2 * Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 2) + 1)))

/-- Definitional equation for `aExt`. -/
theorem aExt_def (k : ℤ) (s : ℕ) :
    aExt k s =
      bSeq k *
        (Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k.toNat + 2)) / (s : ℝ) +
          2 * Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 2) + 1))) := by rfl

/-- Boundary identity `aExt (-1) s = aExt 0 s`. -/
theorem aExt_neg_one (s : ℕ) : aExt (-1) s = aExt 0 s := by simp [aExt_def]

/-- Dimension-dependent sequence `a_{k,s}^*` for the star discrepancy bound. -/
@[nolint defsWithUnderscore]
noncomputable def aStar (k : ℤ) (s : ℕ) : ℝ :=
  bSeq k *
    (Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)))

/-- Definitional equation for `aStar`. -/
theorem aStar_def (k : ℤ) (s : ℕ) :
    aStar k s =
      bSeq k *
        (Real.log (gpwConstant s * (2 : ℝ) ^ (k.toNat + 2) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1))) := by rfl

/-- Boundary identity `aStar (-1) s = aStar 0 s`. -/
theorem aStar_neg_one (s : ℕ) : aStar (-1) s = aStar 0 s := by simp [aStar_def]

/-- Dimension-dependent sequence `a_{k,s}^{AW}` corresponding to the Aistleitner–Weimar scheme
with explicit dimension dependence retained. -/
@[nolint defsWithUnderscore]
noncomputable def aAW (k : ℤ) (s : ℕ) : ℝ :=
  bSeq k *
    (Real.log ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
      Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1)))

/-- Definitional equation for `aAW`. -/
theorem aAW_def (k : ℤ) (s : ℕ) :
    aAW k s =
      bSeq k *
        (Real.log ((2 : ℝ) ^ (k.toNat + 1) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
          Real.log (4 * Real.exp 1 * ((2 : ℝ) ^ (k.toNat + 1) + 1))) := by rfl

/-- Boundary identity `aAW (-1) s = aAW 0 s`. -/
theorem aAW_neg_one (s : ℕ) : aAW (-1) s = aAW 0 s := by simp [aAW_def]

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma twenty_four_div_ten_le_exp_one : (24 / 10 : ℝ) ≤ Real.exp 1 := by
  have h4 : (5 / 4 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]) 4
  rw [← Real.exp_nat_mul] at h4
  norm_num at h4
  linarith

private lemma one_lt_two_mul_sqrt_two_div_pi : 1 < 2 * Real.sqrt (2 / Real.pi) := by
  have hpi_lt : Real.pi < 4 := lt_trans Real.pi_lt_d2 (by norm_num)
  have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
    rw [div_lt_div_iff₀ (by norm_num) Real.pi_pos]; linarith
  have h2 : (1 : ℝ) < (2 * Real.sqrt (2 / Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
  nlinarith [Real.sqrt_nonneg (2 / Real.pi)]

private lemma one_lt_gpw_sq_div_pi_mul_pow (m s : ℕ) :
    1 < gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (m + 2) := by
  have hC : (1 : ℝ) ≤ gpwConstant s ^ 2 := by nlinarith [one_le_gpwConstant s]
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ (m + 2) :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdiv : 1 < (4 : ℝ) / Real.pi :=
    (one_lt_div Real.pi_pos).2 (lt_trans Real.pi_lt_d2 (by norm_num))
  calc (1 : ℝ) < 1 / Real.pi * 4 := by simpa [div_eq_mul_inv, mul_comm] using hdiv
    _ ≤ gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (m + 2) := by gcongr

private lemma one_lt_gpw_mul_pow_mul_sqrt (m s : ℕ) :
    1 < gpwConstant s * (2 : ℝ) ^ (m + 2) * Real.sqrt (2 / Real.pi) := by
  have hC : (1 : ℝ) ≤ gpwConstant s := one_le_gpwConstant s
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 2) :=
    (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  calc (1 : ℝ) < 1 * 2 * Real.sqrt (2 / Real.pi) := by
        simpa using one_lt_two_mul_sqrt_two_div_pi
    _ ≤ gpwConstant s * (2 : ℝ) ^ (m + 2) * Real.sqrt (2 / Real.pi) := by gcongr

private lemma one_lt_pow_mul_sqrt (m : ℕ) :
    1 < (2 : ℝ) ^ (m + 1) * Real.sqrt (2 / Real.pi) := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (m + 1) :=
    (show (2 : ℝ) = (2 : ℝ) ^ 1 by norm_num).trans_le
      (pow_le_pow_right₀ (by norm_num) (by omega))
  exact one_lt_two_mul_sqrt_two_div_pi.trans_le (by gcongr)

private lemma one_lt_mul_exp_one_mul_pow_add_one {c : ℝ} (hc : 2 ≤ c) (m : ℕ) :
    1 < c * Real.exp 1 * ((2 : ℝ) ^ m + 1) := by
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have hce : (4 : ℝ) ≤ c * Real.exp 1 := by nlinarith [two_le_exp_one]
  nlinarith

/-- Positivity of `aExt k s` for `1 ≤ s`. -/
theorem aExt_pos (k : ℤ) {s : ℕ} (hs : 1 ≤ s) : 0 < aExt k s := by
  rw [aExt_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h1 := Real.log_pos (one_lt_gpw_sq_div_pi_mul_pow k.toNat s)
  have h2 := Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 2) le_rfl (k.toNat + 2))
  exact mul_pos (bSeq_pos k) (add_pos (div_pos h1 hs_pos) (by linarith))

/-- Nonnegativity of `aExt k s` for all `k : ℤ` and `s : ℕ`. -/
theorem aExt_nonneg (k : ℤ) (s : ℕ) : 0 ≤ aExt k s := by
  rw [aExt_def]
  have h1 := (Real.log_pos (one_lt_gpw_sq_div_pi_mul_pow k.toNat s)).le
  have h2 := (Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 2) le_rfl (k.toNat + 2))).le
  exact mul_nonneg (bSeq_nonneg k) (add_nonneg (div_nonneg h1 (Nat.cast_nonneg s)) (by linarith))

/-- Positivity of `aStar k s` for `1 ≤ s`. -/
theorem aStar_pos (k : ℤ) {s : ℕ} (hs : 1 ≤ s) : 0 < aStar k s := by
  rw [aStar_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h1 := Real.log_pos (one_lt_gpw_mul_pow_mul_sqrt k.toNat s)
  have h2 := Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 2) le_rfl (k.toNat + 1))
  exact mul_pos (bSeq_pos k) (add_pos (div_pos h1 hs_pos) h2)

/-- Nonnegativity of `aStar k s` for all `k : ℤ` and `s : ℕ`. -/
theorem aStar_nonneg (k : ℤ) (s : ℕ) : 0 ≤ aStar k s := by
  rw [aStar_def]
  have h1 := (Real.log_pos (one_lt_gpw_mul_pow_mul_sqrt k.toNat s)).le
  have h2 := (Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 2) le_rfl (k.toNat + 1))).le
  exact mul_nonneg (bSeq_nonneg k) (add_nonneg (div_nonneg h1 (Nat.cast_nonneg s)) h2)

/-- Positivity of `aAW k s` for `1 ≤ s`. -/
theorem aAW_pos (k : ℤ) {s : ℕ} (hs : 1 ≤ s) : 0 < aAW k s := by
  rw [aAW_def]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h1 := Real.log_pos (one_lt_pow_mul_sqrt k.toNat)
  have h2 := Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 4) (by norm_num) (k.toNat + 1))
  exact mul_pos (bSeq_pos k) (add_pos (div_pos h1 hs_pos) h2)

/-- Nonnegativity of `aAW k s` for all `k : ℤ` and `s : ℕ`. -/
theorem aAW_nonneg (k : ℤ) (s : ℕ) : 0 ≤ aAW k s := by
  rw [aAW_def]
  have h1 := (Real.log_pos (one_lt_pow_mul_sqrt k.toNat)).le
  have h2 :=
    (Real.log_pos (one_lt_mul_exp_one_mul_pow_add_one (c := 4) (by norm_num) (k.toNat + 1))).le
  exact mul_nonneg (bSeq_nonneg k) (add_nonneg (div_nonneg h1 (Nat.cast_nonneg s)) h2)

private lemma log_two_mul_exp_succ_sub_le (m : ℕ) :
    Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (m + 1) + 1)) -
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) ≤ Real.log 2 := by
  have hle :
      2 * Real.exp 1 * ((2 : ℝ) ^ (m + 1) + 1) ≤ (2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) * 2 := by
    rw [pow_succ]; nlinarith [Real.exp_pos 1]
  have hlog := Real.log_le_log (by positivity) hle
  have hmul :
      Real.log ((2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) * 2) =
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ m + 1)) + Real.log 2 :=
    Real.log_mul (by positivity) (by norm_num)
  linarith

/-- For fixed `1 ≤ s`, the sequence `k ↦ aExt k s` is antitone on `ℕ`. -/
theorem aExt_antitone_nat {s : ℕ} (hs : 1 ≤ s) :
    Antitone (fun k : ℕ ↦ aExt (k : ℤ) s) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [aExt_def, aExt_def]
  simp only [Int.toNat_natCast]
  set f₀ : ℝ :=
    Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) / (s : ℝ) +
      2 * Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1))
  set f₁ : ℝ :=
    Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 1 + 2)) / (s : ℝ) +
      2 * Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 2) + 1))
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hC_pos : 0 < gpwConstant s := gpwConstant_pos s
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hdiff1 :
      Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 1 + 2)) -
        Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) = Real.log 2 := by
    have hmul :
        gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 1 + 2) =
          (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) * 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    rw [hmul, Real.log_mul (by positivity) (by norm_num)]; ring
  have hdiff2 :
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 2) + 1)) -
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ≤ Real.log 2 := by
    simpa [Nat.add_right_comm] using log_two_mul_exp_succ_sub_le (k + 2)
  have hf_diff : f₁ - f₀ ≤ 3 * Real.log 2 := by
    have hdiv : Real.log 2 / (s : ℝ) ≤ Real.log 2 :=
      div_le_self (Real.log_nonneg (by norm_num)) hs_ge
    have hsub : f₁ - f₀ =
        (Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 1 + 2)) -
          Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2))) / (s : ℝ) +
          2 * (Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 2) + 1)) -
            Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1))) := by simp only [f₀, f₁]; ring
    rw [hsub, hdiff1]; linarith
  have hf₀_ge : 9 * Real.log 2 ≤ f₀ := by
    have hterm1 : 0 ≤ Real.log (gpwConstant s ^ 2 / Real.pi * (2 : ℝ) ^ (k + 2)) / (s : ℝ) :=
      div_nonneg (Real.log_pos (one_lt_gpw_sq_div_pi_mul_pow k s)).le (Nat.cast_nonneg s)
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 2) :=
      (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num).trans_le
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have harg : (2 : ℝ) ^ 9 ≤ (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ^ 2 := by
      have h24 : (24 : ℝ) ≤ 2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1) := by
        nlinarith [twenty_four_div_ten_le_exp_one]
      nlinarith
    have hlog := Real.log_le_log (by norm_num) harg
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [show 2 * Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2) + 1)) ≤ f₀ by
      simp only [f₀]; linarith]
  have hb := four_mul_bSeq_succ_le_three_mul k
  have hb_pos := bSeq_pos ((k + 1 : ℕ) : ℤ)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith

/-- For fixed `1 ≤ s`, the sequence `k ↦ aStar k s` is antitone on `ℕ`. -/
theorem aStar_antitone_nat {s : ℕ} (hs : 1 ≤ s) :
    Antitone (fun k : ℕ ↦ aStar (k : ℤ) s) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [aStar_def, aStar_def]
  simp only [Int.toNat_natCast]
  set f₀ : ℝ :=
    Real.log (gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))
  set f₁ : ℝ :=
    Real.log (gpwConstant s * (2 : ℝ) ^ (k + 1 + 2) * Real.sqrt (2 / Real.pi)) / (s : ℝ) +
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1))
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hC_pos : 0 < gpwConstant s := gpwConstant_pos s
  have hdiff1 :
      Real.log (gpwConstant s * (2 : ℝ) ^ (k + 1 + 2) * Real.sqrt (2 / Real.pi)) -
        Real.log (gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) = Real.log 2 := by
    have hmul :
        gpwConstant s * (2 : ℝ) ^ (k + 1 + 2) * Real.sqrt (2 / Real.pi) =
          (gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi)) * 2 := by
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring
    rw [hmul, Real.log_mul (by positivity) (by norm_num)]; ring
  have hsub : f₁ - f₀ =
      Real.log 2 / (s : ℝ) +
        (Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1)) -
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))) := by
    have h1 : f₁ - f₀ =
        (Real.log (gpwConstant s * (2 : ℝ) ^ (k + 1 + 2) * Real.sqrt (2 / Real.pi)) -
          Real.log (gpwConstant s * (2 : ℝ) ^ (k + 2) * Real.sqrt (2 / Real.pi))) / (s : ℝ) +
          (Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1 + 1) + 1)) -
            Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 1) + 1))) := by simp only [f₀, f₁]; ring
    rw [h1, hdiff1]
  rcases k with _ | k
  · have hterm1 : 0 ≤ Real.log (gpwConstant s * (2 : ℝ) ^ (0 + 2) * Real.sqrt (2 / Real.pi)) /
        (s : ℝ) :=
      div_nonneg (Real.log_pos (one_lt_gpw_mul_pow_mul_sqrt 0 s)).le (Nat.cast_nonneg s)
    have hdiff2 :
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1 + 1) + 1)) -
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1) + 1)) = Real.log (5 / 3 : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp; norm_num
    have hbound : 2 * (Real.log 2 + Real.log (5 / 3 : ℝ)) ≤
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1) + 1)) := by
      rw [show 2 * (Real.log 2 + Real.log (5 / 3 : ℝ)) = Real.log ((2 * (5 / 3 : ℝ)) ^ 2) by
        rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)]; push_cast; ring]
      apply Real.log_le_log (by norm_num)
      have he := two_le_exp_one; norm_num; linarith
    have hf₀_lb : Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (0 + 1) + 1)) ≤ f₀ := by
      simp only [f₀]; linarith
    have hdiv : Real.log 2 / (s : ℝ) ≤ Real.log 2 := div_le_self hlog2 hs_ge
    rw [hdiff2] at hsub
    have h2f : 2 * (f₁ - f₀) ≤ f₀ := by
      have hle : f₁ - f₀ ≤ Real.log 2 + Real.log (5 / 3 : ℝ) := by linarith [hsub, hdiv]
      exact (mul_le_mul_of_nonneg_left hle (by norm_num)).trans (hbound.trans hf₀_lb)
    simp only [Nat.cast_zero, zero_add, Nat.cast_one, bSeq_zero, bSeq_one]
    linarith [h2f]
  · rcases k with _ | k
    · have hb2 : bSeq ((1 + 1 : ℕ) : ℤ) = 3 / 2 := by rw [bSeq_of_pos (by norm_num)]; norm_num
      have h5 : (5 : ℝ) ≤ gpwConstant s * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi) := by
        have hhalf : (1 / 2 : ℝ) < 2 / Real.pi := by
          rw [div_lt_div_iff₀ (by norm_num) hpi_pos]
          linarith [lt_trans Real.pi_lt_d2 (by norm_num : (3.15 : ℝ) < 4)]
        have hsq : (25 : ℝ) ≤ (8 * Real.sqrt (2 / Real.pi)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
        have h8 : (5 : ℝ) ≤ 8 * Real.sqrt (2 / Real.pi) := by
          nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
        have hC : (1 : ℝ) ≤ gpwConstant s := one_le_gpwConstant s
        calc (5 : ℝ) ≤ 1 * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi) := by
              simpa [show (1 : ℝ) * (2 : ℝ) ^ (1 + 2) = 8 by norm_num] using h8
          _ ≤ gpwConstant s * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi) := by gcongr
      have h3log2 : 3 * Real.log 2 -
          Real.log (gpwConstant s * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi)) ≤
          Real.log (8 / 5 : ℝ) := by
        have h8 : 3 * Real.log 2 = Real.log 8 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; push_cast; ring
        rw [Real.log_div (by norm_num) (by norm_num)]
        linarith [Real.log_le_log (by norm_num) h5]
      have hdiv : (3 * Real.log 2 -
          Real.log (gpwConstant s * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi))) / (s : ℝ) ≤
          Real.log (8 / 5 : ℝ) :=
        (div_le_div_of_nonneg_right h3log2 (Nat.cast_nonneg s)).trans
          (div_le_self (Real.log_nonneg (by norm_num)) hs_ge)
      have hdiff2 :
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1 + 1) + 1)) -
            Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1)) = Real.log (9 / 5 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1; have : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'; field_simp; norm_num
      have hbound : Real.log (8 / 5 : ℝ) + 3 * Real.log (9 / 5 : ℝ) ≤
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1)) := by
        rw [show 3 * Real.log (9 / 5 : ℝ) = Real.log ((9 / 5 : ℝ) ^ 3) by
            rw [Real.log_pow]; push_cast; ring,
          ← Real.log_mul (by norm_num) (by norm_num)]
        apply Real.log_le_log (by norm_num)
        have he := two_le_exp_one; norm_num; linarith
      have hstep : 3 * (f₁ - f₀) - f₀ =
          (3 * Real.log 2 -
            Real.log (gpwConstant s * (2 : ℝ) ^ (1 + 2) * Real.sqrt (2 / Real.pi))) / (s : ℝ) +
            3 * (Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1 + 1) + 1)) -
              Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1))) -
            Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (1 + 1) + 1)) := by
        rw [hsub]; simp only [f₀]; ring
      rw [hdiff2] at hstep
      rw [hb2, show ((1 : ℕ) : ℤ) = 1 from rfl, bSeq_one]
      linarith
    · have hdiff2 :
          Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1 + 1) + 1)) -
            Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) ≤ Real.log 2 := by
        simpa [Nat.add_right_comm] using log_two_mul_exp_succ_sub_le (k + 2 + 1)
      have hf_diff : f₁ - f₀ ≤ 2 * Real.log 2 := by
        linarith [div_le_self hlog2 hs_ge]
      have hf₀_ge : 14 * Real.log 2 ≤ 5 * f₀ := by
        have hterm1 :
            0 ≤ Real.log (gpwConstant s * (2 : ℝ) ^ (k + 2 + 2) * Real.sqrt (2 / Real.pi)) /
              (s : ℝ) :=
          div_nonneg (Real.log_pos (one_lt_gpw_mul_pow_mul_sqrt (k + 2) s)).le (Nat.cast_nonneg s)
        have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 2 + 1) :=
          (show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num).trans_le
            (pow_le_pow_right₀ (by norm_num) (by omega))
        have h18 : (18 : ℝ) ≤ 2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1) := by
          nlinarith [two_le_exp_one]
        have harg : (2 : ℝ) ^ 14 ≤ (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) ^ 5 :=
          (show (2 : ℝ) ^ 14 ≤ (18 : ℝ) ^ 5 by norm_num).trans
            (pow_le_pow_left₀ (by norm_num) h18 5)
        have hlog := Real.log_le_log (by norm_num) harg
        rw [Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog
        linarith [show Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ (k + 2 + 1) + 1)) ≤ f₀ by
          simp only [f₀]; linarith]
      have hb := twelve_mul_bSeq_succ_le_seven_mul (k := k + 2) (by omega)
      have hb_pos := bSeq_pos ((k + 2 + 1 : ℕ) : ℤ)
      nlinarith

/-- The universal discrepancy constant `B = 2 (∑_{k=-1}^∞ √b_k)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def constB : ℝ :=
  2 * (sumFromNegOne (fun k ↦ Real.sqrt (bSeq k))) ^ 2

/-- Definitional equation for `constB`. -/
theorem constB_def :
    constB = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (bSeq k))) ^ 2 := by rfl

/-- The dimension-dependent extreme discrepancy constant `A_s = 2 (∑_{k=-1}^∞ √a_{k,s})^2`. -/
@[nolint defsWithUnderscore]
noncomputable def constAExt (s : ℕ) : ℝ :=
  2 * (sumFromNegOne (fun k ↦ Real.sqrt (aExt k s))) ^ 2

/-- Definitional equation for `constAExt`. -/
theorem constAExt_def (s : ℕ) :
    constAExt s = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (aExt k s))) ^ 2 := by rfl

/-- The dimension-dependent star discrepancy constant `A_s^* = 2 (∑_{k=-1}^∞ √a_{k,s}^*)^2`. -/
@[nolint defsWithUnderscore]
noncomputable def constAStar (s : ℕ) : ℝ :=
  2 * (sumFromNegOne (fun k ↦ Real.sqrt (aStar k s))) ^ 2

/-- Definitional equation for `constAStar`. -/
theorem constAStar_def (s : ℕ) :
    constAStar s = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (aStar k s))) ^ 2 := by rfl

/-- The dimension-dependent constant `A_s^{AW} = 2 (∑_{k=-1}^∞ √a_{k,s}^{AW})^2` for the
Aistleitner–Weimar comparison sequence. -/
@[nolint defsWithUnderscore]
noncomputable def constAAW (s : ℕ) : ℝ :=
  2 * (sumFromNegOne (fun k ↦ Real.sqrt (aAW k s))) ^ 2

/-- Definitional equation for `constAAW`. -/
theorem constAAW_def (s : ℕ) :
    constAAW s = 2 * (sumFromNegOne (fun k ↦ Real.sqrt (aAW k s))) ^ 2 := by rfl

private lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih]

/-- Summability of `k ↦ √(bSeq k)` on `ℕ`. -/
theorem summable_sqrt_bSeq : Summable (fun k : ℕ ↦ Real.sqrt (bSeq (k : ℤ))) := by
  have hgeom : Summable (fun k : ℕ ↦ Real.sqrt 8 * (Real.sqrt (1 / 2 : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_) hgeom
  calc Real.sqrt (bSeq (k : ℤ))
      ≤ Real.sqrt (8 * (2 : ℝ) ^ (-(k : ℤ))) := Real.sqrt_le_sqrt (bSeq_le_eight_mul_zpow k)
    _ = Real.sqrt (8 * (1 / 2 : ℝ) ^ k) := by rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    _ = Real.sqrt 8 * (Real.sqrt (1 / 2 : ℝ)) ^ k := by
        rw [Real.sqrt_mul (by norm_num), sqrt_pow_eq (by norm_num)]

private lemma nat_add_one_le_two_mul_pow (k : ℕ) : (k : ℝ) + 1 ≤ 2 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ((k + 2 : ℕ) : ℝ) + 1
          ≤ (3 / 2 : ℝ) * (((k + 1 : ℕ) : ℝ) + 1) := by push_cast; linarith
        _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ (k + 1)) := by nlinarith
        _ = 2 * (3 / 2 : ℝ) ^ (k + 2) := by rw [pow_succ]; ring

private lemma summable_sqrt_bSeq_mul_linear {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    Summable (fun k : ℕ ↦ Real.sqrt (bSeq (k : ℤ) * (C₀ + C₁ * k))) := by
  set M : ℝ := 16 * (C₀ + C₁)
  have hgeom : Summable (fun k : ℕ ↦ Real.sqrt M * (Real.sqrt (3 / 4 : ℝ)) ^ k) :=
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _)
      (by rw [Real.sqrt_lt' (by norm_num)]; norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_) hgeom
  have hlin : C₀ + C₁ * (k : ℝ) ≤ (C₀ + C₁) * (2 * (3 / 2 : ℝ) ^ k) :=
    (by nlinarith : C₀ + C₁ * (k : ℝ) ≤ (C₀ + C₁) * ((k : ℝ) + 1)).trans
      (mul_le_mul_of_nonneg_left (nat_add_one_le_two_mul_pow k) (by positivity))
  have hb : bSeq (k : ℤ) ≤ 8 * (1 / 2 : ℝ) ^ k := by
    simpa [zpow_neg, zpow_natCast, one_div, inv_pow] using bSeq_le_eight_mul_zpow (k : ℤ)
  have hbound : bSeq (k : ℤ) * (C₀ + C₁ * (k : ℝ)) ≤ M * (3 / 4 : ℝ) ^ k := by
    calc bSeq (k : ℤ) * (C₀ + C₁ * (k : ℝ))
        ≤ (8 * (1 / 2 : ℝ) ^ k) * ((C₀ + C₁) * (2 * (3 / 2 : ℝ) ^ k)) := by gcongr
      _ = M * ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ k := by rw [mul_pow]; ring
      _ = M * (3 / 4 : ℝ) ^ k := by norm_num
  calc Real.sqrt (bSeq (k : ℤ) * (C₀ + C₁ * (k : ℝ)))
      ≤ Real.sqrt (M * (3 / 4 : ℝ) ^ k) := Real.sqrt_le_sqrt hbound
    _ = Real.sqrt M * (Real.sqrt (3 / 4 : ℝ)) ^ k := by
        rw [Real.sqrt_mul (by positivity), sqrt_pow_eq (by norm_num)]

private lemma summable_sqrt_bSeq_mul_log_pair {A B c : ℝ} (hA : 0 < A) (hB : 0 < B) (hc : 0 ≤ c)
    (s r₁ r₂ : ℕ) :
    Summable (fun k : ℕ ↦ Real.sqrt (bSeq (k : ℤ) *
      (Real.log (A * (2 : ℝ) ^ (k + r₁)) / (s : ℝ) +
        c * Real.log (B * ((2 : ℝ) ^ (k + r₂) + 1))))) := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set C₀ : ℝ :=
    (|Real.log A| + (r₁ : ℝ) * Real.log 2) / (s : ℝ) +
      c * (|Real.log (2 * B)| + (r₂ : ℝ) * Real.log 2)
  set C₁ : ℝ := Real.log 2 / (s : ℝ) + c * Real.log 2
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) (fun k ↦ ?_)
    (summable_sqrt_bSeq_mul_linear (C₀ := C₀) (C₁ := C₁) (by positivity) (by positivity))
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ (bSeq_nonneg k)
  have h1 : Real.log (A * (2 : ℝ) ^ (k + r₁)) ≤
      |Real.log A| + ((k : ℝ) + (r₁ : ℝ)) * Real.log 2 := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_pow, Nat.cast_add]
    linarith [le_abs_self (Real.log A)]
  have h2 : Real.log (B * ((2 : ℝ) ^ (k + r₂) + 1)) ≤
      |Real.log (2 * B)| + ((k : ℝ) + (r₂ : ℝ)) * Real.log 2 := by
    have hle : B * ((2 : ℝ) ^ (k + r₂) + 1) ≤ (2 * B) * (2 : ℝ) ^ (k + r₂) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k + r₂) := one_le_pow₀ (by norm_num)
      nlinarith
    have hlog := Real.log_le_log (by positivity) hle
    have hmul :
        Real.log ((2 * B) * (2 : ℝ) ^ (k + r₂)) =
          Real.log (2 * B) + ((k : ℝ) + (r₂ : ℝ)) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_add]
    linarith [le_abs_self (Real.log (2 * B))]
  have h1' := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg s)
  have h2' := mul_le_mul_of_nonneg_left h2 hc
  simp only [C₀, C₁]
  linarith [show (|Real.log A| + ((k : ℝ) + (r₁ : ℝ)) * Real.log 2) / (s : ℝ) =
    (|Real.log A| + (r₁ : ℝ) * Real.log 2) / (s : ℝ) + Real.log 2 / (s : ℝ) * (k : ℝ) by ring]

/-- Summability of `k ↦ √(aExt k s)` on `ℕ`. -/
theorem summable_sqrt_aExt (s : ℕ) :
    Summable (fun k : ℕ ↦ Real.sqrt (aExt (k : ℤ) s)) := by
  have hC : 0 < gpwConstant s := gpwConstant_pos s
  have hpi : 0 < Real.pi := Real.pi_pos
  simpa [aExt_def] using
    summable_sqrt_bSeq_mul_log_pair (A := gpwConstant s ^ 2 / Real.pi) (B := 2 * Real.exp 1)
      (c := 2) (by positivity) (by positivity) (by norm_num) s 2 2

/-- Summability of `k ↦ √(aStar k s)` on `ℕ`. -/
theorem summable_sqrt_aStar (s : ℕ) :
    Summable (fun k : ℕ ↦ Real.sqrt (aStar (k : ℤ) s)) := by
  have hC : 0 < gpwConstant s := gpwConstant_pos s
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs := summable_sqrt_bSeq_mul_log_pair (A := gpwConstant s * Real.sqrt (2 / Real.pi))
    (B := 2 * Real.exp 1) (c := 1) (by positivity) (by positivity) (by norm_num) s 2 1
  refine hs.congr fun k ↦ ?_
  rw [aStar_def]
  simp only [Int.toNat_natCast, one_mul]
  ring_nf

/-- Summability of `k ↦ √(aAW k s)` on `ℕ`. -/
theorem summable_sqrt_aAW (s : ℕ) :
    Summable (fun k : ℕ ↦ Real.sqrt (aAW (k : ℤ) s)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs := summable_sqrt_bSeq_mul_log_pair (A := Real.sqrt (2 / Real.pi))
    (B := 4 * Real.exp 1) (c := 1) (by positivity) (by positivity) (by norm_num) s 1 1
  refine hs.congr fun k ↦ ?_
  rw [aAW_def]
  simp only [Int.toNat_natCast, one_mul]
  ring_nf

private lemma eight_mul_le_two_mul_sumFromNegOne_sq (f : ℤ → ℝ)
    (h0 : f 0 = f (-1)) (hnonneg : 0 ≤ f (-1))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (f (k : ℤ)))) :
    8 * f (-1) ≤ 2 * (sumFromNegOne (fun k ↦ Real.sqrt (f k))) ^ 2 := by
  have htsum : Real.sqrt (f 0) ≤ ∑' k : ℕ, Real.sqrt (f (k : ℤ)) :=
    hsumm.le_tsum 0 fun _ _ ↦ Real.sqrt_nonneg _
  have hsum : 2 * Real.sqrt (f (-1)) ≤ sumFromNegOne (fun k ↦ Real.sqrt (f k)) := by
    rw [sumFromNegOne_def, ← h0]; linarith
  have hsq := pow_le_pow_left₀ (by positivity) hsum 2
  rw [mul_pow, Real.sq_sqrt hnonneg] at hsq
  linarith

/-- Lower bound `8 * b_{-1} ≤ B` from retaining only the `k = -1, 0` terms. -/
theorem eight_mul_bSeq_neg_one_le_constB : 8 * bSeq (-1) ≤ constB := by
  rw [constB_def]
  exact eight_mul_le_two_mul_sumFromNegOne_sq bSeq (by simp) (bSeq_nonneg (-1)) summable_sqrt_bSeq

/-- Lower bound `8 * a_{-1,s} ≤ A_s` for the extreme discrepancy constant when `1 ≤ s`. -/
theorem eight_mul_aExt_neg_one_le_constAExt {s : ℕ} (hs : 1 ≤ s) :
    8 * aExt (-1) s ≤ constAExt s := by
  rw [constAExt_def]
  exact eight_mul_le_two_mul_sumFromNegOne_sq (fun k ↦ aExt k s) (aExt_neg_one s).symm
    (aExt_pos (-1) hs).le (summable_sqrt_aExt s)

/-- Lower bound `8 * a_{-1,s}^* ≤ A_s^*` for the star discrepancy constant when `1 ≤ s`. -/
theorem eight_mul_aStar_neg_one_le_constAStar {s : ℕ} (hs : 1 ≤ s) :
    8 * aStar (-1) s ≤ constAStar s := by
  rw [constAStar_def]
  exact eight_mul_le_two_mul_sumFromNegOne_sq (fun k ↦ aStar k s) (aStar_neg_one s).symm
    (aStar_pos (-1) hs).le (summable_sqrt_aStar s)

/-- Positivity of `constB`. -/
theorem constB_pos : 0 < constB :=
  lt_of_lt_of_le (by linarith [bSeq_pos (-1)]) eight_mul_bSeq_neg_one_le_constB

/-- Positivity of `constAExt s` for `1 ≤ s`. -/
theorem constAExt_pos {s : ℕ} (hs : 1 ≤ s) : 0 < constAExt s :=
  lt_of_lt_of_le (by linarith [aExt_pos (-1) hs]) (eight_mul_aExt_neg_one_le_constAExt hs)

/-- Positivity of `constAStar s` for `1 ≤ s`. -/
theorem constAStar_pos {s : ℕ} (hs : 1 ≤ s) : 0 < constAStar s :=
  lt_of_lt_of_le (by linarith [aStar_pos (-1) hs]) (eight_mul_aStar_neg_one_le_constAStar hs)

/-- Positivity of `constAAW s` for `1 ≤ s`. -/
theorem constAAW_pos {s : ℕ} (hs : 1 ≤ s) : 0 < constAAW s := by
  have h8 := eight_mul_le_two_mul_sumFromNegOne_sq (fun k ↦ aAW k s) (aAW_neg_one s).symm
    (aAW_pos (-1) hs).le (summable_sqrt_aAW s)
  rw [← constAAW_def] at h8
  linarith [aAW_pos (-1) hs]

/-! ### 3. Real Riemann Zeta Function & Base-2 Logarithm -/

/-- The real-valued Riemann zeta function `α ↦ Re(ζ(α))`. -/
@[nolint defsWithUnderscore]
noncomputable def realZeta (α : ℝ) : ℝ :=
  (riemannZeta (α : ℂ)).re

/-- Definitional equation for `realZeta`. -/
theorem realZeta_def (α : ℝ) : realZeta α = (riemannZeta (α : ℂ)).re := by rfl

/-- Dirichlet series representation `∑_{n=0}^∞ n^{-α} = ζ(α)` for `1 < α`. -/
theorem hasSum_realZeta {α : ℝ} (hα : 1 < α) :
    HasSum (fun n : ℕ ↦ (n : ℝ) ^ (-α)) (realZeta α) :=
  TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hα

/-- Shifted Dirichlet series representation `∑_{n=0}^∞ (n + 2)^{-α} = ζ(α) - 1` for `1 < α`. -/
theorem hasSum_realZeta_sub_one {α : ℝ} (hα : 1 < α) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) ^ (-α)) (realZeta α - 1) := by
  have h1 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) (realZeta α) :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hα
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) 1).2 h1
  have hsum0 : ∑ i ∈ Finset.range 1, ((i : ℝ) + 1) ^ (-α) = 1 := by simp
  rw [hsum0] at hshift
  refine hshift.congr_fun fun n ↦ ?_
  push_cast; ring_nf

/-- Positivity `0 < ζ(α) - 1` for `1 < α`. -/
theorem realZeta_sub_one_pos {α : ℝ} (hα : 1 < α) : 0 < realZeta α - 1 := by
  have hsum := hasSum_realZeta_sub_one hα
  have hle : ((0 + 2 : ℕ) : ℝ) ^ (-α) ≤ realZeta α - 1 := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum 0 fun _ _ ↦ by positivity
  linarith [show (0 : ℝ) < ((0 + 2 : ℕ) : ℝ) ^ (-α) by positivity]

/-- The real Riemann zeta function is strictly decreasing on `(1, ∞)`. -/
theorem strictAntiOn_realZeta : StrictAntiOn realZeta (Set.Ioi 1) := by
  intro α hα β hβ hαβ
  have hsumα := hasSum_realZeta_sub_one hα
  have hsumβ := hasSum_realZeta_sub_one hβ
  have hterm : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ^ (-β) < ((n + 2 : ℕ) : ℝ) ^ (-α) := fun n ↦
    Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (show 1 < n + 2 by omega)) (by linarith)
  have hlt : realZeta β - 1 < realZeta α - 1 := by
    rw [← hsumα.tsum_eq, ← hsumβ.tsum_eq]
    exact hsumβ.summable.tsum_lt_tsum (i := 0) (fun n ↦ (hterm n).le) (hterm 0) hsumα.summable
  linarith

/-- The real Riemann zeta function is injective on `(1, ∞)`. -/
theorem injOn_realZeta : Set.InjOn realZeta (Set.Ioi 1) :=
  strictAntiOn_realZeta.injOn

/-- The real Riemann zeta function is continuous on `(1, ∞)`. -/
theorem continuousOn_realZeta : ContinuousOn realZeta (Set.Ioi 1) := by
  intro α hα
  have hne : (α : ℂ) ≠ 1 := by
    intro hEq
    have hre := congrArg Complex.re hEq
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    exact (ne_of_gt (Set.mem_Ioi.1 hα)) hre
  exact (Complex.continuous_re.continuousAt.comp
    ((differentiableAt_riemannZeta hne).continuousAt.comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt

/-- Basel identity `realZeta 2 = π^2 / 6`. -/
theorem realZeta_two : realZeta 2 = Real.pi ^ 2 / 6 := by
  rw [realZeta_def, Complex.ofReal_ofNat, riemannZeta_two]
  norm_cast

/-- Upper bound `realZeta 2 < 2`. -/
theorem realZeta_two_lt_two : realZeta 2 < 2 := by
  rw [realZeta_two]
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

private lemma two_lt_realZeta_101_div_100 : 2 < realZeta (101 / 100 : ℝ) := by
  have hsum : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(101 / 100 : ℝ)))
      (realZeta (101 / 100 : ℝ)) :=
    TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re (by norm_num)
  have hbern : (4 : ℝ) < (25 / 24 : ℝ) ^ (100 : ℕ) := by
    have h1 : (1 : ℝ) + (100 : ℕ) * (1 / 24 : ℝ) ≤ (1 + 1 / 24 : ℝ) ^ (100 : ℕ) :=
      one_add_mul_le_pow (by norm_num) 100
    norm_num at h1 ⊢
  have hrpow_lt : (4 : ℝ) ^ (1 / 100 : ℝ) < 25 / 24 := by
    have hlt := Real.rpow_lt_rpow (by norm_num) hbern (by norm_num : (0 : ℝ) < 1 / 100)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((100 : ℕ) : ℝ) * (1 / 100 : ℝ) = 1 by norm_num, Real.rpow_one] at hlt
  have hinv_lt : (24 / 25 : ℝ) < (4 : ℝ) ^ (-(1 / 100 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), show (24 / 25 : ℝ) = (25 / 24 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by positivity) hrpow_lt
  have hterm : ∀ k ∈ Finset.range 4,
      (24 / 25 : ℝ) * ((k : ℝ) + 1)⁻¹ < ((k : ℝ) + 1) ^ (-(101 / 100 : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpow_ge : (4 : ℝ) ^ (-(1 / 100 : ℝ)) ≤ ((k : ℝ) + 1) ^ (-(1 / 100 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast Finset.mem_range.1 hk) (by norm_num)
    rw [show -(101 / 100 : ℝ) = -(1 / 100 : ℝ) + (-1 : ℝ) by ring,
      Real.rpow_add hk_pos, Real.rpow_neg_one]
    nlinarith [inv_pos.2 hk_pos]
  have hfin_lt := Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩ hterm
  have hfin_eq : ∑ k ∈ Finset.range 4, (24 / 25 : ℝ) * ((k : ℝ) + 1)⁻¹ = 2 := by
    simp [Finset.sum_range_succ]; norm_num
  have hle_tsum :
      ∑ k ∈ Finset.range 4, ((k : ℝ) + 1) ^ (-(101 / 100 : ℝ)) ≤ realZeta (101 / 100 : ℝ) := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum (Finset.range 4) fun _ _ ↦ by positivity
  linarith

/-- There is a unique `α > 1` satisfying `realZeta α = 2`. -/
theorem existsUnique_realZeta_eq_two : ∃! α ∈ Set.Ioi (1 : ℝ), realZeta α = 2 := by
  have hsub : Set.Icc (101 / 100 : ℝ) 2 ⊆ Set.Ioi 1 := fun x hx ↦
    lt_of_lt_of_le (by norm_num) hx.1
  rcases intermediate_value_Icc' (by norm_num) (continuousOn_realZeta.mono hsub)
      ⟨realZeta_two_lt_two.le, two_lt_realZeta_101_div_100.le⟩ with ⟨α, hα_mem, hα_eq⟩
  refine ⟨α, ⟨hsub hα_mem, hα_eq⟩, fun β ⟨hβ_mem, hβ_eq⟩ ↦ ?_⟩
  exact injOn_realZeta hβ_mem (hsub hα_mem) (hβ_eq.trans hα_eq.symm)

/-- The unique real number `α > 1` with `realZeta α = 2` (denoted `ζ⁻¹(2)`). -/
@[nolint defsWithUnderscore]
noncomputable def zetaInvTwo : ℝ :=
  Classical.choose existsUnique_realZeta_eq_two

/-- Definitional equation for `zetaInvTwo`. -/
theorem zetaInvTwo_def :
    zetaInvTwo = Classical.choose existsUnique_realZeta_eq_two := by rfl

/-- `zetaInvTwo` lies in `(1, ∞)`. -/
theorem one_lt_zetaInvTwo : 1 < zetaInvTwo :=
  (Classical.choose_spec existsUnique_realZeta_eq_two).1.1

/-- `realZeta zetaInvTwo = 2`. -/
theorem realZeta_zetaInvTwo : realZeta zetaInvTwo = 2 :=
  (Classical.choose_spec existsUnique_realZeta_eq_two).1.2

/-- Characterization `realZeta α < 2 ↔ zetaInvTwo < α` for `1 < α`. -/
theorem realZeta_lt_two_iff {α : ℝ} (hα : 1 < α) :
    realZeta α < 2 ↔ zetaInvTwo < α := by
  rw [← realZeta_zetaInvTwo]
  exact strictAntiOn_realZeta.lt_iff_gt hα one_lt_zetaInvTwo

/-- Upper bound `zetaInvTwo < 2`. -/
theorem zetaInvTwo_lt_two : zetaInvTwo < 2 :=
  (realZeta_lt_two_iff (by norm_num)).mp realZeta_two_lt_two

/-- Base-2 logarithm `log2 x = log x / log 2`. -/
@[nolint defsWithUnderscore]
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- Definitional equation for `log2`. -/
theorem log2_def (x : ℝ) : log2 x = Real.log x / Real.log 2 := by rfl

/-- `log2 1 = 0`. -/
@[simp]
theorem log2_one : log2 1 = 0 := by simp [log2_def]

/-- `log2 2 = 1`. -/
@[simp]
theorem log2_two : log2 2 = 1 := by
  rw [log2_def, div_self (Real.log_pos (by norm_num)).ne']

/-- `log2 (2 ^ M) = M` for every natural number `M`. -/
@[simp]
theorem log2_pow_two (M : ℕ) : log2 ((2 : ℝ) ^ M) = (M : ℝ) := by
  rw [log2_def, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

/-- Monotonicity of `log2` on `(0, ∞)`. -/
theorem log2_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y := by
  rw [log2_def, log2_def]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_nonneg (by norm_num))

/-- Lower bound `1 ≤ log2 x` for `2 ≤ x`. -/
theorem one_le_log2_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 ≤ log2 x := by
  rw [← log2_two]
  exact log2_mono (by norm_num) hx

/-- Nonnegativity of `Real.log (log2 N)` for `2 ≤ N`. -/
theorem log_log2_nonneg_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 ≤ Real.log (log2 (N : ℝ)) :=
  Real.log_nonneg (one_le_log2_of_two_le (by exact_mod_cast hN))

/-- Monotonicity `Real.log M ≤ Real.log (log2 N)` whenever `2 ^ M ≤ N` and `1 ≤ M`. -/
theorem log_le_log_log2_of_pow_le {M N : ℕ} (hMN : 2 ^ M ≤ N) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ Real.log (log2 (N : ℝ)) := by
  have hle : (M : ℝ) ≤ log2 (N : ℝ) := by
    rw [← log2_pow_two M]
    exact log2_mono (by positivity) (by exact_mod_cast hMN)
  exact Real.log_le_log (by exact_mod_cast hM) hle

end Papers.arxiv_2305_04686
