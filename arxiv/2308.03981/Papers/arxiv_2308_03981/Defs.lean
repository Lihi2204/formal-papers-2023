/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masao Okazaki, Kaoru Sano, "Northcott
   numbers for generalized weighted Weil heights", arXiv:2308.03981,
   https://arxiv.org/abs/2308.03981, DOI: https://doi.org/10.4064/aa230919-9-7. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.03981/README.md.
-/

public import PaperLib.NumberTheory.Height.NorthcottNumber
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import TauCeti.NumberTheory.Height.Arakelov.Absolute

import PaperLib.NumberTheory.Height.PolyEval
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.Rat

/-!
# Core Definitions and Section 2 Weil-Height Preliminaries for `arxiv-2308.03981`

This module defines the core mathematical objects of Masao Okazaki and Kaoru Sano,
*Northcott numbers for generalized weighted Weil heights* (`arXiv:2308.03981`,
DOI `10.4064/aa230919-9-7`), stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`AlgebraicClosure ℚ`, `NumberField.absLogHeight₁`,
`TauCeti.absoluteProjectiveTupleHeight`, `TauCeti.absoluteHeight2`, `Height.northcottNumber`,
`Height.boundedDegreeSet`, `Height.projDeg`).

## Main declarations

* `deg`, `rootsOfUnitySet`, `rootsOfUnityZeroSet`: algebraic degree over `ℚ`, the set `μ` of
  roots of unity in `AlgebraicClosure ℚ`, and `μ₀ = {0} ∪ μ`.
* `absLogHeight₁_root_eq_div`, `absLogHeight₁_intCast_div_of_isCoprime`,
  `absLogHeight₁_mul_le_qbar`, `hasNorthcottSetProperty_proj_qbar`,
  `hasNorthcottSetProperty_boundedDegreeSet_qbar`,
  `heightZeroSet_absLogHeight₁_eq_rootsOfUnityZeroSet`: Section 2 Weil-height preliminaries
  (Lemma `\label{without mentioning it}`, Theorem `\label{North}`, Theorem `\label{Kronecker}`).
* `IsWeight`, `IsNonDecreasingOnPos`, `IsEventuallyNonDecreasing`, `IsEventuallyNonIncreasing`,
  `weightedHeight`, `gammaWeight`, `gammaWeightedHeight`,
  `hasNorthcottSetProperty_weightedHeight_of_finiteDimensional`: generalized weights `w`,
  `w`-weighted Weil height `h^w`, and `γ`-weighted height `h_γ`.
* `projLogHeight`, `euclideanLogHeight`, `weightedProjHeight`, `weightedEuclideanHeight`,
  `projWeightedEuclideanHeight`: projective Weil and Arakelov (`h_2`) logarithmic heights and
  their weighted variants.
* `operatorHeight`, `spectralHeight`, `matDeg`, `ConjRel`, `ConjMat`, `conjMatSet`, `conjGLSet`,
  `conjDeg`, `ProjRel`, `ProjMat`, `projMatSet`, `projMatRankGeTwo`, `projGLSet`, `projMatDeg`:
  matrix operator/spectral heights, degrees, and projective/conjugacy quotients.
* `totallyRealField`: the subfield `ℚ^tr ⊆ AlgebraicClosure ℚ` of totally real algebraic numbers.

## Source correspondence

* `main.tex` (`arXiv:2308.03981`):
  * Section 1 (`\label{Intro}`): `IsWeight`, `weightedHeight`, `gammaWeightedHeight`, `ConjRel`,
    `ConjMat`, `conjMatSet`, `conjGLSet`, `totallyRealField`, `deg`, `rootsOfUnitySet`,
    `rootsOfUnityZeroSet`.
  * Section 2 (`\label{Weil}`):
    * Lemma (`\label{without mentioning it}`): `absLogHeight₁_root_eq_div`,
      `absLogHeight₁_intCast_div_of_isCoprime`, `absLogHeight₁_mul_le_qbar`.
    * Theorem (`\label{North}`): `hasNorthcottSetProperty_proj_qbar`,
      `hasNorthcottSetProperty_boundedDegreeSet_qbar`.
    * Remark (after `\label{North}`):
      `hasNorthcottSetProperty_weightedHeight_of_finiteDimensional`.
    * Theorem (`\label{Kronecker}`): `heightZeroSet_absLogHeight₁_eq_rootsOfUnityZeroSet`.
  * Section 5 (`\label{s}`): `euclideanLogHeight`, `operatorHeight`, `spectralHeight`, `matDeg`,
    `conjDeg`.
  * Section 6 (`\label{op}`): `ProjRel`, `ProjMat`, `projMatSet`, `projMatRankGeTwo`, `projGLSet`,
    `projMatDeg`, `weightedProjHeight`, `weightedEuclideanHeight`, `projWeightedEuclideanHeight`.

## Formalization notes

In `main.tex` (Section 5, displayed formula for `h_2`), the
archimedean and non-archimedean summations are swapped; `euclideanLogHeight` uses the standard
Arakelov/Euclidean height `Real.log (TauCeti.absoluteHeight2 v)` (Euclidean norm at archimedean
places and maximum norm at non-archimedean places), matching Talamanca (2000). See
`README.md#formalization-notes`.
-/

public section

open Filter Height IntermediateField Matrix Module NumberField Polynomial

namespace Papers.arxiv_2308_03981

/-! ### Algebraic degree and roots of unity in `AlgebraicClosure ℚ` -/

/-- The algebraic degree `deg(a) = [ℚ(a) : ℚ]` of an element `a : AlgebraicClosure ℚ`. -/
noncomputable def deg (a : AlgebraicClosure ℚ) : ℕ :=
  Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ)))

theorem deg_def (a : AlgebraicClosure ℚ) :
    deg a = Module.finrank ℚ (IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ))) := by
  rfl

/-- Every element of `AlgebraicClosure ℚ` is integral over `ℚ`. -/
theorem isIntegral_qbar (a : AlgebraicClosure ℚ) : IsIntegral ℚ a :=
  (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral

/-- Every element of `AlgebraicClosure ℚ` has algebraic degree equal to the degree of its
minimal polynomial over `ℚ`. -/
theorem deg_eq_minpoly_natDegree (a : AlgebraicClosure ℚ) :
    deg a = (minpoly ℚ a).natDegree := by
  rw [deg_def, IntermediateField.adjoin.finrank (isIntegral_qbar a)]

/-- Every element of `AlgebraicClosure ℚ` has positive degree over `ℚ`. -/
@[simp]
theorem deg_pos (a : AlgebraicClosure ℚ) : 0 < deg a := by
  rw [deg_eq_minpoly_natDegree]
  exact minpoly.natDegree_pos (isIntegral_qbar a)

theorem one_le_deg (a : AlgebraicClosure ℚ) : 1 ≤ deg a :=
  deg_pos a

/-- Rational numbers have algebraic degree `1`. -/
@[simp]
theorem deg_ratCast (q : ℚ) : deg (q : AlgebraicClosure ℚ) = 1 := by
  rw [deg_def]
  have hmem : (q : AlgebraicClosure ℚ) ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) :=
    IntermediateField.algebraMap_mem _ q
  have hbot : IntermediateField.adjoin ℚ ({(q : AlgebraicClosure ℚ)} : Set (AlgebraicClosure ℚ)) =
      ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr hmem
  rw [hbot, IntermediateField.finrank_bot]

@[simp]
theorem deg_zero : deg (0 : AlgebraicClosure ℚ) = 1 := by
  simpa using deg_ratCast 0

@[simp]
theorem deg_one : deg (1 : AlgebraicClosure ℚ) = 1 := by
  simpa using deg_ratCast 1

/-- Negation preserves the algebraic degree over `ℚ`. -/
@[simp]
theorem deg_neg (a : AlgebraicClosure ℚ) : deg (-a) = deg a := by
  rw [deg_def, deg_def]
  have heq : IntermediateField.adjoin ℚ ({-a} : Set (AlgebraicClosure ℚ)) =
      IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact neg_mem (IntermediateField.mem_adjoin_simple_self ℚ a)
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      simpa using neg_mem (IntermediateField.mem_adjoin_simple_self ℚ (-a))
  rw [heq]

/-- Inversion preserves the algebraic degree over `ℚ`. -/
@[simp]
theorem deg_inv (a : AlgebraicClosure ℚ) : deg a⁻¹ = deg a := by
  rw [deg_def, deg_def]
  have heq : IntermediateField.adjoin ℚ ({a⁻¹} : Set (AlgebraicClosure ℚ)) =
      IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self ℚ a)
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self ℚ a⁻¹)
  rw [heq]

/-- Shifting by a rational scalar preserves the algebraic degree over `ℚ`. -/
@[simp]
theorem deg_add_ratCast (a : AlgebraicClosure ℚ) (q : ℚ) : deg (a + (q : AlgebraicClosure ℚ)) =
    deg a := by
  rw [deg_def, deg_def]
  have heq : IntermediateField.adjoin ℚ ({a + (q : AlgebraicClosure ℚ)} :
        Set (AlgebraicClosure ℚ)) =
      IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ)) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact add_mem (IntermediateField.mem_adjoin_simple_self ℚ a)
        (IntermediateField.algebraMap_mem _ q)
    · rw [IntermediateField.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      have h1 : a + (q : AlgebraicClosure ℚ) ∈
          IntermediateField.adjoin ℚ ({a + (q : AlgebraicClosure ℚ)} :
            Set (AlgebraicClosure ℚ)) :=
        IntermediateField.mem_adjoin_simple_self ℚ _
      have h2 : (q : AlgebraicClosure ℚ) ∈
          IntermediateField.adjoin ℚ ({a + (q : AlgebraicClosure ℚ)} :
            Set (AlgebraicClosure ℚ)) :=
        IntermediateField.algebraMap_mem _ q
      simpa using sub_mem h1 h2
  rw [heq]

/-- If `a` lies in a finite-dimensional subfield `K` over `ℚ`, then `deg a ≤ [K : ℚ]`. -/
theorem deg_le_finrank_of_mem {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    [FiniteDimensional ℚ K] {a : AlgebraicClosure ℚ} (ha : a ∈ K) :
    deg a ≤ Module.finrank ℚ K := by
  rw [deg_def]
  have hle : IntermediateField.adjoin ℚ ({a} : Set (AlgebraicClosure ℚ)) ≤ K := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ha
  exact Submodule.finrank_mono (show (IntermediateField.adjoin ℚ _).toSubmodule ≤ K.toSubmodule
    from hle)

/-- The scalar degree `deg a` agrees with `Height.projDeg ⊥ ![a, 1]`. -/
theorem deg_eq_projDeg_pair_one (a : AlgebraicClosure ℚ) :
    deg a = Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ![a, 1] := by
  rw [deg_eq_minpoly_natDegree, Height.projDeg_pair_one,
    IntermediateField.adjoin.finrank (isIntegral_qbar a).tower_top]
  let e : (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) ≃ₐ[ℚ] ℚ :=
    IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)
  have hmap : minpoly (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) a =
      (minpoly ℚ a).map (algebraMap ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) := by
    refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
    · have hirr := minpoly.irreducible (isIntegral_qbar a)
      have heq : (algebraMap ℚ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))) =
          e.symm.toRingEquiv.toRingHom := by
        ext q
        simp [e]
      rw [heq]
      exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.symm.toRingEquiv).toMulEquiv).mpr hirr
    · rw [Polynomial.aeval_map_algebraMap]
      exact minpoly.aeval ℚ a
    · exact (minpoly.monic (isIntegral_qbar a)).map _
  rw [hmap, (minpoly.monic (isIntegral_qbar a)).natDegree_map]

/-- The set `μ` of roots of unity in `AlgebraicClosure ℚ`. -/
def rootsOfUnitySet : Set (AlgebraicClosure ℚ) :=
  {a : AlgebraicClosure ℚ | IsOfFinOrder a}

theorem rootsOfUnitySet_def :
    rootsOfUnitySet = {a : AlgebraicClosure ℚ | IsOfFinOrder a} := by
  rfl

@[simp]
theorem mem_rootsOfUnitySet {a : AlgebraicClosure ℚ} :
    a ∈ rootsOfUnitySet ↔ IsOfFinOrder a := by
  rfl

/-- The set `μ₀ = {0} ∪ μ` of zero and roots of unity in `AlgebraicClosure ℚ`. -/
noncomputable def rootsOfUnityZeroSet : Set (AlgebraicClosure ℚ) :=
  insert 0 rootsOfUnitySet

theorem rootsOfUnityZeroSet_def :
    rootsOfUnityZeroSet = insert 0 rootsOfUnitySet := by
  rfl

@[simp]
theorem mem_rootsOfUnityZeroSet {a : AlgebraicClosure ℚ} :
    a ∈ rootsOfUnityZeroSet ↔ a = 0 ∨ IsOfFinOrder a := by
  rfl

theorem rootsOfUnitySet_subset_rootsOfUnityZeroSet :
    rootsOfUnitySet ⊆ rootsOfUnityZeroSet :=
  Set.subset_insert 0 rootsOfUnitySet

/-! ### Section 2 Weil-height preliminaries -/

/-- Lemma 2.1(1) (`\label{without mentioning it}`): if `b ^ d = a` with `d > 0`, then
`h(b) = h(a) / d`. -/
theorem absLogHeight₁_root_eq_div {a b : AlgebraicClosure ℚ} {d : ℕ} (hd : 0 < d)
    (hpow : b ^ d = a) :
    NumberField.absLogHeight₁ b = NumberField.absLogHeight₁ a / d := by
  have h := NumberField.absLogHeight₁_pow b d
  rw [hpow] at h
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact eq_div_of_mul_eq hd0 (by linarith)

/-- Lemma 2.1(2) (`\label{without mentioning it}`): for nonzero coprime integers `p, q`,
`h(p / q) = log (max |p| |q|)`. -/
theorem absLogHeight₁_intCast_div_of_isCoprime {p q : ℤ} (hcop : IsCoprime p q) :
    NumberField.absLogHeight₁ ((p : AlgebraicClosure ℚ) / (q : AlgebraicClosure ℚ)) =
      Real.log (max |(p : ℝ)| |(q : ℝ)|) := by
  have hcast : ((p : AlgebraicClosure ℚ) / (q : AlgebraicClosure ℚ)) =
      (((p : ℚ) / (q : ℚ) : ℚ) : AlgebraicClosure ℚ) := by
    push_cast
    rfl
  rw [hcast, NumberField.absLogHeight₁_ratCast, Height.logHeight₁_eq_log_mulHeight₁,
    Rat.mulHeight₁_intCast_div_of_isCoprime hcop]

/-- Lemma 2.1(3) (`\label{without mentioning it}`): subadditivity `h(a * b) ≤ h(a) + h(b)` on
`AlgebraicClosure ℚ`. -/
theorem absLogHeight₁_mul_le_qbar (a b : AlgebraicClosure ℚ) :
    NumberField.absLogHeight₁ (a * b) ≤
      NumberField.absLogHeight₁ a + NumberField.absLogHeight₁ b :=
  NumberField.absLogHeight₁_mul_le (Algebra.IsAlgebraic.isAlgebraic a)
    (Algebra.IsAlgebraic.isAlgebraic b)

/-- Theorem 2.2 (`\label{North}`, projective form): if `L ⊆ AlgebraicClosure ℚ` has `h`-(N), then
for every `N : ℕ` the set of points in `ℙ^n(ℚ̄)` of relative degree `≤ N` over `L` has `h`-(N). -/
theorem hasNorthcottSetProperty_proj_qbar {n : ℕ}
    {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hL : HasNorthcottSetProperty (L : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁)
    (N : ℕ) :
    HasNorthcottSetProperty
      {p : Projectivization (AlgebraicClosure ℚ) (Fin (n + 1) → AlgebraicClosure ℚ) |
        p.relDeg L ≤ N}
      (fun p ↦ Real.log (TauCeti.absoluteProjectiveTupleHeight p.rep)) :=
  Height.hasNorthcottSetProperty_relDeg_le hL N

/-- Theorem 2.2 (`\label{North}`, scalar form): if `L ⊆ AlgebraicClosure ℚ` has `h`-(N), then
`L^(N)` has `h`-(N). -/
theorem hasNorthcottSetProperty_boundedDegreeSet_qbar
    {L : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (hL : HasNorthcottSetProperty (L : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁)
    (N : ℕ) :
    HasNorthcottSetProperty (Height.boundedDegreeSet L N) NumberField.absLogHeight₁ :=
  Height.hasNorthcottSetProperty_boundedDegreeSet hL N

/-- Theorem 2.4 (`\label{Kronecker}`): the zero-height locus of `AlgebraicClosure ℚ` for the
absolute logarithmic Weil height is `μ₀ = {0} ∪ μ`. -/
theorem heightZeroSet_absLogHeight₁_eq_rootsOfUnityZeroSet :
    Height.heightZeroSet (Set.univ : Set (AlgebraicClosure ℚ)) NumberField.absLogHeight₁ =
      rootsOfUnityZeroSet := by
  ext a
  rw [Height.mem_heightZeroSet, mem_rootsOfUnityZeroSet,
    NumberField.absLogHeight₁_eq_zero_iff (isIntegral_qbar a)]
  simp

/-- Characterization of vanishing of `NumberField.absLogHeight₁` on `AlgebraicClosure ℚ`. -/
theorem absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet {a : AlgebraicClosure ℚ} :
    NumberField.absLogHeight₁ a = 0 ↔ a ∈ rootsOfUnityZeroSet := by
  rw [mem_rootsOfUnityZeroSet]
  exact NumberField.absLogHeight₁_eq_zero_iff (isIntegral_qbar a)

/-! ### Weights and generalized weighted Weil heights -/

/-- `w` is non-decreasing on `ℤ_{≥ 1}`. -/
def IsNonDecreasingOnPos (w : ℕ → ℝ) : Prop :=
  ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → w d₁ ≤ w d₂

theorem isNonDecreasingOnPos_def (w : ℕ → ℝ) :
    IsNonDecreasingOnPos w = ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → w d₁ ≤ w d₂ := by
  rfl

/-- `w` is non-increasing on `ℤ_{≥ 1}`. -/
def IsNonIncreasingOnPos (w : ℕ → ℝ) : Prop :=
  ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → w d₂ ≤ w d₁

theorem isNonIncreasingOnPos_def (w : ℕ → ℝ) :
    IsNonIncreasingOnPos w = ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → w d₂ ≤ w d₁ := by
  rfl

/-- `w` is eventually non-decreasing on `ℤ_{≥ 1}`. -/
def IsEventuallyNonDecreasing (w : ℕ → ℝ) : Prop :=
  ∃ d₀, 1 ≤ d₀ ∧ ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ → w d₁ ≤ w d₂

theorem isEventuallyNonDecreasing_def (w : ℕ → ℝ) :
    IsEventuallyNonDecreasing w = ∃ d₀, 1 ≤ d₀ ∧ ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ → w d₁ ≤ w d₂ := by
  rfl

/-- `w` is eventually non-increasing on `ℤ_{≥ 1}`. -/
def IsEventuallyNonIncreasing (w : ℕ → ℝ) : Prop :=
  ∃ d₀, 1 ≤ d₀ ∧ ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ → w d₂ ≤ w d₁

theorem isEventuallyNonIncreasing_def (w : ℕ → ℝ) :
    IsEventuallyNonIncreasing w = ∃ d₀, 1 ≤ d₀ ∧ ∀ d₁ d₂, d₀ ≤ d₁ → d₁ ≤ d₂ → w d₂ ≤ w d₁ := by
  rfl

/-- A function `w : ℕ → ℝ` is a *weight* (in the sense of Okazaki–Sano) if `w(d) > 0` for all
`d ≥ 1` and `w` is eventually non-decreasing or eventually non-increasing. -/
def IsWeight (w : ℕ → ℝ) : Prop :=
  (∀ d, 1 ≤ d → 0 < w d) ∧ (IsEventuallyNonDecreasing w ∨ IsEventuallyNonIncreasing w)

theorem isWeight_def (w : ℕ → ℝ) :
    IsWeight w =
      ((∀ d, 1 ≤ d → 0 < w d) ∧ (IsEventuallyNonDecreasing w ∨ IsEventuallyNonIncreasing w)) := by
  rfl

theorem IsWeight.pos {w : ℕ → ℝ} (hw : IsWeight w) {d : ℕ} (hd : 1 ≤ d) : 0 < w d :=
  hw.1 d hd

theorem IsWeight.of_nonDecreasing {w : ℕ → ℝ} (hpos : ∀ d, 1 ≤ d → 0 < w d)
    (hmono : IsNonDecreasingOnPos w) : IsWeight w :=
  ⟨hpos, .inl ⟨1, le_rfl, hmono⟩⟩

theorem IsWeight.of_nonIncreasing {w : ℕ → ℝ} (hpos : ∀ d, 1 ≤ d → 0 < w d)
    (hanti : IsNonIncreasingOnPos w) : IsWeight w :=
  ⟨hpos, .inr ⟨1, le_rfl, hanti⟩⟩

theorem isWeight_const_one : IsWeight (fun _ ↦ (1 : ℝ)) :=
  IsWeight.of_nonDecreasing (fun _ _ ↦ zero_lt_one) (fun _ _ _ _ ↦ le_rfl)

/-- The `w`-weighted Weil height `h^w(a) = w(deg(a)) · h(a)` on `AlgebraicClosure ℚ`. -/
noncomputable def weightedHeight (w : ℕ → ℝ) (a : AlgebraicClosure ℚ) : ℝ :=
  w (deg a) * NumberField.absLogHeight₁ a

theorem weightedHeight_def (w : ℕ → ℝ) (a : AlgebraicClosure ℚ) :
    weightedHeight w a = w (deg a) * NumberField.absLogHeight₁ a := by
  rfl

@[simp]
theorem weightedHeight_const_one (a : AlgebraicClosure ℚ) :
    weightedHeight (fun _ ↦ (1 : ℝ)) a = NumberField.absLogHeight₁ a := by
  simp [weightedHeight_def]

@[simp]
theorem weightedHeight_zero (w : ℕ → ℝ) : weightedHeight w 0 = 0 := by
  simp [weightedHeight_def]

theorem weightedHeight_nonneg {w : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d) (a : AlgebraicClosure ℚ) :
    0 ≤ weightedHeight w a :=
  mul_nonneg (hw (deg a) (one_le_deg a)).le (NumberField.zero_le_absLogHeight₁ a)

theorem weightedHeight_eq_zero_iff {w : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d)
    {a : AlgebraicClosure ℚ} :
    weightedHeight w a = 0 ↔ a ∈ rootsOfUnityZeroSet := by
  rw [weightedHeight_def, mul_eq_zero,
    or_iff_right (hw (deg a) (one_le_deg a)).ne',
    absLogHeight₁_eq_zero_iff_mem_rootsOfUnityZeroSet]

theorem heightZeroSet_weightedHeight {w : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d)
    (S : Set (AlgebraicClosure ℚ)) :
    Height.heightZeroSet S (weightedHeight w) = S ∩ rootsOfUnityZeroSet := by
  ext a
  simp [Height.mem_heightZeroSet, weightedHeight_eq_zero_iff hw]

/-- The power weight `w_γ(d) = d ^ γ`. -/
noncomputable def gammaWeight (γ : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) ^ γ

theorem gammaWeight_def (γ : ℝ) (d : ℕ) : gammaWeight γ d = (d : ℝ) ^ γ := by
  rfl

/-- The `γ`-weighted Weil height `h_γ(a) = deg(a)^γ · h(a)`. -/
noncomputable def gammaWeightedHeight (γ : ℝ) (a : AlgebraicClosure ℚ) : ℝ :=
  weightedHeight (gammaWeight γ) a

theorem gammaWeightedHeight_def (γ : ℝ) (a : AlgebraicClosure ℚ) :
    gammaWeightedHeight γ a = (deg a : ℝ) ^ γ * NumberField.absLogHeight₁ a := by
  rfl

/-- Remark 2.3: every bounded-degree set `K^(N)` over a finite-dimensional subfield
`K ⊆ AlgebraicClosure ℚ` satisfies `h^w`-(N) for any positive function `w`. -/
theorem hasNorthcottSetProperty_weightedHeight_boundedDegree_of_finiteDimensional
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K] (N : ℕ)
    {w : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d) :
    HasNorthcottSetProperty (Height.boundedDegreeSet K N) (weightedHeight w) := by
  have hKN : HasNorthcottSetProperty (Height.boundedDegreeSet K N) NumberField.absLogHeight₁ :=
    Height.hasNorthcottSetProperty_boundedDegreeSet
      (Height.hasNorthcottSetProperty_coe_of_finiteDimensional K) N
  let D : ℕ := N * Module.finrank ℚ K + 1
  have hS_ne : (Finset.Icc 1 D).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos _⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ := Finset.exists_min_image (Finset.Icc 1 D) w hS_ne
  have hm_pos : 0 < w m := hw m (Finset.mem_Icc.mp hm_mem).1
  have hscaled : HasNorthcottSetProperty (Height.boundedDegreeSet K N)
      (fun a ↦ w m * NumberField.absLogHeight₁ a) :=
    (Height.hasNorthcottSetProperty_const_mul_iff hm_pos).mpr hKN
  refine hscaled.mono_height fun a ha ↦ ?_
  rw [Height.mem_boundedDegreeSet] at ha
  have hdeg_le : deg a ≤ D := by
    have haK : IsIntegral K a := (isIntegral_qbar a).tower_top
    let F := IntermediateField.adjoin K ({a} : Set (AlgebraicClosure ℚ))
    have hfinKF : FiniteDimensional K F := IntermediateField.adjoin.finiteDimensional haK
    have hfinQF : FiniteDimensional ℚ F := Module.Finite.trans K F
    have hfinQR : FiniteDimensional ℚ (F.restrictScalars ℚ) := hfinQF
    have hmem : a ∈ F.restrictScalars ℚ := IntermediateField.mem_adjoin_simple_self K a
    have h1 : deg a ≤ Module.finrank ℚ (F.restrictScalars ℚ) := deg_le_finrank_of_mem hmem
    have h2 : Module.finrank ℚ (F.restrictScalars ℚ) = Module.finrank ℚ F := rfl
    have h3 : Module.finrank ℚ K * Module.finrank K F = Module.finrank ℚ F :=
      Module.finrank_mul_finrank ℚ K F
    rw [h2, ← h3, mul_comm] at h1
    exact h1.trans ((Nat.mul_le_mul_right _ ha).trans (Nat.le_succ _))
  have hwm_le : w m ≤ w (deg a) :=
    hm_min (deg a) (Finset.mem_Icc.mpr ⟨one_le_deg a, hdeg_le⟩)
  exact mul_le_mul_of_nonneg_right hwm_le (NumberField.zero_le_absLogHeight₁ a)

theorem hasNorthcottSetProperty_weightedHeight_of_finiteDimensional
    (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ K]
    {w : ℕ → ℝ} (hw : ∀ d, 1 ≤ d → 0 < w d) :
    HasNorthcottSetProperty (K : Set (AlgebraicClosure ℚ)) (weightedHeight w) := by
  simpa [Height.boundedDegreeSet_one] using
    hasNorthcottSetProperty_weightedHeight_boundedDegree_of_finiteDimensional K 1 hw

/-! ### Projective Weil and Euclidean (`h_2`) logarithmic heights -/

/-- The absolute logarithmic projective Weil height `h(v)` on finite tuples over
`AlgebraicClosure ℚ`, equal to `0` at the zero tuple. -/
noncomputable def projLogHeight {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) : ℝ :=
  Real.log (TauCeti.absoluteProjectiveTupleHeight v)

theorem projLogHeight_def {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    projLogHeight v = Real.log (TauCeti.absoluteProjectiveTupleHeight v) := by
  rfl

@[simp]
theorem projLogHeight_zero {ι : Type*} [Finite ι] :
    projLogHeight (0 : ι → AlgebraicClosure ℚ) = 0 := by
  simp [projLogHeight_def]

theorem projLogHeight_nonneg {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    0 ≤ projLogHeight v :=
  Real.log_nonneg (TauCeti.one_le_absoluteProjectiveTupleHeight v)

@[simp]
theorem projLogHeight_smul {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ)
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    projLogHeight (c • v) = projLogHeight v := by
  rw [projLogHeight_def, projLogHeight_def,
    TauCeti.absoluteProjectiveTupleHeight_smul v hc (Algebra.IsAlgebraic.isAlgebraic c)]

/-- The absolute logarithmic Euclidean (Arakelov) height `h_2(v)` on finite tuples over
`AlgebraicClosure ℚ` (Euclidean norm at archimedean places, maximum norm at finite places;
`h_2(0) = 0`). -/
noncomputable def euclideanLogHeight {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) : ℝ :=
  Real.log (TauCeti.absoluteHeight2 v)

theorem euclideanLogHeight_def {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    euclideanLogHeight v = Real.log (TauCeti.absoluteHeight2 v) := by
  rfl

@[simp]
theorem euclideanLogHeight_zero {ι : Type*} [Finite ι] :
    euclideanLogHeight (0 : ι → AlgebraicClosure ℚ) = 0 := by
  simp [euclideanLogHeight_def]

theorem euclideanLogHeight_nonneg {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    0 ≤ euclideanLogHeight v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact Real.log_nonneg (TauCeti.one_le_absoluteHeight2_of_ne_zero hv)

@[simp]
theorem euclideanLogHeight_smul {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ)
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    euclideanLogHeight (c • v) = euclideanLogHeight v := by
  rw [euclideanLogHeight_def, euclideanLogHeight_def,
    TauCeti.absoluteHeight2_smul v hc (Algebra.IsAlgebraic.isAlgebraic c)]

theorem projLogHeight_le_euclideanLogHeight {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    projLogHeight v ≤ euclideanLogHeight v := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [projLogHeight_def, euclideanLogHeight_def]
    exact Real.log_le_log (TauCeti.absoluteProjectiveTupleHeight_pos v)
      (TauCeti.absoluteProjectiveTupleHeight_le_absoluteHeight2 hv)

/-- The `w`-weighted projective Weil height `h^w(v) = w(deg(v)) · h(v)` on tuples. -/
noncomputable def weightedProjHeight (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (v : ι → AlgebraicClosure ℚ) : ℝ :=
  w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) * projLogHeight v

theorem weightedProjHeight_def (w : ℕ → ℝ) {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ) :
    weightedProjHeight w v =
      w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) * projLogHeight v := by
  rfl

@[simp]
theorem weightedProjHeight_smul (w : ℕ → ℝ) {ι : Type*} [Finite ι] (v : ι → AlgebraicClosure ℚ)
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    weightedProjHeight w (c • v) = weightedProjHeight w v := by
  rw [weightedProjHeight_def, weightedProjHeight_def, Height.projDeg_smul _ hc,
    projLogHeight_smul _ hc]

/-- The `w`-weighted Euclidean height `h_2^w(v) = w(deg(v)) · h_2(v)` on tuples. -/
noncomputable def weightedEuclideanHeight (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (v : ι → AlgebraicClosure ℚ) : ℝ :=
  w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) * euclideanLogHeight v

theorem weightedEuclideanHeight_def (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (v : ι → AlgebraicClosure ℚ) :
    weightedEuclideanHeight w v =
      w (Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) v) *
        euclideanLogHeight v := by
  rfl

@[simp]
theorem weightedEuclideanHeight_zero (w : ℕ → ℝ) {ι : Type*} [Finite ι] :
    weightedEuclideanHeight w (0 : ι → AlgebraicClosure ℚ) = 0 := by
  simp [weightedEuclideanHeight_def]

@[simp]
theorem weightedEuclideanHeight_smul (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (v : ι → AlgebraicClosure ℚ) {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    weightedEuclideanHeight w (c • v) = weightedEuclideanHeight w v := by
  rw [weightedEuclideanHeight_def, weightedEuclideanHeight_def, Height.projDeg_smul _ hc,
    euclideanLogHeight_smul _ hc]

/-- The `w`-weighted Euclidean height descended to projective space `ℙ(ℚ̄^ι)`. -/
noncomputable def projWeightedEuclideanHeight (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (p : Projectivization (AlgebraicClosure ℚ) (ι → AlgebraicClosure ℚ)) : ℝ :=
  weightedEuclideanHeight w p.rep

theorem projWeightedEuclideanHeight_def (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (p : Projectivization (AlgebraicClosure ℚ) (ι → AlgebraicClosure ℚ)) :
    projWeightedEuclideanHeight w p = weightedEuclideanHeight w p.rep := by
  rfl

@[simp]
theorem projWeightedEuclideanHeight_mk (w : ℕ → ℝ) {ι : Type*} [Finite ι]
    (v : ι → AlgebraicClosure ℚ) (hv : v ≠ 0) :
    projWeightedEuclideanHeight w (Projectivization.mk (AlgebraicClosure ℚ) v hv) =
      weightedEuclideanHeight w v := by
  rw [projWeightedEuclideanHeight_def]
  have hmk : Projectivization.mk (AlgebraicClosure ℚ)
      (Projectivization.mk (AlgebraicClosure ℚ) v hv).rep
      (Projectivization.rep_ne_zero _) =
      Projectivization.mk (AlgebraicClosure ℚ) v hv :=
    Projectivization.mk_rep _
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (AlgebraicClosure ℚ) _ _ _ _).mp hmk
  rw [← hc, Units.smul_def, weightedEuclideanHeight_smul _ _ c.ne_zero]

/-- The projective space `ℙ^n(L)` viewed as a subset of
`Projectivization (AlgebraicClosure ℚ) (Fin (n + 1) → AlgebraicClosure ℚ)`. -/
def projSpaceOfField (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    Set (Projectivization (AlgebraicClosure ℚ) (Fin (n + 1) → AlgebraicClosure ℚ)) :=
  {p | ∃ (v : Fin (n + 1) → AlgebraicClosure ℚ) (hv : v ≠ 0),
    (∀ i, v i ∈ L) ∧ Projectivization.mk (AlgebraicClosure ℚ) v hv = p}

theorem projSpaceOfField_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    projSpaceOfField L n =
      {p | ∃ (v : Fin (n + 1) → AlgebraicClosure ℚ) (hv : v ≠ 0),
        (∀ i, v i ∈ L) ∧ Projectivization.mk (AlgebraicClosure ℚ) v hv = p} := by
  rfl

/-! ### Operator height, spectral height, matrix degree, and matrix quotients -/

/-- Talamanca's operator height `h_op(A) = sup_{x ∈ ℚ̄^n} (h_2(A x) - h_2(x))`. -/
noncomputable def operatorHeight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : ℝ :=
  sSup (Set.range fun x : Fin n → AlgebraicClosure ℚ ↦
    euclideanLogHeight (A.mulVec x) - euclideanLogHeight x)

theorem operatorHeight_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    operatorHeight A = sSup (Set.range fun x : Fin n → AlgebraicClosure ℚ ↦
      euclideanLogHeight (A.mulVec x) - euclideanLogHeight x) := by
  rfl

/-- Talamanca's spectral height `h_s(A) = lim_{k → ∞} h_op(A^k) / k`. -/
noncomputable def spectralHeight {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : ℝ :=
  Filter.limUnder Filter.atTop fun k : ℕ ↦ operatorHeight (A ^ k) / (k : ℝ)

theorem spectralHeight_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    spectralHeight A =
      Filter.limUnder Filter.atTop fun k : ℕ ↦ operatorHeight (A ^ k) / (k : ℝ) := by
  rfl

/-- The projective degree `deg(A)` of a matrix `A ∈ M_n(ℚ̄)`, defined as the degree over `ℚ`
of the field generated by all entry ratios `a_{kl} / a_{ij}` (and `1` for `A = 0`). -/
noncomputable def matDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : ℕ :=
  Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
    (fun p : Fin n × Fin n ↦ A p.1 p.2)

theorem matDeg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    matDeg A = Height.projDeg (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
      (fun p : Fin n × Fin n ↦ A p.1 p.2) := by
  rfl

@[simp]
theorem matDeg_zero {n : ℕ} : matDeg (0 : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) = 1 := by
  rw [matDeg_def]
  exact Height.projDeg_zero (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) (ι := Fin n × Fin n)

@[simp]
theorem matDeg_pos {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : 0 < matDeg A :=
  Height.projDeg_pos _ _

@[simp]
theorem matDeg_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ))
    {c : AlgebraicClosure ℚ} (hc : c ≠ 0) :
    matDeg (c • A) = matDeg A := by
  simpa [matDeg_def, Pi.smul_def] using
    Height.projDeg_smul (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) hc
      (fun p : Fin n × Fin n ↦ A p.1 p.2)

/-- Projective conjugacy equivalence `A ∼_conj B`: there exist `P ∈ GL_n(ℚ̄)` and `c ∈ ℚ̄×`
such that `B = c · (P⁻¹ A P)`. -/
def ConjRel (n : ℕ) (A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ)) (c : (AlgebraicClosure ℚ)ˣ),
    B = (c : AlgebraicClosure ℚ) • (P.inv * A * P.val)

theorem conjRel_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    ConjRel n A B =
      (∃ (P : Matrix.GeneralLinearGroup (Fin n) (AlgebraicClosure ℚ))
        (c : (AlgebraicClosure ℚ)ˣ),
        B = (c : AlgebraicClosure ℚ) • (P.inv * A * P.val)) := by
  rfl

/-- `ConjRel n` is an equivalence relation on `M_n(ℚ̄)`. -/
def conjSetoid (n : ℕ) : Setoid (Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) where
  r := ConjRel n
  iseqv :=
    { refl := fun A ↦ ⟨1, 1, by simp⟩
      symm := by
        rintro A B ⟨P, c, rfl⟩
        refine ⟨P⁻¹, c⁻¹, ?_⟩
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Units.val_inv_eq_inv_val]
        rw [inv_mul_cancel₀ c.ne_zero, one_smul]
        change A = P.val * (P.inv * A * P.val) * P.inv
        calc A = 1 * A * 1 := by simp
          _ = (P.val * P.inv) * A * (P.val * P.inv) := by rw [P.val_inv]
          _ = P.val * (P.inv * A * P.val) * P.inv := by simp only [Matrix.mul_assoc]
      trans := by
        rintro A B C ⟨P, c, rfl⟩ ⟨Q, d, rfl⟩
        refine ⟨P * Q, d * c, ?_⟩
        change (d : AlgebraicClosure ℚ) •
            (Q.inv * ((c : AlgebraicClosure ℚ) • (P.inv * A * P.val)) * Q.val) =
          ((d : AlgebraicClosure ℚ) * (c : AlgebraicClosure ℚ)) •
            ((Q.inv * P.inv) * A * (P.val * Q.val))
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc] }

/-- The quotient `Conj(M_n(ℚ̄)) = M_n(ℚ̄) / ∼_conj`. -/
def ConjMat (n : ℕ) : Type :=
  Quotient (conjSetoid n)

/-- The canonical projection `A ↦ [A]_conj` into `ConjMat n`. -/
def mkConj {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : ConjMat n :=
  Quotient.mk (conjSetoid n) A

theorem mkConj_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} :
    mkConj A = mkConj B ↔ ConjRel n A B :=
  Quotient.eq

/-- The subset `Conj(M_n(L)) ⊆ Conj(M_n(ℚ̄))` of classes represented by matrices over `L`. -/
def conjMatSet (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) : Set (ConjMat n) :=
  {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ), (∀ i j, A i j ∈ L) ∧ mkConj A = q}

theorem conjMatSet_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    conjMatSet L n =
      {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ mkConj A = q} := by
  rfl

/-- The subset `Conj(GL_n(L)) ⊆ Conj(M_n(L))` of classes represented by invertible matrices
over `L`. -/
def conjGLSet (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) : Set (ConjMat n) :=
  {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    (∀ i j, A i j ∈ L) ∧ IsUnit A.det ∧ mkConj A = q}

theorem conjGLSet_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    conjGLSet L n =
      {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ IsUnit A.det ∧ mkConj A = q} := by
  rfl

theorem conjGLSet_subset_conjMatSet (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    conjGLSet L n ⊆ conjMatSet L n :=
  fun _ ⟨A, hL, _, hq⟩ ↦ ⟨A, hL, hq⟩

/-- The minimal matrix degree `deg([A]_conj) = min_{B ∈ [A]_conj} deg(B)` of a conjugacy class. -/
noncomputable def conjDeg {n : ℕ} (q : ConjMat n) : ℕ :=
  sInf {d : ℕ | ∃ B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ), mkConj B = q ∧ matDeg B = d}

theorem conjDeg_def {n : ℕ} (q : ConjMat n) :
    conjDeg q =
      sInf {d : ℕ | ∃ B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        mkConj B = q ∧ matDeg B = d} := by
  rfl

theorem conjDeg_le_matDeg {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    conjDeg (mkConj A) ≤ matDeg A :=
  Nat.sInf_le ⟨A, rfl, rfl⟩

theorem exists_rep_matDeg_eq_conjDeg {n : ℕ} (q : ConjMat n) :
    ∃ B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ), mkConj B = q ∧ matDeg B = conjDeg q := by
  obtain ⟨A, rfl⟩ := Quotient.exists_rep q
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ B, mkConj B = mkConj A ∧ matDeg B = d}) ⟨matDeg A, A, rfl, rfl⟩

@[simp]
theorem conjDeg_pos {n : ℕ} (q : ConjMat n) : 0 < conjDeg q := by
  obtain ⟨B, _, hB⟩ := exists_rep_matDeg_eq_conjDeg q
  rw [← hB]
  exact matDeg_pos B

/-- Projective scaling equivalence `A ∼ B` on `M_n(ℚ̄)`: `∃ c ∈ ℚ̄×, B = c • A`. -/
def ProjRel (n : ℕ) (A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : Prop :=
  ∃ c : (AlgebraicClosure ℚ)ˣ, B = (c : AlgebraicClosure ℚ) • A

theorem projRel_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    ProjRel n A B = ∃ c : (AlgebraicClosure ℚ)ˣ, B = (c : AlgebraicClosure ℚ) • A := by
  rfl

/-- `ProjRel n` is an equivalence relation on `M_n(ℚ̄)`. -/
def projSetoid (n : ℕ) : Setoid (Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) where
  r := ProjRel n
  iseqv :=
    { refl := fun A ↦ ⟨1, by simp⟩
      symm := by
        rintro A B ⟨c, rfl⟩
        exact ⟨c⁻¹, by simp [smul_smul]⟩
      trans := by
        rintro A B C ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨d * c, by simp [smul_smul]⟩ }

/-- The projective matrix quotient `ℙ(M_n(ℚ̄)) = M_n(ℚ̄) / ∼`. -/
def ProjMat (n : ℕ) : Type :=
  Quotient (projSetoid n)

/-- The canonical projection `A ↦ [A]` into `ProjMat n`. -/
def mkProj {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) : ProjMat n :=
  Quotient.mk (projSetoid n) A

theorem mkProj_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)} :
    mkProj A = mkProj B ↔ ProjRel n A B :=
  Quotient.eq

/-- The subset `ℙ(M_n(L)) ⊆ ℙ(M_n(ℚ̄))` of scaling classes represented over `L`. -/
def projMatSet (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) : Set (ProjMat n) :=
  {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ), (∀ i j, A i j ∈ L) ∧ mkProj A = q}

theorem projMatSet_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    projMatSet L n =
      {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ mkProj A = q} := by
  rfl

/-- The subset `ℙ(M_n(L))_{≥ 2}` of projective classes of matrices over `L` of rank at least `2`. -/
def projMatRankGeTwo (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) : Set (ProjMat n) :=
  {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    (∀ i j, A i j ∈ L) ∧ 2 ≤ A.rank ∧ mkProj A = q}

theorem projMatRankGeTwo_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    projMatRankGeTwo L n =
      {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ 2 ≤ A.rank ∧ mkProj A = q} := by
  rfl

/-- The subset `ℙ(GL_n(L))` of projective classes of invertible matrices over `L`. -/
def projGLSet (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) : Set (ProjMat n) :=
  {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
    (∀ i j, A i j ∈ L) ∧ IsUnit A.det ∧ mkProj A = q}

theorem projGLSet_def (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (n : ℕ) :
    projGLSet L n =
      {q | ∃ A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ),
        (∀ i j, A i j ∈ L) ∧ IsUnit A.det ∧ mkProj A = q} := by
  rfl

theorem projGLSet_subset_projMatRankGeTwo (L : IntermediateField ℚ (AlgebraicClosure ℚ))
    {n : ℕ} (hn : 2 ≤ n) :
    projGLSet L n ⊆ projMatRankGeTwo L n := by
  rintro q ⟨A, hL, hdet, rfl⟩
  refine ⟨A, hL, ?_, rfl⟩
  have hrank : A.rank = n := by
    have hcard := Matrix.rank_of_isUnit A (Matrix.isUnit_iff_isUnit_det A |>.mpr hdet)
    simpa using hcard
  omega

/-- The matrix degree descended to `ProjMat n`. -/
noncomputable def projMatDeg {n : ℕ} : ProjMat n → ℕ :=
  Quotient.lift matDeg fun A B ⟨c, hB⟩ ↦ by
    subst hB
    exact (matDeg_smul A c.ne_zero).symm

@[simp]
theorem projMatDeg_mkProj {n : ℕ} (A : Matrix (Fin n) (Fin n) (AlgebraicClosure ℚ)) :
    projMatDeg (mkProj A) = matDeg A := by
  rfl

/-! ### The field `ℚ^tr` of totally real algebraic numbers -/

/-- The intermediate field `ℚ^tr ⊆ AlgebraicClosure ℚ` of totally real algebraic numbers,
consisting of all `x ∈ ℚ̄` whose image under every `ℚ`-embedding `ℚ̄ →ₐ[ℚ] ℂ` is real. -/
noncomputable def totallyRealField : IntermediateField ℚ (AlgebraicClosure ℚ) where
  carrier := {x : AlgebraicClosure ℚ | ∀ σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ, (σ x).im = 0}
  mul_mem' := by
    intro a b ha hb σ
    rw [map_mul, Complex.mul_im, ha σ, hb σ]
    ring
  one_mem' := fun σ ↦ by simp
  add_mem' := by
    intro a b ha hb σ
    rw [map_add, Complex.add_im, ha σ, hb σ, add_zero]
  zero_mem' := fun σ ↦ by simp
  inv_mem' := by
    intro a ha σ
    rw [map_inv₀, Complex.inv_im, ha σ, neg_zero, zero_div]
  algebraMap_mem' := fun q σ ↦ by
    rw [AlgHom.commutes]
    exact Complex.ratCast_im q

theorem mem_totallyRealField {x : AlgebraicClosure ℚ} :
    x ∈ totallyRealField ↔ ∀ σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ, (σ x).im = 0 := by
  rfl

/-- An algebraic number `x ∈ AlgebraicClosure ℚ` lies in `totallyRealField` if and only if every
complex root of `minpoly ℚ x` is real. -/
theorem mem_totallyRealField_iff_aroots_im_eq_zero {x : AlgebraicClosure ℚ} :
    x ∈ totallyRealField ↔ ∀ z ∈ (minpoly ℚ x).aroots ℂ, z.im = 0 := by
  constructor
  · intro hx z hz
    have hmin_int : IsIntegral ℚ x := isIntegral_qbar x
    have hroot : Polynomial.eval₂ (Algebra.ofId ℚ ℂ) z (minpoly ℚ x) = 0 :=
      (Polynomial.mem_aroots.mp hz).2
    let Kx := IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))
    let f₀ : Kx →ₐ[ℚ] ℂ :=
      (AdjoinRoot.liftAlgHom (minpoly ℚ x) (Algebra.ofId ℚ ℂ) z hroot).comp
        (IntermediateField.adjoinRootEquivAdjoin ℚ hmin_int).symm.toAlgHom
    let _ : Algebra Kx ℂ := f₀.toRingHom.toAlgebra
    let σ : AlgebraicClosure ℚ →ₐ[ℚ] ℂ :=
      (IsAlgClosed.lift (R := Kx) (S := AlgebraicClosure ℚ) (M := ℂ)).restrictScalars ℚ
    have hσx : σ x = z := by
      have hcomm :=
        (IsAlgClosed.lift (R := Kx) (S := AlgebraicClosure ℚ) (M := ℂ)).commutes
          (IntermediateField.AdjoinSimple.gen ℚ x)
      change σ (IntermediateField.AdjoinSimple.gen ℚ x : AlgebraicClosure ℚ) = z
      rw [show σ (IntermediateField.AdjoinSimple.gen ℚ x : AlgebraicClosure ℚ) =
        f₀ (IntermediateField.AdjoinSimple.gen ℚ x) from hcomm]
      change AdjoinRoot.liftAlgHom (minpoly ℚ x) (Algebra.ofId ℚ ℂ) z hroot
        ((IntermediateField.adjoinRootEquivAdjoin ℚ hmin_int).symm
          (IntermediateField.AdjoinSimple.gen ℚ x)) = z
      rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]
    rw [← hσx]
    exact hx σ
  · intro hz σ
    have hroot : Polynomial.aeval (σ x) (minpoly ℚ x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    exact hz (σ x) (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero (isIntegral_qbar x), hroot⟩)

/-- An algebraic number `x ∈ AlgebraicClosure ℚ` lies in `totallyRealField` if and only if the
number field `ℚ(x)` is totally real (`NumberField.IsTotallyReal`). -/
theorem mem_totallyRealField_iff_isTotallyReal {x : AlgebraicClosure ℚ} :
    x ∈ totallyRealField ↔
      NumberField.IsTotallyReal
        (IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))) := by
  rw [mem_totallyRealField_iff_aroots_im_eq_zero]
  let Kx := IntermediateField.adjoin ℚ ({x} : Set (AlgebraicClosure ℚ))
  constructor
  · intro hz
    refine ⟨fun w ↦ ?_⟩
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    let φ : Kx →ₐ[ℚ] ℂ := w.embedding.toRatAlgHom
    have hgen : Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ x) (minpoly ℚ x) = 0 := by
      apply Subtype.ext
      have hval := Polynomial.aeval_algHom_apply Kx.val (IntermediateField.AdjoinSimple.gen ℚ x)
        (minpoly ℚ x)
      change Kx.val (Polynomial.aeval (IntermediateField.AdjoinSimple.gen ℚ x) (minpoly ℚ x)) = 0
      rw [← hval]
      exact minpoly.aeval ℚ x
    have hroot : Polynomial.aeval (φ (IntermediateField.AdjoinSimple.gen ℚ x))
        (minpoly ℚ x) = 0 := by
      rw [Polynomial.aeval_algHom_apply, hgen, map_zero]
    have hreal : (φ (IntermediateField.AdjoinSimple.gen ℚ x)).im = 0 :=
      hz _ (Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero (isIntegral_qbar x), hroot⟩)
    have hgen_conj : NumberField.ComplexEmbedding.conjugate w.embedding
        (IntermediateField.AdjoinSimple.gen ℚ x) =
        w.embedding (IntermediateField.AdjoinSimple.gen ℚ x) := by
      change star (φ (IntermediateField.AdjoinSimple.gen ℚ x)) =
        φ (IntermediateField.AdjoinSimple.gen ℚ x)
      exact Complex.conj_eq_iff_im.mpr hreal
    ext y
    have hy : y.1 ∈ Kx := y.2
    refine IntermediateField.adjoin_induction (F := ℚ) (s := ({x} : Set (AlgebraicClosure ℚ)))
      (motive := fun a ha ↦ NumberField.ComplexEmbedding.conjugate w.embedding ⟨a, ha⟩ =
        w.embedding ⟨a, ha⟩) ?_ ?_ ?_ ?_ ?_ hy
    · intro a ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hgen_conj
    · intro q
      change star (w.embedding (algebraMap ℚ Kx q)) = w.embedding (algebraMap ℚ Kx q)
      rw [RingHom.map_rat_algebraMap]
      exact Complex.conj_ofReal (q : ℝ)
    · intro a b ha hb hia hib
      change NumberField.ComplexEmbedding.conjugate w.embedding (⟨a, ha⟩ + ⟨b, hb⟩) =
        w.embedding (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, map_add, hia, hib]
    · intro a ha hia
      change NumberField.ComplexEmbedding.conjugate w.embedding (⟨a, ha⟩⁻¹) =
        w.embedding (⟨a, ha⟩⁻¹)
      rw [map_inv₀, map_inv₀, hia]
    · intro a b ha hb hia hib
      change NumberField.ComplexEmbedding.conjugate w.embedding (⟨a, ha⟩ * ⟨b, hb⟩) =
        w.embedding (⟨a, ha⟩ * ⟨b, hb⟩)
      rw [map_mul, map_mul, hia, hib]
  · intro htr z hz
    have hmin_int : IsIntegral ℚ x := isIntegral_qbar x
    have hroot : Polynomial.eval₂ (Algebra.ofId ℚ ℂ) z (minpoly ℚ x) = 0 :=
      (Polynomial.mem_aroots.mp hz).2
    let φ : Kx →+* ℂ :=
      ((AdjoinRoot.liftAlgHom (minpoly ℚ x) (Algebra.ofId ℚ ℂ) z hroot).comp
        (IntermediateField.adjoinRootEquivAdjoin ℚ hmin_int).symm.toAlgHom).toRingHom
    let w : NumberField.InfinitePlace Kx := NumberField.InfinitePlace.mk φ
    have hreal := NumberField.InfinitePlace.isReal_iff.mp (htr.isReal w)
    have hφ_real : NumberField.ComplexEmbedding.IsReal φ := by
      have hmk : NumberField.InfinitePlace.mk w.embedding = NumberField.InfinitePlace.mk φ :=
        NumberField.InfinitePlace.mk_embedding w
      rcases NumberField.InfinitePlace.mk_eq_iff.mp hmk with h2 | h2
      · rwa [← h2]
      · rw [← h2]
        exact (NumberField.ComplexEmbedding.isReal_conjugate_iff).mpr hreal
    have hconj : star (φ (IntermediateField.AdjoinSimple.gen ℚ x)) =
        φ (IntermediateField.AdjoinSimple.gen ℚ x) := by
      have h := NumberField.ComplexEmbedding.isReal_iff.mp hφ_real
      simpa using RingHom.congr_fun h (IntermediateField.AdjoinSimple.gen ℚ x)
    have hφx : φ (IntermediateField.AdjoinSimple.gen ℚ x) = z := by
      change AdjoinRoot.liftAlgHom (minpoly ℚ x) (Algebra.ofId ℚ ℂ) z hroot
        ((IntermediateField.adjoinRootEquivAdjoin ℚ hmin_int).symm
          (IntermediateField.AdjoinSimple.gen ℚ x)) = z
      rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]
    rw [hφx] at hconj
    exact Complex.conj_eq_iff_im.mp hconj

end Papers.arxiv_2308_03981
