module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Unifying Linear Algebra",
   arXiv:2306.01490, https://arxiv.org/abs/2306.01490. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Main Equation and Characterization of Determinants

This module formalizes the axiomatic theory of $n$-determinants via a single vector-expansion
identity ("the main equation") from Jerzy Dydak, *"Unifying Linear Algebra"*
(`arXiv:2306.01490v1`), proved under standard Lean axioms.

Given a module $V$ over a semiring $F$, a function $D : V^n \to F$ satisfies the main equation if
$D(v_1, \dots, v_n) \cdot b = \sum_{k=1}^n D(v_1, \dots, b, \dots, v_n) \cdot v_k$ for all $v$
and $b \in V$. Over a field $F$, an $n$-determinant is a nonzero solution on a space $V$ not
spanned by fewer than $n$ vectors ($\dim_F V = n$), implying vanishing on linearly dependent
tuples, multilinearity, alternating and antisymmetric structure, linear-independence detection,
Cramer's rule, characterization of alternating solutions, and scalar uniqueness.

## Main declarations

* `Papers.«arxiv-2306.01490».SatisfiesMainEquation` and `IsNDeterminant`: the main equation and
  $n$-determinant predicate, with `isNDeterminant_iff_not_span_tuple` and
  `isNDeterminant_iff_finrank`.
* `Papers.«arxiv-2306.01490».example1Det`: piecewise solution on $\mathbb{R}^2$ failing
  multilinearity when $\dim V < n$.
* `Papers.«arxiv-2306.01490».IsNDeterminant.isMultilinear`, `IsNDeterminant.isAlternating`,
  `IsNDeterminant.isAntisymmetric`, and `IsNDeterminant.toAlternatingMap`: multilinearity and
  alternating structure across all dimensions and field characteristics.
* `Papers.«arxiv-2306.01490».IsNDeterminant.apply_ne_zero_iff_linearIndependent`: nonvanishing
  characterizes linear independence.
* `Papers.«arxiv-2306.01490».tupleInterchange`, `tupleScale`, `tupleReplace`: elementary tuple
  operations and determinant transformation rules.
* `Papers.«arxiv-2306.01490».satisfiesMainEquation_of_alternatingMap`,
  `isNDeterminant_iff_alternating`, `cramers_rule_iff`, and
  `exists_smul_of_isNDeterminant_of_alternatingMap`: characterization, Cramer's rule, and scalar
  uniqueness.

## Source correspondence

* Section 2 opening (`\label{MainEquation}`, lines 134–137): `SatisfiesMainEquation`,
  `span_range_eq_top_of_satisfiesMainEquation`, `exists_span_eq_top_of_satisfiesMainEquation`.
* Example 2.1 (`\label{Example1}`, lines 139–147 & line 327): `example1Det`,
  `satisfiesMainEquation_example1Det`, `not_isMultilinear_example1Det`,
  `not_isNDeterminant_example1Det`.
* Definition 2.2 (`\label{MainDefinition}`, lines 152–158): `IsNDeterminant`,
  `isNDeterminant_iff_not_span_tuple`, `IsNDeterminant.finrank_eq`, `isNDeterminant_iff_finrank`.
* Observation 2.3 (`\label{1dimCase}`, lines 160–167): `exists_mul_of_isNDeterminant_one`,
  `isNDeterminant_one_iff`, `isNDeterminant_zero_iff`.
* Observation 2.4 & Proposition 2.5 (`\label{Nullity}`, `\label{LinearDependenceProp}`,
  lines 169–182): `AreParallel`, `IsNDeterminant.apply_eq_zero_of_areParallel`,
  `IsNDeterminant.map_eq_zero_of_eq`, `IsNDeterminant.apply_eq_zero_of_not_linearIndependent`.
* Proposition 2.6 (`\label{MultiLinearity}`, lines 184–209): `IsMultilinear`,
  `IsNDeterminant.isMultilinear`, `IsNDeterminant.toMultilinearMap`.
* Propositions 2.7 & 2.8 (`\label{AntiSymmetry}`, `\label{LinearInDependenceProp}`,
  lines 211–233): `IsAntisymmetric`, `IsAlternating`, `IsNDeterminant.isAlternating`,
  `IsNDeterminant.isAntisymmetric`, `IsNDeterminant.toAlternatingMap`,
  `IsNDeterminant.apply_ne_zero_iff_linearIndependent`.
* Elementary tuple operations (lines 235–240): `tupleInterchange`, `tupleScale`, `tupleReplace`.
* Theorem 2.9 (`\label{CharOfDeterminants}`, lines 242–252):
  `satisfiesMainEquation_of_alternatingMap`,
  `satisfiesMainEquation_of_isMultilinear_of_isAntisymmetric`, `isNDeterminant_iff_alternating`.
* Corollaries 2.10 & 2.11 (`\label{CramersRule}`, `\label{UniquenessOfDet}`, lines 255–276):
  `cramers_rule_iff`, `cramers_rule_existsUnique`,
  `exists_smul_of_isNDeterminant_of_alternatingMap`, `exists_ne_zero_smul_of_isNDeterminant`,
  `exists_smul_of_isNDeterminant_of_isAntisymmetric`.

## Formalization notes

1. **Dimension bound in `\label{CharOfDeterminants}`**: The statement omits an upper bound on
   $\dim_{\mathbb{F}} V$, though its proof reduces to a finite basis and uses pigeonhole on
   $(n + 1)$ basis vectors ($\dim_{\mathbb{F}} V \le n$). On $\mathbb{Q}^3$ (`finrank_rat_three`,
   $n = 2$), `ratProjDet2` is multilinear, alternating, and antisymmetric yet fails
   `SatisfiesMainEquation` (`not_satisfiesMainEquation_ratProjDet2`).
2. **Antisymmetric versus alternating in characteristic $2$ (`\label{CharOfDeterminants}`,
   `\label{UniquenessOfDet}`)**: Lines 211–215 conflate antisymmetry with the alternating
   condition. Over $\mathbb{Z}/2\mathbb{Z}$ (`finrank_zmodTwo_two`, $n = 2$), `zmodTwoDot` is
   multilinear and antisymmetric yet fails `SatisfiesMainEquation`
   (`not_satisfiesMainEquation_zmodTwoDot`) and is not a scalar multiple of the $2$-determinant
   `zmodTwoStdDet` (`not_exists_smul_zmodTwoDot_zmodTwoStdDet`). Both theorems hold over all fields
   for alternating maps and whenever $(2 : F) \ne 0$ for antisymmetric multilinear maps.
-/

public section

namespace Papers.arxiv_2306_01490

/-! ### The main equation and spanning consequences -/

/-- A function `D : (Fin n → V) → F` satisfies the main determinant equation if for every
`n`-tuple `v` and vector `b : V`, `D v • b = ∑ k : Fin n, D (Function.update v k b) • v k`. -/
def SatisfiesMainEquation {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] {n : ℕ}
    (D : (Fin n → V) → F) : Prop :=
  ∀ (v : Fin n → V) (b : V), D v • b = ∑ k : Fin n, D (Function.update v k b) • v k

theorem satisfiesMainEquation_def {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {n : ℕ} (D : (Fin n → V) → F) :
    SatisfiesMainEquation D ↔
      ∀ (v : Fin n → V) (b : V), D v • b = ∑ k : Fin n, D (Function.update v k b) • v k :=
  Iff.rfl

section MainEquationSpan

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F}

/-- If `D` satisfies the main equation over a field `F` and `D v ≠ 0`, then `v` spans `V`. -/
theorem span_range_eq_top_of_satisfiesMainEquation (hD : SatisfiesMainEquation D) {v : Fin n → V}
    (hv : D v ≠ 0) : Submodule.span F (Set.range v) = ⊤ := by
  refine eq_top_iff.mpr fun b _ ↦ ?_
  have hb : b = ∑ k : Fin n, ((D v)⁻¹ * D (Function.update v k b)) • v k := by
    conv_lhs => rw [← inv_smul_smul₀ hv b, hD v b, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_smul (D v)⁻¹ _ (v k)).symm
  rw [hb]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Any nonzero `D : (Fin n → V) → F` satisfying the main equation over a field `F` admits an
`n`-tuple spanning `V`. -/
theorem exists_span_eq_top_of_satisfiesMainEquation (hne : D ≠ 0) (hD : SatisfiesMainEquation D) :
    ∃ v : Fin n → V, Submodule.span F (Set.range v) = ⊤ :=
  let ⟨v, hv⟩ := Function.ne_iff.mp hne
  ⟨v, span_range_eq_top_of_satisfiesMainEquation hD hv⟩

/-- Any vector space admitting a nonzero solution `D : (Fin n → V) → F` to the main equation is
finite-dimensional. -/
theorem finite_of_satisfiesMainEquation (hne : D ≠ 0) (hD : SatisfiesMainEquation D) :
    Module.Finite F V := by
  classical
  obtain ⟨v, hv⟩ := exists_span_eq_top_of_satisfiesMainEquation hne hD
  exact ⟨⟨Finset.univ.image v, by simpa using hv⟩⟩

/-- Any vector space admitting a nonzero solution `D : (Fin n → V) → F` to the main equation has
`Module.finrank F V ≤ n`. -/
theorem finrank_le_of_satisfiesMainEquation (hne : D ≠ 0) (hD : SatisfiesMainEquation D) :
    Module.finrank F V ≤ n := by
  obtain ⟨v, hv⟩ := exists_span_eq_top_of_satisfiesMainEquation hne hD
  rw [← finrank_top F V, ← hv]
  exact (finrank_range_le_card v).trans_eq (Fintype.card_fin n)

end MainEquationSpan

/-! ### Piecewise real counterexample when $\dim V < n$ -/

/-- Piecewise function on `ℝ²` sending `(x, y)` to `0` if `x = 0` or `y = 0` and to `x - y`
otherwise; satisfies the `2`-variable main equation on `ℝ` without being multilinear. -/
noncomputable def example1Det (v : Fin 2 → ℝ) : ℝ :=
  @ite ℝ (v 0 = 0 ∨ v 1 = 0) (Classical.propDecidable _) 0 (v 0 - v 1)

theorem example1Det_def (v : Fin 2 → ℝ) :
    example1Det v = @ite ℝ (v 0 = 0 ∨ v 1 = 0) (Classical.propDecidable _) 0 (v 0 - v 1) := by rfl

@[simp]
theorem example1Det_of_zero_left (v : Fin 2 → ℝ) (h : v 0 = 0) : example1Det v = 0 := by
  unfold example1Det; split_ifs with hcond <;> [rfl; exact False.elim (hcond (Or.inl h))]

@[simp]
theorem example1Det_of_zero_right (v : Fin 2 → ℝ) (h : v 1 = 0) : example1Det v = 0 := by
  unfold example1Det; split_ifs with hcond <;> [rfl; exact False.elim (hcond (Or.inr h))]

@[simp]
theorem example1Det_of_ne_zero (v : Fin 2 → ℝ) (h₀ : v 0 ≠ 0) (h₁ : v 1 ≠ 0) :
    example1Det v = v 0 - v 1 := by
  unfold example1Det; split_ifs with hcond <;> [exact False.elim (hcond.elim h₀ h₁); rfl]

/-- The piecewise function `example1Det` is nonzero. -/
theorem example1Det_ne_zero : example1Det ≠ 0 := fun h ↦ by
  have hval : example1Det ![2, 1] = 0 := congr_fun h ![2, 1]
  rw [example1Det_of_ne_zero ![2, 1] (by norm_num) (by norm_num)] at hval
  norm_num at hval

/-- The piecewise function `example1Det` satisfies the `2`-variable main equation on `ℝ`. -/
theorem satisfiesMainEquation_example1Det : SatisfiesMainEquation example1Det := fun v b ↦ by
  rw [Fin.sum_univ_two]; simp only [smul_eq_mul]
  by_cases hb : b = 0
  · rw [example1Det_of_zero_left (Function.update v 0 b) (by simp [hb]),
      example1Det_of_zero_right (Function.update v 1 b) (by simp [hb]), hb]; ring
  · by_cases hv0 : v 0 = 0
    · rw [example1Det_of_zero_left v hv0,
        example1Det_of_zero_left (Function.update v 1 b) (by simp [hv0]), hv0]; ring
    · by_cases hv1 : v 1 = 0
      · rw [example1Det_of_zero_right v hv1,
          example1Det_of_zero_right (Function.update v 0 b) (by simp [hv1]), hv1]; ring
      · rw [example1Det_of_ne_zero v hv0 hv1,
          example1Det_of_ne_zero (Function.update v 0 b) (by simp [hb]) (by simp [hv1]),
          example1Det_of_ne_zero (Function.update v 1 b) (by simp [hv0]) (by simp [hb])]
        simp only [Function.update_self, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
          Function.update_of_ne, one_ne_zero]; ring

/-! ### Definition and dimension characterization of $n$-determinants -/

section NDeterminantDefs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F}

/-- An `n`-determinant on a vector space `V` over a field `F` is a nonzero function
`D : (Fin n → V) → F` satisfying the main equation such that no finite subset of `V` of
cardinality strictly less than `n` spans `V`. -/
def IsNDeterminant (D : (Fin n → V) → F) : Prop :=
  D ≠ 0 ∧ SatisfiesMainEquation D ∧ ∀ s : Finset V, s.card < n → Submodule.span F (s : Set V) ≠ ⊤

theorem isNDeterminant_def (D : (Fin n → V) → F) :
    IsNDeterminant D ↔
      D ≠ 0 ∧ SatisfiesMainEquation D ∧
        ∀ s : Finset V, s.card < n → Submodule.span F (s : Set V) ≠ ⊤ :=
  Iff.rfl

/-- An `n`-determinant is nonzero. -/
theorem IsNDeterminant.ne_zero (hD : IsNDeterminant D) : D ≠ 0 := hD.1

/-- An `n`-determinant satisfies the main equation. -/
theorem IsNDeterminant.satisfiesMainEquation (hD : IsNDeterminant D) : SatisfiesMainEquation D :=
  hD.2.1

/-- If `D` is an `n`-determinant on `V`, no `Finset` of cardinality `< n` spans `V`. -/
theorem IsNDeterminant.span_ne_top_of_card_lt (hD : IsNDeterminant D) {s : Finset V}
    (hs : s.card < n) : Submodule.span F (s : Set V) ≠ ⊤ :=
  hD.2.2 s hs

/-- For `1 ≤ n`, the finset non-spanning condition in `IsNDeterminant` is equivalent to `V` not
being spanned by any `(n - 1)`-tuple of vectors. -/
theorem isNDeterminant_iff_not_span_tuple (hn : 1 ≤ n) :
    IsNDeterminant D ↔
      D ≠ 0 ∧ SatisfiesMainEquation D ∧
        ∀ w : Fin (n - 1) → V, Submodule.span F (Set.range w) ≠ ⊤ := by
  classical
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hs w ↦ ?_, fun hw s hs ↦ ?_⟩
  · have hcard : (Finset.univ.image w).card < n :=
      Finset.card_image_le.trans_lt (by rw [Finset.card_fin]; omega)
    simpa using hs (Finset.univ.image w) hcard
  · rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · have hzero := hw fun _ : Fin (n - 1) ↦ (0 : V)
      have hbot : Submodule.span F (Set.range fun _ : Fin (n - 1) ↦ (0 : V)) = ⊥ :=
        Submodule.span_eq_bot.mpr fun _ ⟨_, hx⟩ ↦ hx.symm
      rw [hbot] at hzero; simpa using hzero
    · let e : Fin s.card ≃ s := s.equivFin.symm
      let w : Fin (n - 1) → V := fun i ↦ if hi : (i : ℕ) < s.card then (e ⟨i, hi⟩ : V) else v₀
      have hrng : Set.range w = (s : Set V) := Set.ext fun x ↦
        ⟨fun ⟨i, hi⟩ ↦ hi ▸ by dsimp [w]; split_ifs with h <;> [exact (e ⟨i, h⟩).2; exact hv₀],
          fun hx ↦ ⟨⟨e.symm ⟨x, hx⟩, by omega⟩, by simp [w, (e.symm ⟨x, hx⟩).isLt]⟩⟩
      exact hrng ▸ hw w

/-- If `V` admits an `n`-determinant over `F`, then `V` is finite-dimensional over `F`. -/
theorem IsNDeterminant.finite (hD : IsNDeterminant D) : Module.Finite F V :=
  finite_of_satisfiesMainEquation hD.ne_zero hD.satisfiesMainEquation

/-- If `D` is an `n`-determinant on `V` over `F`, then `Module.finrank F V = n`. -/
theorem IsNDeterminant.finrank_eq (hD : IsNDeterminant D) : Module.finrank F V = n := by
  classical
  have hfin : Module.Finite F V := hD.finite
  have hle := finrank_le_of_satisfiesMainEquation hD.ne_zero hD.satisfiesMainEquation
  by_contra hne
  let b := Module.finBasis F V
  let s : Finset V := Finset.univ.image b
  have hcard : s.card < n :=
    lt_of_le_of_lt (Finset.card_image_le.trans_eq (Finset.card_fin _)) (lt_of_le_of_ne hle hne)
  exact hD.span_ne_top_of_card_lt hcard (by simp [s])

/-- A function `D : (Fin n → V) → F` is an `n`-determinant if and only if `D ≠ 0`, `D` satisfies
the main equation, `V` is finite-dimensional over `F`, and `Module.finrank F V = n`. -/
theorem isNDeterminant_iff_finrank :
    IsNDeterminant D ↔
      D ≠ 0 ∧ SatisfiesMainEquation D ∧ Module.Finite F V ∧ Module.finrank F V = n := by
  refine ⟨fun hD ↦ ⟨hD.ne_zero, hD.satisfiesMainEquation, hD.finite, hD.finrank_eq⟩, ?_⟩
  rintro ⟨hne, hmain, _, hdim⟩
  refine ⟨hne, hmain, fun s hs hspan ↦ ?_⟩
  have hle : Module.finrank F V ≤ s.card := by
    rw [← finrank_top F V, ← hspan]
    exact (finrank_span_le_card (s : Set V)).trans_eq (by simp)
  omega

end NDeterminantDefs

/-- The piecewise function `example1Det` on `ℝ` is not a `2`-determinant because `dim_ℝ ℝ = 1`. -/
theorem not_isNDeterminant_example1Det : ¬ IsNDeterminant example1Det := fun hD ↦ by
  have hdim := hD.finrank_eq; rw [Module.finrank_self ℝ] at hdim; omega

/-! ### Low-dimensional $n$-determinants ($n = 1$ and $n = 0$) -/

/-- Every `1`-determinant `D : (Fin 1 → F) → F` on a field `F` has the form `D x = m * x 0` for a
nonzero scalar `m : F`. -/
theorem exists_mul_of_isNDeterminant_one {F : Type*} [Field F] {D : (Fin 1 → F) → F}
    (hD : IsNDeterminant D) : ∃ m : F, m ≠ 0 ∧ ∀ x : Fin 1 → F, D x = m * x 0 := by
  let e : Fin 1 → F := fun _ ↦ 1
  have hform : ∀ x : Fin 1 → F, D x = D e * x 0 := fun x ↦ by
    have hmain := hD.satisfiesMainEquation e (x 0)
    have hupd : Function.update e 0 (x 0) = x := by ext i; fin_cases i; rfl
    rw [Fin.sum_univ_one, hupd] at hmain
    simpa [e, smul_eq_mul] using hmain.symm
  exact ⟨D e, fun hz ↦ hD.ne_zero (funext fun x ↦ by simp [hform x, hz]), hform⟩

/-- A function `D : (Fin 1 → F) → F` is a `1`-determinant if and only if `D x = m * x 0` for some
nonzero `m : F`. -/
theorem isNDeterminant_one_iff {F : Type*} [Field F] {D : (Fin 1 → F) → F} :
    IsNDeterminant D ↔ ∃ m : F, m ≠ 0 ∧ ∀ x : Fin 1 → F, D x = m * x 0 := by
  refine ⟨exists_mul_of_isNDeterminant_one, fun ⟨m, hm, hDx⟩ ↦ isNDeterminant_iff_finrank.mpr ?_⟩
  refine ⟨fun hz ↦ hm ?_, fun v b ↦ ?_, inferInstance, Module.finrank_self F⟩
  · have h1 : D (fun _ ↦ 1) = 0 := congr_fun hz (fun _ ↦ 1)
    rw [hDx] at h1; simpa using h1
  · rw [Fin.sum_univ_one, hDx v, hDx (Function.update v 0 b)]
    simp [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]

/-- A function `D : (Fin 0 → V) → F` is a `0`-determinant if and only if `V` is a subsingleton
and `D 0 ≠ 0`. -/
theorem isNDeterminant_zero_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {D : (Fin 0 → V) → F} : IsNDeterminant D ↔ Subsingleton V ∧ D 0 ≠ 0 := by
  constructor
  · intro hD
    obtain ⟨v, hv⟩ :=
      exists_span_eq_top_of_satisfiesMainEquation hD.ne_zero hD.satisfiesMainEquation
    have hsub : Subsingleton V := Subsingleton.intro fun x y ↦ by
      have hx : x ∈ (⊤ : Submodule F V) := trivial
      have hy : y ∈ (⊤ : Submodule F V) := trivial
      rw [← hv, Set.range_eq_empty, Submodule.span_empty] at hx hy
      rw [(Submodule.mem_bot F).mp hx, (Submodule.mem_bot F).mp hy]
    exact ⟨hsub, fun hz ↦ hD.ne_zero (funext fun w ↦ (Subsingleton.elim w 0 ▸ hz))⟩
  · rintro ⟨hsub, hD0⟩
    refine ⟨fun h ↦ hD0 (congr_fun h 0), fun v b ↦ ?_, fun _ hs ↦ by omega⟩
    rw [Subsingleton.elim b 0, smul_zero, Finset.univ_eq_empty, Finset.sum_empty]

/-! ### Parallel vectors, linear dependence, and vanishing -/

/-- Two vectors `u` and `w` in an `F`-module `V` are parallel (collinear) if one is a scalar
multiple of the other. -/
def AreParallel (F : Type*) [Semiring F] {V : Type*} [AddCommMonoid V] [Module F V]
    (u w : V) : Prop := (∃ c : F, u = c • w) ∨ (∃ c : F, w = c • u)

theorem areParallel_def (F : Type*) [Semiring F] {V : Type*} [AddCommMonoid V] [Module F V]
    (u w : V) : AreParallel F u w ↔ (∃ c : F, u = c • w) ∨ (∃ c : F, w = c • u) := Iff.rfl

@[simp]
theorem areParallel_self (F : Type*) [Semiring F] {V : Type*} [AddCommMonoid V] [Module F V]
    (u : V) : AreParallel F u u := Or.inl ⟨1, (one_smul F u).symm⟩

/-- Parallelism of vectors is symmetric. -/
theorem areParallel_symm {F : Type*} [Semiring F] {V : Type*} [AddCommMonoid V] [Module F V]
    {u w : V} (h : AreParallel F u w) : AreParallel F w u := h.symm

section LinearDependence

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F}

/-- Any `n`-determinant vanishes on linearly dependent `n`-tuples. -/
theorem IsNDeterminant.apply_eq_zero_of_not_linearIndependent (hD : IsNDeterminant D)
    {v : Fin n → V} (hv : ¬ LinearIndependent F v) : D v = 0 := by
  by_contra hDv
  have hspan := span_range_eq_top_of_satisfiesMainEquation hD.satisfiesMainEquation hDv
  exact hv (linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank, hspan, finrank_top, hD.finrank_eq, Fintype.card_fin]))

/-- Any `n`-determinant vanishes when two entries at distinct indices `k ≠ m` are parallel. -/
theorem IsNDeterminant.apply_eq_zero_of_areParallel (hD : IsNDeterminant D) {v : Fin n → V}
    {k m : Fin n} (hkm : k ≠ m) (hpar : AreParallel F (v k) (v m)) : D v = 0 := by
  refine hD.apply_eq_zero_of_not_linearIndependent fun hli ↦ ?_
  rw [Fintype.linearIndependent_iff] at hli
  have aux : ∀ {i j : Fin n}, i ≠ j → ∀ c : F, v i = c • v j → False := fun {i j} hij c hvc ↦ by
    let g : Fin n → F := Function.update (Function.update (0 : Fin n → F) j (-c)) i 1
    have hsum : ∑ r : Fin n, g r • v r = 0 := by
      have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ hmem]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j, g r • v r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          simp [g, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hr)).1, (Finset.mem_erase.mp hr).1]
      rw [hrest, zero_add]; simp [g, hij.symm, hvc, neg_smul]
    have hi1 : g i = 0 := hli g hsum i
    simp [g] at hi1
  exact hpar.elim (fun ⟨c, hc⟩ ↦ aux hkm c hc) (fun ⟨c, hc⟩ ↦ aux hkm.symm c hc)

/-- Any `n`-determinant vanishes when two entries at distinct indices `k ≠ m` are equal. -/
theorem IsNDeterminant.map_eq_zero_of_eq (hD : IsNDeterminant D) {v : Fin n → V} {k m : Fin n}
    (hkm : k ≠ m) (heq : v k = v m) : D v = 0 :=
  hD.apply_eq_zero_of_areParallel hkm (heq ▸ areParallel_self F (v k))

end LinearDependence

/-! ### Multilinearity of $n$-determinants -/

/-- A function `f : (∀ i : Fin n, V i) → W` is `F`-multilinear if it is additive and homogeneous
of degree `1` in each coordinate independently. -/
def IsMultilinear (F : Type*) [Semiring F] {n : ℕ} {V : Fin n → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] {W : Type*} [AddCommMonoid W] [Module F W]
    (f : (∀ i, V i) → W) : Prop :=
  (∀ (u : ∀ i, V i) (k : Fin n) (x y : V k),
    f (Function.update u k (x + y)) = f (Function.update u k x) + f (Function.update u k y)) ∧
  (∀ (u : ∀ i, V i) (k : Fin n) (c : F) (x : V k),
    f (Function.update u k (c • x)) = c • f (Function.update u k x))

theorem isMultilinear_def (F : Type*) [Semiring F] {n : ℕ} {V : Fin n → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] {W : Type*} [AddCommMonoid W] [Module F W]
    (f : (∀ i, V i) → W) :
    IsMultilinear F f ↔
      (∀ (u : ∀ i, V i) (k : Fin n) (x y : V k),
        f (Function.update u k (x + y)) = f (Function.update u k x) + f (Function.update u k y)) ∧
      (∀ (u : ∀ i, V i) (k : Fin n) (c : F) (x : V k),
        f (Function.update u k (c • x)) = c • f (Function.update u k x)) := Iff.rfl

section MultilinearityDefs

variable {F : Type*} [Semiring F] {n : ℕ} {V : Fin n → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] {W : Type*} [AddCommMonoid W] [Module F W]

/-- Bundles a function satisfying `IsMultilinear` into a Mathlib `MultilinearMap`. -/
def IsMultilinear.toMultilinearMap {f : (∀ i, V i) → W} (hf : IsMultilinear F f) :
    MultilinearMap (RingHom.id F) V W where
  toFun := f
  map_update_add' := fun {inst} u k x y ↦ by
    rw [Subsingleton.elim inst (instDecidableEqFin n)]; exact hf.1 u k x y
  map_update_smul' := fun {inst} u k c x ↦ by
    rw [Subsingleton.elim inst (instDecidableEqFin n)]; exact hf.2 u k c x

@[simp]
theorem IsMultilinear.coe_toMultilinearMap {f : (∀ i, V i) → W} (hf : IsMultilinear F f) :
    ⇑hf.toMultilinearMap = f := by rfl

@[simp]
theorem isMultilinear_coe_multilinearMap (f : MultilinearMap (RingHom.id F) V W) :
    IsMultilinear F (f : (∀ i, V i) → W) :=
  ⟨fun u k x y ↦ f.map_update_add u k x y, fun u k c x ↦ f.map_update_smul u k c x⟩

end MultilinearityDefs

/-- The piecewise function `example1Det` on `ℝ` is not `ℝ`-multilinear. -/
theorem not_isMultilinear_example1Det : ¬ IsMultilinear ℝ example1Det := fun hmul ↦ by
  have h := hmul.2 ![1, 1] 0 2 1
  have hupd1 : Function.update (![1, 1] : Fin 2 → ℝ) 0 (1 : ℝ) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hupd2 : Function.update (![1, 1] : Fin 2 → ℝ) 0 ((2 : ℝ) • (1 : ℝ)) = ![2, 1] := by
    ext i; fin_cases i <;> norm_num
  rw [hupd1, hupd2, example1Det_of_ne_zero ![2, 1] (by norm_num) (by norm_num),
    example1Det_of_ne_zero ![1, 1] (by norm_num) (by norm_num)] at h
  norm_num at h

section NDeterminantMultilinear

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F}

private lemma eq_zero_of_smul_mem_span_erase (hD : IsNDeterminant D) (u : Fin n → V) (k : Fin n)
    {δ : F} (hmem : ∀ b : V, ∃ c : Fin n → F, δ • b = ∑ j ∈ Finset.univ.erase k, c j • u j) :
    δ = 0 := by
  classical
  by_contra hδ
  let s : Finset V := (Finset.univ.erase k).image u
  have hcard : s.card < n := Finset.card_image_le.trans_lt
    (by simp [Finset.card_erase_of_mem (Finset.mem_univ k)]; have := k.isLt; omega)
  refine hD.span_ne_top_of_card_lt hcard (eq_top_iff.mpr fun b _ ↦ ?_)
  obtain ⟨c, hc⟩ := hmem b
  have hb : b = ∑ j ∈ Finset.univ.erase k, (δ⁻¹ * c j) • u j := by
    rw [← inv_smul_smul₀ hδ b, hc, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_smul δ⁻¹ (c j) (u j)).symm
  rw [hb]
  exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem u hj)))

/-- Every `n`-determinant on a vector space `V` over a field `F` is `F`-multilinear. -/
theorem IsNDeterminant.isMultilinear (hD : IsNDeterminant D) : IsMultilinear F D := by
  constructor
  · intro u k x y
    let u₁ := Function.update u k x
    let u₂ := Function.update u k y
    let u₁₂ := Function.update u k (x + y)
    refine sub_eq_zero.mp (eq_zero_of_smul_mem_span_erase hD u k fun b ↦ ?_)
    refine ⟨fun j ↦ D (Function.update u₁₂ j b) -
        (D (Function.update u₁ j b) + D (Function.update u₂ j b)), ?_⟩
    rw [sub_smul, add_smul, hD.satisfiesMainEquation u₁₂ b, hD.satisfiesMainEquation u₁ b,
      hD.satisfiesMainEquation u₂ b, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hk : D (Function.update u₁₂ k b) • u₁₂ k -
        (D (Function.update u₁ k b) • u₁ k + D (Function.update u₂ k b) • u₂ k) = 0 := by
      simp [u₁, u₂, u₁₂, smul_add]
    rw [hk, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [u₁, u₂, u₁₂, (Finset.mem_erase.mp hj).1, sub_smul, add_smul]
  · intro u k c x
    let u₁ := Function.update u k x
    let u₂ := Function.update u k (c • x)
    change D u₂ = c * D u₁
    refine sub_eq_zero.mp (eq_zero_of_smul_mem_span_erase hD u k fun b ↦ ?_)
    refine ⟨fun j ↦ D (Function.update u₂ j b) - c * D (Function.update u₁ j b), ?_⟩
    rw [sub_smul, mul_smul, hD.satisfiesMainEquation u₂ b, hD.satisfiesMainEquation u₁ b,
      Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
    have hk : D (Function.update u₂ k b) • u₂ k - c • (D (Function.update u₁ k b) • u₁ k) = 0 := by
      simp [u₁, u₂, smul_smul, mul_comm]
    rw [hk, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [u₁, u₂, (Finset.mem_erase.mp hj).1, sub_smul, mul_smul]

/-- Bundles an `n`-determinant as a Mathlib `MultilinearMap`. -/
def IsNDeterminant.toMultilinearMap (hD : IsNDeterminant D) :
    MultilinearMap (RingHom.id F) (fun _ : Fin n ↦ V) F := hD.isMultilinear.toMultilinearMap

@[simp]
theorem IsNDeterminant.coe_toMultilinearMap (hD : IsNDeterminant D) :
    ⇑hD.toMultilinearMap = D := by rfl

end NDeterminantMultilinear

/-! ### Antisymmetry, alternating maps, and linear independence -/

/-- A function `f : (Fin n → V) → W` is antisymmetric if swapping any two entries at indices
`i < j` negates the value of `f`. -/
def IsAntisymmetric {n : ℕ} {V W : Type*} [Neg W] (f : (Fin n → V) → W) : Prop :=
  ∀ (u : Fin n → V) {i j : Fin n}, i < j → f (u ∘ Equiv.swap i j) = -f u

theorem isAntisymmetric_def {n : ℕ} {V W : Type*} [Neg W] (f : (Fin n → V) → W) :
    IsAntisymmetric f ↔
      ∀ (u : Fin n → V) {i j : Fin n}, i < j → f (u ∘ Equiv.swap i j) = -f u := Iff.rfl

/-- Antisymmetry for `i < j` is equivalent to sign reversal for all `i ≠ j`. -/
theorem isAntisymmetric_iff_swap_ne {n : ℕ} {V W : Type*} [InvolutiveNeg W]
    {f : (Fin n → V) → W} :
    IsAntisymmetric f ↔ ∀ (u : Fin n → V) {i j : Fin n}, i ≠ j → f (u ∘ Equiv.swap i j) = -f u :=
  ⟨fun hf u {i j} hij ↦ (lt_or_gt_of_ne hij).elim (hf u) fun hgt ↦ Equiv.swap_comm i j ▸ hf u hgt,
    fun hf u {_ _} hij ↦ hf u (ne_of_lt hij)⟩

/-- A function `f : (Fin n → V) → W` is alternating if it vanishes whenever two entries at distinct
indices coincide. -/
def IsAlternating {n : ℕ} {V W : Type*} [Zero W] (f : (Fin n → V) → W) : Prop :=
  ∀ (u : Fin n → V) {i j : Fin n}, i ≠ j → u i = u j → f u = 0

theorem isAlternating_def {n : ℕ} {V W : Type*} [Zero W] (f : (Fin n → V) → W) :
    IsAlternating f ↔ ∀ (u : Fin n → V) {i j : Fin n}, i ≠ j → u i = u j → f u = 0 := Iff.rfl

@[simp]
theorem isAlternating_coe_alternatingMap {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} (f : V [⋀^Fin n]→ₗ[F] W) :
    IsAlternating (f : (Fin n → V) → W) :=
  fun u _ _ hij huv ↦ f.map_eq_zero_of_eq u huv hij

/-- Bundles a multilinear alternating function into a Mathlib `AlternatingMap`. -/
def IsMultilinear.toAlternatingMap {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} {f : (Fin n → V) → W}
    (hmul : IsMultilinear F f) (halt : IsAlternating f) : V [⋀^Fin n]→ₗ[F] W where
  toMultilinearMap := hmul.toMultilinearMap
  map_eq_zero_of_eq' u _ _ huv hij := halt u hij huv

@[simp]
theorem IsMultilinear.coe_toAlternatingMap {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} {f : (Fin n → V) → W}
    (hmul : IsMultilinear F f) (halt : IsAlternating f) :
    ⇑(hmul.toAlternatingMap halt) = f := by rfl

/-- Every multilinear alternating function into an additive commutative group is antisymmetric
(valid over any semiring `F`, including characteristic `2`). -/
theorem IsAlternating.isAntisymmetric {F : Type*} [Semiring F] {n : ℕ} {V W : Type*}
    [AddCommMonoid V] [Module F V] [AddCommGroup W] [Module F W] {f : (Fin n → V) → W}
    (hmul : IsMultilinear F f) (halt : IsAlternating f) : IsAntisymmetric f := by
  intro u i j hij
  have hne : i ≠ j := ne_of_lt hij
  let w := Function.update (Function.update u i (u i + u j)) j (u i + u j)
  have hw0 : f w = 0 := halt w hne (by simp [w, hne])
  have hexpand : f w = f u + f (u ∘ Equiv.swap i j) := by
    dsimp [w]
    rw [hmul.1 _ j (u i) (u j), Function.update_comm hne (u i + u j) (u i) u,
      Function.update_comm hne (u i + u j) (u j) u, Function.update_eq_self,
      hmul.1 _ i (u i) (u j), hmul.1 _ i (u i) (u j)]
    have h1 : f (Function.update (Function.update u j (u i)) i (u i)) = 0 :=
      halt _ hne (by simp [hne.symm])
    have h3 : Function.update (Function.update u j (u i)) i (u j) = u ∘ Equiv.swap i j := by
      rw [Equiv.comp_swap_eq_update]
    have h4 : f (Function.update u i (u j)) = 0 := halt _ hne (by simp [hne.symm])
    rw [h1, zero_add, h3, Function.update_eq_self, h4, add_zero, add_comm]
  exact eq_neg_of_add_eq_zero_right (hexpand.symm.trans hw0)

/-- Over a field `F` with `(2 : F) ≠ 0`, every multilinear antisymmetric function into an
`F`-module `W` is alternating. -/
theorem IsMultilinear.isAlternating_of_isAntisymmetric {F : Type*} [Field F] {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (hchar : (2 : F) ≠ 0) {f : (Fin n → V) → W} (hmul : IsMultilinear F f)
    (hanti : IsAntisymmetric f) : IsAlternating f := fun u {i j} hij huv ↦ by
  have hswap : u ∘ Equiv.swap i j = u := funext fun r ↦ by
    rcases eq_or_ne r i with rfl | hri
    · simp [huv.symm]
    · rcases eq_or_ne r j with rfl | hrj
      · simp [huv]
      · simp [Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hs := (isAntisymmetric_iff_swap_ne.mp hanti) u hij
  rw [hswap] at hs
  have hsum : f u + f u = 0 := by nth_rw 2 [hs]; exact add_neg_cancel (f u)
  have hscale := hmul.2 u i 2 (u i)
  rw [two_smul F (u i), hmul.1 u i (u i) (u i), Function.update_eq_self] at hscale
  exact (smul_eq_zero.mp (hscale.symm.trans hsum)).resolve_left hchar

section NDeterminantAlternating

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ} {D : (Fin n → V) → F}

/-- Every `n`-determinant is alternating. -/
theorem IsNDeterminant.isAlternating (hD : IsNDeterminant D) : IsAlternating D :=
  fun _ _ _ hij huv ↦ hD.map_eq_zero_of_eq hij huv

/-- Bundles an `n`-determinant as a Mathlib `AlternatingMap`. -/
def IsNDeterminant.toAlternatingMap (hD : IsNDeterminant D) : V [⋀^Fin n]→ₗ[F] F :=
  hD.isMultilinear.toAlternatingMap hD.isAlternating

@[simp]
theorem IsNDeterminant.coe_toAlternatingMap (hD : IsNDeterminant D) :
    ⇑hD.toAlternatingMap = D := by rfl

@[simp]
theorem IsNDeterminant.toAlternatingMap_toMultilinearMap (hD : IsNDeterminant D) :
    hD.toAlternatingMap.toMultilinearMap = hD.toMultilinearMap := by rfl

/-- Every `n`-determinant is antisymmetric (over any field `F`, including characteristic `2`). -/
theorem IsNDeterminant.isAntisymmetric (hD : IsNDeterminant D) : IsAntisymmetric D :=
  hD.isAlternating.isAntisymmetric hD.isMultilinear

/-- An `n`-determinant is nonzero on every linearly independent `n`-tuple. -/
theorem IsNDeterminant.apply_ne_zero_of_linearIndependent (hD : IsNDeterminant D) {v : Fin n → V}
    (hv : LinearIndependent F v) : D v ≠ 0 := fun hzero ↦ by
  have hfin : Module.Finite F V := hD.finite
  have hcard : Fintype.card (Fin n) = Module.finrank F V :=
    (Fintype.card_fin n).trans hD.finrank_eq.symm
  let b : Module.Basis (Fin n) F V := basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hv hcard
  have hA0 : hD.toAlternatingMap = 0 := b.ext_alternating fun σ hσ ↦ by
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
    have hcomp : (fun i ↦ b (σ i)) = v ∘ π := by ext i; simp [hb, π]
    change hD.toAlternatingMap (fun i ↦ b (σ i)) = 0
    rw [hcomp, hD.toAlternatingMap.map_perm v π, coe_toAlternatingMap, hzero, smul_zero]
  exact hD.ne_zero (funext fun w ↦ by simpa using DFunLike.congr_fun hA0 w)

/-- For any `n`-determinant `D`, `D v ≠ 0` if and only if the tuple `v` is linearly independent. -/
theorem IsNDeterminant.apply_ne_zero_iff_linearIndependent (hD : IsNDeterminant D)
    {v : Fin n → V} : D v ≠ 0 ↔ LinearIndependent F v :=
  ⟨fun hne ↦ by_contra fun hdep ↦ hne (hD.apply_eq_zero_of_not_linearIndependent hdep),
    hD.apply_ne_zero_of_linearIndependent⟩

end NDeterminantAlternating

/-! ### Elementary tuple operations -/

section ElementaryTupleOps

/-- Elementary tuple interchange: swaps the `i`-th and `j`-th entries of an `n`-tuple `v`. -/
def tupleInterchange {n : ℕ} {V : Type*} (i j : Fin n) (v : Fin n → V) : Fin n → V :=
  v ∘ Equiv.swap i j

theorem tupleInterchange_def {n : ℕ} {V : Type*} (i j : Fin n) (v : Fin n → V) :
    tupleInterchange i j v = v ∘ Equiv.swap i j := by rfl

@[simp, grind =]
theorem tupleInterchange_apply {n : ℕ} {V : Type*} (i j : Fin n) (v : Fin n → V) (k : Fin n) :
    tupleInterchange i j v k = v (Equiv.swap i j k) := by rfl

@[simp]
theorem tupleInterchange_self {n : ℕ} {V : Type*} (i : Fin n) (v : Fin n → V) :
    tupleInterchange i i v = v := by ext k; simp

/-- Elementary tuple scaling: multiplies the `i`-th entry of `v` by a scalar `c`. -/
def tupleScale {F V : Type*} [SMul F V] {n : ℕ} (i : Fin n) (c : F) (v : Fin n → V) :
    Fin n → V := Function.update v i (c • v i)

theorem tupleScale_def {F V : Type*} [SMul F V] {n : ℕ} (i : Fin n) (c : F) (v : Fin n → V) :
    tupleScale i c v = Function.update v i (c • v i) := by rfl

@[simp, grind =]
theorem tupleScale_apply {F V : Type*} [SMul F V] {n : ℕ} (i : Fin n) (c : F) (v : Fin n → V)
    (k : Fin n) : tupleScale i c v k = Function.update v i (c • v i) k := by rfl

/-- Elementary tuple replacement: adds `c • v j` to the `i`-th entry of `v`. -/
def tupleReplace {F V : Type*} [Add V] [SMul F V] {n : ℕ} (i j : Fin n) (c : F)
    (v : Fin n → V) : Fin n → V := Function.update v i (v i + c • v j)

theorem tupleReplace_def {F V : Type*} [Add V] [SMul F V] {n : ℕ} (i j : Fin n) (c : F)
    (v : Fin n → V) : tupleReplace i j c v = Function.update v i (v i + c • v j) := by rfl

@[simp, grind =]
theorem tupleReplace_apply {F V : Type*} [Add V] [SMul F V] {n : ℕ} (i j : Fin n) (c : F)
    (v : Fin n → V) (k : Fin n) :
    tupleReplace i j c v k = Function.update v i (v i + c • v j) k := by rfl

/-- Swapping two distinct entries negates any `AlternatingMap`. -/
@[simp]
theorem alternatingMap_apply_tupleInterchange {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommGroup W] [Module F V] [Module F W] {n : ℕ} (f : V [⋀^Fin n]→ₗ[F] W) {i j : Fin n}
    (hij : i ≠ j) (v : Fin n → V) : f (tupleInterchange i j v) = -f v := by
  rw [tupleInterchange_def, f.map_swap v hij]

/-- Scaling the `i`-th entry by `c` scales any `AlternatingMap` by `c`. -/
@[simp]
theorem alternatingMap_apply_tupleScale {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} (f : V [⋀^Fin n]→ₗ[F] W) (i : Fin n)
    (c : F) (v : Fin n → V) : f (tupleScale i c v) = c • f v := by
  rw [tupleScale_def, f.map_update_smul, Function.update_eq_self]

/-- Adding a scalar multiple of the `j`-th entry to a distinct `i`-th entry leaves any
`AlternatingMap` invariant. -/
@[simp]
theorem alternatingMap_apply_tupleReplace {F V W : Type*} [CommSemiring F] [AddCommMonoid V]
    [AddCommMonoid W] [Module F V] [Module F W] {n : ℕ} (f : V [⋀^Fin n]→ₗ[F] W) {i j : Fin n}
    (hij : i ≠ j) (c : F) (v : Fin n → V) : f (tupleReplace i j c v) = f v := by
  rw [tupleReplace_def, f.map_update_add, f.map_update_smul, Function.update_eq_self,
    f.map_update_self v hij, smul_zero, add_zero]

/-- Swapping two distinct entries negates an `n`-determinant. -/
theorem IsNDeterminant.apply_tupleInterchange {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) {i j : Fin n}
    (hij : i ≠ j) (v : Fin n → V) : D (tupleInterchange i j v) = -D v := by
  rw [← hD.coe_toAlternatingMap, alternatingMap_apply_tupleInterchange _ hij]

/-- Scaling the `i`-th entry by `c` multiplies an `n`-determinant by `c`. -/
theorem IsNDeterminant.apply_tupleScale {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) (i : Fin n) (c : F) (v : Fin n → V) :
    D (tupleScale i c v) = c * D v := by
  rw [← hD.coe_toAlternatingMap, alternatingMap_apply_tupleScale, hD.coe_toAlternatingMap,
    smul_eq_mul]

/-- Adding `c • v j` to the `i`-th entry for `i ≠ j` leaves an `n`-determinant unchanged. -/
theorem IsNDeterminant.apply_tupleReplace {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {D : (Fin n → V) → F} (hD : IsNDeterminant D) {i j : Fin n} (hij : i ≠ j) (c : F)
    (v : Fin n → V) : D (tupleReplace i j c v) = D v := by
  rw [← hD.coe_toAlternatingMap, alternatingMap_apply_tupleReplace _ hij]

end ElementaryTupleOps

/-! ### Characterization of functions satisfying the main equation -/

section CharacterizationOfDeterminants

private def mainEquationDefect {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V] {n : ℕ}
    (D : V [⋀^Fin n]→ₗ[F] F) (u : Fin (n + 1) → V) : V :=
  D (Fin.tail u) • u 0 - ∑ k : Fin n, D (Function.update (Fin.tail u) k (u 0)) • Fin.tail u k

private lemma mainEquationDefect_update_succ {F V : Type*} [CommRing F] [AddCommGroup V]
    [Module F V] {n : ℕ} (D : V [⋀^Fin n]→ₗ[F] F) (u : Fin (n + 1) → V) (k₀ : Fin n) (z : V) :
    mainEquationDefect D (Function.update u k₀.succ z) =
      D (Function.update (Fin.tail u) k₀ z) • u 0 -
        (D (Function.update (Fin.tail u) k₀ (u 0)) • z +
          ∑ k ∈ Finset.univ.erase k₀,
            D (Function.update (Function.update (Fin.tail u) k (u 0)) k₀ z) • Fin.tail u k) := by
  have htail : Fin.tail (Function.update u k₀.succ z) = Function.update (Fin.tail u) k₀ z := by
    ext i; by_cases h : i = k₀ <;> simp [Fin.tail, h]
  have hu0 : Function.update u k₀.succ z 0 = u 0 :=
    Function.update_of_ne (Fin.succ_ne_zero k₀).symm z u
  simp only [mainEquationDefect, htail, hu0]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), Function.update_idem, Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
  rw [Function.update_comm hne.symm z (u 0) (Fin.tail u), Function.update_of_ne hne]

private def mainEquationDefectAlternating {F V : Type*} [CommRing F] [AddCommGroup V] [Module F V]
    {n : ℕ} (D : V [⋀^Fin n]→ₗ[F] F) : V [⋀^Fin (n + 1)]→ₗ[F] V where
  toFun := mainEquationDefect D
  map_update_add' := fun {inst} u p x y ↦ by
    rcases Subsingleton.elim inst (instDecidableEqFin (n + 1)) with rfl
    cases p using Fin.cases with
    | zero =>
      have htail : ∀ z : V, Fin.tail (Function.update u 0 z) = Fin.tail u := fun _ ↦ by
        ext i; simp [Fin.tail]
      simp only [mainEquationDefect, htail, Function.update_self, D.map_update_add, smul_add,
        add_smul, Finset.sum_add_distrib, sub_add_sub_comm]
    | succ k₀ =>
      simp only [mainEquationDefect_update_succ, D.map_update_add, add_smul, smul_add,
        Finset.sum_add_distrib, add_add_add_comm, sub_add_sub_comm]
  map_update_smul' := fun {inst} u p c x ↦ by
    rcases Subsingleton.elim inst (instDecidableEqFin (n + 1)) with rfl
    cases p using Fin.cases with
    | zero =>
      have htail : ∀ z : V, Fin.tail (Function.update u 0 z) = Fin.tail u := fun _ ↦ by
        ext i; simp [Fin.tail]
      simp only [mainEquationDefect, htail, Function.update_self, D.map_update_smul, smul_eq_mul,
        mul_smul, RingHom.id_apply, smul_comm c (D (Fin.tail u)) x, Finset.smul_sum, smul_sub]
    | succ k₀ =>
      simp only [mainEquationDefect_update_succ, D.map_update_smul, smul_eq_mul, mul_smul,
        RingHom.id_apply, smul_comm (D (Function.update (Fin.tail u) k₀ (u 0))) c x,
        Finset.smul_sum, smul_add, smul_sub]
  map_eq_zero_of_eq' := fun u i j huv hij ↦ by
    let v := Fin.tail u
    have hzero_case : ∀ k₀ : Fin n, u 0 = v k₀ → mainEquationDefect D u = 0 := fun k₀ hk₀ ↦ by
      simp only [mainEquationDefect]
      change D v • u 0 - ∑ k : Fin n, D (Function.update v k (u 0)) • v k = 0
      rw [hk₀, ← Finset.sum_erase_add _ _ (Finset.mem_univ k₀), Function.update_eq_self]
      have hrest : ∑ k ∈ Finset.univ.erase k₀, D (Function.update v k (v k₀)) • v k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          rw [D.map_update_self v (Finset.mem_erase.mp hk).1, zero_smul]
      rw [hrest, zero_add, sub_self]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (hij rfl)
      | succ j' => exact hzero_case j' huv
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact hzero_case i' huv.symm
      | succ j' =>
        have hne' : i' ≠ j' := fun h ↦ hij (congr_arg Fin.succ h)
        have hveq : v i' = v j' := huv
        simp only [mainEquationDefect]
        change D v • u 0 - ∑ k : Fin n, D (Function.update v k (u 0)) • v k = 0
        rw [D.map_eq_zero_of_eq v hveq hne', zero_smul, zero_sub, neg_eq_zero]
        have hmem : j' ∈ Finset.univ.erase i' :=
          Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ j'⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i'), ← Finset.sum_erase_add _ _ hmem]
        have hrest : ∑ k ∈ (Finset.univ.erase i').erase j',
            D (Function.update v k (u 0)) • v k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hki : k ≠ i' := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
            have hkj : k ≠ j' := (Finset.mem_erase.mp hk).1
            rw [D.map_eq_zero_of_eq _ (by simp [hki.symm, hkj.symm, hveq]) hne', zero_smul]
        have hswap_upd : Function.update v i' (u 0) ∘ Equiv.swap i' j' =
            Function.update v j' (u 0) := by
          ext r
          rcases eq_or_ne r i' with rfl | hri
          · rw [Function.comp_apply, Equiv.swap_apply_left, Function.update_of_ne hne'.symm,
              Function.update_of_ne hne', hveq]
          · rcases eq_or_ne r j' with rfl | hrj
            · rw [Function.comp_apply, Equiv.swap_apply_right, Function.update_self,
                Function.update_self]
            · simp [hri, hrj, Equiv.swap_apply_of_ne_of_ne hri hrj]
        rw [hrest, zero_add, ← hswap_upd, D.map_swap _ hne', ← hveq, neg_smul, neg_add_cancel]

/-- Every `F`-valued alternating map `D : V [⋀^Fin n]→ₗ[F] F` on a finite-dimensional vector
space `V` with `Module.finrank F V ≤ n` satisfies the main equation (over any field `F`, including
characteristic `2`). -/
theorem satisfiesMainEquation_of_alternatingMap {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Module.Finite F V] {n : ℕ} (hdim : Module.finrank F V ≤ n)
    (D : V [⋀^Fin n]→ₗ[F] F) : SatisfiesMainEquation (D : (Fin n → V) → F) := by
  let L := mainEquationDefectAlternating D
  have hL0 : L = 0 := (Module.finBasis F V).ext_alternating fun idx hidx ↦ by
    have hcard : n + 1 ≤ Module.finrank F V := by
      simpa using Fintype.card_le_of_injective idx hidx
    omega
  intro v b
  let w : Fin (n + 1) → V := Fin.cons b v
  have eval0 : mainEquationDefect D w = 0 := DFunLike.congr_fun hL0 w
  have htail : Fin.tail w = v := by ext i; simp [w, Fin.tail]
  have hw0 : w 0 = b := rfl
  simp only [mainEquationDefect, htail, hw0] at eval0
  exact sub_eq_zero.mp eval0

/-- Over a field `F` with `(2 : F) ≠ 0`, every multilinear and antisymmetric function
`D : (Fin n → V) → F` on a finite-dimensional vector space `V` with `Module.finrank F V ≤ n`
satisfies the main equation. -/
theorem satisfiesMainEquation_of_isMultilinear_of_isAntisymmetric {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V] {n : ℕ} (hchar : (2 : F) ≠ 0)
    (hdim : Module.finrank F V ≤ n) {D : (Fin n → V) → F} (hmul : IsMultilinear F D)
    (hanti : IsAntisymmetric D) : SatisfiesMainEquation D := by
  have halt := hmul.isAlternating_of_isAntisymmetric hchar hanti
  simpa using satisfiesMainEquation_of_alternatingMap hdim (hmul.toAlternatingMap halt)

/-- A function `D : (Fin n → V) → F` is an `n`-determinant if and only if `D ≠ 0`, `D` is
`F`-multilinear and alternating, `V` is finite-dimensional over `F`, and
`Module.finrank F V = n`. -/
theorem isNDeterminant_iff_alternating {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} {D : (Fin n → V) → F} :
    IsNDeterminant D ↔
      D ≠ 0 ∧ IsMultilinear F D ∧ IsAlternating D ∧
        Module.Finite F V ∧ Module.finrank F V = n := by
  refine ⟨fun hD ↦ ⟨hD.ne_zero, hD.isMultilinear, hD.isAlternating, hD.finite, hD.finrank_eq⟩, ?_⟩
  rintro ⟨hne, hmul, halt, hfin, hdim⟩
  have hmain : SatisfiesMainEquation D := by
    simpa using satisfiesMainEquation_of_alternatingMap hdim.le (hmul.toAlternatingMap halt)
  exact isNDeterminant_iff_finrank.mpr ⟨hne, hmain, hfin, hdim⟩

end CharacterizationOfDeterminants

/-! ### Counterexamples to dropping $\dim V \le n$ or $2 \ne 0$ -/

section Counterexamples

private lemma isMultilinear_upperMinor2 {R : Type*} [CommRing R] {m : ℕ} (i₀ i₁ : Fin m) :
    IsMultilinear R (fun v : Fin 2 → (Fin m → R) ↦ v 0 i₀ * v 1 i₁ - v 0 i₁ * v 1 i₀) := by
  refine ⟨fun u k x y ↦ ?_, fun u k c x ↦ ?_⟩ <;> (fin_cases k <;> simp <;> ring)

private lemma isAlternating_upperMinor2 {R : Type*} [CommRing R] {m : ℕ} (i₀ i₁ : Fin m) :
    IsAlternating (fun v : Fin 2 → (Fin m → R) ↦ v 0 i₀ * v 1 i₁ - v 0 i₁ * v 1 i₀) := by
  intro u i j hij huv
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp at huv ⊢; rw [huv]; ring
  · dsimp at huv ⊢; rw [huv]; ring
  · exact absurd rfl hij

/-- The $2 \times 2$ upper-left minor `(v 0 0) * (v 1 1) - (v 0 1) * (v 1 0)` on pairs of vectors
in `ℚ³`, witnessing that multilinear alternating maps on spaces of dimension `> n` need not
satisfy the main equation. -/
def ratProjDet2 (v : Fin 2 → (Fin 3 → ℚ)) : ℚ := v 0 0 * v 1 1 - v 0 1 * v 1 0

theorem ratProjDet2_def (v : Fin 2 → (Fin 3 → ℚ)) :
    ratProjDet2 v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by rfl

/-- The space `Fin 3 → ℚ` has dimension `3` over `ℚ`. -/
theorem finrank_rat_three : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp

/-- The projected minor `ratProjDet2` on `ℚ³` is `ℚ`-multilinear. -/
theorem isMultilinear_ratProjDet2 : IsMultilinear ℚ ratProjDet2 := isMultilinear_upperMinor2 0 1

/-- The projected minor `ratProjDet2` on `ℚ³` is alternating. -/
theorem isAlternating_ratProjDet2 : IsAlternating ratProjDet2 := isAlternating_upperMinor2 0 1

/-- The projected minor `ratProjDet2` on `ℚ³` is antisymmetric. -/
theorem isAntisymmetric_ratProjDet2 : IsAntisymmetric ratProjDet2 :=
  isAlternating_ratProjDet2.isAntisymmetric isMultilinear_ratProjDet2

/-- On `ℚ³` ($\dim_{\mathbb{Q}} \mathbb{Q}^3 = 3 > 2$), the multilinear alternating function
`ratProjDet2` fails to satisfy the `2`-variable main equation. -/
theorem not_satisfiesMainEquation_ratProjDet2 : ¬ SatisfiesMainEquation ratProjDet2 := by
  intro hmain
  let v : Fin 2 → (Fin 3 → ℚ) := fun i ↦ if i = 0 then ![1, 0, 0] else ![0, 1, 0]
  let b : Fin 3 → ℚ := ![0, 0, 1]
  have h := congr_fun (hmain v b) 2
  rw [Fin.sum_univ_two] at h
  simp [v, b, ratProjDet2] at h

/-- The standard symmetric dot product on `(ZMod 2)²`, which in characteristic `2` is both
multilinear and antisymmetric without being alternating. -/
def zmodTwoDot (v : Fin 2 → (Fin 2 → ZMod 2)) : ZMod 2 := v 0 0 * v 1 0 + v 0 1 * v 1 1

theorem zmodTwoDot_def (v : Fin 2 → (Fin 2 → ZMod 2)) :
    zmodTwoDot v = v 0 0 * v 1 0 + v 0 1 * v 1 1 := by rfl

/-- The standard `2`-determinant on `(ZMod 2)²`. -/
def zmodTwoStdDet (v : Fin 2 → (Fin 2 → ZMod 2)) : ZMod 2 := v 0 0 * v 1 1 - v 0 1 * v 1 0

theorem zmodTwoStdDet_def (v : Fin 2 → (Fin 2 → ZMod 2)) :
    zmodTwoStdDet v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by rfl

/-- The vector space `Fin 2 → ZMod 2` has dimension `2` over `ZMod 2`. -/
theorem finrank_zmodTwo_two : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp

/-- The standard determinant `zmodTwoStdDet` is a genuine `2`-determinant on `(ZMod 2)²`. -/
theorem isNDeterminant_zmodTwoStdDet : IsNDeterminant zmodTwoStdDet := by
  rw [isNDeterminant_iff_alternating]
  refine ⟨?_, isMultilinear_upperMinor2 0 1, isAlternating_upperMinor2 0 1,
    inferInstance, finrank_zmodTwo_two⟩
  intro h0
  have h := congr_fun h0 (fun i ↦ if i = 0 then ![1, 0] else ![0, 1])
  simp [zmodTwoStdDet] at h

/-- The dot product `zmodTwoDot` on `(ZMod 2)²` is `(ZMod 2)`-multilinear. -/
theorem isMultilinear_zmodTwoDot : IsMultilinear (ZMod 2) zmodTwoDot := by
  refine ⟨fun u k x y ↦ ?_, fun u k c x ↦ ?_⟩ <;> (fin_cases k <;> simp [zmodTwoDot] <;> ring)

/-- In characteristic `2`, the symmetric dot product `zmodTwoDot` on `(ZMod 2)²` is
antisymmetric (`-x = x` in `ZMod 2`). -/
theorem isAntisymmetric_zmodTwoDot : IsAntisymmetric zmodTwoDot := by
  intro u i j hij
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · have hneg : ∀ x : ZMod 2, -x = x := fun x ↦ by
      rw [neg_eq_neg_one_mul]
      exact one_mul x
    rw [hneg]
    simp [zmodTwoDot, mul_comm]
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

/-- On the `2`-dimensional space `(ZMod 2)²`, the multilinear antisymmetric function `zmodTwoDot`
fails to satisfy the `2`-variable main equation. -/
theorem not_satisfiesMainEquation_zmodTwoDot : ¬ SatisfiesMainEquation zmodTwoDot := by
  intro hmain
  let v : Fin 2 → (Fin 2 → ZMod 2) := fun _ ↦ ![1, 0]
  let b : Fin 2 → ZMod 2 := ![0, 1]
  have h := congr_fun (hmain v b) 1
  rw [Fin.sum_univ_two] at h
  simp [v, b, zmodTwoDot] at h

/-- On `(ZMod 2)²`, the multilinear antisymmetric function `zmodTwoDot` is not a scalar multiple
of the `2`-determinant `zmodTwoStdDet`. -/
theorem not_exists_smul_zmodTwoDot_zmodTwoStdDet :
    ¬ ∃ c : ZMod 2, ∀ v, zmodTwoDot v = c * zmodTwoStdDet v := by
  rintro ⟨c, hc⟩
  have h := hc (fun _ ↦ ![1, 0])
  simp [zmodTwoDot, zmodTwoStdDet] at h

end Counterexamples

/-! ### Cramer's rule and uniqueness of $n$-determinants -/

section CramersRuleAndUniqueness

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}

/-- Cramer's rule for an `n`-determinant `D` on `V`: if `v : Fin n → V` is linearly independent,
then `∑ k, x k • v k = b` holds if and only if `x k = D (Function.update v k b) / D v` for all
`k : Fin n` (with nonzero denominator `D v ≠ 0` guaranteed by
`IsNDeterminant.apply_ne_zero_of_linearIndependent`). -/
theorem cramers_rule_iff {D : (Fin n → V) → F} (hD : IsNDeterminant D) {v : Fin n → V}
    (hv : LinearIndependent F v) (b : V) (x : Fin n → F) :
    (∑ k : Fin n, x k • v k = b) ↔ ∀ k : Fin n, x k = D (Function.update v k b) / D v := by
  have hDv : D v ≠ 0 := hD.apply_ne_zero_of_linearIndependent hv
  have hsol : ∑ k : Fin n, (D (Function.update v k b) / D v) • v k = b := by
    calc
      ∑ k : Fin n, (D (Function.update v k b) / D v) • v k =
          (D v)⁻¹ • ∑ k : Fin n, D (Function.update v k b) • v k := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_inv_mul, mul_smul]
      _ = (D v)⁻¹ • (D v • b) := by rw [← hD.satisfiesMainEquation v b]
      _ = b := inv_smul_smul₀ hDv b
  constructor
  · intro hx k
    have hdiff : ∑ j : Fin n, (x j - D (Function.update v j b) / D v) • v j = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, hx, hsol, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hdiff k)
  · intro hx
    simpa [fun k ↦ (hx k).symm] using hsol

/-- Existence and uniqueness of solutions in Cramer's rule: for any `n`-determinant `D` and
linearly independent `n`-tuple `v : Fin n → V`, every `b : V` has a unique coordinate tuple
`x : Fin n → F` with `∑ k, x k • v k = b`. -/
theorem cramers_rule_existsUnique {D : (Fin n → V) → F} (hD : IsNDeterminant D) {v : Fin n → V}
    (hv : LinearIndependent F v) (b : V) : ∃! x : Fin n → F, ∑ k : Fin n, x k • v k = b := by
  refine ⟨fun k ↦ D (Function.update v k b) / D v,
    (cramers_rule_iff hD hv b _).mpr fun _ ↦ rfl, fun y hy ↦ ?_⟩
  ext k
  exact (cramers_rule_iff hD hv b y).mp hy k

/-- Uniqueness of alternating forms relative to an `n`-determinant: over any field `F` (including
characteristic `2`), every `F`-valued alternating map `D₂ : V [⋀^Fin n]→ₗ[F] F` is a scalar
multiple of any `n`-determinant `D₁` on `V`. -/
theorem exists_smul_of_isNDeterminant_of_alternatingMap {D₁ : (Fin n → V) → F}
    (hD₁ : IsNDeterminant D₁) (D₂ : V [⋀^Fin n]→ₗ[F] F) :
    ∃ c : F, ∀ v : Fin n → V, D₂ v = c * D₁ v := by
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hD₁.ne_zero
  have hli : LinearIndependent F v₀ := hD₁.apply_ne_zero_iff_linearIndependent.mp hv₀
  let c : F := D₂ v₀ / D₁ v₀
  let L : V [⋀^Fin n]→ₗ[F] F := D₂ - c • hD₁.toAlternatingMap
  have hL0 : (L : (Fin n → V) → F) = 0 := by
    by_contra hLne
    have hfin : Module.Finite F V := hD₁.finite
    have hLdet : IsNDeterminant (L : (Fin n → V) → F) :=
      ⟨hLne, satisfiesMainEquation_of_alternatingMap hD₁.finrank_eq.le L,
        fun _ hs ↦ hD₁.span_ne_top_of_card_lt hs⟩
    have hLv₀ : L v₀ ≠ 0 := hLdet.apply_ne_zero_of_linearIndependent hli
    have hLv₀_eq : L v₀ = 0 := by
      change D₂ v₀ - c * hD₁.toAlternatingMap v₀ = 0
      rw [hD₁.coe_toAlternatingMap]
      dsimp [c]
      rw [div_mul_cancel₀ _ hv₀, sub_self]
    exact hLv₀ hLv₀_eq
  refine ⟨c, fun v ↦ ?_⟩
  have hv : D₂ v - c * hD₁.toAlternatingMap v = 0 := congr_fun hL0 v
  rw [hD₁.coe_toAlternatingMap] at hv
  exact sub_eq_zero.mp hv

/-- Any two `n`-determinants on the same vector space `V` over a field `F` differ by a nonzero
scalar factor. -/
theorem exists_ne_zero_smul_of_isNDeterminant {D₁ D₂ : (Fin n → V) → F}
    (hD₁ : IsNDeterminant D₁) (hD₂ : IsNDeterminant D₂) :
    ∃ c : F, c ≠ 0 ∧ ∀ v : Fin n → V, D₂ v = c * D₁ v := by
  obtain ⟨c, hc⟩ := exists_smul_of_isNDeterminant_of_alternatingMap hD₁ hD₂.toAlternatingMap
  simp only [IsNDeterminant.coe_toAlternatingMap] at hc
  refine ⟨c, ?_, hc⟩
  rintro rfl
  apply hD₂.ne_zero
  ext v
  rw [hc v, zero_mul]
  rfl

/-- Over a field `F` with `(2 : F) ≠ 0`, every multilinear and antisymmetric function
`D₂ : (Fin n → V) → F` is a scalar multiple of any `n`-determinant `D₁` on `V`. -/
theorem exists_smul_of_isNDeterminant_of_isAntisymmetric (hchar : (2 : F) ≠ 0)
    {D₁ D₂ : (Fin n → V) → F} (hD₁ : IsNDeterminant D₁) (hmul : IsMultilinear F D₂)
    (hanti : IsAntisymmetric D₂) : ∃ c : F, ∀ v : Fin n → V, D₂ v = c * D₁ v := by
  have halt := hmul.isAlternating_of_isAntisymmetric hchar hanti
  simpa using exists_smul_of_isNDeterminant_of_alternatingMap hD₁ (hmul.toAlternatingMap halt)

end CramersRuleAndUniqueness

end Papers.arxiv_2306_01490
