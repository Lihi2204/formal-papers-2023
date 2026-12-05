module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dexter Kozen, Alexandra Silva, Erik Voogd,
   "Joint Distributions in Probabilistic Semantics", arXiv:2309.06913,
   https://arxiv.org/abs/2309.06913, DOI: https://doi.org/10.46298/entics.12279. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Approach to Joint Distributions

This module formalizes Section 3 (`sec:finite`) of Kozen, Silva, and Voogd,
*Joint Distributions in Probabilistic Semantics* (`arXiv:2309.06913`), treating finite-state
probability measures, Markov kernels, joint distributions (couplings), kernel equivalence modulo
zero-probability states, and direct composition of discrete joint distributions without
disintegration.

## Main definitions

- `Papers.arxiv_2309_06913.IsDiscreteProb`: finite probability distribution on a `Fintype`.
- `Papers.arxiv_2309_06913.IsDiscreteKernel`: row-stochastic Markov kernel matrix.
- `Papers.arxiv_2309_06913.IsDiscreteCoupling`: joint probability matrix with prescribed
  left and right marginals.
- `Papers.arxiv_2309_06913.discreteBind`: pushing a discrete probability measure through a
  discrete Markov kernel (`xᵀ A`).
- `Papers.arxiv_2309_06913.discreteMarkovLift`: input-remembering kernel `A'(i, j, k)`.
- `Papers.arxiv_2309_06913.discreteJ`: joint distribution `J A = xᵀ A'` induced by `x` and `A`.
- `Papers.arxiv_2309_06913.DiscreteKernelEquiv`: kernel equivalence `A ≡_x B` on positive-mass
  states.
- `Papers.arxiv_2309_06913.discreteComp`: direct composition `γ` of two discrete couplings
  without disintegration.

## Main results

- `Papers.arxiv_2309_06913.isDiscreteCoupling_discreteJ`: `J A` is a coupling with left
  marginal `x` and right marginal `xᵀ A`.
- `Papers.arxiv_2309_06913.discreteJ_eq_iff`: `J A = J B ↔ A ≡_x B` (eq. `eq:discdisintegrate`).
- `Papers.arxiv_2309_06913.isDiscreteCoupling_discreteComp`: `discreteComp α β y` is a
  coupling with marginals `x` and `z` (Section 3, property (i)).
- `Papers.arxiv_2309_06913.discreteComp_discreteJ`: `discreteComp (J A) (J B) y = J (A * B)`
  (Section 3, property (ii)).
- `Papers.arxiv_2309_06913.discreteJ_eq_discreteComp_iff`: faithfulness of `J` on compositions
  (Section 3, property (iii)).
-/

public section

namespace Papers.arxiv_2309_06913

section Discrete

variable {ι κ τ : Type*}

/-- A discrete probability distribution on a finite type `ι` is a nonnegative vector summing to `1`
(Section 3.1 of `arXiv:2309.06913`). -/
structure IsDiscreteProb [Fintype ι] (x : ι → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i, 0 ≤ x i
  /-- Entries sum to `1`. -/
  sum_eq_one : ∑ i, x i = 1

/-- A discrete Markov kernel from `ι` to `κ` is a matrix with nonnegative entries whose rows
each sum to `1` (Section 3.1 of `arXiv:2309.06913`). -/
structure IsDiscreteKernel [Fintype κ] (A : Matrix ι κ ℝ) : Prop where
  /-- Every matrix entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ A i j
  /-- Each row sums to `1`. -/
  row_sum_eq_one : ∀ i, ∑ j, A i j = 1

/-- Integrating a discrete Markov kernel `A` with respect to a distribution `x` yields the
pushforward distribution `(xᵀ A)(j) = ∑ i, A i j * x i` (Section 3.1 of `arXiv:2309.06913`). -/
def discreteBind [Fintype ι] (x : ι → ℝ) (A : Matrix ι κ ℝ) : κ → ℝ :=
  fun j ↦ ∑ i, A i j * x i

/-- Pushing a discrete probability measure through a discrete Markov kernel yields a discrete
probability measure. -/
theorem isDiscreteProb_discreteBind [Fintype ι] [Fintype κ] {x : ι → ℝ} {A : Matrix ι κ ℝ}
    (hx : IsDiscreteProb x) (hA : IsDiscreteKernel A) :
    IsDiscreteProb (discreteBind x A) where
  nonneg j := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hA.nonneg i j) (hx.nonneg i)
  sum_eq_one := by
    simp only [discreteBind]
    rw [Finset.sum_comm]
    calc
      ∑ i, ∑ j, A i j * x i = ∑ i, (∑ j, A i j) * x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
      _ = ∑ i, x i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hA.row_sum_eq_one i, one_mul]
      _ = 1 := hx.sum_eq_one

/-- Composition of discrete Markov kernels is matrix multiplication and preserves the Markov
kernel property. -/
theorem isDiscreteKernel_mul [Fintype κ] [Fintype τ] {A : Matrix ι κ ℝ} {B : Matrix κ τ ℝ}
    (hA : IsDiscreteKernel A) (hB : IsDiscreteKernel B) :
    IsDiscreteKernel (A * B) where
  nonneg i k := by
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA.nonneg i j) (hB.nonneg j k)
  row_sum_eq_one i := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ k, A i j * B j k = ∑ j, A i j * ∑ k, B j k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      _ = ∑ j, A i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hB.row_sum_eq_one j, mul_one]
      _ = 1 := hA.row_sum_eq_one i

/-- A discrete joint probability measure (coupling) on `ι × κ` with left marginal `x` and right
marginal `y` (Section 3.1 of `arXiv:2309.06913`). -/
structure IsDiscreteCoupling [Fintype ι] [Fintype κ] (α : Matrix ι κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) : Prop where
  /-- Every entry is nonnegative. -/
  nonneg : ∀ i j, 0 ≤ α i j
  /-- Row sums recover the left marginal `x`. -/
  row_sum : ∀ i, ∑ j, α i j = x i
  /-- Column sums recover the right marginal `y`. -/
  col_sum : ∀ j, ∑ i, α i j = y j

/-- The input-remembering kernel `A'(i, j, k)` equal to `A(i, k)` if `i = j` and `0` otherwise
(Section 3.2 of `arXiv:2309.06913`). -/
def discreteMarkovLift [DecidableEq ι] (A : Matrix ι κ ℝ) (i j : ι) (k : κ) : ℝ :=
  if i = j then A i k else 0

/-- The joint distribution `J A = xᵀ A'` with entries `(J A)(i, j) = A(i, j) * x(i)`
(Section 3.2 of `arXiv:2309.06913`). -/
def discreteJ (x : ι → ℝ) (A : Matrix ι κ ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ A i j * x i

/-- Integrating `discreteMarkovLift A` against `x` reproduces `discreteJ x A`. -/
theorem sum_mul_discreteMarkovLift [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (A : Matrix ι κ ℝ)
    (i : ι) (k : κ) :
    ∑ s, x s * discreteMarkovLift A s i k = discreteJ x A i k := by
  simp only [discreteMarkovLift, discreteJ, Matrix.of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

/-- `discreteJ x A` is a discrete coupling with left marginal `x` and right marginal
`discreteBind x A` (Section 3.2 of `arXiv:2309.06913`). -/
theorem isDiscreteCoupling_discreteJ [Fintype ι] [Fintype κ] {x : ι → ℝ} {A : Matrix ι κ ℝ}
    (hx : IsDiscreteProb x) (hA : IsDiscreteKernel A) :
    IsDiscreteCoupling (discreteJ x A) x (discreteBind x A) where
  nonneg i j := mul_nonneg (hA.nonneg i j) (hx.nonneg i)
  row_sum i := by
    simp only [discreteJ, Matrix.of_apply]
    rw [← Finset.sum_mul, hA.row_sum_eq_one i, one_mul]
  col_sum j := rfl

/-- Two discrete Markov kernels `A, B` are equivalent modulo `x`-null states (`A ≡_x B`) when they
agree on every row `i` with `x i > 0` (Section 3.2 of `arXiv:2309.06913`). -/
def DiscreteKernelEquiv (x : ι → ℝ) (A B : Matrix ι κ ℝ) : Prop :=
  ∀ i, 0 < x i → ∀ j, A i j = B i j

/-- Discrete faithfulness equivalence `J A = J B ↔ A ≡_x B` (equation `eq:discdisintegrate` in
Section 3.2 of `arXiv:2309.06913`). -/
theorem discreteJ_eq_iff {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (A B : Matrix ι κ ℝ) :
    discreteJ x A = discreteJ x B ↔ DiscreteKernelEquiv x A B := by
  constructor
  · intro h i hxi j
    have hij : A i j * x i = B i j * x i := congr_fun (congr_fun h i) j
    exact mul_right_cancel₀ (ne_of_gt hxi) hij
  · intro h
    ext i j
    simp only [discreteJ, Matrix.of_apply]
    rcases lt_or_eq_of_le (hx i) with hpos | hzero
    · rw [h i hpos j]
    · rw [← hzero, mul_zero, mul_zero]

/-- Direct composition of discrete joint distributions `α` (on `ι × κ`) and `β` (on `κ × τ`) over
the shared marginal `y` on `κ` without disintegration (Section 3.2 of `arXiv:2309.06913`):
`γ(i, k) = ∑_{j : y j > 0} α(i, j) * β(j, k) / y(j)`. -/
noncomputable def discreteComp [Fintype κ] (α : Matrix ι κ ℝ) (β : Matrix κ τ ℝ) (y : κ → ℝ) :
    Matrix ι τ ℝ :=
  Matrix.of fun i k ↦ ∑ j, if 0 < y j then α i j * β j k / y j else 0

private lemma entry_eq_zero_of_col_sum_eq_zero [Fintype ι] [Fintype κ] {α : Matrix ι κ ℝ}
    {x : ι → ℝ} {y : κ → ℝ} (hα : IsDiscreteCoupling α x y) {i : ι} {j : κ} (hy : y j = 0) :
    α i j = 0 := by
  have hsum : ∑ i', α i' j = 0 := (hα.col_sum j).trans hy
  exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦ hα.nonneg i' j).mp hsum i (Finset.mem_univ i)

private lemma entry_eq_zero_of_row_sum_eq_zero [Fintype κ] [Fintype τ] {β : Matrix κ τ ℝ}
    {y : κ → ℝ} {z : τ → ℝ} (hβ : IsDiscreteCoupling β y z) {j : κ} {k : τ} (hy : y j = 0) :
    β j k = 0 := by
  have hsum : ∑ k', β j k' = 0 := (hβ.row_sum j).trans hy
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hβ.nonneg j k').mp hsum k (Finset.mem_univ k)

/-- Property (i) of Section 3.2 (`arXiv:2309.06913`): composing discrete couplings `α` (with
marginals `x, y`) and `β` (with marginals `y, z`) produces a discrete coupling with marginals
`x` and `z`. -/
theorem isDiscreteCoupling_discreteComp [Fintype ι] [Fintype κ] [Fintype τ]
    {α : Matrix ι κ ℝ} {β : Matrix κ τ ℝ} {x : ι → ℝ} {y : κ → ℝ} {z : τ → ℝ}
    (hα : IsDiscreteCoupling α x y) (hβ : IsDiscreteCoupling β y z) :
    IsDiscreteCoupling (discreteComp α β y) x z where
  nonneg i k := by
    simp only [discreteComp, Matrix.of_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs with hy
    · exact div_nonneg (mul_nonneg (hα.nonneg i j) (hβ.nonneg j k)) (le_of_lt hy)
    · exact le_rfl
  row_sum i := by
    simp only [discreteComp, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ k, (if 0 < y j then α i j * β j k / y j else 0) = ∑ j, α i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hy_nonneg : 0 ≤ y j := by
          rw [← hα.col_sum j]
          exact Finset.sum_nonneg fun i' _ ↦ hα.nonneg i' j
        rcases lt_or_eq_of_le hy_nonneg with hpos | hzero
        · simp only [hpos, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.mul_sum, hβ.row_sum j, mul_div_cancel_right₀ _
            (ne_of_gt hpos)]
        · have hnot : ¬ (0 < y j) := by linarith
          simp only [hnot, ↓reduceIte, Finset.sum_const_zero]
          exact (entry_eq_zero_of_col_sum_eq_zero hα hzero.symm).symm
      _ = x i := hα.row_sum i
  col_sum k := by
    simp only [discreteComp, Matrix.of_apply]
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, (if 0 < y j then α i j * β j k / y j else 0) = ∑ j, β j k := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hy_nonneg : 0 ≤ y j := by
          rw [← hβ.row_sum j]
          exact Finset.sum_nonneg fun k' _ ↦ hβ.nonneg j k'
        rcases lt_or_eq_of_le hy_nonneg with hpos | hzero
        · simp only [hpos, ↓reduceIte]
          rw [← Finset.sum_div, ← Finset.sum_mul, hα.col_sum j, mul_comm (y j),
            mul_div_cancel_right₀ _ (ne_of_gt hpos)]
        · have hnot : ¬ (0 < y j) := by linarith
          simp only [hnot, ↓reduceIte, Finset.sum_const_zero]
          exact (entry_eq_zero_of_row_sum_eq_zero hβ hzero.symm).symm
      _ = z k := hβ.col_sum k

/-- Property (ii) of Section 3.2 (`arXiv:2309.06913`): discrete composition is functorial with
respect to `discreteJ`, i.e., `discreteComp (J_x A) (J_y B) y = J_x (A * B)`. -/
theorem discreteComp_discreteJ [Fintype ι] [Fintype κ] {x : ι → ℝ} {A : Matrix ι κ ℝ}
    {B : Matrix κ τ ℝ} (hx : IsDiscreteProb x) (hA : IsDiscreteKernel A) :
    discreteComp (discreteJ x A) (discreteJ (discreteBind x A) B) (discreteBind x A) =
      discreteJ x (A * B) := by
  set y := discreteBind x A
  have hα : IsDiscreteCoupling (discreteJ x A) x y := isDiscreteCoupling_discreteJ hx hA
  ext i k
  simp only [discreteComp, discreteJ, Matrix.of_apply, Matrix.mul_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hy_nonneg : 0 ≤ y j := by
    rw [← hα.col_sum j]
    exact Finset.sum_nonneg fun i' _ ↦ hα.nonneg i' j
  rcases lt_or_eq_of_le hy_nonneg with hpos | hzero
  · simp only [hpos, ↓reduceIte]
    have hne : y j ≠ 0 := ne_of_gt hpos
    field_simp [hne]
  · have hnot : ¬ (0 < y j) := by linarith
    simp only [hnot, ↓reduceIte]
    have hAij : A i j * x i = 0 := entry_eq_zero_of_col_sum_eq_zero hα hzero.symm
    calc
      (0 : ℝ) = (A i j * x i) * B j k := by rw [hAij, zero_mul]
      _ = A i j * B j k * x i := by ring

/-- Property (iii) of Section 3.2 (`arXiv:2309.06913`): if a discrete kernel `C` induces the
composed joint distribution `discreteComp (J_x A) (J_y B) y`, then `A * B ≡_x C`. -/
theorem discreteJ_eq_discreteComp_iff [Fintype ι] [Fintype κ] {x : ι → ℝ} {A : Matrix ι κ ℝ}
    {B : Matrix κ τ ℝ} {C : Matrix ι τ ℝ} (hx : IsDiscreteProb x) (hA : IsDiscreteKernel A) :
    discreteJ x C =
        discreteComp (discreteJ x A) (discreteJ (discreteBind x A) B) (discreteBind x A) ↔
      DiscreteKernelEquiv x (A * B) C := by
  rw [discreteComp_discreteJ hx hA, eq_comm, discreteJ_eq_iff hx.nonneg]

end Discrete

end Papers.arxiv_2309_06913
