module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, Jing Yuan, Twumasi
   Mensah-Boateng, "Achieving Long-term Fairness in Submodular Maximization through
   Randomization", arXiv:2304.04700, https://arxiv.org/abs/2304.04700. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2304_04700.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multilinear Extension, Correlation Gap, and Lemma 1 (`arXiv:2304.04700`)

This module develops the multilinear extension `F(y)` of a monotone submodular function `f`
(`main.tex:149-150`), proves the `(1 - 1/e)` correlation gap of monotone submodular functions
from scratch under standard Lean axioms, and proves **Lemma 1** (`\label{lem:1}`,
`main.tex:173-192`), relating the optimal values of **P.0** and **P.1**.

It also provides the convexity/pipage-step, submodular upper-bound, chain-rule derivative, and
discrete-step progress inequalities used in Sections 3 and 4.

## Main definitions

- `bernoulliWeight`: product-measure weight `\prod_{i \in S} y_i \prod_{i \notin S} (1 - y_i)`.
- `multilinearPartial`: partial derivative `\partial F / \partial y_i` along coordinate `i`.
- `marginalVec`: marginal probability vector `\hat{y}_i = \sum_{S \in \mathcal{F}} x_S 1_{i \in S}`.

## Main results

- `multilinearExt_monotone`: `F` is coordinatewise monotone on `[0, 1]^V` for monotone `f`.
- `multilinearExt_submod_upper`: `F(z) - F(y) ≤ \sum_i z_i F(i | y)` for monotone submodular `f`.
- `multilinearExt_pipage_le_max`: one pipage rounding step along `e_i - e_j` never decreases `F`
  (or `F + L` for any linear `L`).
- `multilinearExt_step_lower_bound`: discrete additive step lower bound for continuous greedy.
- `correlation_gap`: `(1 - 1/e) \sum_S x_S f(S) ≤ F(\hat{y})`.
- `lemma_1`: `(1 - 1/e) \sum_{S \in \mathcal{F}} x^*_S f(S) ≤ F(y^*)` (`\label{lem:1}`,
  `main.tex:173-192`).
-/

public section

namespace Papers.arxiv_2304_04700

open scoped BigOperators
open Cslib.Algorithms.Lean.Submodular

section BasicProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The independent Bernoulli weight `\prod_{i \in S} y_i \prod_{i \notin S} (1 - y_i)` of
subset `S` under marginal probabilities `y`. -/
def bernoulliWeight (y : V → ℝ) (S : Finset V) : ℝ :=
  (∏ i ∈ S, y i) * (∏ i ∈ Sᶜ, (1 - y i))

theorem bernoulliWeight_nonneg {y : V → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (S : Finset V) :
    0 ≤ bernoulliWeight y S := by
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hy i).1)
    (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hy i).2)

/-- The Bernoulli weights sum to `1` over all subsets `S ⊆ V`. -/
theorem sum_bernoulliWeight (y : V → ℝ) :
    ∑ S : Finset V, bernoulliWeight y S = 1 := by
  have hprod : ∏ i : V, (y i + (1 - y i)) = 1 := by simp
  rw [← hprod, Finset.prod_add]
  refine Finset.sum_bij (fun S _ ↦ S) (fun S _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ S))
    (fun _ _ _ _ h ↦ h) (fun S _ ↦ ⟨S, Finset.mem_univ S, rfl⟩) fun S _ ↦ ?_
  simp only [bernoulliWeight, Finset.compl_eq_univ_sdiff]

theorem multilinearExt_eq_sum_weight (f : Finset V → ℝ) (y : V → ℝ) :
    multilinearExt f y = ∑ S : Finset V, f S * bernoulliWeight y S := by
  simp only [multilinearExt_eq_sum, bernoulliWeight, mul_assoc]

omit [Fintype V] in
/-- The indicator vector `1_T : V → ℝ`. -/
def indicatorVec (T : Finset V) : V → ℝ :=
  fun i ↦ if i ∈ T then 1 else 0

omit [Fintype V] in
theorem indicatorVec_apply (T : Finset V) (i : V) :
    indicatorVec T i = if i ∈ T then 1 else 0 := by rfl

omit [Fintype V] in
theorem indicatorVec_mem_unitCube (T : Finset V) (i : V) :
    0 ≤ indicatorVec T i ∧ indicatorVec T i ≤ 1 := by
  unfold indicatorVec
  split_ifs <;> norm_num

theorem bernoulliWeight_indicatorVec (T S : Finset V) :
    bernoulliWeight (indicatorVec T) S = if S = T then 1 else 0 := by
  unfold bernoulliWeight indicatorVec
  by_cases hST : S = T
  · subst hST
    have h1 : ∏ i ∈ S, (if i ∈ S then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [hi]
    have h2 : ∏ i ∈ Sᶜ, (1 - if i ∈ S then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hni : i ∉ S := (Finset.mem_compl.mp hi)
        simp [hni]
    simp [h1, h2]
  · simp only [hST, ↓reduceIte]
    have hne : ¬ (S ⊆ T ∧ T ⊆ S) := fun h ↦ hST (Finset.Subset.antisymm h.1 h.2)
    by_cases h1 : S ⊆ T
    · have h2 : ¬ T ⊆ S := fun h ↦ hne ⟨h1, h⟩
      obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp h2
      have hzero : ∏ i ∈ Sᶜ, (1 - if i ∈ T then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_compl.mpr hjS) (by simp [hjT])
      simp [hzero]
    · obtain ⟨j, hjS, hjT⟩ := Finset.not_subset.mp h1
      have hzero : ∏ i ∈ S, (if i ∈ T then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero hjS (by simp [hjT])
      simp [hzero]

/-- Evaluating the multilinear extension on the indicator vector of `T` recovers `f(T)`. -/
theorem multilinearExt_indicatorVec (f : Finset V → ℝ) (T : Finset V) :
    multilinearExt f (indicatorVec T) = f T := by
  simp [multilinearExt_eq_sum_weight, bernoulliWeight_indicatorVec]

theorem multilinearExt_zero (f : Finset V → ℝ) :
    multilinearExt f 0 = f ∅ := by
  have h0 : (0 : V → ℝ) = indicatorVec ∅ := by ext i; simp [indicatorVec]
  rw [h0, multilinearExt_indicatorVec]

theorem multilinearExt_nonneg {f : Finset V → ℝ} {y : V → ℝ}
    (hf : ∀ S, 0 ≤ f S) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    0 ≤ multilinearExt f y := by
  rw [multilinearExt_eq_sum_weight]
  exact Finset.sum_nonneg fun S _ ↦ mul_nonneg (hf S) (bernoulliWeight_nonneg hy S)

theorem multilinearExt_add (f g : Finset V → ℝ) (y : V → ℝ) :
    multilinearExt (fun S ↦ f S + g S) y = multilinearExt f y + multilinearExt g y := by
  simp only [multilinearExt_eq_sum_weight, add_mul, Finset.sum_add_distrib]

theorem multilinearExt_const (c : ℝ) (y : V → ℝ) :
    multilinearExt (fun _ ↦ c) y = c := by
  rw [multilinearExt_eq_sum_weight, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]

/-- Partial derivative `\partial F / \partial y_i` of the multilinear extension at `y`. -/
def multilinearPartial (f : Finset V → ℝ) (y : V → ℝ) (i : V) : ℝ :=
  multilinearExt f (Function.update y i 1) - multilinearExt f (Function.update y i 0)

/-- Reduced Bernoulli weight on `V \ {i}` for a subset `S` with `i ∉ S`. -/
def bernoulliWeightWithout (y : V → ℝ) (i : V) (S : Finset V) : ℝ :=
  (∏ j ∈ S, y j) * (∏ j ∈ (insert i S)ᶜ, (1 - y j))

private theorem bernoulliWeightWithout_nonneg {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1)
    (i : V) (S : Finset V) : 0 ≤ bernoulliWeightWithout y i S :=
  mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hy j).1)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (hy j).2)

private theorem bernoulliWeight_eq_mul_without_not_mem {y : V → ℝ} {i : V} {S : Finset V}
    (hi : i ∉ S) :
    bernoulliWeight y S = (1 - y i) * bernoulliWeightWithout y i S := by
  unfold bernoulliWeight bernoulliWeightWithout
  have hcompl : Sᶜ = insert i (insert i S)ᶜ := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  have hnotmem : i ∉ (insert i S)ᶜ := by simp
  rw [hcompl, Finset.prod_insert hnotmem]
  ring

private theorem bernoulliWeight_insert_eq_mul_without {y : V → ℝ} {i : V} {S : Finset V}
    (hi : i ∉ S) :
    bernoulliWeight y (insert i S) = y i * bernoulliWeightWithout y i S := by
  unfold bernoulliWeight bernoulliWeightWithout
  rw [Finset.prod_insert hi]
  ring

private theorem bernoulliWeightWithout_update (y : V → ℝ) (i : V) (t : ℝ) {S : Finset V}
    (hi : i ∉ S) :
    bernoulliWeightWithout (Function.update y i t) i S = bernoulliWeightWithout y i S := by
  unfold bernoulliWeightWithout
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Function.update, hji]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ by
      have : j ∉ insert i S := Finset.mem_compl.mp hj
      exact this (h ▸ Finset.mem_insert_self i S)
    simp [Function.update, hji]

/-- Splitting a sum over all `S : Finset V` into pairs `(S, insert i S)` with `i ∉ S`. -/
private theorem sum_finset_split (i : V) (g : Finset V → ℝ) :
    ∑ S : Finset V, g S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ i ∉ S), (g S + g (insert i S)) := by
  rw [Finset.sum_add_distrib]
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun S : Finset V ↦ i ∉ S) g).symm
  rw [hpart]
  congr 1
  refine Finset.sum_bij (fun S _ ↦ S.erase i)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩)
    (fun S₁ h₁ S₂ h₂ hEq ↦ ?_)
    (fun S hS ↦ ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
      Finset.erase_insert (Finset.mem_filter.mp hS).2⟩)
    fun S hS ↦ ?_
  · have hi₁ : i ∈ S₁ := not_not.mp (Finset.mem_filter.mp h₁).2
    have hi₂ : i ∈ S₂ := not_not.mp (Finset.mem_filter.mp h₂).2
    rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq]
  · have hi : i ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
    rw [Finset.insert_erase hi]

/-- Explicit decomposition of `F(y)` along coordinate `i`. -/
theorem multilinearExt_split_coord (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearExt f y =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ i ∉ S),
        ((1 - y i) * f S + y i * f (insert i S)) * bernoulliWeightWithout y i S := by
  rw [multilinearExt_eq_sum_weight, sum_finset_split i]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  rw [bernoulliWeight_eq_mul_without_not_mem hi, bernoulliWeight_insert_eq_mul_without hi]
  ring

/-- The multilinear extension is affine in each coordinate `y_i`. -/
theorem multilinearExt_update_affine (f : Finset V → ℝ) (y : V → ℝ) (i : V) (t : ℝ) :
    multilinearExt f (Function.update y i t) =
      t * multilinearExt f (Function.update y i 1) +
        (1 - t) * multilinearExt f (Function.update y i 0) := by
  simp only [multilinearExt_split_coord f _ i, Function.update_self]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  rw [bernoulliWeightWithout_update y i t hi, bernoulliWeightWithout_update y i 1 hi,
    bernoulliWeightWithout_update y i 0 hi]
  ring

theorem multilinearExt_eq_affine_coord (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearExt f y =
      y i * multilinearExt f (Function.update y i 1) +
        (1 - y i) * multilinearExt f (Function.update y i 0) := by
  have h := multilinearExt_update_affine f y i (y i)
  simpa only [Function.update_eq_self] using h

theorem multilinearPartial_eq_sum (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearPartial f y i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ i ∉ S),
        (f (insert i S) - f S) * bernoulliWeightWithout y i S := by
  unfold multilinearPartial
  simp only [multilinearExt_split_coord f _ i, Function.update_self, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  rw [bernoulliWeightWithout_update y i 1 hi, bernoulliWeightWithout_update y i 0 hi]
  ring

theorem multilinearPartial_update_self (f : Finset V → ℝ) (y : V → ℝ) (i : V) (t : ℝ) :
    multilinearPartial f (Function.update y i t) i = multilinearPartial f y i := by
  simp [multilinearPartial]

theorem multilinearPartial_nonneg {f : Finset V → ℝ} {y : V → ℝ}
    (hmono : Monotone f) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (i : V) :
    0 ≤ multilinearPartial f y i := by
  rw [multilinearPartial_eq_sum]
  refine Finset.sum_nonneg fun S _ ↦ mul_nonneg ?_ (bernoulliWeightWithout_nonneg hy i S)
  exact sub_nonneg.mpr (hmono (Finset.subset_insert i S))

/-- `F(i | y) = (1 - y_i) * ∂F/∂y_i(y)`. -/
theorem multilinearMarginal_eq_mul_partial (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearMarginal f y i = (1 - y i) * multilinearPartial f y i := by
  rw [multilinearMarginal_eq_sub]
  unfold multilinearPartial
  have h := multilinearExt_eq_affine_coord f y i
  linarith

/-- `F(i | y) = \sum_S (f(S \cup \{i\}) - f(S)) \cdot \mathrm{bernoulliWeight}\,y\,S`. -/
theorem multilinearMarginal_eq_sum (f : Finset V → ℝ) (y : V → ℝ) (i : V) :
    multilinearMarginal f y i =
      ∑ S : Finset V, (f (insert i S) - f S) * bernoulliWeight y S := by
  rw [multilinearMarginal_eq_mul_partial, multilinearPartial_eq_sum, sum_finset_split i,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  rw [bernoulliWeight_eq_mul_without_not_mem hi, Finset.insert_idem]
  ring

theorem multilinearMarginal_nonneg {f : Finset V → ℝ} {y : V → ℝ}
    (hmono : Monotone f) (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (i : V) :
    0 ≤ multilinearMarginal f y i := by
  rw [multilinearMarginal_eq_mul_partial]
  exact mul_nonneg (sub_nonneg.mpr (hy i).2) (multilinearPartial_nonneg hmono hy i)

/-- The expected indicator of `i ∈ S` under `bernoulliWeight y` equals `y i`. -/
theorem sum_bernoulliWeight_mem (y : V → ℝ) (i : V) :
    ∑ S : Finset V, (if i ∈ S then bernoulliWeight y S else 0) = y i := by
  have h : (∑ S : Finset V, (if i ∈ S then bernoulliWeight y S else 0)) =
      multilinearExt (fun S ↦ if i ∈ S then (1 : ℝ) else 0) y := by
    rw [multilinearExt_eq_sum_weight]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  rw [h, multilinearExt_eq_affine_coord _ y i]
  have h1 : multilinearExt (fun S ↦ if i ∈ S then (1 : ℝ) else 0) (Function.update y i 1) = 1 := by
    rw [multilinearExt_eq_sum_weight]
    have hsum : ∑ S : Finset V, (if i ∈ S then (1 : ℝ) else 0) *
        bernoulliWeight (Function.update y i 1) S =
        ∑ S : Finset V, bernoulliWeight (Function.update y i 1) S := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hi : i ∈ S
      · simp [hi]
      · simp [hi, bernoulliWeight_eq_mul_without_not_mem hi]
    rw [hsum, sum_bernoulliWeight]
  have h0 : multilinearExt (fun S ↦ if i ∈ S then (1 : ℝ) else 0) (Function.update y i 0) = 0 := by
    rw [multilinearExt_eq_sum_weight]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    by_cases hi : i ∈ S
    · have hzero : bernoulliWeight (Function.update y i 0) S = 0 := by
        unfold bernoulliWeight
        rw [Finset.prod_eq_zero hi (by simp), zero_mul]
      simp [hzero]
    · simp [hi]
  rw [h1, h0]
  ring

/-- The multilinear extension of a modular function `S ↦ \sum_{i ∈ S} c i` is linear:
`\sum_i c i * y i`. -/
theorem multilinearExt_modular (c : V → ℝ) (y : V → ℝ) :
    multilinearExt (fun S ↦ ∑ i ∈ S, c i) y = ∑ i : V, c i * y i := by
  rw [multilinearExt_eq_sum_weight]
  have hswap :
      ∑ S : Finset V, (∑ i ∈ S, c i) * bernoulliWeight y S =
        ∑ S : Finset V, ∑ i : V, c i * (if i ∈ S then bernoulliWeight y S else 0) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul]
    have hite : ∑ i : V, c i * (if i ∈ S then bernoulliWeight y S else 0) =
        ∑ i : V, if i ∈ S then c i * bernoulliWeight y S else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_bernoulliWeight_mem]

/-- Coordinatewise monotonicity of `F` on `[0, 1]^V` for monotone `f`. -/
theorem multilinearExt_monotone {f : Finset V → ℝ} (hmono : Monotone f)
    {y₁ y₂ : V → ℝ} (hy₁ : ∀ i, 0 ≤ y₁ i ∧ y₁ i ≤ 1) (hy₂ : ∀ i, 0 ≤ y₂ i ∧ y₂ i ≤ 1)
    (hle : ∀ i, y₁ i ≤ y₂ i) :
    multilinearExt f y₁ ≤ multilinearExt f y₂ := by
  suffices h : ∀ (D : Finset V) (u v : V → ℝ),
      (∀ i, 0 ≤ u i ∧ u i ≤ 1) → (∀ i, 0 ≤ v i ∧ v i ≤ 1) →
      (∀ i, u i ≤ v i) → (∀ i, i ∉ D → u i = v i) →
      multilinearExt f u ≤ multilinearExt f v by
    exact h Finset.univ y₁ y₂ hy₁ hy₂ hle fun i hi ↦ absurd (Finset.mem_univ i) hi
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro u v _ _ _ heq
    have huv : u = v := funext fun i ↦ heq i (Finset.notMem_empty i)
    rw [huv]
  | @insert a D ha ih =>
    intro u v hu hv huv heq
    let w : V → ℝ := Function.update u a (v a)
    have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i ↦ by
      by_cases hi : i = a
      · subst hi; simp [w, hv]
      · simp [w, hi, hu]
    have hstep : multilinearExt f u ≤ multilinearExt f w := by
      have hw_eq := multilinearExt_update_affine f u a (v a)
      have hdiff : multilinearExt f w - multilinearExt f u =
          (v a - u a) * multilinearPartial f u a := by
        unfold w multilinearPartial
        rw [hw_eq, multilinearExt_eq_affine_coord f u a]
        ring
      have hnonneg : 0 ≤ (v a - u a) * multilinearPartial f u a :=
        mul_nonneg (sub_nonneg.mpr (huv a)) (multilinearPartial_nonneg hmono hu a)
      linarith
    refine hstep.trans (ih w v hw hv (fun i ↦ ?_) (fun i hi ↦ ?_))
    · by_cases hia : i = a
      · subst hia; simp [w]
      · simp [w, hia, huv i]
    · by_cases hia : i = a
      · subst hia; simp [w]
      · simp [w, hia, heq i (by simp [hia, hi])]

end BasicProperties

/-! ## Submodular Upper Bound, Pipage Convexity, and Discrete Step Bound -/

section SubmodularProperties

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Submodular upper bound at an integral set `T`: `f(T) - F(y) ≤ \sum_{i ∈ T} F(i | y)`. -/
theorem multilinearExt_submod_upper_finset {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) {y : V → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (T : Finset V) :
    f T - multilinearExt f y ≤ ∑ i ∈ T, multilinearMarginal f y i := by
  have h1 : f T - multilinearExt f y =
      ∑ S : Finset V, (f T - f S) * bernoulliWeight y S := by
    rw [multilinearExt_eq_sum_weight]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  rw [h1]
  have h2 : ∑ S : Finset V, (f T - f S) * bernoulliWeight y S ≤
      ∑ S : Finset V, (∑ i ∈ T, (f (insert i S) - f S)) * bernoulliWeight y S := by
    refine Finset.sum_le_sum fun S _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (bernoulliWeight_nonneg hy S)
    simpa only [marginalGain] using hf.sub_le_sum_marginalGain_full_of_monotone hmono S T
  refine h2.trans_eq ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multilinearMarginal_eq_sum]

/-- Submodular upper bound at any fractional vector `z ∈ [0, 1]^V`:
`F(z) - F(y) ≤ \sum_i z_i F(i | y)`. -/
theorem multilinearExt_submod_upper {f : Finset V → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) {y z : V → ℝ}
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    multilinearExt f z - multilinearExt f y ≤ ∑ i : V, z i * multilinearMarginal f y i := by
  have h1 : multilinearExt f z - multilinearExt f y =
      ∑ T : Finset V, (f T - multilinearExt f y) * bernoulliWeight z T := by
    rw [multilinearExt_eq_sum_weight]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  rw [h1]
  calc ∑ T : Finset V, (f T - multilinearExt f y) * bernoulliWeight z T
      ≤ ∑ T : Finset V, (∑ i ∈ T, multilinearMarginal f y i) * bernoulliWeight z T :=
        Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_right
          (multilinearExt_submod_upper_finset hf hmono hy T) (bernoulliWeight_nonneg hz T)
    _ = multilinearExt (fun T ↦ ∑ i ∈ T, multilinearMarginal f y i) z := by
        rw [multilinearExt_eq_sum_weight]
    _ = ∑ i : V, multilinearMarginal f y i * z i := multilinearExt_modular _ z
    _ = ∑ i : V, z i * multilinearMarginal f y i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Second cross-difference of `F` along distinct coordinates `i ≠ j` is non-positive for
submodular `f`. -/
theorem multilinearExt_second_diff_nonpos {f : Finset V → ℝ} (hf : IsSubmodular f)
    {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j) :
    multilinearExt f (Function.update (Function.update y i 1) j 1) -
      multilinearExt f (Function.update (Function.update y i 1) j 0) -
      multilinearExt f (Function.update (Function.update y i 0) j 1) +
      multilinearExt f (Function.update (Function.update y i 0) j 0) ≤ 0 := by
  have hy_upd : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 →
      ∀ k, 0 ≤ Function.update y i a k ∧ Function.update y i a k ≤ 1 := by
    intro a ha0 ha1 k
    by_cases hki : k = i
    · subst hki; simp [ha0, ha1]
    · simp [hki, hy]
  have h1 : multilinearExt f (Function.update (Function.update y i 1) j 1) -
      multilinearExt f (Function.update (Function.update y i 1) j 0) =
      multilinearPartial f (Function.update y i 1) j := rfl
  have h0 : multilinearExt f (Function.update (Function.update y i 0) j 1) -
      multilinearExt f (Function.update (Function.update y i 0) j 0) =
      multilinearPartial f (Function.update y i 0) j := rfl
  have hgoal : multilinearExt f (Function.update (Function.update y i 1) j 1) -
      multilinearExt f (Function.update (Function.update y i 1) j 0) -
      multilinearExt f (Function.update (Function.update y i 0) j 1) +
      multilinearExt f (Function.update (Function.update y i 0) j 0) =
      multilinearPartial f (Function.update y i 1) j -
      multilinearPartial f (Function.update y i 0) j := by
    unfold multilinearPartial
    ring
  rw [hgoal, multilinearPartial_eq_sum, multilinearPartial_eq_sum]
  have hpart : ∀ (a : ℝ),
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ j ∉ S),
        (f (insert j S) - f S) * bernoulliWeightWithout (Function.update y i a) j S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ j ∉ S ∧ i ∉ S),
        ((1 - a) * (f (insert j S) - f S) + a * (f (insert j (insert i S)) - f (insert i S))) *
          ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) := by
    intro a
    let A := Finset.univ.filter (fun S : Finset V ↦ j ∉ S ∧ i ∉ S)
    let B := Finset.univ.filter (fun S : Finset V ↦ j ∉ S ∧ i ∈ S)
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_filter]
      intro S _ h1' h2'
      exact h1'.2 h2'.2
    have hunion : Finset.univ.filter (fun S : Finset V ↦ j ∉ S) = A ∪ B := by
      ext S
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hunion, Finset.sum_union hdisj]
    have hB : ∑ S ∈ B, (f (insert j S) - f S) *
        bernoulliWeightWithout (Function.update y i a) j S =
        ∑ S ∈ A, (f (insert j (insert i S)) - f (insert i S)) *
          bernoulliWeightWithout (Function.update y i a) j (insert i S) := by
      refine Finset.sum_bij (fun S _ ↦ S.erase i)
        (fun S hS ↦ by
          obtain ⟨_, hj, _⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h ↦ hj (Finset.erase_subset i S h), Finset.notMem_erase i S⟩)
        (fun S₁ h₁ S₂ h₂ hEq ↦ by
          have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp h₁).2.2
          have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp h₂).2.2
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, hEq])
        (fun S hS ↦ by
          obtain ⟨_, hj, hi⟩ := Finset.mem_filter.mp hS
          refine ⟨insert i S, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [hij.symm, hj], Finset.mem_insert_self i S⟩, Finset.erase_insert hi⟩)
        fun S hS ↦ by
          have hi : i ∈ S := (Finset.mem_filter.mp hS).2.2
          rw [Finset.insert_erase hi]
    rw [hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    obtain ⟨_, hj, hi⟩ := Finset.mem_filter.mp hS
    have hw0 : bernoulliWeightWithout (Function.update y i a) j S =
        (1 - a) * ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) := by
      unfold bernoulliWeightWithout
      have h1' : ∏ k ∈ S, Function.update y i a k = ∏ k ∈ S, y k :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          simp [Function.update, hki]
      have hcompl : (insert j S)ᶜ = insert i (insert j (insert i S))ᶜ := by
        ext k
        simp only [Finset.mem_compl, Finset.mem_insert, not_or]
        by_cases hki : k = i
        · subst hki; simp [hij, hi]
        · simp [hki]
      have hni : i ∉ (insert j (insert i S))ᶜ := by simp
      have h2' : ∏ k ∈ (insert j (insert i S))ᶜ, (1 - Function.update y i a k) =
          ∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ by
            have : k ∉ insert j (insert i S) := Finset.mem_compl.mp hk
            exact this (by simp [h])
          simp [Function.update, hki]
      rw [h1', hcompl, Finset.prod_insert hni, Function.update_self, h2']
      ring
    have hw1 : bernoulliWeightWithout (Function.update y i a) j (insert i S) =
        a * ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) := by
      unfold bernoulliWeightWithout
      rw [Finset.prod_insert hi, Function.update_self]
      have h1' : ∏ k ∈ S, Function.update y i a k = ∏ k ∈ S, y k :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
          simp [Function.update, hki]
      have h2' : ∏ k ∈ (insert j (insert i S))ᶜ, (1 - Function.update y i a k) =
          ∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hki : k ≠ i := fun h ↦ by
            have : k ∉ insert j (insert i S) := Finset.mem_compl.mp hk
            exact this (by simp [h])
          simp [Function.update, hki]
      rw [h1', h2']
      ring
    rw [hw0, hw1]
    ring
  rw [hpart 1, hpart 0, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun S hS ↦ ?_
  obtain ⟨_, hj, hi⟩ := Finset.mem_filter.mp hS
  have hsubmod : f (insert j (insert i S)) + f S ≤ f (insert i S) + f (insert j S) :=
    hf.insert_add_le j (Finset.subset_insert i S) (by simp [hij.symm, hj])
  have hw_nonneg : 0 ≤ (∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k)) :=
    mul_nonneg (Finset.prod_nonneg fun k _ ↦ (hy k).1)
      (Finset.prod_nonneg fun k _ ↦ sub_nonneg.mpr (hy k).2)
  have hfact : ((1 - (1 : ℝ)) * (f (insert j S) - f S) +
        (1 : ℝ) * (f (insert j (insert i S)) - f (insert i S))) *
      ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) -
      ((1 - (0 : ℝ)) * (f (insert j S) - f S) +
        (0 : ℝ) * (f (insert j (insert i S)) - f (insert i S))) *
      ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) =
      (f (insert j (insert i S)) + f S - f (insert i S) - f (insert j S)) *
      ((∏ k ∈ S, y k) * (∏ k ∈ (insert j (insert i S))ᶜ, (1 - y k))) := by ring
  rw [hfact]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw_nonneg

/-- Pipage rounding convexity along `e_i - e_j` for `F(y) + \sum_k c_k y_k`:
the value at `y` is at most the maximum of the two endpoints `y + θ₁ (e_i - e_j)` and
`y + θ₂ (e_j - e_i)`. -/
theorem multilinearExt_add_linear_pipage_le_max {f : Finset V → ℝ} (hf : IsSubmodular f)
    (c : V → ℝ) {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    let ya : V → ℝ := Function.update (Function.update y i (y i + θ₁)) j (y j - θ₁)
    let yb : V → ℝ := Function.update (Function.update y i (y i - θ₂)) j (y j + θ₂)
    multilinearExt f y + ∑ k : V, c k * y k ≤
      max (multilinearExt f ya + ∑ k : V, c k * ya k)
          (multilinearExt f yb + ∑ k : V, c k * yb k) := by
  intro ya yb
  by_cases hsum : θ₁ + θ₂ = 0
  · have h1 : θ₁ = 0 := by linarith
    have hya : ya = y := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [ya, h1]
      · by_cases hki : k = i
        · subst hki; simp [ya, h1]
        · simp [ya, hkj, hki]
    rw [hya]
    exact le_max_left _ _
  · have hpos : 0 < θ₁ + θ₂ := lt_of_le_of_ne (add_nonneg hθ₁ hθ₂) (Ne.symm hsum)
    let g (t : ℝ) : ℝ :=
      multilinearExt f (Function.update (Function.update y i (y i + t)) j (y j - t)) +
        ∑ k : V, c k * (Function.update (Function.update y i (y i + t)) j (y j - t)) k
    let f11 := multilinearExt f (Function.update (Function.update y i 1) j 1)
    let f10 := multilinearExt f (Function.update (Function.update y i 1) j 0)
    let f01 := multilinearExt f (Function.update (Function.update y i 0) j 1)
    let f00 := multilinearExt f (Function.update (Function.update y i 0) j 0)
    have hF_quad : ∀ t : ℝ,
        multilinearExt f (Function.update (Function.update y i (y i + t)) j (y j - t)) =
          (y i + t) * (y j - t) * f11 + (y i + t) * (1 - (y j - t)) * f10 +
          (1 - (y i + t)) * (y j - t) * f01 + (1 - (y i + t)) * (1 - (y j - t)) * f00 := by
      intro t
      rw [multilinearExt_update_affine f (Function.update y i (y i + t)) j (y j - t)]
      have hswap1 : Function.update (Function.update y i (y i + t)) j 1 =
          Function.update (Function.update y j 1) i (y i + t) :=
        Function.update_comm hij (y i + t) 1 y
      have hswap0 : Function.update (Function.update y i (y i + t)) j 0 =
          Function.update (Function.update y j 0) i (y i + t) :=
        Function.update_comm hij (y i + t) 0 y
      rw [hswap1, hswap0,
        multilinearExt_update_affine f (Function.update y j 1) i (y i + t),
        multilinearExt_update_affine f (Function.update y j 0) i (y i + t)]
      have hc11 : Function.update (Function.update y j 1) i 1 =
          Function.update (Function.update y i 1) j 1 := Function.update_comm hij.symm 1 1 y
      have hc01 : Function.update (Function.update y j 1) i 0 =
          Function.update (Function.update y i 0) j 1 := Function.update_comm hij.symm 1 0 y
      have hc10 : Function.update (Function.update y j 0) i 1 =
          Function.update (Function.update y i 1) j 0 := Function.update_comm hij.symm 0 1 y
      have hc00 : Function.update (Function.update y j 0) i 0 =
          Function.update (Function.update y i 0) j 0 := Function.update_comm hij.symm 0 0 y
      rw [hc11, hc01, hc10, hc00]
      simp only [f11, f10, f01, f00]
      ring
    have hL_lin : ∀ t : ℝ,
        ∑ k : V, c k * (Function.update (Function.update y i (y i + t)) j (y j - t)) k =
          (∑ k : V, c k * y k) + (c i - c j) * t := by
      intro t
      have hsub : ∑ k : V, c k * (Function.update (Function.update y i (y i + t)) j (y j - t)) k -
          ∑ k : V, c k * y k = (c i - c j) * t := by
        rw [← Finset.sum_sub_distrib]
        have hsupp : ∀ k : V, k ∉ ({i, j} : Finset V) →
            c k * (Function.update (Function.update y i (y i + t)) j (y j - t)) k - c k * y k =
              0 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [Function.update, hk.1, hk.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset V))
          (fun k _ hk ↦ hsupp k hk)]
        rw [Finset.sum_pair hij]
        simp [Function.update, hij]
        ring
      linarith
    have hD2 : f11 - f10 - f01 + f00 ≤ 0 := multilinearExt_second_diff_nonpos hf hy hij
    have hconv : (θ₁ + θ₂) * g 0 ≤ θ₂ * g θ₁ + θ₁ * g (-θ₂) := by
      have hdiff : θ₂ * g θ₁ + θ₁ * g (-θ₂) - (θ₁ + θ₂) * g 0 =
          -(θ₁ * θ₂ * (θ₁ + θ₂)) * (f11 - f10 - f01 + f00) := by
        simp only [g, hF_quad, hL_lin]
        ring
      have hprod_nonneg : 0 ≤ θ₁ * θ₂ * (θ₁ + θ₂) :=
        mul_nonneg (mul_nonneg hθ₁ hθ₂) hpos.le
      nlinarith
    have hg0 : g 0 = multilinearExt f y + ∑ k : V, c k * y k := by
      simp only [g, add_zero, sub_zero, Function.update_eq_self]
    have hg1 : g θ₁ = multilinearExt f ya + ∑ k : V, c k * ya k := rfl
    have hg2 : g (-θ₂) = multilinearExt f yb + ∑ k : V, c k * yb k := by
      simp only [g, yb, sub_neg_eq_add, ← sub_eq_add_neg]
    have hmax : θ₂ * g θ₁ + θ₁ * g (-θ₂) ≤ (θ₁ + θ₂) * max (g θ₁) (g (-θ₂)) := by
      have ha' := mul_le_mul_of_nonneg_left (le_max_left (g θ₁) (g (-θ₂))) hθ₂
      have hb' := mul_le_mul_of_nonneg_left (le_max_right (g θ₁) (g (-θ₂))) hθ₁
      linarith
    rw [← hg0, ← hg1, ← hg2]
    nlinarith

/-- Specialization of `multilinearExt_add_linear_pipage_le_max` to `c = 0`:
one pipage rounding step along `e_i - e_j` never decreases `F(y)`. -/
theorem multilinearExt_pipage_le_max {f : Finset V → ℝ} (hf : IsSubmodular f)
    {y : V → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) {i j : V} (hij : i ≠ j)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    multilinearExt f y ≤
      max (multilinearExt f (Function.update (Function.update y i (y i + θ₁)) j (y j - θ₁)))
          (multilinearExt f (Function.update (Function.update y i (y i - θ₂)) j (y j + θ₂))) := by
  simpa using multilinearExt_add_linear_pipage_le_max hf 0 hy hij hθ₁ hθ₂

/-- Product-of-complement lower bound (Weierstrass inequality): for `a_i ∈ [0, 1]`,
`1 - \sum_{i ∈ s} a_i ≤ \prod_{i ∈ s} (1 - a_i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hxa := ha x (Finset.mem_insert_self x s)
    have hs := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have h1x : 0 ≤ 1 - a x := sub_nonneg.mpr hxa.2
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ (ha i (Finset.mem_insert_of_mem hi)).1
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs h1x
    nlinarith [mul_nonneg hxa.1 hsum_nonneg]

/-- Independent-union identity for the multilinear extension:
`F(y + r - y ⊙ r) = E_{R ~ r, S ~ y}[f(S ∪ R)]`. -/
theorem multilinearExt_union_eq (f : Finset V → ℝ) (y r : V → ℝ) :
    multilinearExt f (fun i ↦ y i + r i - y i * r i) =
      ∑ R : Finset V, bernoulliWeight r R *
        ∑ S : Finset V, f (S ∪ R) * bernoulliWeight y S := by
  have hrhs : ∑ R : Finset V, bernoulliWeight r R *
      ∑ S : Finset V, f (S ∪ R) * bernoulliWeight y S =
      ∑ T : Finset V, f T *
        ∑ p ∈ (Finset.univ : Finset (Finset V × Finset V)).filter (fun p ↦ p.1 ∪ p.2 = T),
          bernoulliWeight y p.1 * bernoulliWeight r p.2 := by
    have hpair :
        ∑ R : Finset V, bernoulliWeight r R * ∑ S : Finset V, f (S ∪ R) * bernoulliWeight y S =
          ∑ p : Finset V × Finset V,
            f (p.1 ∪ p.2) * (bernoulliWeight y p.1 * bernoulliWeight r p.2) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun R _ ↦ by ring
    rw [hpair]
    have hfiber := (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun p : Finset V × Finset V ↦ p.1 ∪ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (f := fun p ↦ f (p.1 ∪ p.2) * (bernoulliWeight y p.1 * bernoulliWeight r p.2))).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hrhs, multilinearExt_eq_sum_weight]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  congr 1
  -- Coordinatewise factorization of the weight of `{ (S, R) | S ∪ R = T }`.
  have hbw_ite : ∀ (w : V → ℝ) (A : Finset V),
      bernoulliWeight w A = ∏ i : V, if i ∈ A then w i else 1 - w i := by
    intro w A
    rw [Finset.prod_ite]
    unfold bernoulliWeight
    congr 1
    · refine Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
    · refine Finset.prod_congr (by ext i; simp) fun _ _ ↦ rfl
  have hterm : ∀ (S R : Finset V),
      bernoulliWeight y S * bernoulliWeight r R =
        ∏ i : V, ((if i ∈ S then y i else 1 - y i) * (if i ∈ R then r i else 1 - r i)) := by
    intro S R
    rw [hbw_ite y S, hbw_ite r R, Finset.prod_mul_distrib]
  let choices (i : V) : Finset (Bool × Bool) :=
    if i ∈ T then {(true, false), (false, true), (true, true)} else {(false, false)}
  have hpi_eq :
      bernoulliWeight (fun i ↦ y i + r i - y i * r i) T =
        ∑ g ∈ Fintype.piFinset choices,
          ∏ i : V, ((if (g i).1 then y i else 1 - y i) * (if (g i).2 then r i else 1 - r i)) := by
    rw [hbw_ite]
    have hprod_split :
        (∏ i : V, if i ∈ T then (y i + r i - y i * r i) else (1 - (y i + r i - y i * r i))) =
        ∏ i : V, ∑ c ∈ choices i,
          ((if c.1 then y i else 1 - y i) * (if c.2 then r i else 1 - r i)) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ T
      · simp only [choices, hi, ↓reduceIte]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [↓reduceIte, Bool.false_eq_true]
        ring
      · simp only [choices, hi, ↓reduceIte, Finset.sum_singleton, Bool.false_eq_true]
        ring
    rw [hprod_split, Finset.prod_univ_sum]
  rw [hpi_eq]
  refine Finset.sum_bij
    (fun g _ ↦ (Finset.univ.filter fun i ↦ (g i).1 = true,
                Finset.univ.filter fun i ↦ (g i).2 = true))
    (fun g hg ↦ ?_) (fun g₁ _ g₂ _ hEq ↦ ?_) (fun p hp ↦ ?_) (fun g _ ↦ ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext i
    have hgi := Fintype.mem_piFinset.mp hg i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ T
    · simp only [choices, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hgi
      simp only [hi, iff_true]
      rcases hgi with h | h | h <;> rw [h] <;> simp
    · simp only [choices, hi, ↓reduceIte, Finset.mem_singleton] at hgi
      rw [hgi]
      simp [hi]
  · ext i
    · have h1 := Finset.ext_iff.mp (congrArg Prod.fst hEq) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
      cases h1' : (g₁ i).1 <;> cases h2' : (g₂ i).1
      · rfl
      · exact absurd (h1.mpr h2') (by simp [h1'])
      · exact absurd (h1.mp h1') (by simp [h2'])
      · rfl
    · have h2 := Finset.ext_iff.mp (congrArg Prod.snd hEq) i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
      cases h1' : (g₁ i).2 <;> cases h2' : (g₂ i).2
      · rfl
      · exact absurd (h2.mpr h2') (by simp [h1'])
      · exact absurd (h2.mp h1') (by simp [h2'])
      · rfl
  · have hpT : p.1 ∪ p.2 = T := (Finset.mem_filter.mp hp).2
    refine ⟨fun i ↦ (decide (i ∈ p.1), decide (i ∈ p.2)), ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ T
      · simp only [choices, hi, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
        rw [← hpT, Finset.mem_union] at hi
        by_cases h1 : i ∈ p.1
        · by_cases h2 : i ∈ p.2
          · exact Or.inr (Or.inr (by simp [h1, h2]))
          · exact Or.inl (by simp [h1, h2])
        · have h2 : i ∈ p.2 := hi.resolve_left h1
          exact Or.inr (Or.inl (by simp [h1, h2]))
      · simp only [choices, hi, ↓reduceIte, Finset.mem_singleton]
        rw [← hpT, Finset.mem_union, not_or] at hi
        simp [hi.1, hi.2]
    · ext i <;> simp
  · rw [hterm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Discrete additive step progress lemma**: for monotone `f`, `y, z ∈ [0, 1]^V`, and
`Δ ∈ [0, 1]` with `y + Δ • z ∈ [0, 1]^V`,
`F(y + Δ z) - F(y) ≥ Δ (1 - Δ ∑ z_i) ∑ z_i F(i | y)`. -/
theorem multilinearExt_step_lower_bound {f : Finset V → ℝ} (hmono : Monotone f)
    {y z : V → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hyz : ∀ i, y i + Δ * z i ≤ 1) :
    Δ * (1 - Δ * ∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i) ≤
      multilinearExt f (fun i ↦ y i + Δ * z i) - multilinearExt f y := by
  let r : V → ℝ := fun i ↦ Δ * z i
  have hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 := fun i ↦
    ⟨mul_nonneg hΔ0 (hz i).1, by nlinarith [(hz i).2]⟩
  let w : V → ℝ := fun i ↦ y i + r i - y i * r i
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i ↦ by
    have h1 : 0 ≤ (1 - y i) * (1 - r i) :=
      mul_nonneg (sub_nonneg.mpr (hy i).2) (sub_nonneg.mpr (hr i).2)
    have h2 : y i * r i ≤ r i := mul_le_of_le_one_left (hr i).1 (hy i).2
    constructor <;> dsimp [w] <;> linarith [(hy i).1]
  have hyz_cube : ∀ i, 0 ≤ y i + Δ * z i ∧ y i + Δ * z i ≤ 1 := fun i ↦
    ⟨add_nonneg (hy i).1 (hr i).1, hyz i⟩
  have hmono_step : multilinearExt f w ≤ multilinearExt f (fun i ↦ y i + Δ * z i) :=
    multilinearExt_monotone hmono hw hyz_cube fun i ↦ by
      dsimp [w, r]
      nlinarith [(hy i).1, (hr i).1]
  have hdiff : multilinearExt f w - multilinearExt f y =
      ∑ R : Finset V, bernoulliWeight r R *
        ∑ S : Finset V, (f (S ∪ R) - f S) * bernoulliWeight y S := by
    rw [multilinearExt_union_eq f y r]
    have hFy : multilinearExt f y =
        ∑ R : Finset V, bernoulliWeight r R * ∑ S : Finset V, f S * bernoulliWeight y S := by
      rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul, multilinearExt_eq_sum_weight]
    rw [hFy, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  have hterm_nonneg : ∀ R : Finset V,
      0 ≤ bernoulliWeight r R * ∑ S : Finset V, (f (S ∪ R) - f S) * bernoulliWeight y S :=
    fun R ↦ mul_nonneg (bernoulliWeight_nonneg hr R)
      (Finset.sum_nonneg fun S _ ↦ mul_nonneg (sub_nonneg.mpr (hmono Finset.subset_union_left))
        (bernoulliWeight_nonneg hy S))
  let singletons : Finset (Finset V) := Finset.univ.image fun i : V ↦ ({i} : Finset V)
  have hdrop :
      ∑ R ∈ singletons, bernoulliWeight r R *
        ∑ S : Finset V, (f (S ∪ R) - f S) * bernoulliWeight y S ≤
      ∑ R : Finset V, bernoulliWeight r R *
        ∑ S : Finset V, (f (S ∪ R) - f S) * bernoulliWeight y S :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ singletons)
      fun R _ _ ↦ hterm_nonneg R
  have hsing :
      ∑ R ∈ singletons, bernoulliWeight r R *
        ∑ S : Finset V, (f (S ∪ R) - f S) * bernoulliWeight y S =
      ∑ i : V, bernoulliWeight r {i} * multilinearMarginal f y i := by
    rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [multilinearMarginal_eq_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by simp [Finset.union_singleton]
  have hlow : Δ * (1 - Δ * ∑ i : V, z i) * (∑ i : V, z i * multilinearMarginal f y i) ≤
      ∑ i : V, bernoulliWeight r {i} * multilinearMarginal f y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hprod : 1 - Δ * ∑ j : V, z j ≤ ∏ j ∈ ({i} : Finset V)ᶜ, (1 - r j) := by
      have hw' := one_sub_sum_le_prod_one_sub ({i} : Finset V)ᶜ (a := r)
        fun j _ ↦ hr j
      have hsum_le : ∑ j ∈ ({i} : Finset V)ᶜ, r j ≤ Δ * ∑ j : V, z j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ (hr j).1
      linarith
    have hwt : Δ * (1 - Δ * ∑ j : V, z j) * z i ≤ bernoulliWeight r {i} := by
      unfold bernoulliWeight
      rw [Finset.prod_singleton]
      have : Δ * (1 - Δ * ∑ j : V, z j) * z i = r i * (1 - Δ * ∑ j : V, z j) := by
        dsimp [r]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hprod (hr i).1
    have hmarg : 0 ≤ multilinearMarginal f y i := multilinearMarginal_nonneg hmono hy i
    calc Δ * (1 - Δ * ∑ j : V, z j) * (z i * multilinearMarginal f y i)
        = (Δ * (1 - Δ * ∑ j : V, z j) * z i) * multilinearMarginal f y i := by ring
      _ ≤ bernoulliWeight r {i} * multilinearMarginal f y i :=
        mul_le_mul_of_nonneg_right hwt hmarg
  linarith [hmono_step, hdiff, hdrop, hsing, hlow]

end SubmodularProperties

/-! ## Chain Rule, Correlation Gap, and Lemma 1 -/

section CorrelationGapAndLemma1

variable {V ι : Type*} [Fintype V] [DecidableEq V]

/-- Derivative of `s ↦ multilinearExt f (fun i ↦ g i s)` via the product rule. -/
theorem hasDerivAt_multilinearExt_comp (f : Finset V → ℝ) (g g' : V → ℝ → ℝ) (t : ℝ)
    (hg : ∀ i, HasDerivAt (g i) (g' i t) t) :
    HasDerivAt (fun s ↦ multilinearExt f (fun i ↦ g i s))
      (∑ i : V, g' i t * multilinearPartial f (fun j ↦ g j t) i) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ S : Finset V,
      f S * ((∏ i ∈ S, g i s) * (∏ i ∈ Sᶜ, (1 - g i s))))
      (∑ S : Finset V, f S *
        ((∑ i ∈ S, (∏ j ∈ S.erase i, g j t) * g' i t) * (∏ i ∈ Sᶜ, (1 - g i t)) +
         (∏ i ∈ S, g i t) *
           (∑ i ∈ Sᶜ, (∏ j ∈ Sᶜ.erase i, (1 - g j t)) * (-g' i t)))) t := by
    refine HasDerivAt.fun_sum fun S _ ↦ ?_
    refine (HasDerivAt.mul ?_ ?_).const_mul (f S)
    · simpa only [smul_eq_mul] using HasDerivAt.fun_finsetProd (u := S) fun i _ ↦ hg i
    · simpa only [smul_eq_mul] using
        HasDerivAt.fun_finsetProd (u := Sᶜ) fun i _ ↦ (hg i).const_sub 1
  have hfun : (fun s ↦ multilinearExt f (fun i ↦ g i s)) =
      (fun s ↦ ∑ S : Finset V, f S * ((∏ i ∈ S, g i s) * (∏ i ∈ Sᶜ, (1 - g i s)))) := by
    ext s
    simp only [multilinearExt_eq_sum, mul_assoc]
  rw [hfun]
  convert hsum using 1
  have hrhs :
      ∑ S : Finset V, f S *
        ((∑ i ∈ S, (∏ j ∈ S.erase i, g j t) * g' i t) * (∏ i ∈ Sᶜ, (1 - g i t)) +
         (∏ i ∈ S, g i t) *
           (∑ i ∈ Sᶜ, (∏ j ∈ Sᶜ.erase i, (1 - g j t)) * (-g' i t))) =
      ∑ S : Finset V, ∑ i : V,
        g' i t * f S *
          (if i ∈ S then (∏ j ∈ S.erase i, g j t) * (∏ j ∈ Sᶜ, (1 - g j t))
           else -((∏ j ∈ S, g j t) * (∏ j ∈ Sᶜ.erase i, (1 - g j t)))) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V)
      (fun i ↦ i ∈ S)
      (fun i ↦ g' i t * f S *
        (if i ∈ S then (∏ j ∈ S.erase i, g j t) * (∏ j ∈ Sᶜ, (1 - g j t))
         else -((∏ j ∈ S, g j t) * (∏ j ∈ Sᶜ.erase i, (1 - g j t)))))).symm
    rw [hsplit]
    congr 1
    · have hfilt : Finset.univ.filter (fun i : V ↦ i ∈ S) = S := by ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]; ring
    · have hfilt : Finset.univ.filter (fun i : V ↦ i ∉ S) = Sᶜ := by ext i; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun i hi ↦ by
        have hni : i ∉ S := Finset.mem_compl.mp hi
        simp [hni]; ring
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multilinearPartial_eq_sum, Finset.mul_sum, sum_finset_split i]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  have h1 : Sᶜ.erase i = (insert i S)ᶜ := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert, not_or]
  have h2 : (insert i S).erase i = S := Finset.erase_insert hi
  simp only [hi, ↓reduceIte, Finset.mem_insert_self, h1, h2, bernoulliWeightWithout]
  ring

/-- **Correlation Gap of Monotone Submodular Functions** (`main.tex:189`, Agrawal et al. 2010):
for any monotone submodular `f` with `0 ≤ f ∅` and any sub-probability distribution `x` over
`2^V` with marginals `\hat{y}_i = \sum_{S : i ∈ S} x_S`,
`(1 - 1/e) \sum_S x_S f(S) ≤ F(\hat{y})`. -/
theorem correlation_gap {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {x : Finset V → ℝ} (hx0 : ∀ S, 0 ≤ x S) (hx1 : ∑ S : Finset V, x S ≤ 1) :
    (1 - Real.exp (-1)) * (∑ S : Finset V, x S * f S) ≤
      multilinearExt f (fun i ↦ ∑ S : Finset V, if i ∈ S then x S else 0) := by
  let yHat : V → ℝ := fun i ↦ ∑ S : Finset V, if i ∈ S then x S else 0
  have hyHat : ∀ i, 0 ≤ yHat i ∧ yHat i ≤ 1 := fun i ↦ by
    constructor
    · exact Finset.sum_nonneg fun S _ ↦ by split_ifs <;> [exact hx0 S; exact le_rfl]
    · calc yHat i ≤ ∑ S : Finset V, x S := Finset.sum_le_sum fun S _ ↦ by
              split_ifs <;> [exact le_rfl; exact hx0 S]
        _ ≤ 1 := hx1
  -- Pad the remaining probability mass `1 - ∑ x_S ≥ 0` onto `∅` so total mass equals `1`
  -- without altering `yHat` and without decreasing `∑ x_S f(S)`.
  let mass : ℝ := 1 - ∑ S : Finset V, x S
  have hmass : 0 ≤ mass := sub_nonneg.mpr hx1
  let x' : Finset V → ℝ := fun S ↦ if S = ∅ then x ∅ + mass else x S
  have hx'0 : ∀ S, 0 ≤ x' S := fun S ↦ by
    unfold x'; split_ifs
    · exact add_nonneg (hx0 ∅) hmass
    · exact hx0 S
  have hx'1 : ∑ S : Finset V, x' S = 1 := by
    have hsplit : ∑ S : Finset V, x' S = (∑ S : Finset V, x S) + mass := by
      have hdiff : ∑ S : Finset V, (x' S - x S) = mass := by
        rw [Finset.sum_eq_single ∅]
        · simp [x']
        · intro S _ hne; simp [x', hne]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      rw [Finset.sum_sub_distrib] at hdiff
      linarith
    rw [hsplit]
    dsimp [mass]
    ring
  have hyHat_eq : ∀ i, yHat i = ∑ S : Finset V, if i ∈ S then x' S else 0 := fun i ↦ by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hi : i ∈ S
    · have hne : S ≠ ∅ := fun h ↦ by simp [h] at hi
      simp [hi, x', hne]
    · simp [hi]
  have hval_le : ∑ S : Finset V, x S * f S ≤ ∑ S : Finset V, x' S * f S := by
    refine Finset.sum_le_sum fun S _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (nonneg_of_empty_nonneg_of_monotone hf0 hmono S)
    unfold x'
    split_ifs with hS
    · subst hS; linarith
    · exact le_rfl
  set E : ℝ := ∑ S : Finset V, x' S * f S
  -- Define the smooth trajectory `y(t)_i = 1 - exp(-t * yHat i)` for `t ∈ [0, 1]`.
  let g (i : V) (t : ℝ) : ℝ := 1 - Real.exp (-(t * yHat i))
  let g' (i : V) (t : ℝ) : ℝ := yHat i * Real.exp (-(t * yHat i))
  have hg_deriv : ∀ i t, HasDerivAt (g i) (g' i t) t := by
    intro i t
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s * yHat i)) (-yHat i) t := by
      have hmul : HasDerivAt (fun s : ℝ ↦ s * yHat i) (1 * yHat i) t :=
        (hasDerivAt_id t).mul_const (yHat i)
      simpa using hmul.fun_neg
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s * yHat i)))
        (Real.exp (-(t * yHat i)) * (-yHat i)) t :=
      h1.exp
    have h3 : HasDerivAt (g i) (-(Real.exp (-(t * yHat i)) * (-yHat i))) t := h2.const_sub 1
    convert h3 using 1
    dsimp [g']
    ring
  have hg_cube : ∀ t, 0 ≤ t → ∀ i, 0 ≤ g i t ∧ g i t ≤ 1 := by
    intro t ht i
    have hprod : 0 ≤ t * yHat i := mul_nonneg ht (hyHat i).1
    constructor
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    · have : 0 ≤ Real.exp (-(t * yHat i)) := (Real.exp_pos _).le
      linarith
  let Φ (t : ℝ) : ℝ := Real.exp t * (E - multilinearExt f (fun i ↦ g i t))
  have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt Φ (Real.exp t * (E - multilinearExt f (fun i ↦ g i t) -
        ∑ i : V, g' i t * multilinearPartial f (fun j ↦ g j t) i)) t := by
    intro t _
    have hF := hasDerivAt_multilinearExt_comp f g g' t fun i ↦ hg_deriv i t
    have hsub := hF.const_sub E
    have hmul := (Real.hasDerivAt_exp t).mul hsub
    convert hmul using 1
    ring
  have hΦ_deriv_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Real.exp t * (E - multilinearExt f (fun i ↦ g i t) -
        ∑ i : V, g' i t * multilinearPartial f (fun j ↦ g j t) i) ≤ 0 := by
    intro t ht
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos t).le ?_
    -- Note `g' i t * partial_i = yHat i * (1 - g i t) * partial_i = yHat i * F(i | g t)`.
    have hstep : ∑ i : V, g' i t * multilinearPartial f (fun j ↦ g j t) i =
        ∑ i : V, yHat i * multilinearMarginal f (fun j ↦ g j t) i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [multilinearMarginal_eq_mul_partial]
      dsimp [g, g']
      ring
    rw [hstep]
    -- Expand `yHat i = ∑_{S : i ∈ S} x' S` and apply `multilinearExt_submod_upper_finset`.
    have hlower : E - multilinearExt f (fun j ↦ g j t) ≤
        ∑ i : V, yHat i * multilinearMarginal f (fun j ↦ g j t) i := by
      have hLHS : E - multilinearExt f (fun j ↦ g j t) =
          ∑ S : Finset V, x' S * (f S - multilinearExt f (fun j ↦ g j t)) := by
        simp only [E, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hx'1, one_mul]
      rw [hLHS]
      calc ∑ S : Finset V, x' S * (f S - multilinearExt f (fun j ↦ g j t))
          ≤ ∑ S : Finset V, x' S * (∑ i ∈ S, multilinearMarginal f (fun j ↦ g j t) i) :=
            Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
              (multilinearExt_submod_upper_finset hf hmono (hg_cube t ht.1) S) (hx'0 S)
        _ = ∑ S : Finset V, ∑ i : V,
              (if i ∈ S then x' S else 0) * multilinearMarginal f (fun j ↦ g j t) i := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [Finset.mul_sum]
            have hite :
                ∑ i : V, (if i ∈ S then x' S else 0) * multilinearMarginal f (fun j ↦ g j t) i =
                  ∑ i : V, if i ∈ S then x' S * multilinearMarginal f (fun j ↦ g j t) i else 0 :=
              Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
            rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : V, yHat i * multilinearMarginal f (fun j ↦ g j t) i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul, hyHat_eq i]
    linarith
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hΦ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hΦ_deriv t ht').deriv]
      exact hΦ_deriv_nonpos t ht'
  have hΦ10 : Φ 1 ≤ Φ 0 :=
    hΦ_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ0 : Φ 0 = E - f ∅ := by
    have hg0 : (fun i ↦ g i 0) = 0 := by ext i; simp [g]
    simp [Φ, hg0, multilinearExt_zero]
  have hFg1 : (1 - Real.exp (-1)) * E ≤ multilinearExt f (fun i ↦ g i 1) := by
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.exp 1 * (E - multilinearExt f (fun i ↦ g i 1)) ≤ E := by
      dsimp [Φ] at hΦ10
      linarith [hΦ0, hf0]
    have h2 : E - multilinearExt f (fun i ↦ g i 1) ≤ Real.exp (-1) * E := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-1)).le
      have : Real.exp (-1) * (Real.exp 1 * (E - multilinearExt f (fun i ↦ g i 1))) =
          E - multilinearExt f (fun i ↦ g i 1) := by
        rw [← mul_assoc, mul_comm (Real.exp (-1)), hexp, one_mul]
      linarith
    linarith
  have hg1_le_yHat : ∀ i, g i 1 ≤ yHat i := fun i ↦ by
    dsimp [g]
    rw [one_mul]
    have h := Real.add_one_le_exp (-yHat i)
    linarith
  have hmono_end : multilinearExt f (fun i ↦ g i 1) ≤ multilinearExt f yHat :=
    multilinearExt_monotone hmono (hg_cube 1 zero_le_one) hyHat hg1_le_yHat
  have h1e_nonneg : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  calc (1 - Real.exp (-1)) * (∑ S : Finset V, x S * f S)
      ≤ (1 - Real.exp (-1)) * E := mul_le_mul_of_nonneg_left hval_le h1e_nonneg
    _ ≤ multilinearExt f (fun i ↦ g i 1) := hFg1
    _ ≤ multilinearExt f yHat := hmono_end

/-- The marginal probability vector `\hat{y}_i = \sum_{S \in \mathcal{F}} x_S 1_{i \in S}`
induced by a distribution `x` (`main.tex:185`). -/
def marginalVec (b : ℕ) (x : Finset V → ℝ) : V → ℝ :=
  fun i ↦ ∑ S ∈ feasibleSets V b, if i ∈ S then x S else 0

theorem marginalVec_eq_full_sum {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    {x : Finset V → ℝ} (hx : IsFeasibleP0 groups α β b x) (i : V) :
    marginalVec b x i = ∑ S : Finset V, if i ∈ S then x S else 0 := by
  unfold marginalVec
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
  simp [hx.support_subset S hS]

theorem sum_marginalVec_group (grp : Finset V) (b : ℕ) (x : Finset V → ℝ) :
    ∑ i ∈ grp, marginalVec b x i = expectedGroupCount grp b x := by
  rw [expectedGroupCount_eq_sum]
  unfold marginalVec
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : (∑ i ∈ grp, if i ∈ S then x S else 0) = ((S ∩ grp).card : ℝ) * x S := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have heq : grp.filter (fun i ↦ i ∈ S) = S ∩ grp := by
      ext i
      simp [and_comm]
    rw [heq]
  rw [hcard, mul_comm]

/-- Equation (11) (`\label{eq:11}`, `main.tex:186-192`): when the groups are pairwise disjoint and
`x` is feasible for **P.0**, its marginal vector `\hat{y}` lies in `polytopeB`. -/
theorem marginalVec_mem_polytopeB [Fintype ι] {groups : ι → Finset V} {α β : ι → ℝ} {b : ℕ}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂)) {x : Finset V → ℝ}
    (hx : IsFeasibleP0 groups α β b x) :
    marginalVec b x ∈ polytopeB groups α β b := by
  rw [mem_polytopeB_iff]
  refine ⟨fun i ↦ ?_, fun t ↦ ?_, ?_⟩
  · constructor
    · exact Finset.sum_nonneg fun S hS ↦ by split_ifs <;> [exact hx.nonneg S hS; exact le_rfl]
    · calc marginalVec b x i ≤ ∑ S ∈ feasibleSets V b, x S :=
            Finset.sum_le_sum fun S hS ↦ by split_ifs <;> [exact le_rfl; exact hx.nonneg S hS]
        _ ≤ 1 := hx.sum_le_one
  · rw [sum_marginalVec_group]
    exact ⟨hx.group_lower t, hx.group_upper t⟩
  · have hbi : ∑ t : ι, ∑ i ∈ groups t, marginalVec b x i =
        ∑ i ∈ Finset.univ.biUnion groups, marginalVec b x i :=
      (Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hdisj hne).symm
    rw [hbi, sum_marginalVec_group, expectedGroupCount_eq_sum]
    calc ∑ S ∈ feasibleSets V b, x S * ((S ∩ Finset.univ.biUnion groups).card : ℝ)
        ≤ ∑ S ∈ feasibleSets V b, x S * (b : ℝ) := by
          refine Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_left ?_ (hx.nonneg S hS)
          exact Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans
            (mem_feasibleSets.mp hS))
      _ = (∑ S ∈ feasibleSets V b, x S) * (b : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (b : ℝ) := mul_le_mul_of_nonneg_right hx.sum_le_one (Nat.cast_nonneg b)
      _ = (b : ℝ) := one_mul _

/-- **Lemma 1 (`\label{lem:1}`, `main.tex:173-192`)**: for non-overlapping groups, if `x*` is an
optimal solution of **P.0** and `y*` is an optimal solution of **P.1**, then
`(1 - 1/e) \sum_{S \in \mathcal{F}} x^*_S f(S) ≤ F(y^*)`. -/
theorem lemma_1 [Fintype ι] {f : Finset V → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    (hf0 : 0 ≤ f ∅) {groups : ι → Finset V}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (groups t₁) (groups t₂))
    {α β : ι → ℝ} {b : ℕ} {xStar : Finset V → ℝ} {yStar : V → ℝ}
    (hx : IsOptimalP0 f groups α β b xStar) (hy : IsOptimalP1 f groups α β b yStar) :
    (1 - Real.exp (-1)) * p0Objective f b xStar ≤ multilinearExt f yStar := by
  have hx0 : ∀ S : Finset V, 0 ≤ xStar S := fun S ↦ by
    by_cases hS : S ∈ feasibleSets V b
    · exact hx.feasible.nonneg S hS
    · rw [hx.feasible.support_subset S hS]
  have hx1 : ∑ S : Finset V, xStar S ≤ 1 := by
    have heq : ∑ S : Finset V, xStar S = ∑ S ∈ feasibleSets V b, xStar S :=
      (Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ hx.feasible.support_subset S hS).symm
    rw [heq]
    exact hx.feasible.sum_le_one
  have hobj : p0Objective f b xStar = ∑ S : Finset V, xStar S * f S := by
    rw [p0Objective_eq_sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ by
      simp [hx.feasible.support_subset S hS]
  have hyHat_eq : (fun i ↦ ∑ S : Finset V, if i ∈ S then xStar S else 0) =
      marginalVec b xStar := funext fun i ↦ (marginalVec_eq_full_sum hx.feasible i).symm
  have hgap := correlation_gap hf hmono hf0 hx0 hx1
  rw [← hobj, hyHat_eq] at hgap
  exact hgap.trans (hy.ge_of_mem_B _ (marginalVec_mem_polytopeB hdisj hx.feasible))

end CorrelationGapAndLemma1

end Papers.arxiv_2304_04700
