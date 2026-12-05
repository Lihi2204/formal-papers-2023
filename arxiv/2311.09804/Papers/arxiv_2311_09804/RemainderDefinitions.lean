module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_09804.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2311_09804.InverseMoments
import Papers.arxiv_2311_09804.PairJaccardMoments
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Linearization Remainder Definitions and Symmetry Variance Decomposition

This module defines the pairwise linearization remainder terms $R_{ij}^{(n)}$ and their total sum
$R_n = \sum_{1 \le i < j \le n} R_{ij}^{(n)}$ for the pairwise and average Jaccard indices in the
Erdős–Rényi random graph `G(Fin n, p)`, establishes permutation equivariance, zero expectation,
the exact symmetry decomposition of `Var[R_n]`, and the asymptotic bound on `Var[R_{01}^{(n)}]`,
proved under standard Lean axioms.

## Main declarations

- **Definitions and basic identities**: `pairRemainder`, `totalRemainder`,
  `pairJaccardIndex_eq_add_pairRemainder`, `integral_pairRemainder`, `integral_totalRemainder`,
  `pairRemainder_comap_perm`, `identDistrib_pairRemainder`, `identDistrib_pairRemainder_prod`, and
  `covariance_pairRemainder_perm`.
- **Symmetry decomposition of `Var[R_n]`**: `variance_totalRemainder_eq`.
- **Pairwise variance**: `variance_pairRemainder_eq` and `variance_pairRemainder_isBigO`.

## Source correspondence

`main.tex` (Section 3):
- Eqs. `(17)`–`(20)`:
  `pairRemainder`, `totalRemainder`, `pairJaccardIndex_eq_add_pairRemainder`,
  `integral_pairRemainder`, `integral_totalRemainder`.
- Eq. `(25)`: `variance_totalRemainder_eq`.
- Eqs. `(26)`–`(27)`: `variance_pairRemainder_eq`,
  `variance_pairRemainder_isBigO`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 1. Remainder definitions and basic identities -/

section DefinitionsAndIdentities

/-- The linearization remainder term $R_{ij}^{(n)}$ in the decomposition of `pairJaccardIndex`,
taking value `0` when `pairUnionCount G i j = 0`. -/
noncomputable def pairRemainder (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n))
    (i j : Fin n) : ℝ :=
  if pairUnionCount G i j = 0 then 0
  else
    (((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ)) /
        (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2)) *
      (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (pairUnionCount G i j : ℝ) - 1)

theorem pairRemainder_def (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairRemainder n p G i j =
      if pairUnionCount G i j = 0 then 0
      else
        (((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
            (p : ℝ) * (pairUnionCount G i j : ℝ)) /
            (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2)) *
          (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (pairUnionCount G i j : ℝ) - 1) := rfl

@[simp]
theorem pairRemainder_of_pairUnionCount_eq_zero (n : ℕ) (p : unitInterval)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (h : pairUnionCount G i j = 0) :
    pairRemainder n p G i j = 0 := by
  rw [pairRemainder_def, ite_eq_left h]

theorem pairRemainder_of_pairUnionCount_ne_zero (n : ℕ) (p : unitInterval)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (h : pairUnionCount G i j ≠ 0) :
    pairRemainder n p G i j =
      (((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) -
          (p : ℝ) * (pairUnionCount G i j : ℝ)) /
          (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2)) *
        (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) / (pairUnionCount G i j : ℝ) - 1) := by
  rw [pairRemainder_def, ite_eq_right h]

theorem pairRemainder_comm (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairRemainder n p G i j = pairRemainder n p G j i := by
  simp only [pairRemainder_def, pairCommonCount_comm, pairUnionCount_comm]

theorem pairRemainder_comap_perm (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    pairRemainder n p (G.comap π) i j = pairRemainder n p G (π i) (π j) := by
  simp only [pairRemainder_def, pairCommonCount_comap_perm, pairUnionCount_comap_perm]

@[fun_prop]
theorem measurable_pairRemainder (n : ℕ) (p : unitInterval) (i j : Fin n) :
    Measurable (fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G i j) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

private lemma two_sub_coe_pos (p : unitInterval) : 0 < 2 - (p : ℝ) := by
  linarith [p.2.2]

private lemma two_sub_coe_ne_zero (p : unitInterval) : 2 - (p : ℝ) ≠ 0 :=
  (two_sub_coe_pos p).ne'

/-- Exact linearization identity decomposing `pairJaccardIndex p G i j` into `p / (2 - p)`,
the linear numerator term, and `pairRemainder n p G i j` for all `3 ≤ n` and `0 < p`. -/
theorem pairJaccardIndex_eq_add_pairRemainder {n : ℕ} (hn : 3 ≤ n) {p : unitInterval}
    (hp : 0 < (p : ℝ)) (G : SimpleGraph (Fin n)) (i j : Fin n) :
    pairJaccardIndex p G i j =
      (p : ℝ) / (2 - (p : ℝ)) +
        ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ)) /
          (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) +
        pairRemainder n p G i j := by
  by_cases hT : pairUnionCount G i j = 0
  · have hS : pairCommonCount G i j = 0 :=
      Nat.eq_zero_of_le_zero (hT ▸ pairCommonCount_le_pairUnionCount G i j)
    simp [hT, hS, pairJaccardIndex_of_pairUnionCount_eq_zero,
      pairRemainder_of_pairUnionCount_eq_zero]
  · rw [pairJaccardIndex_of_pairUnionCount_ne_zero p hT,
      pairRemainder_of_pairUnionCount_ne_zero n p hT]
    have hT_ne : (pairUnionCount G i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    have hn2_ne : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hp2_ne : 2 - (p : ℝ) ≠ 0 := two_sub_coe_ne_zero p
    field_simp [hT_ne, hn2_ne, hp.ne', hp2_ne]
    ring

/-- The total remainder $R_n = \sum_{i < j} R_{ij}^{(n)}$ over all unordered vertex pairs. -/
noncomputable def totalRemainder (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairRemainder n p G i j

theorem totalRemainder_def (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n)) :
    totalRemainder n p G =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), pairRemainder n p G i j := rfl

@[fun_prop]
theorem measurable_totalRemainder (n : ℕ) (p : unitInterval) :
    Measurable (totalRemainder n p) :=
  SimpleGraph.measurable_of_fintype_simpleGraph _

private abbrev UpperPair (n : ℕ) : Type := {q : Fin n × Fin n // q.1 < q.2}

private lemma UpperPair.ext {n : ℕ} {e₁ e₂ : UpperPair n}
    (h1 : e₁.1.1 = e₂.1.1) (h2 : e₁.1.2 = e₂.1.2) : e₁ = e₂ :=
  Subtype.ext (Prod.ext h1 h2)

private lemma card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 :=
  card_upperPairs n

private lemma totalRemainder_eq_sum_upperPair (n : ℕ) (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    totalRemainder n p G = ∑ e : UpperPair n, pairRemainder n p G e.1.1 e.1.2 :=
  sum_lt_eq_sum_upperPairs (fun i j ↦ pairRemainder n p G i j)

private def permUpperPair {n : ℕ} (π : Equiv.Perm (Fin n)) : UpperPair n ≃ UpperPair n where
  toFun e := ⟨(min (π e.1.1) (π e.1.2), max (π e.1.1) (π e.1.2)),
    min_lt_max.mpr (π.injective.ne e.2.ne)⟩
  invFun f := ⟨(min (π.symm f.1.1) (π.symm f.1.2), max (π.symm f.1.1) (π.symm f.1.2)),
    min_lt_max.mpr (π.symm.injective.ne f.2.ne)⟩
  left_inv e := by
    rcases e with ⟨⟨i, j⟩, hij⟩
    dsimp only
    rcases le_total (π i) (π j) with h | h
    · exact UpperPair.ext
        (by simp only [min_eq_left h, max_eq_right h, Equiv.symm_apply_apply, min_eq_left hij.le])
        (by simp only [min_eq_left h, max_eq_right h, Equiv.symm_apply_apply, max_eq_right hij.le])
    · exact UpperPair.ext
        (by simp only [min_eq_right h, max_eq_left h, Equiv.symm_apply_apply, min_eq_right hij.le])
        (by simp only [min_eq_right h, max_eq_left h, Equiv.symm_apply_apply, max_eq_left hij.le])
  right_inv f := by
    rcases f with ⟨⟨i, j⟩, hij⟩
    dsimp only
    rcases le_total (π.symm i) (π.symm j) with h | h
    · exact UpperPair.ext
        (by simp only [min_eq_left h, max_eq_right h, Equiv.apply_symm_apply, min_eq_left hij.le])
        (by simp only [min_eq_left h, max_eq_right h, Equiv.apply_symm_apply, max_eq_right hij.le])
    · exact UpperPair.ext
        (by simp only [min_eq_right h, max_eq_left h, Equiv.apply_symm_apply, min_eq_right hij.le])
        (by simp only [min_eq_right h, max_eq_left h, Equiv.apply_symm_apply, max_eq_left hij.le])

theorem totalRemainder_comap_perm (n : ℕ) (p : unitInterval) (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) :
    totalRemainder n p (G.comap π) = totalRemainder n p G := by
  rw [totalRemainder_eq_sum_upperPair, totalRemainder_eq_sum_upperPair]
  calc
    ∑ e : UpperPair n, pairRemainder n p (G.comap π) e.1.1 e.1.2
        = ∑ e : UpperPair n,
            pairRemainder n p G (permUpperPair π e).1.1 (permUpperPair π e).1.2 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [pairRemainder_comap_perm]
          dsimp only [permUpperPair]
          rcases le_total (π e.1.1) (π e.1.2) with h | h
          · simp [min_eq_left h, max_eq_right h]
          · simp [min_eq_right h, max_eq_left h, pairRemainder_comm]
    _ = ∑ f : UpperPair n, pairRemainder n p G f.1.1 f.1.2 :=
        Fintype.sum_equiv (permUpperPair π) _ _ fun _ ↦ rfl

/-- Exact zero expectation of each pairwise remainder `pairRemainder n p G i j` under `G(Fin n, p)`
for `3 ≤ n`, `0 < p`, and `i ≠ j`. -/
theorem integral_pairRemainder {n : ℕ} (hn : 3 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ))
    {i j : Fin n} (hij : i ≠ j) :
    ∫ G : SimpleGraph (Fin n), pairRemainder n p G i j ∂G(Fin n, p) = 0 := by
  have hfun : (fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G i j) =
      fun G ↦ (pairJaccardIndex p G i j - (p : ℝ) / (2 - (p : ℝ))) -
        ((2 - (p : ℝ)) * (pairCommonCount G i j : ℝ) - (p : ℝ) * (pairUnionCount G i j : ℝ)) /
          (((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) ^ 2) := by
    ext G
    linarith [pairJaccardIndex_eq_add_pairRemainder hn hp G i j]
  rw [hfun, integral_sub (integrable_binomialRandom_fun p _) (integrable_binomialRandom_fun p _),
    integral_sub (integrable_binomialRandom_fun p _) (integrable_const _),
    integral_pairJaccardIndex p hij, integral_const, probReal_univ, one_smul, sub_self,
    zero_sub, integral_div, integral_sub
      ((integrable_binomialRandom_fun p _).const_mul _)
      ((integrable_binomialRandom_fun p _).const_mul _),
    integral_const_mul, integral_const_mul, integral_pairCommonCount p hij,
    integral_pairUnionCount p hij]
  have hlin : (2 - (p : ℝ)) * (((n - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) -
      (p : ℝ) * (((n - 2 : ℕ) : ℝ) * (p : ℝ) * (2 - (p : ℝ))) = 0 := by ring
  simp [hlin]

/-- Exact zero expectation of the total remainder `totalRemainder n p` under `G(Fin n, p)` for
`3 ≤ n` and `0 < p`. -/
theorem integral_totalRemainder {n : ℕ} (hn : 3 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    ∫ G : SimpleGraph (Fin n), totalRemainder n p G ∂G(Fin n, p) = 0 := by
  have hfun : totalRemainder n p =
      fun G ↦ ∑ e : UpperPair n, pairRemainder n p G e.1.1 e.1.2 :=
    funext (totalRemainder_eq_sum_upperPair n p)
  rw [hfun, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  refine Finset.sum_eq_zero fun e _ ↦ integral_pairRemainder hn hp e.2.ne

private lemma exists_perm_pair_eq {α : Type*} {i j u v : α}
    (hij : i ≠ j) (huv : u ≠ v) : ∃ π : Equiv.Perm α, π i = u ∧ π j = v := by
  classical
  let π₁ : Equiv.Perm α := Equiv.swap i u
  have hπ₁_i : π₁ i = u := Equiv.swap_apply_left i u
  have hπ₁_j : π₁ j ≠ u := fun h ↦ hij (π₁.injective (hπ₁_i.trans h.symm))
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ j) v
  refine ⟨π₁.trans π₂, ?_, ?_⟩
  · change π₂ (π₁ i) = u
    rw [hπ₁_i]
    exact Equiv.swap_apply_of_ne_of_ne hπ₁_j.symm huv
  · exact Equiv.swap_apply_left (π₁ j) v

private lemma exists_perm_three_eq {α : Type*} {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) :
    ∃ π : Equiv.Perm α, π a₁ = b₁ ∧ π a₂ = b₂ ∧ π a₃ = b₃ := by
  classical
  obtain ⟨π₁, h1, h2⟩ := exists_perm_pair_eq ha12 hb12
  have h31 : π₁ a₃ ≠ b₁ := fun h ↦ ha13 (π₁.injective (h1.trans h.symm))
  have h32 : π₁ a₃ ≠ b₂ := fun h ↦ ha23 (π₁.injective (h2.trans h.symm))
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ a₃) b₃
  refine ⟨π₁.trans π₂, ?_, ?_, ?_⟩
  · change π₂ (π₁ a₁) = b₁; rw [h1]; exact Equiv.swap_apply_of_ne_of_ne h31.symm hb13
  · change π₂ (π₁ a₂) = b₂; rw [h2]; exact Equiv.swap_apply_of_ne_of_ne h32.symm hb23
  · exact Equiv.swap_apply_left (π₁ a₃) b₃

private lemma exists_perm_four_eq {α : Type*} {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : α}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha14 : a₁ ≠ a₄)
    (ha23 : a₂ ≠ a₃) (ha24 : a₂ ≠ a₄) (ha34 : a₃ ≠ a₄)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb14 : b₁ ≠ b₄)
    (hb23 : b₂ ≠ b₃) (hb24 : b₂ ≠ b₄) (hb34 : b₃ ≠ b₄) :
    ∃ π : Equiv.Perm α, π a₁ = b₁ ∧ π a₂ = b₂ ∧ π a₃ = b₃ ∧ π a₄ = b₄ := by
  classical
  obtain ⟨π₁, h1, h2, h3⟩ := exists_perm_three_eq ha12 ha13 ha23 hb12 hb13 hb23
  have h41 : π₁ a₄ ≠ b₁ := fun h ↦ ha14 (π₁.injective (h1.trans h.symm))
  have h42 : π₁ a₄ ≠ b₂ := fun h ↦ ha24 (π₁.injective (h2.trans h.symm))
  have h43 : π₁ a₄ ≠ b₃ := fun h ↦ ha34 (π₁.injective (h3.trans h.symm))
  let π₂ : Equiv.Perm α := Equiv.swap (π₁ a₄) b₄
  refine ⟨π₁.trans π₂, ?_, ?_, ?_, ?_⟩
  · change π₂ (π₁ a₁) = b₁; rw [h1]; exact Equiv.swap_apply_of_ne_of_ne h41.symm hb14
  · change π₂ (π₁ a₂) = b₂; rw [h2]; exact Equiv.swap_apply_of_ne_of_ne h42.symm hb24
  · change π₂ (π₁ a₃) = b₃; rw [h3]; exact Equiv.swap_apply_of_ne_of_ne h43.symm hb34
  · exact Equiv.swap_apply_left (π₁ a₄) b₄

private lemma identDistrib_of_comap_perm {n : ℕ} {γ : Type*} [MeasurableSpace γ]
    (p : unitInterval) (π : Equiv.Perm (Fin n))
    {f g : SimpleGraph (Fin n) → γ} (hf : Measurable f) (hg : Measurable g)
    (hfg : ∀ G, f (G.comap π) = g G) :
    IdentDistrib f g G(Fin n, p) G(Fin n, p) := by
  refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
  have hcomp : f ∘ (SimpleGraph.comap π) = g := funext hfg
  rw [← hcomp, ← Measure.map_map hf (SimpleGraph.measurable_comap π),
    SimpleGraph.map_comap_perm_binomialRandom π p]

theorem identDistrib_pairRemainder {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    IdentDistrib (fun G ↦ pairRemainder n p G i j) (fun G ↦ pairRemainder n p G u v)
      G(Fin n, p) G(Fin n, p) := by
  obtain ⟨π, hπi, hπj⟩ := exists_perm_pair_eq hij huv
  exact identDistrib_of_comap_perm p π (measurable_pairRemainder n p i j)
    (measurable_pairRemainder n p u v) fun G ↦ by
      rw [pairRemainder_comap_perm, hπi, hπj]

theorem identDistrib_pairRemainder_prod {n : ℕ} (p : unitInterval) (π : Equiv.Perm (Fin n))
    (i j k l : Fin n) :
    IdentDistrib (fun G ↦ (pairRemainder n p G i j, pairRemainder n p G k l))
      (fun G ↦ (pairRemainder n p G (π i) (π j), pairRemainder n p G (π k) (π l)))
      G(Fin n, p) G(Fin n, p) := by
  exact identDistrib_of_comap_perm p π
    ((measurable_pairRemainder n p i j).prodMk (measurable_pairRemainder n p k l))
    ((measurable_pairRemainder n p (π i) (π j)).prodMk (measurable_pairRemainder n p (π k) (π l)))
    fun G ↦ by simp [pairRemainder_comap_perm]

theorem covariance_pairRemainder_perm {n : ℕ} (p : unitInterval) (π : Equiv.Perm (Fin n))
    (i j k l : Fin n) :
    cov[fun G ↦ pairRemainder n p G (π i) (π j), fun G ↦ pairRemainder n p G (π k) (π l);
        G(Fin n, p)] =
      cov[fun G ↦ pairRemainder n p G i j, fun G ↦ pairRemainder n p G k l; G(Fin n, p)] := by
  conv_rhs => rw [← SimpleGraph.map_comap_perm_binomialRandom π p]
  rw [covariance_map_fun (measurable_pairRemainder n p i j).aestronglyMeasurable
    (measurable_pairRemainder n p k l).aestronglyMeasurable
    (SimpleGraph.measurable_comap π).aemeasurable]
  simp_rw [pairRemainder_comap_perm]

theorem variance_pairRemainder_eq_of_ne {n : ℕ} (p : unitInterval) {i j u v : Fin n}
    (hij : i ≠ j) (huv : u ≠ v) :
    Var[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G i j; G(Fin n, p)] =
      Var[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G u v; G(Fin n, p)] :=
  (identDistrib_pairRemainder p hij huv).variance_eq

end DefinitionsAndIdentities

/-! ### 2. Symmetry decomposition of `Var[R_n]` -/

section SymmetryDecomposition

private lemma covariance_pairRemainder_totalRemainder_perm {n : ℕ} (p : unitInterval)
    (π : Equiv.Perm (Fin n)) (i j : Fin n) :
    cov[fun G ↦ pairRemainder n p G (π i) (π j), fun G ↦ totalRemainder n p G; G(Fin n, p)] =
      cov[fun G ↦ pairRemainder n p G i j, fun G ↦ totalRemainder n p G; G(Fin n, p)] := by
  conv_rhs => rw [← SimpleGraph.map_comap_perm_binomialRandom π p]
  rw [covariance_map_fun (measurable_pairRemainder n p i j).aestronglyMeasurable
    (measurable_totalRemainder n p).aestronglyMeasurable
    (SimpleGraph.measurable_comap π).aemeasurable]
  simp_rw [pairRemainder_comap_perm, totalRemainder_comap_perm]

private lemma choose_two_cast (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
  choose_two_cast_eq n

/-- Exact symmetry decomposition of `Var[totalRemainder n p]` for `4 ≤ n`. -/
theorem variance_totalRemainder_eq {n : ℕ} (hn : 4 ≤ n) (p : unitInterval) :
    Var[fun G : SimpleGraph (Fin n) ↦ totalRemainder n p G; G(Fin n, p)] =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) *
        Var[fun G : SimpleGraph (Fin n) ↦
          pairRemainder n p G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p)] +
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) *
        cov[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G ⟨0, by omega⟩ ⟨1, by omega⟩,
          fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G ⟨0, by omega⟩ ⟨2, by omega⟩;
          G(Fin n, p)] +
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) *
        cov[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G ⟨0, by omega⟩ ⟨1, by omega⟩,
          fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G ⟨2, by omega⟩ ⟨3, by omega⟩;
          G(Fin n, p)] := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  have h01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have h02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have h12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have h03 : v₀ ≠ v₃ := by simp [v₀, v₃, Fin.ext_iff]
  have h13 : v₁ ≠ v₃ := by simp [v₁, v₃, Fin.ext_iff]
  have h23 : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
  have hsum_fn : totalRemainder n p =
      fun G : SimpleGraph (Fin n) ↦ ∑ e : UpperPair n, pairRemainder n p G e.1.1 e.1.2 :=
    funext (totalRemainder_eq_sum_upperPair n p)
  have hvar1 : Var[totalRemainder n p; G(Fin n, p)] =
      ∑ e : UpperPair n,
        cov[fun G ↦ pairRemainder n p G e.1.1 e.1.2, totalRemainder n p; G(Fin n, p)] := by
    rw [← covariance_self (measurable_totalRemainder n p).aemeasurable]
    conv_lhs => arg 1; rw [hsum_fn]
    exact covariance_fun_sum_left
      (X := fun (e : UpperPair n) (G : SimpleGraph (Fin n)) ↦ pairRemainder n p G e.1.1 e.1.2)
      (Y := totalRemainder n p)
      (fun e ↦ memLp_two_binomialRandom_fun p _) (memLp_two_binomialRandom_fun p _)
  have hconst_e : ∀ e : UpperPair n,
      cov[fun G ↦ pairRemainder n p G e.1.1 e.1.2, totalRemainder n p; G(Fin n, p)] =
        cov[fun G ↦ pairRemainder n p G v₀ v₁, totalRemainder n p; G(Fin n, p)] := by
    intro e
    obtain ⟨π, hπ0, hπ1⟩ := exists_perm_pair_eq h01 e.2.ne
    have hperm := covariance_pairRemainder_totalRemainder_perm (n := n) p π v₀ v₁
    rw [hπ0, hπ1] at hperm
    exact hperm
  rw [hvar1, Finset.sum_congr rfl (fun e _ ↦ hconst_e e), Finset.sum_const, Finset.card_univ,
    card_upperPair, nsmul_eq_mul]
  have hcov_split :
      cov[fun G ↦ pairRemainder n p G v₀ v₁, totalRemainder n p; G(Fin n, p)] =
        ∑ f : UpperPair n,
          cov[fun G ↦ pairRemainder n p G v₀ v₁,
            fun G ↦ pairRemainder n p G f.1.1 f.1.2; G(Fin n, p)] := by
    rw [hsum_fn]
    exact covariance_fun_sum_right
      (X := fun (f : UpperPair n) (G : SimpleGraph (Fin n)) ↦ pairRemainder n p G f.1.1 f.1.2)
      (Y := fun G ↦ pairRemainder n p G v₀ v₁)
      (fun f ↦ memLp_two_binomialRandom_fun p _) (memLp_two_binomialRandom_fun p _)
  rw [hcov_split]
  let SA : Finset (UpperPair n) :=
    Finset.univ.filter fun f : UpperPair n ↦ f.1.1.val = 0 ∧ f.1.2.val = 1
  let SB : Finset (UpperPair n) :=
    Finset.univ.filter fun f : UpperPair n ↦ f.1.1.val = 0 ∧ 2 ≤ f.1.2.val
  let SC : Finset (UpperPair n) :=
    Finset.univ.filter fun f : UpperPair n ↦ f.1.1.val = 1 ∧ 2 ≤ f.1.2.val
  let SD : Finset (UpperPair n) :=
    Finset.univ.filter fun f : UpperPair n ↦ 2 ≤ f.1.1.val
  let g : UpperPair n → ℝ := fun f ↦
    cov[fun G ↦ pairRemainder n p G v₀ v₁, fun G ↦ pairRemainder n p G f.1.1 f.1.2; G(Fin n, p)]
  have hpart : ∑ f : UpperPair n, g f =
      (∑ f ∈ SA, g f) + (∑ f ∈ SB, g f) + (∑ f ∈ SC, g f) + (∑ f ∈ SD, g f) := by
    have hsub1 : Finset.univ = SA ∪ (SB ∪ (SC ∪ SD)) := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, SA, SB, SC, SD,
        true_iff]
      have hlt : f.1.1.val < f.1.2.val := f.2
      omega
    have hd1 : Disjoint SA (SB ∪ (SC ∪ SD)) := by
      rw [Finset.disjoint_left]
      intro f hf hrest
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, SA, SB, SC, SD]
        at hf hrest
      omega
    have hd2 : Disjoint SB (SC ∪ SD) := by
      rw [Finset.disjoint_left]
      intro f hf hrest
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, SB, SC, SD]
        at hf hrest
      omega
    have hd3 : Disjoint SC SD := by
      rw [Finset.disjoint_left]
      intro f hf hrest
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SC, SD] at hf hrest
      omega
    rw [hsub1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
    ring
  have hSA : ∑ f ∈ SA, g f =
      Var[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G v₀ v₁; G(Fin n, p)] := by
    let e₀ : UpperPair n := ⟨(v₀, v₁), by simp [v₀, v₁]⟩
    have hSA_eq : SA = {e₀} := by
      ext f
      rw [Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SA, e₀]
      constructor
      · intro ⟨h1, h2⟩
        exact UpperPair.ext (Fin.ext h1) (Fin.ext h2)
      · intro h
        rw [h]
        simp [v₀, v₁]
    rw [hSA_eq, Finset.sum_singleton]
    exact covariance_self (measurable_pairRemainder n p v₀ v₁).aemeasurable
  have hSB_val : ∀ f ∈ SB, g f = g ⟨(v₀, v₂), by simp [v₀, v₂]⟩ := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SB] at hf
    have hf0 : f.1.1 = v₀ := Fin.ext hf.1
    have h0f : v₀ ≠ f.1.2 := fun h ↦ by have := congrArg Fin.val h; simp [v₀] at this; omega
    have h1f : v₁ ≠ f.1.2 := fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this; omega
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_three_eq h01 h02 h12 h01 h0f h1f
    have hperm := covariance_pairRemainder_perm (n := n) p π v₀ v₁ v₀ v₂
    rw [hπ0, hπ1, hπ2] at hperm
    dsimp only [g]
    rw [hf0]
    exact hperm
  have hSC_val : ∀ f ∈ SC, g f = g ⟨(v₀, v₂), by simp [v₀, v₂]⟩ := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SC] at hf
    have hf1 : f.1.1 = v₁ := Fin.ext hf.1
    have h0f : v₀ ≠ f.1.2 := fun h ↦ by have := congrArg Fin.val h; simp [v₀] at this; omega
    have h1f : v₁ ≠ f.1.2 := fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this; omega
    obtain ⟨π, hπ0, hπ1, hπ2⟩ := exists_perm_three_eq h01 h02 h12 h01.symm h1f h0f
    have hperm := covariance_pairRemainder_perm (n := n) p π v₀ v₁ v₀ v₂
    rw [hπ0, hπ1, hπ2] at hperm
    have hsym : (fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G v₁ v₀) =
        fun G ↦ pairRemainder n p G v₀ v₁ := funext fun G ↦ pairRemainder_comm n p G v₁ v₀
    rw [hsym] at hperm
    dsimp only [g]
    rw [hf1]
    exact hperm
  have hcard_fst : ∀ a : ℕ, a < 2 →
      (Finset.univ.filter fun f : UpperPair n ↦ f.1.1.val = a ∧ 2 ≤ f.1.2.val).card = n - 2 := by
    intro a ha
    rw [← Fintype.card_fin (n - 2), ← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf ↦ (⟨f.1.2.val - 2, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have := f.1.2.isLt; omega⟩ : Fin (n - 2)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
        have hv : f₁.1.2.val = f₂.1.2.val := by
          have := congrArg Fin.val h; dsimp only at this
          have := f₁.1.2.isLt; have := f₂.1.2.isLt; omega
        exact UpperPair.ext (Fin.ext (by omega)) (Fin.ext hv))
      (fun k _ ↦ ⟨⟨(⟨a, by omega⟩, ⟨k.val + 2, by have := k.isLt; omega⟩), by
          simp only [Fin.lt_def]; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
        Fin.ext (by dsimp only; omega)⟩)
  have hSB : ∑ f ∈ SB, g f = ((n - 2 : ℕ) : ℝ) * g ⟨(v₀, v₂), by simp [v₀, v₂]⟩ := by
    rw [Finset.sum_congr rfl hSB_val, Finset.sum_const, hcard_fst 0 (by decide), nsmul_eq_mul]
  have hSC : ∑ f ∈ SC, g f = ((n - 2 : ℕ) : ℝ) * g ⟨(v₀, v₂), by simp [v₀, v₂]⟩ := by
    rw [Finset.sum_congr rfl hSC_val, Finset.sum_const, hcard_fst 1 (by decide), nsmul_eq_mul]
  have hSD_val : ∀ f ∈ SD, g f = g ⟨(v₂, v₃), by simp [v₂, v₃]⟩ := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SD] at hf
    have h0f1 : v₀ ≠ f.1.1 := fun h ↦ by have := congrArg Fin.val h; simp [v₀] at this; omega
    have h0f2 : v₀ ≠ f.1.2 := fun h ↦ by
      have := congrArg Fin.val h; simp [v₀] at this
      have := f.2; simp only [Fin.lt_def] at this; omega
    have h1f1 : v₁ ≠ f.1.1 := fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this; omega
    have h1f2 : v₁ ≠ f.1.2 := fun h ↦ by
      have := congrArg Fin.val h; simp [v₁] at this
      have := f.2; simp only [Fin.lt_def] at this; omega
    obtain ⟨π, hπ0, hπ1, hπ2, hπ3⟩ := exists_perm_four_eq h01 h02 h03 h12 h13 h23
      h01 h0f1 h0f2 h1f1 h1f2 f.2.ne
    have hperm := covariance_pairRemainder_perm (n := n) p π v₀ v₁ v₂ v₃
    rwa [hπ0, hπ1, hπ2, hπ3] at hperm
  have hSD_card : SD.card = (n - 2).choose 2 := by
    rw [← card_upperPair (n - 2), ← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf ↦ ⟨(⟨f.1.1.val - 2, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SD] at hf
          have := f.1.1.isLt; omega⟩,
        ⟨f.1.2.val - 2, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SD] at hf
          have := f.1.2.isLt; omega⟩), by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, SD] at hf
          have hlt : f.1.1.val < f.1.2.val := f.2
          simp only [Fin.lt_def]; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun f₁ hf₁ f₂ hf₂ h ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SD] at hf₁ hf₂
        have h1 : f₁.1.1.val - 2 = f₂.1.1.val - 2 := congrArg (fun x ↦ x.1.1.val) h
        have h2 : f₁.1.2.val - 2 = f₂.1.2.val - 2 := congrArg (fun x ↦ x.1.2.val) h
        have := f₁.1.1.isLt; have := f₂.1.1.isLt; have := f₁.1.2.isLt; have := f₂.1.2.isLt
        exact UpperPair.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun g _ ↦ ⟨⟨(⟨g.1.1.val + 2, by have := g.1.1.isLt; omega⟩,
          ⟨g.1.2.val + 2, by have := g.1.2.isLt; omega⟩), by
          have hlt : g.1.1.val < g.1.2.val := g.2
          simp only [Fin.lt_def]; omega⟩,
        by simp [SD],
        UpperPair.ext (Fin.ext (by simp)) (Fin.ext (by simp))⟩)
  have hSD : ∑ f ∈ SD, g f =
      ((n - 2).choose 2 : ℝ) * g ⟨(v₂, v₃), by simp [v₂, v₃]⟩ := by
    rw [Finset.sum_congr rfl hSD_val, Finset.sum_const, hSD_card, nsmul_eq_mul]
  rw [hpart, hSA, hSB, hSC, hSD, choose_two_cast n, choose_two_cast (n - 2),
    Nat.cast_sub (by omega : 2 ≤ n)]
  dsimp only [g]
  norm_num
  ring

end SymmetryDecomposition

/-! ### 3. Asymptotic variance of `pairRemainder` -/

section VariancePairRemainder

lemma tendsto_natCast_of_tendsto_mul_unitInterval {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) hp
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (unitInterval.le_one (p n))

lemma tendsto_sub_nat_mul_pUnion (c : ℕ) {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ ((n - c : ℕ) : ℝ) * (pUnion (p n) : ℝ)) atTop atTop := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ))) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) hp
  refine tendsto_atTop_mono' atTop ?_ hhalf
  filter_upwards [hn_top.eventually_ge_atTop (2 * c : ℕ)] with n hnc
  have hnc' : 2 * c ≤ n := by exact_mod_cast hnc
  have hc_le : c ≤ n := by omega
  have hcast : ((n - c : ℕ) : ℝ) = (n : ℝ) - (c : ℝ) := Nat.cast_sub hc_le
  have hhalf_n : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - c : ℕ) : ℝ) := by
    rw [hcast]
    have : (2 : ℝ) * (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnc'
    linarith
  have hpU_ge : (p n : ℝ) ≤ (pUnion (p n) : ℝ) := by
    rw [coe_pUnion]
    exact le_mul_of_one_le_right (unitInterval.nonneg (p n))
      (by linarith [unitInterval.le_one (p n)])
  calc
    (1 / 2 : ℝ) * ((n : ℝ) * (p n : ℝ)) = ((1 / 2 : ℝ) * (n : ℝ)) * (p n : ℝ) := by ring
    _ ≤ ((n - c : ℕ) : ℝ) * (p n : ℝ) :=
        mul_le_mul_of_nonneg_right hhalf_n (unitInterval.nonneg (p n))
    _ ≤ ((n - c : ℕ) : ℝ) * (pUnion (p n) : ℝ) :=
        mul_le_mul_of_nonneg_left hpU_ge (Nat.cast_nonneg _)

private lemma integral_sq_sub_mean_binomial (m : ℕ) (q : unitInterval) :
    ∫ s : ℕ, ((s : ℝ) - (m : ℝ) * (q : ℝ)) ^ 2 ∂Bin(m, q) =
      (q : ℝ) * (1 - (q : ℝ)) * (m : ℝ) := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, q) Bin(m, q) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hmeas : Measurable (fun x : ℝ ↦ (x - (m : ℝ) * (q : ℝ)) ^ 2) :=
    (measurable_id.sub measurable_const).pow_const 2
  have hmap : ∫ s : ℕ, ((s : ℝ) - (m : ℝ) * (q : ℝ)) ^ 2 ∂Bin(m, q) =
      ∫ x : ℝ, (x - (m : ℝ) * (q : ℝ)) ^ 2 ∂Bin(ℝ, m, q) :=
    hcast.integral_comp hmeas.stronglyMeasurable.aestronglyMeasurable
  have hmean : ∫ x : ℝ, x ∂Bin(ℝ, m, q) = (m : ℝ) * (q : ℝ) := by
    simpa only [id_eq, mul_comm] using
      integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, m, q)))
  have hvar := variance_eq_integral (μ := Bin(ℝ, m, q)) aemeasurable_id
  simp only [id_eq, hmean] at hvar
  rw [hmap, ← hvar]
  exact TauCeti.Probability.variance_id_map_cast_binomial m q

private lemma integral_binomial_eq_sum_measureReal (m : ℕ) (q : unitInterval) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂Bin(m, q) = ∑ k ∈ Finset.Iic m, (Bin(m, q)).real {k} * f k := by
  rw [integral_binomial]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomial_real_singleton, smul_eq_mul]

private lemma sum_Iic_binomial_real (m : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.Iic m, (Bin(m, q)).real {k} = 1 := by
  have h := integral_binomial_eq_sum_measureReal m q (fun _ ↦ 1)
  simpa using h.symm

private lemma sum_Iic_mul_natCast_binomial_real (m : ℕ) (q : unitInterval) :
    ∑ k ∈ Finset.Iic m, (Bin(m, q)).real {k} * (k : ℝ) = (m : ℝ) * (q : ℝ) := by
  rw [← integral_binomial_eq_sum_measureReal]
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, q) Bin(m, q) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [integral_of_hasLaw_binomial hcast, mul_comm]

private lemma sum_Iic_eq_zero_add_Icc (m : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.Iic m, g k = g 0 + ∑ k ∈ Finset.Icc 1 m, g k := by
  have hset : Finset.Iic m = insert 0 (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hset, Finset.sum_insert (by simp)]

/-- Exact formula for `Var[pairRemainder n p · i j; G(Fin n, p)]` when `3 ≤ n`, `0 < p`, and
`i ≠ j`. -/
theorem variance_pairRemainder_eq {n : ℕ} (hn : 3 ≤ n) {p : unitInterval} (hp : 0 < (p : ℝ))
    {i j : Fin n} (hij : i ≠ j) :
    Var[fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G i j; G(Fin n, p)] =
      (2 * (1 - (p : ℝ)) / (((n : ℝ) - 2) * (2 - (p : ℝ)) ^ 3)) *
        ((((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ)) *
            ∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion p)).real {m}) -
          1 + 2 * (Bin(n - 2, pUnion p)).real {0}) := by
  rw [variance_of_integral_eq_zero (measurable_pairRemainder n p i j).aemeasurable
    (integral_pairRemainder hn hp hij)]
  let M : ℝ := ((n : ℝ) - 2) * (p : ℝ) * (2 - (p : ℝ))
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hp2_pos : 0 < 2 - (p : ℝ) := two_sub_coe_pos p
  have hM_pos : 0 < M := mul_pos (mul_pos hn2_pos hp) hp2_pos
  have hM_eq : M = ((n - 2 : ℕ) : ℝ) * (pUnion p : ℝ) := by
    dsimp only [M]
    rw [Nat.cast_sub (by omega : 2 ≤ n), coe_pUnion]
    ring
  let f : ℕ → ℕ → ℝ := fun s m ↦
    if m = 0 then 0
    else
      ((((2 - (p : ℝ)) * (s : ℝ) - (p : ℝ) * (m : ℝ)) / (M * (2 - (p : ℝ)))) *
        (M / (m : ℝ) - 1)) ^ 2
  have hfun : (fun G : SimpleGraph (Fin n) ↦ pairRemainder n p G i j ^ 2) =
      fun G ↦ f (pairCommonCount G i j) (pairUnionCount G i j) := by
    ext G
    by_cases hT : pairUnionCount G i j = 0
    · simp [f, hT]
    · rw [pairRemainder_of_pairUnionCount_ne_zero n p hT]
      simp only [f, hT, ↓reduceIte, M]
      congr 2
      ring
  rw [hfun, integral_pairCommonCount_pairUnionCount p hij f,
    sum_Iic_eq_zero_add_Icc (n - 2)]
  have h0 : (Bin(n - 2, pUnion p)).real {0} * ∫ s : ℕ, f s 0 ∂Bin(0, pCond p) = 0 := by
    simp [f]
  rw [h0, zero_add]
  let c : ℝ := 2 * (1 - (p : ℝ)) / (((n : ℝ) - 2) ^ 2 * (p : ℝ) * (2 - (p : ℝ)) ^ 4)
  let w : ℕ → ℝ := fun m ↦ (Bin(n - 2, pUnion p)).real {m}
  have hterm : ∀ m ∈ Finset.Icc 1 (n - 2),
      w m * ∫ s : ℕ, f s m ∂Bin(m, pCond p) =
        c * ((M ^ 2 * ((1 / (m : ℝ)) * w m) - 2 * M * w m) + (w m * (m : ℝ))) := by
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hm0 : m ≠ 0 := hm_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hpt : (fun s : ℕ ↦ f s m) =
        fun s : ℕ ↦ ((M / (m : ℝ) - 1) ^ 2 / M ^ 2) *
          ((s : ℝ) - (m : ℝ) * (pCond p : ℝ)) ^ 2 := by
      ext s
      simp only [f, hm0, ↓reduceIte, coe_pCond]
      field_simp [hM_pos.ne', hp2_pos.ne', hm_ne]
    rw [hpt, integral_const_mul, integral_sq_sub_mean_binomial m (pCond p),
      coe_pCond_mul_one_sub_coe_pCond]
    dsimp only [c, M]
    field_simp [hm_ne, hn2_pos.ne', hp.ne', hp2_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hw_sum : ∑ m ∈ Finset.Icc 1 (n - 2), w m = 1 - w 0 := by
    have h := sum_Iic_eq_zero_add_Icc (n - 2) w
    rw [sum_Iic_binomial_real] at h
    linarith
  have hwm_sum : ∑ m ∈ Finset.Icc 1 (n - 2), w m * (m : ℝ) = M := by
    have h := sum_Iic_eq_zero_add_Icc (n - 2) (fun m ↦ w m * (m : ℝ))
    rw [sum_Iic_mul_natCast_binomial_real, Nat.cast_zero, mul_zero, zero_add] at h
    rw [← h, hM_eq]
  rw [hw_sum, hwm_sum]
  dsimp only [c, M]
  field_simp [hn2_pos.ne', hp.ne', hp2_pos.ne']
  ring

lemma unitInterval_mul_pos_setup {n : ℕ} {q : unitInterval}
    (hn4 : (4 : ℝ) ≤ (n : ℝ)) (hnp0 : 0 < (n : ℝ) * (q : ℝ)) :
    4 ≤ n ∧ 3 ≤ n ∧ (0 : ℝ) < (n : ℝ) ∧ 0 < (q : ℝ) ∧ 0 ≤ 1 - (q : ℝ) := by
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact ⟨hn4', by omega, hn_pos, (mul_pos_iff_of_pos_left hn_pos).mp hnp0,
    sub_nonneg.mpr (unitInterval.le_one q)⟩

/-- Asymptotic variance bound `Var[R_{01}^{(n)}] = O((1 - p_n) / (n^2 p_n))` as `n p_n → ∞`. -/
theorem variance_pairRemainder_isBigO {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        if hn : 3 ≤ n then
          Var[fun G : SimpleGraph (Fin n) ↦
            pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)]
        else 0) =O[atTop]
      (fun n : ℕ ↦ (1 - (p n : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ))) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  have hsub_top := tendsto_sub_nat_mul_pUnion 2 hp
  let M : ℕ → ℝ := fun n ↦ ((n - 2 : ℕ) : ℝ) * (pUnion (p n) : ℝ)
  obtain ⟨C₁, hC₁⟩ := (binomial_inv_moment_asymptotic_seq (m := fun n ↦ n - 2)
    (p := fun n ↦ pUnion (p n)) hsub_top).bound
  obtain ⟨C₂, hC₂⟩ := (isLittleO_exp_neg_one_div_rpow hsub_top one_pos 1).isBigO.bound
  have hC₁_nn : 0 ≤ C₁ := by
    obtain ⟨n, h1, h2⟩ := (hC₁.and (hsub_top.eventually_gt_atTop 0)).exists
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (sq_nonneg _))] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (div_pos one_pos (sq_pos_of_pos h2))
  have hC₂_nn : 0 ≤ C₂ := by
    obtain ⟨n, h1, h2⟩ := (hC₂.and (hsub_top.eventually_gt_atTop 0)).exists
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h2.le _)] at h1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h1) (Real.rpow_pos_of_pos h2 _)
  refine Asymptotics.isBigO_iff.mpr ⟨8 * (C₁ + 2 * C₂), ?_⟩
  filter_upwards [hC₁, hC₂, hn_top.eventually_ge_atTop 4, hp.eventually_gt_atTop 0,
    hsub_top.eventually_gt_atTop 0] with n hC₁n hC₂n hn4 hnp0 hMpos
  obtain ⟨hn4', hn3', hn_pos, hp_pos, h1p_nn⟩ := unitInterval_mul_pos_setup hn4 hnp0
  have h2p_ge : 1 ≤ 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
  have hn2_eq : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  have hn2_ge : (n : ℝ) / 2 ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    linarith
  have hM_ge : (n : ℝ) * (p n : ℝ) / 2 ≤ M n := by
    dsimp only [M]; rw [hn2_eq, coe_pUnion]
    have hn20 : 0 ≤ (n : ℝ) - 2 := by linarith
    have hp0 : 0 ≤ (p n : ℝ) := hp_pos.le
    have hmul : (n : ℝ) / 2 * (p n : ℝ) * 1 ≤ ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) := by
      gcongr
    linarith
  have hM_eq : M n = ((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) := by
    dsimp only [M]; rw [hn2_eq, coe_pUnion]; ring
  simp only [hn3', ↓reduceDIte]
  rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity),
    variance_pairRemainder_eq hn3' hp_pos (by simp [Fin.ext_iff] :
      (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)]
  rcases h1p_nn.eq_or_lt with h1p0 | _
  · simp [h1p0.symm]
  · have hw0_le : (Bin(n - 2, pUnion (p n))).real {0} ≤ C₂ / M n := by
      have h1pU : 0 ≤ 1 - (pUnion (p n) : ℝ) := sub_nonneg.mpr (unitInterval.le_one _)
      have h1p_exp : 1 - (pUnion (p n) : ℝ) ≤ Real.exp (-(pUnion (p n) : ℝ)) := by
        linarith [Real.add_one_le_exp (-(pUnion (p n) : ℝ))]
      have hexp : (1 - (pUnion (p n) : ℝ)) ^ (n - 2) ≤ Real.exp (-(1 : ℝ) * M n) :=
        (pow_le_pow_left₀ h1pU h1p_exp _).trans_eq
          (by rw [← Real.exp_nat_mul]; congr 1; dsimp only [M]; ring)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_nonneg hMpos.le _), Real.rpow_neg_one, ← one_div] at hC₂n
      rw [binomial_real_zero]
      exact hexp.trans (hC₂n.trans_eq (by ring))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hC₁n
    have hsum_err : M n * (∑ m ∈ Finset.Icc 1 (n - 2),
          (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) - 1 +
          2 * (Bin(n - 2, pUnion (p n))).real {0} ≤ (C₁ + 2 * C₂) / M n := by
      have h1 : M n * ((∑ m ∈ Finset.Icc 1 (n - 2),
            (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) - 1 / M n) ≤ C₁ / M n := by
        calc M n * ((∑ m ∈ Finset.Icc 1 (n - 2),
              (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) - 1 / M n)
            ≤ M n * (C₁ * (1 / (M n) ^ 2)) :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans hC₁n) hMpos.le
          _ = C₁ / M n := by field_simp [hMpos.ne']
      rw [mul_sub, mul_one_div_cancel hMpos.ne'] at h1
      rw [add_div, mul_div_assoc]
      linarith
    have hpre_le : 2 * (1 - (p n : ℝ)) / (((n : ℝ) - 2) * (2 - (p n : ℝ)) ^ 3) ≤
        4 * (1 - (p n : ℝ)) / (n : ℝ) := by
      have hden_le : (n : ℝ) / 2 ≤ ((n : ℝ) - 2) * (2 - (p n : ℝ)) ^ 3 := by
        have hcube : (1 : ℝ) ≤ (2 - (p n : ℝ)) ^ 3 := one_le_pow₀ h2p_ge
        nlinarith
      calc 2 * (1 - (p n : ℝ)) / (((n : ℝ) - 2) * (2 - (p n : ℝ)) ^ 3)
          ≤ 2 * (1 - (p n : ℝ)) / ((n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg zero_le_two h1p_nn) (by positivity) hden_le
        _ = 4 * (1 - (p n : ℝ)) / (n : ℝ) := by ring
    have hinv_M : 1 / M n ≤ 2 / ((n : ℝ) * (p n : ℝ)) := by
      rw [div_le_div_iff₀ hMpos hnp0]; linarith
    have hpref_pos : 0 < 2 * (1 - (p n : ℝ)) / (((n : ℝ) - 2) * (2 - (p n : ℝ)) ^ 3) := by
      have : 0 < (n : ℝ) - 2 := by linarith
      positivity
    have hsum_nn : 0 ≤ M n * (∑ m ∈ Finset.Icc 1 (n - 2),
          (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) - 1 +
        2 * (Bin(n - 2, pUnion (p n))).real {0} := by
      refine nonneg_of_mul_nonneg_right ?_ hpref_pos
      rw [hM_eq, ← variance_pairRemainder_eq hn3' hp_pos (by simp [Fin.ext_iff] :
        (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)]
      exact variance_nonneg _ _
    calc (2 * (1 - (p n : ℝ)) / (((n : ℝ) - 2) * (2 - (p n : ℝ)) ^ 3)) *
          (((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) *
              (∑ m ∈ Finset.Icc 1 (n - 2), (1 / (m : ℝ)) * (Bin(n - 2, pUnion (p n))).real {m}) -
            1 + 2 * (Bin(n - 2, pUnion (p n))).real {0})
        ≤ (4 * (1 - (p n : ℝ)) / (n : ℝ)) * ((C₁ + 2 * C₂) / M n) := by
            rw [← hM_eq]; exact mul_le_mul hpre_le hsum_err hsum_nn (by positivity)
      _ ≤ (4 * (1 - (p n : ℝ)) / (n : ℝ)) * ((C₁ + 2 * C₂) * (2 / ((n : ℝ) * (p n : ℝ)))) := by
            gcongr; rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_M (by positivity)
      _ = 8 * (C₁ + 2 * C₂) * ((1 - (p n : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ))) := by ring

end VariancePairRemainder

end Papers.arxiv_2311_09804
