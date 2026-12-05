module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gérard Cornuéjols, Yatharth Dubey,
   "Branch-and-Bound versus Lift-and-Project Relaxations in Combinatorial Optimization",
   arXiv:2311.00185, https://arxiv.org/abs/2311.00185, DOI:
   https://doi.org/10.1007/s10107-025-02248-7. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Papers.arxiv_2311_00185.LiftAndProject

import Mathlib.Data.Nat.Choose.Basic

/-!
# Skewed $k$-Trees, Uniform Knapsack, and Maximum Clique on Degenerate Graphs

This module formalizes Section 3 ("Skewed $k$-trees", Section 3.1 "Uniform Knapsack with Small
Capacity", and Section 3.2 "Max Clique on Sparse Graphs") of Gérard Cornuéjols and Yatharth Dubey,
*Branch-and-Bound versus Lift-and-Project Relaxations in Combinatorial Optimization*
(`arXiv:2311.00185`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_00185.skewedKTree`, `Papers.arxiv_2311_00185.skewedKTree_isSimple`,
  `Papers.arxiv_2311_00185.skewedKTree_leafCount`, `Papers.arxiv_2311_00185.skewedKTree_size`,
  `Papers.arxiv_2311_00185.skewedKTree_size_le`,
  `Papers.arxiv_2311_00185.skewedKTree_existsUnique_leaf_oneVars`,
  `Papers.arxiv_2311_00185.skewedKTree_leaf_card_oneVars_or_univ`:
  construction of the skewed $k$-tree $\mathcal{T}^{\pi, k}$, exact binomial-sum leaf and node
  counts, polynomial size bound $|\mathcal{T}^{\pi, k}| \le 2 (m + 1)^k$, unique leaf realization
  of every subset $J$ with $|J| \le k$, and the dichotomy $|J_v^1| = k$ or
  $J_v^0 \cup J_v^1 = \mathrm{univ}$.
- `Papers.arxiv_2311_00185.hull_eq_integerHull_and_size_le_of_k_ones_faces`,
  `Papers.arxiv_2311_00185.skewedKTree_hull_antitone`,
  `Papers.arxiv_2311_00185.skewedKTree_self_hull_eq_integerHull`:
  polynomial bound and exactness for arbitrary simple branch-and-bound trees branching iff an atom
  is nonempty and non-integral when all $k$-ones faces are empty or integral, plus the skewed
  $k$-tree relaxation hierarchy $\mathcal{T}^{\pi, k'}(P) \subseteq \mathcal{T}^{\pi, k}(P)$ and
  exactness $\mathcal{T}^{\pi, m}(P) = P_I$.
- `Papers.arxiv_2311_00185.skewedKTree_hull_eq_integerHull_of_sum_le`,
  `Papers.arxiv_2311_00185.exists_knapsack_sheraliAdams_ne_integerHull`,
  `Papers.arxiv_2311_00185.uniformKnapsackMatrix`,
  `Papers.arxiv_2311_00185.uniformKnapsack_sheraliAdams_ne_integerHull`,
  `Papers.arxiv_2311_00185.uniformKnapsack_fin1_sheraliAdams_eq_integerHull`:
  exactness of $\mathcal{T}^{\pi, k}(P) = P_I$ under $\sum_i x_i \le k - \varepsilon$, the
  Sherali–Adams lower bound $SA^{\lfloor n(q-2)/(q-1) \rfloor}(P) \ne P_I$ for all $n \ge 1$ and
  $q \ge 3$, and the single-row uniform knapsack $P_{n, q}$ for $q \le n$ with boundary analysis at
  $n = 1$.
- `Papers.arxiv_2311_00185.cliqueNum_le_degeneracy_add_one`,
  `Papers.arxiv_2311_00185.fractionalCliquePolytope`,
  `Papers.arxiv_2311_00185.skewedKTree_hull_fractionalCliquePolytope`,
  `Papers.arxiv_2311_00185.exists_isIndepSet_card_mul_degeneracy_add_one`,
  `Papers.arxiv_2311_00185.fractionalClique_sheraliAdams_ne_integerHull`:
  clique-number bound $\omega(G) \le d + 1$, exactness $\mathcal{T}^{\pi, \omega(G)}(P) = P_I$ on
  the fractional clique polytope, greedy independent set of size $\ge |V| / (d + 1)$, and the
  Sherali–Adams lower bound $SA^{\lfloor |V|/(d+1) - 3 \rfloor}(P) \ne P_I$ for $|V| \ge 3(d + 1)$.

## Source correspondence

- Section 3, Definition 2 & Theorem 3 (, `lines 300–320`):
  `skewedKTreeAux`, `skewedKTree`, `skewedKTree_isSimple`, `skewedKTree_leafCount`,
  `skewedKTree_size`, `skewedKTree_size_le`, `skewedKTree_existsUnique_leaf_oneVars`,
  `skewedKTree_leaf_card_oneVars_or_univ`.
- Section 3, Remarks (`lines 323–329`): `hull_eq_integerHull_and_size_le_of_k_ones_faces`,
  `skewedKTree_hull_antitone`, `skewedKTree_self_hull_eq_integerHull`.
- Section 3.1, Theorem 4 (, `lines 344–352`):
  `skewedKTree_hull_eq_integerHull_of_sum_le`, `exists_knapsack_sheraliAdams_ne_integerHull`,
  `uniformKnapsackMatrix`, `uniformKnapsackRhs`, `uniformKnapsack_sheraliAdams_ne_integerHull`,
  `uniformKnapsack_fin1_sheraliAdams_eq_integerHull`.
- Section 3.2, Definition 3 & Theorem 5 (, `lines 364–380`):
  `cliqueNum_le_degeneracy_add_one`, `fractionalCliquePolytope`,
  `skewedKTree_hull_fractionalCliquePolytope`, `exists_isIndepSet_card_mul_degeneracy_add_one`,
  `fractionalClique_sheraliAdams_ne_integerHull`.

## Formalization Notes

- In Section 3.1 (`line 351`), the proof of  witnesses the Sherali–Adams
  lower bound via the single-row knapsack $P_{n, q} = \{x \in [0, 1]^n : \sum_j q x_j \le 2(q-1)\}$
  and cites Karlin–Mathieu–Nguyen (2011) for the symmetric point with coordinate value
  $\frac{2(q-1)/q}{n + (t-1)(q-1)/q}$. At $n = 1$, $2(q-1)/q \ge 4/3 > 1$, so $P_{1, q} = [0, 1]^1$
  is already integral (`uniformKnapsack_fin1_sheraliAdams_eq_integerHull`); moreover, in standard
  $t$-round Sherali–Adams (`sheraliAdams t`, where $SA^0(P) = P$), feasibility of the truncated
  degree-$1$ moment witness on $P_{n, q}$ requires $(t + 1)\alpha \le 1$, which holds for
  $t = \lfloor n(q-2)/(q-1) \rfloor$ when $n \ge q$ (`uniformKnapsack_sheraliAdams_ne_integerHull`).
  The existential statement of  itself holds for **all** $n \ge 1$ and
  $q \ge 3$ (`exists_knapsack_sheraliAdams_ne_integerHull`), using $[0, 1/2]$ at $n = 1$ and
  $\{x \in [0, 1]^n : 1/2 \le \sum_i x_i \le 2 - 2/q\}$ for $n \ge 2$.
- In Section 3.2 (`line 371`),  writes the fractional clique polytope as
  $\{x \in \mathbb{R}^n_+ : x_u + x_v \le 1 \ \forall \ uv \notin E\}$. On a complete graph
  $K_n$ ($n \ge 1$) or at isolated clique vertices, there are no non-edges incident to a universal
  vertex, so that set in $\mathbb{R}^n_+$ is unbounded
  (`not_isBounded_nonneg_fractionalCliqueSet_top_fin2`); consistent with the standing assumption
  $P \subseteq [0, 1]^n$ of Section 2, `fractionalCliquePolytope G` is defined inside `unitCube V`
  as `edgeStableSetPolytope Gᶜ` (imposing $x_u + x_v \le 1$ on distinct non-adjacent pairs
  $u \ne v$). In addition, the Sherali–Adams separation
  $SA^{\lfloor n/(d+1) - 3 \rfloor}(P) \ne P_I$ requires $n \ge 3(d + 1)$ so that the level is
  well-defined in $\mathbb{N}$ and an independent set of size $\ge 3$ exists; on $G = \bot$ on
  `Fin 2` ($n = 2 < 3(0 + 1)$), $SA^t(P) = P_I$ for all $t \in \mathbb{N}$
  (`fractionalClique_bot_fin2_sheraliAdams_eq_integerHull`).
-/

@[expose] public section

namespace Papers.arxiv_2311_00185

open scoped Matrix

/-! ### Section 3: Skewed $k$-Trees and Leaf Structure -/

/-- Auxiliary recursive builder for a skewed $k$-tree along a variable list `ord`, given `ones`
variables already fixed to `1`: branches on the head variable iff `ones < k`. -/
def skewedKTreeAux {n : Type*} (k : ℕ) : List n → ℕ → BBTree n
  | [], _ => .leaf
  | i :: rest, ones =>
      if ones < k then .branch i (skewedKTreeAux k rest ones) (skewedKTreeAux k rest (ones + 1))
      else .leaf

lemma skewedKTreeAux_def {n : Type*} (k : ℕ) (ord : List n) (ones : ℕ) :
    skewedKTreeAux k ord ones =
      match ord with
      | [] => .leaf
      | i :: rest =>
          if ones < k then .branch i (skewedKTreeAux k rest ones) (skewedKTreeAux k rest (ones + 1))
          else .leaf := by
  cases ord <;> rfl

/-- The skewed $k$-tree $\mathcal{T}^{\pi, k}$ associated to a variable ordering `π : Fin m ≃ n`,
branching sequentially along `π 0, …, π (m - 1)` at every leaf where fewer than `k` variables are
fixed to `1`. -/
def skewedKTree {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) : BBTree n :=
  skewedKTreeAux k ((List.finRange m).map π) 0

lemma skewedKTree_def {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    skewedKTree π k = skewedKTreeAux k ((List.finRange m).map π) 0 := rfl

private def skewedKTreeList {n : Type*} : List n → ℕ → BBTree n
  | _, 0 => .leaf
  | [], _ + 1 => .leaf
  | i :: rest, r + 1 => .branch i (skewedKTreeList rest (r + 1)) (skewedKTreeList rest r)

private lemma skewedKTreeAux_eq_list {n : Type*} (k : ℕ) (ord : List n) (ones : ℕ) :
    skewedKTreeAux k ord ones = skewedKTreeList ord (k - ones) := by
  induction ord generalizing ones with
  | nil => cases k - ones <;> rfl
  | cons i rest ih =>
    by_cases h : ones < k
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt h)
      have hr' : k - (ones + 1) = r := by omega
      simp [skewedKTreeAux, h, ih, hr, hr', skewedKTreeList]
    · have h0 : k - ones = 0 := by omega
      simp [skewedKTreeAux, h, h0, skewedKTreeList]

private lemma skewedKTree_eq_list {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    skewedKTree π k = skewedKTreeList ((List.finRange m).map π) k := by
  simpa [skewedKTree] using skewedKTreeAux_eq_list k ((List.finRange m).map π) 0

private lemma skewedKTreeList_isSimpleWith {n : Type*} {ord : List n} {S : Set n}
    (hnd : ord.Nodup) (hdisj : ∀ x ∈ ord, x ∉ S) (k : ℕ) :
    (skewedKTreeList ord k).IsSimpleWith S := by
  induction ord generalizing S k with
  | nil => cases k <;> trivial
  | cons i rest ih =>
    cases k with
    | zero => trivial
    | succ r =>
      rw [List.nodup_cons] at hnd
      have hdisj' : ∀ x ∈ rest, x ∉ insert i S := fun x hx hm ↦
        (Set.mem_insert_iff.mp hm).elim (fun h ↦ hnd.1 (h ▸ hx))
          (hdisj x (List.mem_cons_of_mem i hx))
      exact ⟨hdisj i List.mem_cons_self, ih hnd.2 hdisj' (r + 1), ih hnd.2 hdisj' r⟩

/-- Every skewed $k$-tree `skewedKTree π k` is simple (never branches twice on the same variable
along a root-to-leaf path). -/
theorem skewedKTree_isSimple {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    (skewedKTree π k).IsSimple := by
  rw [skewedKTree_eq_list]
  exact skewedKTreeList_isSimpleWith ((List.nodup_finRange m).map π.injective) (by simp) k

private lemma sum_choose_range_min_eq (m k : ℕ) :
    ∑ s ∈ Finset.range (min k m + 1), m.choose s = ∑ s ∈ Finset.range (k + 1), m.choose s := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot ↦ ?_
  rw [Finset.mem_range] at hs hnot
  exact Nat.choose_eq_zero_of_lt (by omega)

private lemma skewedKTreeList_leafCount {n : Type*} (ord : List n) (k : ℕ) :
    (skewedKTreeList ord k).leafCount = ∑ s ∈ Finset.range (k + 1), ord.length.choose s := by
  induction ord generalizing k with
  | nil =>
    cases k with
    | zero => simp [skewedKTreeList]
    | succ r => simp [skewedKTreeList, Finset.sum_range_succ']
  | cons i rest ih =>
    cases k with
    | zero => simp [skewedKTreeList]
    | succ r =>
      simp only [skewedKTreeList, BBTree.leafCount_branch, ih (r + 1), ih r, List.length_cons]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.choose_zero_right, Finset.sum_congr rfl fun s _ ↦ Nat.choose_succ_succ rest.length s,
        Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [Finset.sum_range_succ']
      rw [Nat.choose_zero_right]; ring

/-- Exact leaf count of `skewedKTree π k` as the truncated binomial sum
$\sum_{s=0}^{\min(k, m)} \binom{m}{s}$. -/
theorem skewedKTree_leafCount {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    (skewedKTree π k).leafCount = ∑ s ∈ Finset.range (min k m + 1), m.choose s := by
  rw [skewedKTree_eq_list, skewedKTreeList_leafCount, List.length_map, List.length_finRange,
    sum_choose_range_min_eq]

/-- Equivalent form of `skewedKTree_leafCount` summed over `Finset.range (k + 1)`. -/
theorem skewedKTree_leafCount_eq_sum_range {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    (skewedKTree π k).leafCount = ∑ s ∈ Finset.range (k + 1), m.choose s := by
  rw [skewedKTree_leafCount, sum_choose_range_min_eq]

/-- Exact node count `|𝒯^{π, k}| = 2 (∑_{s=0}^{min(k, m)} m.choose s) - 1` of `skewedKTree π k`. -/
theorem skewedKTree_size {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    (skewedKTree π k).size = 2 * (∑ s ∈ Finset.range (min k m + 1), m.choose s) - 1 := by
  rw [(skewedKTree π k).size_eq_two_mul_leafCount_sub_one, skewedKTree_leafCount]

private lemma pow_succ_add_pow_le (a r : ℕ) :
    a ^ (r + 1) + a ^ r ≤ (a + 1) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc a ^ (r + 2) + a ^ (r + 1) = (a ^ (r + 1) + a ^ r) * a := by ring
      _ ≤ (a ^ (r + 1) + a ^ r) * (a + 1) := Nat.mul_le_mul_left _ (Nat.le_succ a)
      _ ≤ (a + 1) ^ (r + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + 1) ^ (r + 2) := by ring

private lemma sum_choose_le_succ_pow (m k : ℕ) :
    ∑ s ∈ Finset.range (k + 1), m.choose s ≤ (m + 1) ^ k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ r => simp [Finset.sum_range_succ']
  | succ m ih =>
    cases k with
    | zero => simp
    | succ r =>
      have hsplit : ∑ s ∈ Finset.range (r + 2), (m + 1).choose s =
          (∑ s ∈ Finset.range (r + 2), m.choose s) + ∑ s ∈ Finset.range (r + 1), m.choose s := by
        conv_lhs => rw [Finset.sum_range_succ']
        rw [Nat.choose_zero_right, Finset.sum_congr rfl fun s _ ↦ Nat.choose_succ_succ m s,
          Finset.sum_add_distrib]
        conv_rhs => arg 1; rw [Finset.sum_range_succ']
        rw [Nat.choose_zero_right]; ring
      rw [hsplit]
      exact (Nat.add_le_add (ih (r + 1)) (ih r)).trans (pow_succ_add_pow_le (m + 1) r)

/-- Polynomial size bound `|𝒯^{π, k}| ≤ 2 (m + 1)^k` (`n^{O(k)}`) for `skewedKTree π k`. -/
theorem skewedKTree_size_le {m : ℕ} {n : Type*} (π : Fin m ≃ n) (k : ℕ) :
    (skewedKTree π k).size ≤ 2 * (m + 1) ^ k := by
  have hleaf := sum_choose_le_succ_pow m k
  rw [← skewedKTree_leafCount_eq_sum_range π k] at hleaf
  rw [(skewedKTree π k).size_eq_two_mul_leafCount_sub_one]; omega

private lemma oneVars_branch_false {n : Type*} [DecidableEq n] (j : n) (T₀ T₁ : BBTree n)
    (w : List Bool) : (BBTree.branch j T₀ T₁).oneVars (false :: w) = T₀.oneVars w := by
  ext x; simp

private lemma oneVars_branch_true {n : Type*} [DecidableEq n] (j : n) (T₀ T₁ : BBTree n)
    (w : List Bool) : (BBTree.branch j T₀ T₁).oneVars (true :: w) = insert j (T₁.oneVars w) := by
  ext x; simp

private lemma zeroVars_branch_false {n : Type*} [DecidableEq n] (j : n) (T₀ T₁ : BBTree n)
    (w : List Bool) : (BBTree.branch j T₀ T₁).zeroVars (false :: w) = insert j (T₀.zeroVars w) := by
  ext x; simp

private lemma zeroVars_branch_true {n : Type*} [DecidableEq n] (j : n) (T₀ T₁ : BBTree n)
    (w : List Bool) : (BBTree.branch j T₀ T₁).zeroVars (true :: w) = T₁.zeroVars w := by
  ext x; simp

private lemma oneVars_leaf {n : Type*} [DecidableEq n] (v : List Bool) :
    (BBTree.leaf : BBTree n).oneVars v = ∅ := by
  ext x; simp

private lemma oneVars_nil {n : Type*} [DecidableEq n] (T : BBTree n) :
    T.oneVars [] = ∅ := by
  ext x; simp

private lemma notMem_oneVars_of_isSimpleWith {n : Type*} [DecidableEq n] {S : Set n} {T : BBTree n}
    (hT : T.IsSimpleWith S) {v : List Bool} {j : n} (hj : j ∈ S) : j ∉ T.oneVars v := by
  induction T generalizing S v with
  | leaf => simp [oneVars_leaf]
  | branch i T₀ T₁ ih₀ ih₁ =>
    rcases hT with ⟨hiS, h₀, h₁⟩
    rcases v with _ | ⟨b, w⟩
    · simp [oneVars_nil]
    · cases b
      · rw [oneVars_branch_false]; exact ih₀ h₀ (Set.mem_insert_of_mem i hj)
      · rw [oneVars_branch_true, Finset.mem_insert, not_or]
        exact ⟨fun hji ↦ hiS (hji ▸ hj), ih₁ h₁ (Set.mem_insert_of_mem i hj)⟩

private lemma injOn_leaves_oneVars_of_isSimpleWith {n : Type*} [DecidableEq n] {S : Set n}
    {T : BBTree n} (hT : T.IsSimpleWith S) :
    ∀ ⦃v₁ : List Bool⦄, v₁ ∈ T.leaves → ∀ ⦃v₂ : List Bool⦄, v₂ ∈ T.leaves →
      T.oneVars v₁ = T.oneVars v₂ → v₁ = v₂ := by
  induction T generalizing S with
  | leaf =>
    intro v₁ hv₁ v₂ hv₂ _
    simp only [BBTree.leaves_leaf, List.mem_singleton] at hv₁ hv₂
    rw [hv₁, hv₂]
  | branch j T₀ T₁ ih₀ ih₁ =>
    rcases hT with ⟨_, h₀, h₁⟩
    intro v₁ hv₁ v₂ hv₂ heq
    simp only [BBTree.leaves_branch, List.mem_append, List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨w₁, hw₁, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;>
      rcases hv₂ with ⟨w₂, hw₂, rfl⟩ | ⟨w₂, hw₂, rfl⟩
    · rw [oneVars_branch_false, oneVars_branch_false] at heq
      exact congrArg (false :: ·) (ih₀ h₀ hw₁ hw₂ heq)
    · rw [oneVars_branch_false, oneVars_branch_true] at heq
      exact False.elim (notMem_oneVars_of_isSimpleWith h₀ (Set.mem_insert j S)
        (heq.symm ▸ Finset.mem_insert_self j _))
    · rw [oneVars_branch_true, oneVars_branch_false] at heq
      exact False.elim (notMem_oneVars_of_isSimpleWith h₀ (Set.mem_insert j S)
        (heq ▸ Finset.mem_insert_self j _))
    · rw [oneVars_branch_true, oneVars_branch_true] at heq
      have hj₁ : j ∉ T₁.oneVars w₁ := notMem_oneVars_of_isSimpleWith h₁ (Set.mem_insert j S)
      have hj₂ : j ∉ T₁.oneVars w₂ := notMem_oneVars_of_isSimpleWith h₁ (Set.mem_insert j S)
      have heq' : T₁.oneVars w₁ = T₁.oneVars w₂ := by
        rw [← Finset.erase_insert hj₁, heq, Finset.erase_insert hj₂]
      exact congrArg (true :: ·) (ih₁ h₁ hw₁ hw₂ heq')

/-- In any simple branch-and-bound tree, distinct leaves fix distinct subsets of variables to `1`.
-/
theorem BBTree.IsSimple.injOn_leaves_oneVars {n : Type*} [DecidableEq n] {T : BBTree n}
    (hT : T.IsSimple) ⦃v₁ v₂ : List Bool⦄ (hv₁ : v₁ ∈ T.leaves) (hv₂ : v₂ ∈ T.leaves)
    (heq : T.oneVars v₁ = T.oneVars v₂) : v₁ = v₂ :=
  injOn_leaves_oneVars_of_isSimpleWith hT hv₁ hv₂ heq

private lemma skewedKTreeList_oneVars_subset {n : Type*} [DecidableEq n] (ord : List n) (k : ℕ)
    (v : List Bool) : (skewedKTreeList ord k).oneVars v ⊆ ord.toFinset := by
  induction ord generalizing k v with
  | nil => cases k <;> simp [skewedKTreeList, oneVars_leaf]
  | cons i rest ih =>
    cases k with
    | zero => simp [skewedKTreeList, oneVars_leaf]
    | succ r =>
      rcases v with _ | ⟨b, w⟩
      · simp [skewedKTreeList, oneVars_nil]
      · cases b
        · simpa [skewedKTreeList, oneVars_branch_false] using
            (ih (r + 1) w).trans (Finset.subset_insert i _)
        · simpa [skewedKTreeList, oneVars_branch_true] using Finset.insert_subset_insert i (ih r w)

private lemma skewedKTreeList_exists_leaf_oneVars {n : Type*} [DecidableEq n] {ord : List n}
    (hnd : ord.Nodup) {k : ℕ} {J : Finset n} (hJsub : J ⊆ ord.toFinset) (hJcard : J.card ≤ k) :
    ∃ v ∈ (skewedKTreeList ord k).leaves, (skewedKTreeList ord k).oneVars v = J := by
  induction ord generalizing k J with
  | nil =>
    obtain rfl : J = ∅ := Finset.subset_empty.mp (by simpa using hJsub)
    cases k <;> exact ⟨[], by simp [skewedKTreeList], by simp [skewedKTreeList, oneVars_leaf]⟩
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero =>
      obtain rfl : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJcard)
      exact ⟨[], by simp [skewedKTreeList], by simp [skewedKTreeList, oneVars_leaf]⟩
    | succ r =>
      by_cases hi : i ∈ J
      · have hsub' : J.erase i ⊆ rest.toFinset := fun x hx ↦ by
          have hx' := hJsub (Finset.mem_of_mem_erase hx)
          simp only [List.toFinset_cons, Finset.mem_insert] at hx'
          exact hx'.resolve_left (Finset.ne_of_mem_erase hx)
        have hcard' : (J.erase i).card ≤ r := by rw [Finset.card_erase_of_mem hi]; omega
        obtain ⟨w, hw, hJw⟩ := ih hnd.2 hsub' hcard'
        refine ⟨true :: w, by simp [skewedKTreeList, hw], ?_⟩
        rw [skewedKTreeList, oneVars_branch_true, hJw, Finset.insert_erase hi]
      · have hsub' : J ⊆ rest.toFinset := fun x hx ↦ by
          have hx' := hJsub hx
          simp only [List.toFinset_cons, Finset.mem_insert] at hx'
          exact hx'.resolve_left fun hxi ↦ hi (hxi ▸ hx)
        obtain ⟨w, hw, hJw⟩ := ih hnd.2 hsub' hJcard
        exact ⟨false :: w, by simp [skewedKTreeList, hw],
          by rw [skewedKTreeList, oneVars_branch_false, hJw]⟩

/-- For every subset `J` of at most `k` variables, `skewedKTree π k` has a unique leaf `v` whose
set of variables fixed to `1` equals `J`. -/
theorem skewedKTree_existsUnique_leaf_oneVars {m : ℕ} {n : Type*} [DecidableEq n]
    (π : Fin m ≃ n) (k : ℕ) {J : Finset n} (hJ : J.card ≤ k) :
    ∃! v, v ∈ (skewedKTree π k).leaves ∧ (skewedKTree π k).oneVars v = J := by
  have hsub : J ⊆ ((List.finRange m).map π).toFinset := fun x _ ↦
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨π.symm x, List.mem_finRange _, π.apply_symm_apply x⟩)
  obtain ⟨v, hv, hJv⟩ := skewedKTreeList_exists_leaf_oneVars
    ((List.nodup_finRange m).map π.injective) hsub hJ
  rw [← skewedKTree_eq_list] at hv hJv
  exact ⟨v, ⟨hv, hJv⟩, fun w ⟨hw, hJw⟩ ↦
    (skewedKTree_isSimple π k).injOn_leaves_oneVars hw hv (hJw.trans hJv.symm)⟩

private lemma skewedKTreeList_leaf_dichotomy {n : Type*} [DecidableEq n] {ord : List n}
    (hnd : ord.Nodup) (k : ℕ) {v : List Bool} (hv : v ∈ (skewedKTreeList ord k).leaves) :
    ((skewedKTreeList ord k).oneVars v).card = k ∨
      ord.toFinset ⊆ (skewedKTreeList ord k).zeroVars v ∪ (skewedKTreeList ord k).oneVars v := by
  induction ord generalizing k v with
  | nil => exact Or.inr (by simp)
  | cons i rest ih =>
    rw [List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [skewedKTreeList, BBTree.leaves_leaf, List.mem_singleton] at hv
      subst hv; exact Or.inl (by simp [skewedKTreeList, oneVars_leaf])
    | succ r =>
      simp only [skewedKTreeList, BBTree.leaves_branch, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rcases ih hnd.2 (r + 1) hw with hcard | hcov
        · exact Or.inl (by simpa [skewedKTreeList, oneVars_branch_false] using hcard)
        · refine Or.inr ?_
          rw [List.toFinset_cons, skewedKTreeList, zeroVars_branch_false, oneVars_branch_false,
            Finset.insert_union]
          exact Finset.insert_subset_insert i hcov
      · rcases ih hnd.2 r hw with hcard | hcov
        · have hi_not : i ∉ (skewedKTreeList rest r).oneVars w := fun hi ↦
            hnd.1 (List.mem_toFinset.mp (skewedKTreeList_oneVars_subset rest r w hi))
          refine Or.inl ?_
          rw [skewedKTreeList, oneVars_branch_true, Finset.card_insert_of_notMem hi_not, hcard]
        · refine Or.inr ?_
          rw [List.toFinset_cons, skewedKTreeList, zeroVars_branch_true, oneVars_branch_true,
            Finset.union_insert]
          exact Finset.insert_subset_insert i hcov

/-- Every leaf `v` of `skewedKTree π k` either fixes `k` variables to `1` or fixes all variables in
`n` to `0` or `1`. -/
theorem skewedKTree_leaf_card_oneVars_or_univ {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (π : Fin m ≃ n) (k : ℕ) {v : List Bool} (hv : v ∈ (skewedKTree π k).leaves) :
    ((skewedKTree π k).oneVars v).card = k ∨
      (skewedKTree π k).zeroVars v ∪ (skewedKTree π k).oneVars v = Finset.univ := by
  rw [skewedKTree_eq_list] at hv ⊢
  rcases skewedKTreeList_leaf_dichotomy ((List.nodup_finRange m).map π.injective) k hv with
    hcard | hcov
  · exact Or.inl hcard
  · refine Or.inr (Finset.eq_univ_of_forall fun x ↦ hcov ?_)
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨π.symm x, List.mem_finRange _, π.apply_symm_apply x⟩)

/-! ### Remarks on $k$-Ones Faces and the Skewed $k$-Tree Relaxation Hierarchy -/

private lemma integerHull_inter_coord_zero_eq {n : Type*} {Q : Set (n → ℝ)} (hQ : Q ⊆ unitCube n)
    (hQint : Q = integerHull Q) (j : n) :
    Q ∩ {x | x j = 0} = integerHull (Q ∩ {x | x j = 0}) := by
  have hcomm : convexHull ℝ (Q ∩ intPoints n) ∩ {x | x j = 0} =
      convexHull ℝ ((Q ∩ intPoints n) ∩ {x | x j = 0}) := by
    simpa using (BBTree.branch j .leaf .leaf).atom_convexHull_eq
      (Set.inter_subset_left.trans hQ) [false]
  calc Q ∩ {x | x j = 0}
      = convexHull ℝ (Q ∩ intPoints n) ∩ {x | x j = 0} := by rw [← integerHull_def, ← hQint]
    _ = convexHull ℝ ((Q ∩ {x | x j = 0}) ∩ intPoints n) := by
          rw [hcomm, Set.inter_right_comm]
    _ = integerHull (Q ∩ {x | x j = 0}) := rfl

private lemma card_oneVars_le_of_faces_integral {n : Type*} [DecidableEq n] {forbidden : Set n}
    {T : BBTree n} (hT : T.IsSimpleWith forbidden) {P : Set (n → ℝ)} (hP : P ⊆ unitCube n)
    {k : ℕ} (hFace : ∀ S : Finset n, (∀ i ∈ S, i ∉ forbidden) → S.card = k →
      P ∩ {x | ∀ i ∈ S, x i = 1} = integerHull (P ∩ {x | ∀ i ∈ S, x i = 1}))
    (hBranch : ∀ v ∈ T.nodes, v ∉ T.leaves ↔
      (T.atom P v).Nonempty ∧ T.atom P v ≠ integerHull (T.atom P v)) :
    ∀ v ∈ T.leaves, (T.oneVars v).card ≤ k := by
  induction T generalizing forbidden P k with
  | leaf =>
    intro v hv; simp only [BBTree.leaves_leaf, List.mem_singleton] at hv
    subst hv; simp [oneVars_leaf]
  | branch j T₀ T₁ ih₀ ih₁ =>
    rcases hT with ⟨hj_not_forb, hT₀, hT₁⟩
    have hk_ne : k ≠ 0 := fun hk0 ↦ by
      subst hk0
      have hPint : P = integerHull P := by simpa using hFace ∅ (by simp) rfl
      have hroot := (hBranch [] (BBTree.nil_mem_nodes _)).mp (by simp)
      exact hroot.2 (by simpa using hPint)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
    intro v hv
    simp only [BBTree.leaves_branch, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [oneVars_branch_false]
      let P₀ : Set (n → ℝ) := P ∩ {x | x j = 0}
      refine ih₀ hT₀ (P := P₀) (Set.inter_subset_left.trans hP) (fun S hS hScard ↦ ?_)
        (fun u hu ↦ ?_) w hw
      · have hQ := hFace S (fun i hi ↦ fun hf ↦ hS i hi (Set.mem_insert_of_mem j hf)) hScard
        have heq : P₀ ∩ {x | ∀ i ∈ S, x i = 1} =
            (P ∩ {x | ∀ i ∈ S, x i = 1}) ∩ {x | x j = 0} := by ext x; simp [P₀, and_right_comm]
        rw [heq]
        exact integerHull_inter_coord_zero_eq (Set.inter_subset_left.trans hP) hQ j
      · simpa [P₀] using hBranch (false :: u) (by simp [hu])
    · rw [oneVars_branch_true]
      have hjw : j ∉ T₁.oneVars w := notMem_oneVars_of_isSimpleWith hT₁ (Set.mem_insert j _)
      rw [Finset.card_insert_of_notMem hjw]
      let P₁ : Set (n → ℝ) := P ∩ {x | x j = 1}
      refine Nat.add_le_add_right
        (ih₁ hT₁ (P := P₁) (Set.inter_subset_left.trans hP) (fun S hS hScard ↦ ?_)
          (fun u hu ↦ ?_) w hw) 1
      · have hjS : j ∉ S := fun hjS ↦ hS j hjS (Set.mem_insert j forbidden)
        have hforb' : ∀ i ∈ insert j S, i ∉ forbidden := fun i hi ↦
          (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hj_not_forb)
            (fun hiS hf ↦ hS i hiS (Set.mem_insert_of_mem j hf))
        have hQ := hFace (insert j S) hforb' (by rw [Finset.card_insert_of_notMem hjS, hScard])
        have heq : P₁ ∩ {x | ∀ i ∈ S, x i = 1} =
            P ∩ {x | ∀ i ∈ insert j S, x i = 1} := by ext x; simp [P₁, and_assoc]
        rwa [heq]
      · simpa [P₁] using hBranch (true :: u) (by simp [hu])

/-- If every face of `P ⊆ unitCube n` obtained by fixing `k` variables to `1` equals its integer
hull (including the empty case `∅ = integerHull ∅`), then **any** simple branch-and-bound tree `T`
that branches at a node iff its atom is nonempty and non-integral achieves
`T.hull P = integerHull P` with at most `∑_{s=0}^k |n|.choose s` leaves and size at most
`2 (|n| + 1)^k`. -/
theorem hull_eq_integerHull_and_size_le_of_k_ones_faces {n : Type*} [Fintype n]
    {P : Set (n → ℝ)} (hP : P ⊆ unitCube n) {k : ℕ}
    (hFace : ∀ S : Finset n, S.card = k →
      P ∩ {x | ∀ i ∈ S, x i = 1} = integerHull (P ∩ {x | ∀ i ∈ S, x i = 1}))
    {T : BBTree n} (hSimple : T.IsSimple)
    (hBranch : ∀ v ∈ T.nodes, v ∉ T.leaves ↔
      (T.atom P v).Nonempty ∧ T.atom P v ≠ integerHull (T.atom P v)) :
    T.hull P = integerHull P ∧
      T.leafCount ≤ ∑ s ∈ Finset.range (k + 1), (Fintype.card n).choose s ∧
      T.size ≤ 2 * (Fintype.card n + 1) ^ k := by
  classical
  have hhull : T.hull P = integerHull P := by
    refine T.hull_eq_integerHull_of_leaves hP fun v hv ↦ ?_
    have hnot : ¬ ((T.atom P v).Nonempty ∧ T.atom P v ≠ integerHull (T.atom P v)) :=
      fun h ↦ (hBranch v (T.leaves_subset_nodes hv)).mpr h hv
    by_cases hne : (T.atom P v).Nonempty
    · have hint : T.atom P v = integerHull (T.atom P v) := not_ne_iff.mp fun h ↦ hnot ⟨hne, h⟩
      rw [hint]; exact integerHull_mono (T.atom_subset P v)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.empty_subset _
  have hcard_le : ∀ v ∈ T.leaves, (T.oneVars v).card ≤ k :=
    card_oneVars_le_of_faces_integral hSimple hP (fun S _ hS ↦ hFace S hS) hBranch
  have hleaf_le : T.leafCount ≤ ∑ s ∈ Finset.range (k + 1), (Fintype.card n).choose s := by
    have hinj : Set.InjOn T.oneVars (T.leaves.toFinset : Set (List Bool)) :=
      fun v₁ hv₁ v₂ hv₂ heq ↦
        hSimple.injOn_leaves_oneVars (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂) heq
    have hsub : T.leaves.toFinset.image T.oneVars ⊆
        Finset.univ.filter (fun S : Finset n ↦ S.card ≤ k) := fun S hS ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_le v (List.mem_toFinset.mp hv)⟩
    have hfilter_card : (Finset.univ.filter (fun S : Finset n ↦ S.card ≤ k)).card =
        ∑ s ∈ Finset.range (min k (Fintype.card n) + 1), (Fintype.card n).choose s := by
      have hbi : Finset.univ.filter (fun S : Finset n ↦ S.card ≤ k) =
          (Finset.range (min k (Fintype.card n) + 1)).biUnion
            (fun s ↦ (Finset.univ : Finset n).powersetCard s) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
        exact ⟨fun h ↦ ⟨S.card, by have := S.card_le_univ; omega, rfl⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
      rw [hbi, Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun s _ ↦ by rw [Finset.card_powersetCard, Finset.card_univ]
      · intro s₁ _ s₂ _ hne; exact Finset.disjoint_left.mpr fun S h1 h2 ↦ hne
          ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
    calc T.leafCount = T.leaves.length := T.length_leaves.symm
      _ = T.leaves.toFinset.card := (List.toFinset_card_of_nodup T.leaves_nodup).symm
      _ = (T.leaves.toFinset.image T.oneVars).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ.filter (fun S : Finset n ↦ S.card ≤ k)).card := Finset.card_le_card hsub
      _ = ∑ s ∈ Finset.range (k + 1), (Fintype.card n).choose s := by
            rw [hfilter_card, sum_choose_range_min_eq]
  have hsize_le : T.size ≤ 2 * (Fintype.card n + 1) ^ k := by
    have hpow := hleaf_le.trans (sum_choose_le_succ_pow (Fintype.card n) k)
    rw [T.size_eq_two_mul_leafCount_sub_one]; omega
  exact ⟨hhull, hleaf_le, hsize_le⟩

private lemma skewedKTreeList_hull_antitone {n : Type*} (ord : List n) {k k' : ℕ} (hle : k ≤ k')
    (P : Set (n → ℝ)) : (skewedKTreeList ord k').hull P ⊆ (skewedKTreeList ord k).hull P := by
  induction ord generalizing k k' P with
  | nil =>
    have h1 : skewedKTreeList ([] : List n) k' = .leaf := by cases k' <;> rfl
    have h2 : skewedKTreeList ([] : List n) k = .leaf := by cases k <;> rfl
    rw [h1, h2]
  | cons i rest ih =>
    cases k with
    | zero =>
      simpa [skewedKTreeList] using (skewedKTreeList (i :: rest) k').hull_subset_convexHull P
    | succ r =>
      obtain ⟨r', rfl⟩ : ∃ r', k' = r' + 1 := ⟨k' - 1, by omega⟩
      have hr : r ≤ r' := by omega
      simp only [skewedKTreeList, BBTree.hull_branch]
      exact convexHull_mono (Set.union_subset_union
        (ih (Nat.add_le_add_right hr 1) (P ∩ {x | x i = 0}))
        (ih hr (P ∩ {x | x i = 1})))

/-- Skewed $k$-tree relaxation hierarchy: for `k ≤ k'`, `(skewedKTree π k').hull P` is contained in
`(skewedKTree π k).hull P`. -/
theorem skewedKTree_hull_antitone {m : ℕ} {n : Type*} (π : Fin m ≃ n) {k k' : ℕ} (hle : k ≤ k')
    (P : Set (n → ℝ)) : (skewedKTree π k').hull P ⊆ (skewedKTree π k).hull P := by
  rw [skewedKTree_eq_list, skewedKTree_eq_list]
  exact skewedKTreeList_hull_antitone _ hle P

private lemma atom_subset_integerHull_of_zeroVars_union_oneVars_eq_univ {n : Type*} [Fintype n]
    [DecidableEq n] (T : BBTree n) {P : Set (n → ℝ)} {v : List Bool}
    (huniv : T.zeroVars v ∪ T.oneVars v = Finset.univ) :
    T.atom P v ⊆ integerHull P := fun x ⟨hxP, hxc⟩ ↦ by
  refine inter_intPoints_subset_integerHull P ⟨hxP, zeroOnePoints_subset_intPoints n fun j ↦ ?_⟩
  have hj : j ∈ T.zeroVars v ∪ T.oneVars v := huniv ▸ Finset.mem_univ j
  rcases Finset.mem_union.mp hj with hj0 | hj1
  · exact Or.inl (by simpa using hxc (j, false) (T.mem_zeroVars_iff.mp hj0))
  · exact Or.inr (by simpa using hxc (j, true) (T.mem_oneVars_iff.mp hj1))

/-- At level `k = m`, `skewedKTree π m` recovers the exact integer hull `integerHull P` for any
`P ⊆ unitCube n`. -/
theorem skewedKTree_self_hull_eq_integerHull {m : ℕ} {n : Type*} (π : Fin m ≃ n)
    {P : Set (n → ℝ)} (hP : P ⊆ unitCube n) : (skewedKTree π m).hull P = integerHull P := by
  classical
  let _ : Fintype n := Fintype.ofEquiv (Fin m) π
  refine (skewedKTree π m).hull_eq_integerHull_of_leaves hP fun v hv ↦ ?_
  rcases skewedKTree_leaf_card_oneVars_or_univ π m hv with hcard | huniv
  · have hm : Fintype.card n = m := by simpa using Fintype.card_congr π.symm
    have h1univ : (skewedKTree π m).oneVars v = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard.trans hm.symm)
    exact atom_subset_integerHull_of_zeroVars_union_oneVars_eq_univ _ (by simp [h1univ])
  · exact atom_subset_integerHull_of_zeroVars_union_oneVars_eq_univ _ huniv

/-! ### Section 3.1: Uniform Knapsack with Small Capacity -/

/-- If `∑ i, x i ≤ k - ε` (`0 < ε`) holds on `P ⊆ unitCube n`, then the skewed $k$-tree
`skewedKTree π k` recovers the exact integer hull `(skewedKTree π k).hull P = integerHull P`. -/
theorem skewedKTree_hull_eq_integerHull_of_sum_le {m : ℕ} {n : Type*} [Fintype n] (π : Fin m ≃ n)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) {P : Set (n → ℝ)} (hP : P ⊆ unitCube n)
    (hsum : ∀ x ∈ P, ∑ i : n, x i ≤ (k : ℝ) - ε) :
    (skewedKTree π k).hull P = integerHull P := by
  classical
  refine (skewedKTree π k).hull_eq_integerHull_of_leaves hP fun v hv ↦ ?_
  rcases skewedKTree_leaf_card_oneVars_or_univ π k hv with hcard | huniv
  · intro x ⟨hxP, hxc⟩
    have hx_nn : ∀ i : n, 0 ≤ x i := fun i ↦ (mem_unitCube_iff.mp (hP hxP) i).1
    have hsub_sum : (k : ℝ) ≤ ∑ i : n, x i := by
      calc (k : ℝ) = ∑ j ∈ (skewedKTree π k).oneVars v, (1 : ℝ) := by simp [hcard]
        _ = ∑ j ∈ (skewedKTree π k).oneVars v, x j := Finset.sum_congr rfl fun j hj ↦ by
              have h1 : x j = 1 :=
                by simpa using hxc (j, true) ((skewedKTree π k).mem_oneVars_iff.mp hj)
              exact h1.symm
        _ ≤ ∑ i : n, x i := Finset.sum_le_univ_sum_of_nonneg hx_nn
    linarith [hsum x hxP]
  · exact atom_subset_integerHull_of_zeroVars_union_oneVars_eq_univ _ huniv

private lemma rltProd_eq_sum {V : Type*} [DecidableEq V] (g : Finset V → ℝ)
    (U₁ U₂ : Finset V) :
    rltProd g U₁ U₂ = ∑ T ∈ U₂.powerset, (-1 : ℝ) ^ T.card * g (U₁ ∪ T) := rfl

private lemma rowShift_apply_eq {n : Type*} [Fintype n] [DecidableEq n] (a : n → ℝ) (β : ℝ)
    (y : Finset n → ℝ) (S : Finset n) :
    rowShift a β y S = (∑ r : n, a r * y (insert r S)) - β * y S := rfl

private lemma rltProd_deg_one {V : Type*} [DecidableEq V] {g : Finset V → ℝ}
    (hg : ∀ I : Finset V, 2 ≤ I.card → g I = 0) :
    (∀ U₁ U₂ : Finset V, 2 ≤ U₁.card → rltProd g U₁ U₂ = 0) ∧
    (∀ (w : V) (U₂ : Finset V), w ∉ U₂ → rltProd g {w} U₂ = g {w}) ∧
    (∀ U₂ : Finset V, rltProd g ∅ U₂ = g ∅ - ∑ w ∈ U₂, g {w}) := by
  have h2 (U₁ U₂ : Finset V) (hU₁ : 2 ≤ U₁.card) : rltProd g U₁ U₂ = 0 := by
    rw [rltProd_eq_sum]
    exact Finset.sum_eq_zero fun T _ ↦ by
      rw [hg _ (hU₁.trans (Finset.card_le_card Finset.subset_union_left)), mul_zero]
  have h1 (w : V) (U₂ : Finset V) (hwU₂ : w ∉ U₂) : rltProd g {w} U₂ = g {w} := by
    rw [rltProd_eq_sum, Finset.sum_eq_single ∅] <;> [simp; skip; simp]
    intro T hT hT0
    have hwT : w ∉ T := Finset.notMem_mono (Finset.mem_powerset.mp hT) hwU₂
    have hT1 : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
    rw [Finset.singleton_union, hg (insert w T) (by rw [Finset.card_insert_of_notMem hwT]; omega),
      mul_zero]
  refine ⟨h2, h1, fun U₂ ↦ ?_⟩
  induction U₂ using Finset.induction_on with
  | empty => simp [rltProd_eq_sum]
  | insert u W huW ih =>
    rw [rltProd_eq_sum, Finset.sum_powerset_insert huW, Finset.sum_insert huW]
    have hr0 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ T.card * g (∅ ∪ T)) = rltProd g ∅ W := rfl
    have hr1 : (∑ T ∈ W.powerset, (-1 : ℝ) ^ (insert u T).card * g (∅ ∪ insert u T)) =
        -rltProd g {u} W := by
      rw [rltProd_eq_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [Finset.card_insert_of_notMem (Finset.notMem_mono (Finset.mem_powerset.mp hT) huW),
        pow_succ, Finset.empty_union, Finset.singleton_union]; ring
    rw [hr0, ih, hr1, h1 u W huW]; ring

private lemma const_mem_sheraliAdams_of_uniform_rows {r n t : ℕ} {c β : Fin r → ℝ} {α : ℝ}
    (hα_nn : 0 ≤ α) (hα_box : ((t : ℝ) + 1) * α ≤ 1)
    (hβ_le : ∀ ℓ : Fin r, β ℓ ≤ c ℓ)
    (hrow : ∀ ℓ : Fin r, (t : ℝ) * ((c ℓ - β ℓ) * α) ≤ (n : ℝ) * c ℓ * α - β ℓ) :
    (fun _ : Fin n ↦ α) ∈ sheraliAdams t (Matrix.of fun ℓ (_ : Fin n) ↦ c ℓ) β := by
  let y : Finset (Fin n) → ℝ := fun I ↦ if I = ∅ then 1 else if I.card = 1 then α else 0
  have hy_empty : y ∅ = 1 := by simp [y]
  have hy_sing (w : Fin n) : y {w} = α := by simp [y]
  have hy_ge2 (I : Finset (Fin n)) (hI : 2 ≤ I.card) : y I = 0 := by
    dsimp [y]; rw [ite_eq_right_iff.mpr (by rintro rfl; simp at hI),
      ite_eq_right_iff.mpr (by omega)]
  obtain ⟨hy_r2, hy_r1, hy_r0⟩ := rltProd_deg_one hy_ge2
  refine ⟨y, ⟨hy_empty, fun U₁ U₂ hd hc ↦ ?_, fun ℓ U₁ U₂ hd hc ↦ ?_⟩, fun w ↦ (hy_sing w).symm⟩
  · rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c
        rw [hy_r0 U₂, hy_empty]
        have hsum_eq : ∑ w ∈ U₂, y {w} = (U₂.card : ℝ) * α := by simp [hy_sing]
        have hcard_le : (U₂.card : ℝ) ≤ (t : ℝ) + 1 :=
          by exact_mod_cast (by simpa using hc : U₂.card ≤ t + 1)
        linarith [mul_le_mul_of_nonneg_right hcard_le hα_nn]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hy_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hy_sing]
        exact hα_nn
    · exact (hy_r2 U₁ U₂ hge).ge
  · let A : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun ℓ _ ↦ c ℓ
    let g := rowShift (A ℓ) (β ℓ) y
    have hg_ge2 (I : Finset (Fin n)) (hI : 2 ≤ I.card) : g I = 0 := by
      simp only [g, rowShift_apply_eq, A, Matrix.of_apply, hy_ge2 I hI, mul_zero, sub_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by
        rw [hy_ge2 _ (hI.trans (Finset.card_le_card (Finset.subset_insert j I))), mul_zero]
    have hg_sing (w : Fin n) : g {w} = (c ℓ - β ℓ) * α := by
      simp only [g, rowShift_apply_eq, A, Matrix.of_apply, hy_sing]
      have hsum : ∑ j : Fin n, c ℓ * y (insert j {w}) = c ℓ * α := by
        rw [Finset.sum_eq_single w]
        · rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self w), hy_sing]
        · intro j _ hjw; rw [hy_ge2 _ (by rw [Finset.card_pair hjw]), mul_zero]
        · simp
      rw [hsum]; ring
    have hg_empty : g ∅ = (n : ℝ) * c ℓ * α - β ℓ := by
      simp only [g, rowShift_apply_eq, A, Matrix.of_apply, Finset.insert_empty, hy_sing, hy_empty,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    obtain ⟨hg_r2, hg_r1, hg_r0⟩ := rltProd_deg_one hg_ge2
    change 0 ≤ rltProd g U₁ U₂
    have hdiff_nn : 0 ≤ (c ℓ - β ℓ) * α := mul_nonneg (sub_nonneg.mpr (hβ_le ℓ)) hα_nn
    rcases lt_or_ge U₁.card 2 with hlt | hge
    · interval_cases hU₁c : U₁.card
      · obtain rfl := Finset.card_eq_zero.mp hU₁c
        rw [hg_r0 U₂, hg_empty]
        have hsum_eq : ∑ w ∈ U₂, g {w} = (U₂.card : ℝ) * ((c ℓ - β ℓ) * α) := by simp [hg_sing]
        have hcard_le : (U₂.card : ℝ) ≤ (t : ℝ) :=
          by exact_mod_cast (by simpa using hc : U₂.card ≤ t)
        linarith [mul_le_mul_of_nonneg_right hcard_le hdiff_nn, hrow ℓ]
      · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hU₁c
        rw [hg_r1 w U₂ (Finset.disjoint_left.mp hd (Finset.mem_singleton_self w)), hg_sing]
        exact hdiff_nn
    · exact (hg_r2 U₁ U₂ hge).ge

private lemma sum_binary_eq_nat {n : Type*} [Fintype n] {z : n → ℝ} (hz : z ∈ zeroOnePoints n) :
    ∃ k : ℕ, ∑ i : n, z i = (k : ℝ) := by
  classical
  let S1 : Finset n := Finset.univ.filter fun i : n ↦ z i = 1
  refine ⟨S1.card, ?_⟩
  rw [← Finset.sum_subset S1.subset_univ]
  · simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    dsimp only [S1] at hi; exact (Finset.mem_filter.mp hi).2
  · intro i _ hi; dsimp only [S1] at hi
    exact (hz i).resolve_right fun h1 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)

/-- For every dimension `n ≥ 1` and every integer `q ≥ 3`, there exists a cube-bounded polytope
`P = cubePolytope A b ⊆ [0, 1]^n` on which `∑ i, x i ≤ 2 - 2 / q` is valid, yet
`sheraliAdams (n * (q - 2) / (q - 1)) A b ≠ integerHull (cubePolytope A b)`. -/
theorem exists_knapsack_sheraliAdams_ne_integerHull {n q : ℕ} (hn : 1 ≤ n) (hq : 3 ≤ q) :
    ∃ (r : ℕ) (A : Matrix (Fin r) (Fin n) ℝ) (b : Fin r → ℝ),
      (∀ x ∈ cubePolytope A b, ∑ i : Fin n, x i ≤ 2 - 2 / (q : ℝ)) ∧
        sheraliAdams (n * (q - 2) / (q - 1)) A b ≠ integerHull (cubePolytope A b) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have h2div_le : 2 / (q : ℝ) ≤ 2 / 3 := by
    rw [div_le_div_iff₀ hq_pos (by norm_num)]; exact_mod_cast (by omega : 6 ≤ 2 * q)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -1
    let b : Fin 1 → ℝ := fun _ ↦ -(1 / 2 : ℝ)
    have ht0 : 1 * (q - 2) / (q - 1) = 0 := Nat.div_eq_of_lt (by omega)
    refine ⟨1, A, b, fun x ⟨_, hAx⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have h0 := hAx 0
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one] at h0 ⊢
      linarith
    · rw [ht0, sheraliAdams_zero_eq_cubePolytope] at heq
      have hhalf_mem : (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ cubePolytope A b := by
        refine ⟨mem_unitCube_iff.mpr fun _ ↦ by norm_num, fun _ ↦ ?_⟩
        simp [A, b, Matrix.mulVec, dotProduct]
      have hle0 : ∀ x ∈ integerHull (cubePolytope A b), x 0 ≤ 0 := by
        intro x hx
        rw [integerHull_eq_convexHull_inter_zeroOnePoints (cubePolytope_subset_unitCube A b)] at hx
        let f0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
        have hsub : cubePolytope A b ∩ zeroOnePoints (Fin 1) ⊆ f0 ⁻¹' Set.Iic 0 := by
          rintro z ⟨⟨_, hAz⟩, hz01⟩
          have h0 := hAz 0
          simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one] at h0
          rcases hz01 0 with hz0 | hz1 <;> [simp [f0, hz0]; linarith]
        simpa [f0] using convexHull_min hsub ((convex_Iic 0).linear_preimage f0) hx
      linarith [hle0 _ (heq ▸ hhalf_mem)]
  · let t : ℕ := n * (q - 2) / (q - 1)
    have ht_lt : t < n := Nat.div_lt_of_lt_mul (by
      calc n * (q - 2) < n * (q - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = (q - 1) * n := Nat.mul_comm _ _)
    let c : Fin 2 → ℝ := ![1, -1]
    let β : Fin 2 → ℝ := ![1 / 2, -(2 - 2 / (q : ℝ))]
    let A : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun ℓ _ ↦ c ℓ
    refine ⟨2, A, β, fun x ⟨_, hAx⟩ ↦ ?_, fun heq ↦ ?_⟩
    · have h1 := hAx 1
      simp only [A, c, β, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_zero, neg_one_mul, Finset.sum_neg_distrib] at h1
      linarith
    · let D : ℝ := 2 * (n : ℝ) - (t : ℝ)
      have hnt : (t : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast ht_lt
      have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hD_pos : 0 < D := by dsimp [D]; linarith
      let α : ℝ := 1 / D
      have hα_nn : 0 ≤ α := by positivity
      have hD_mul : D * α = 1 := mul_one_div_cancel hD_pos.ne'
      have hx_SA : (fun _ : Fin n ↦ α) ∈ sheraliAdams t A β := by
        refine const_mem_sheraliAdams_of_uniform_rows hα_nn (by nlinarith) (fun ℓ ↦ ?_) (fun ℓ ↦ ?_)
        · fin_cases ℓ <;> simp [c, β] <;> linarith
        · fin_cases ℓ
          · simp only [Fin.zero_eta, Fin.isValue, c, β, Matrix.cons_val_zero]
            linarith
          · simp only [Fin.mk_one, Fin.isValue, c, β, Matrix.cons_val_one, Matrix.cons_val_zero]
            have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
            have hpoly : 0 ≤ (3 * (q : ℝ) - 4) * ((n : ℝ) - (t : ℝ)) := by nlinarith
            have hq2 : (q : ℝ) * (2 / (q : ℝ)) = 2 := mul_div_cancel₀ 2 hq_pos.ne'
            have hid : ((q : ℝ) * D) * (((n : ℝ) * (-1) * α - -(2 - 2 / (q : ℝ))) -
                (t : ℝ) * ((-1 - -(2 - 2 / (q : ℝ))) * α)) =
                (3 * (q : ℝ) - 4) * ((n : ℝ) - (t : ℝ)) := by
              calc ((q : ℝ) * D) * (((n : ℝ) * (-1) * α - -(2 - 2 / (q : ℝ))) -
                      (t : ℝ) * ((-1 - -(2 - 2 / (q : ℝ))) * α))
                  = (D * α) * (-((q : ℝ) * (n : ℝ)) -
                      ((q : ℝ) - (q : ℝ) * (2 / (q : ℝ))) * (t : ℝ)) +
                      (2 * (q : ℝ) - (q : ℝ) * (2 / (q : ℝ))) * D := by ring
                _ = (3 * (q : ℝ) - 4) * ((n : ℝ) - (t : ℝ)) := by
                      rw [hD_mul, hq2]; dsimp [D]; ring
            have hqD_pos : 0 < (q : ℝ) * D := mul_pos hq_pos hD_pos
            nlinarith
      have hint_ge1 : ∀ x ∈ integerHull (cubePolytope A β), 1 ≤ ∑ i : Fin n, x i := by
        intro x hx
        rw [integerHull_eq_convexHull_inter_zeroOnePoints (cubePolytope_subset_unitCube A β)] at hx
        let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
          ∑ i : Fin n, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
        have hsub : cubePolytope A β ∩ zeroOnePoints (Fin n) ⊆ f ⁻¹' Set.Ici 1 := by
          rintro z ⟨⟨_, hAz⟩, hz01⟩
          obtain ⟨kz, hkz⟩ := sum_binary_eq_nat hz01
          have hz0 := hAz 0
          simp only [A, c, β, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.isValue,
            Matrix.cons_val_zero, one_mul, hkz] at hz0
          have hkz_ge1 : 1 ≤ kz := by
            by_contra h0; have hkz0 : kz = 0 := by omega
            simp [hkz0] at hz0; linarith
          simpa [f, hkz] using (by exact_mod_cast hkz_ge1 : (1 : ℝ) ≤ (kz : ℝ))
        simpa [f] using convexHull_min hsub ((convex_Ici 1).linear_preimage f) hx
      have hsum_lt1 : ∑ _ : Fin n, α < 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α]
        rw [mul_one_div, div_lt_one hD_pos]; dsimp [D]; linarith
      linarith [hint_ge1 _ (heq ▸ hx_SA)]

/-- Single-row constraint matrix `(-q, …, -q)` for the uniform knapsack polytope
`P_{n, q} = {x ∈ [0, 1]^n | ∑_j q x_j ≤ 2(q - 1)}`. -/
def uniformKnapsackMatrix (n q : ℕ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ -(q : ℝ)

lemma uniformKnapsackMatrix_def (n q : ℕ) :
    uniformKnapsackMatrix n q = Matrix.of (fun _ _ ↦ -(q : ℝ)) := rfl

/-- Right-hand side vector `-2(q - 1)` for `uniformKnapsackMatrix n q`. -/
def uniformKnapsackRhs (q : ℕ) : Fin 1 → ℝ :=
  fun _ ↦ -(2 * ((q : ℝ) - 1))

lemma uniformKnapsackRhs_def (q : ℕ) :
    uniformKnapsackRhs q = fun _ ↦ -(2 * ((q : ℝ) - 1)) := rfl

/-- For `1 ≤ q`, the inequality `∑ i, x i ≤ 2 - 2 / q` holds on the uniform knapsack polytope
`cubePolytope (uniformKnapsackMatrix n q) (uniformKnapsackRhs q)`. -/
theorem uniformKnapsack_sum_le {n q : ℕ} (hq : 1 ≤ q)
    {x : Fin n → ℝ} (hx : x ∈ cubePolytope (uniformKnapsackMatrix n q) (uniformKnapsackRhs q)) :
    ∑ i : Fin n, x i ≤ 2 - 2 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have h0 := hx.2 0
  simp only [uniformKnapsackMatrix, uniformKnapsackRhs, Matrix.mulVec, dotProduct, Matrix.of_apply,
    neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum] at h0
  rw [show 2 - 2 / (q : ℝ) = 2 * ((q : ℝ) - 1) / (q : ℝ) by field_simp, le_div_iff₀ hq_pos,
    mul_comm]
  linarith

/-- On the single-row uniform knapsack polytope `P_{n, q}` with `3 ≤ q` and `q ≤ n`,
`sheraliAdams (n * (q - 2) / (q - 1))` strictly contains the integer hull `(P_{n, q})_I`. -/
theorem uniformKnapsack_sheraliAdams_ne_integerHull {n q : ℕ} (hq : 3 ≤ q) (hqn : q ≤ n) :
    sheraliAdams (n * (q - 2) / (q - 1)) (uniformKnapsackMatrix n q) (uniformKnapsackRhs q) ≠
      integerHull (cubePolytope (uniformKnapsackMatrix n q) (uniformKnapsackRhs q)) := by
  intro heq
  let t : ℕ := n * (q - 2) / (q - 1)
  have ht_le : t + 2 ≤ n := by
    have hlt : n * (q - 2) < (n - 1) * (q - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
      obtain ⟨d, rfl⟩ : ∃ d, n = r + 3 + d := ⟨n - (r + 3), by omega⟩
      have h1 : r + 3 + d - 1 = r + 2 + d := by omega
      have h2 : r + 3 - 1 = r + 2 := by omega
      have h3 : r + 3 - 2 = r + 1 := by omega
      rw [h1, h2, h3]; nlinarith
    have hdiv : t < n - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm (q - 1)])
    omega
  let D : ℝ := (q : ℝ) * (n : ℝ) + (t : ℝ) * ((q : ℝ) - 2)
  have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ht_le_r : (t : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast ht_le
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  let α : ℝ := 2 * ((q : ℝ) - 1) / D
  have hα_nn : 0 ≤ α := div_nonneg (by linarith) hD_pos.le
  have hD_mul : D * α = 2 * ((q : ℝ) - 1) := mul_div_cancel₀ _ hD_pos.ne'
  have hbox : ((t : ℝ) + 1) * α ≤ 1 := by
    rw [show ((t : ℝ) + 1) * α = (((t : ℝ) + 1) * (2 * ((q : ℝ) - 1))) / D by dsimp [α]; ring,
      div_le_one hD_pos]
    have hid : D - ((t : ℝ) + 1) * (2 * ((q : ℝ) - 1)) =
        (q : ℝ) * ((n : ℝ) - (t : ℝ) - 2) + 2 := by dsimp [D]; ring
    nlinarith
  have hx_SA : (fun _ : Fin n ↦ α) ∈
      sheraliAdams t (uniformKnapsackMatrix n q) (uniformKnapsackRhs q) := by
    refine const_mem_sheraliAdams_of_uniform_rows hα_nn hbox
      (fun _ ↦ by simp only [uniformKnapsackRhs]; linarith) fun _ ↦ ?_
    simp only [uniformKnapsackRhs]
    have hrow_eq : (n : ℝ) * -(q : ℝ) * α - -(2 * ((q : ℝ) - 1)) -
        (t : ℝ) * ((-(q : ℝ) - -(2 * ((q : ℝ) - 1))) * α) =
        2 * ((q : ℝ) - 1) - D * α := by dsimp [D]; ring
    linarith [hD_mul]
  have hint_le1 : ∀ x ∈ integerHull
      (cubePolytope (uniformKnapsackMatrix n q) (uniformKnapsackRhs q)), ∑ i : Fin n, x i ≤ 1 := by
    intro x hx
    rw [integerHull_eq_convexHull_inter_zeroOnePoints (cubePolytope_subset_unitCube _ _)] at hx
    let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
      ∑ i : Fin n, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i
    have hsub : cubePolytope (uniformKnapsackMatrix n q) (uniformKnapsackRhs q) ∩
        zeroOnePoints (Fin n) ⊆ f ⁻¹' Set.Iic 1 := by
      rintro z ⟨hzP, hz01⟩
      obtain ⟨kz, hkz⟩ := sum_binary_eq_nat hz01
      have hsum_le := uniformKnapsack_sum_le (by omega) hzP
      rw [hkz] at hsum_le
      have h2div_pos : 0 < 2 / (q : ℝ) := div_pos zero_lt_two (by linarith)
      have hkz_lt2 : (kz : ℝ) < 2 := by linarith
      have hkz_le1 : kz ≤ 1 := by
        have : kz < 2 := by exact_mod_cast hkz_lt2
        omega
      simpa [f, hkz] using (by exact_mod_cast hkz_le1 : (kz : ℝ) ≤ 1)
    simpa [f] using convexHull_min hsub ((convex_Iic 1).linear_preimage f) hx
  have hsum_gt1 : 1 < ∑ _ : Fin n, α := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, α]
    rw [show (n : ℝ) * (2 * ((q : ℝ) - 1) / D) = (2 * (n : ℝ) * ((q : ℝ) - 1)) / D by ring,
      one_lt_div hD_pos]
    have hid : 2 * (n : ℝ) * ((q : ℝ) - 1) - D = ((q : ℝ) - 2) * ((n : ℝ) - (t : ℝ)) := by
      dsimp [D]; ring
    nlinarith
  linarith [hint_le1 _ (heq ▸ hx_SA)]

/-- Boundary counterexample at `n = 1`: for every `q ≥ 3`, `P_{1, q}` equals the entire unit
interval `unitCube (Fin 1)`, so `sheraliAdams 0` on `P_{1, q}` already equals
`integerHull P_{1, q}`. -/
theorem uniformKnapsack_fin1_sheraliAdams_eq_integerHull {q : ℕ} (hq : 3 ≤ q) :
    sheraliAdams 0 (uniformKnapsackMatrix 1 q) (uniformKnapsackRhs q) =
      integerHull (cubePolytope (uniformKnapsackMatrix 1 q) (uniformKnapsackRhs q)) := by
  have hcube : cubePolytope (uniformKnapsackMatrix 1 q) (uniformKnapsackRhs q) =
      unitCube (Fin 1) := by
    refine Set.Subset.antisymm (cubePolytope_subset_unitCube _ _) fun x hx ↦ ⟨hx, fun _ ↦ ?_⟩
    have hx1 := (mem_unitCube_iff.mp hx 0).2
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    simp only [uniformKnapsackMatrix, uniformKnapsackRhs, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Fin.sum_univ_one]
    nlinarith [(mem_unitCube_iff.mp hx 0).1]
  rw [sheraliAdams_zero_eq_cubePolytope, hcube, integerHull_unitCube]

/-! ### Section 3.2: Maximum Clique on Sparse (Degenerate) Graphs -/

/-- On any finite simple graph `G`, the maximum clique size `G.cliqueNum` is at most
`G.degeneracy + 1`. -/
theorem cliqueNum_le_degeneracy_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ G.degeneracy + 1 := by
  classical
  obtain ⟨C⟩ := G.isSubgraphDegenerate_degeneracy_of_finite.colorable_of_finite
  obtain ⟨s, hs_clique, hs_card⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn C (s : Set V) := fun u hu v hv hcol ↦ by
    by_contra hne
    exact C.valid (hs_clique hu hv hne) hcol
  calc G.cliqueNum = s.card := hs_card.symm
    _ = (s.image C).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (G.degeneracy + 1))).card :=
          Finset.card_le_card (Finset.subset_univ _)
    _ = G.degeneracy + 1 := Fintype.card_fin _

/-- The fractional clique polytope of a simple graph `G`, defined inside `unitCube V` by imposing
`x u + x v ≤ 1` for every distinct non-adjacent pair `u ≠ v` (`¬ G.Adj u v`), i.e.,
`edgeStableSetPolytope Gᶜ`. -/
def fractionalCliquePolytope {V : Type*} (G : SimpleGraph V) : Set (V → ℝ) :=
  edgeStableSetPolytope Gᶜ

lemma fractionalCliquePolytope_def {V : Type*} (G : SimpleGraph V) :
    fractionalCliquePolytope G = edgeStableSetPolytope Gᶜ := rfl

@[simp, grind =] lemma mem_fractionalCliquePolytope_iff {V : Type*} {G : SimpleGraph V}
    {x : V → ℝ} :
    x ∈ fractionalCliquePolytope G ↔
      x ∈ unitCube V ∧ ∀ u v, u ≠ v → ¬ G.Adj u v → x u + x v ≤ 1 := by
  simp [fractionalCliquePolytope, SimpleGraph.compl_adj, and_imp]

lemma cubePolytope_compl_eq_fractionalCliquePolytope {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    cubePolytope (graphStableSetMatrix Gᶜ) (graphStableSetRhs Gᶜ) =
      fractionalCliquePolytope G :=
  cubePolytope_graphStableSetMatrix Gᶜ

/-- For any finite simple graph `G` and any vertex ordering `π : Fin m ≃ V`, the skewed
`G.cliqueNum`-tree recovers the exact integer hull of `fractionalCliquePolytope G`. -/
theorem skewedKTree_hull_fractionalCliquePolytope {m : ℕ} {V : Type*}
    (π : Fin m ≃ V) (G : SimpleGraph V) :
    (skewedKTree π G.cliqueNum).hull (fractionalCliquePolytope G) =
      integerHull (fractionalCliquePolytope G) := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin m) π
  refine (skewedKTree π G.cliqueNum).hull_eq_integerHull_of_leaves
    (edgeStableSetPolytope_subset_unitCube Gᶜ) fun z hz ↦ ?_
  rcases skewedKTree_leaf_card_oneVars_or_univ π G.cliqueNum hz with hcard | huniv
  · let K : Finset V := (skewedKTree π G.cliqueNum).oneVars z
    by_cases hK : G.IsClique (K : Set V)
    · intro x ⟨hxP, hxc⟩
      refine inter_intPoints_subset_integerHull _
        ⟨hxP, zeroOnePoints_subset_intPoints V fun u ↦ ?_⟩
      by_cases huK : u ∈ K
      · exact Or.inr
          (by simpa using hxc (u, true) ((skewedKTree π G.cliqueNum).mem_oneVars_iff.mp huK))
      · have hex_not_adj : ∃ v ∈ K, ¬ G.Adj u v := by
          by_contra hall; push Not at hall
          let K' : Finset V := insert u K
          have hcl_ins : G.IsClique (K' : Set V) := by
            rw [show (K' : Set V) = insert u (K : Set V) from Finset.coe_insert u K]
            exact hK.insert fun v hv _ ↦ hall v hv
          have hle := hcl_ins.card_le_cliqueNum
          rw [show K'.card = K.card + 1 from Finset.card_insert_of_notMem huK, hcard] at hle
          omega
        obtain ⟨v, hvK, hnot_adj⟩ := hex_not_adj
        have huv : u ≠ v := fun heq ↦ huK (heq ▸ hvK)
        have hxv : x v = 1 :=
          by simpa using hxc (v, true) ((skewedKTree π G.cliqueNum).mem_oneVars_iff.mp hvK)
        have hsum_le := (mem_fractionalCliquePolytope_iff.mp hxP).2 u v huv hnot_adj
        have hxu0 := (mem_unitCube_iff.mp hxP.1 u).1
        exact Or.inl (by linarith)
    · intro x ⟨hxP, hxc⟩
      rw [SimpleGraph.isClique_iff, Set.Pairwise] at hK
      push Not at hK
      obtain ⟨u, huK, v, hvK, huv, hnot_adj⟩ := hK
      have hxu : x u = 1 :=
        by simpa using hxc (u, true) ((skewedKTree π G.cliqueNum).mem_oneVars_iff.mp huK)
      have hxv : x v = 1 :=
        by simpa using hxc (v, true) ((skewedKTree π G.cliqueNum).mem_oneVars_iff.mp hvK)
      have hsum_le := (mem_fractionalCliquePolytope_iff.mp hxP).2 u v huv hnot_adj
      linarith
  · exact atom_subset_integerHull_of_zeroVars_union_oneVars_eq_univ _ huniv

/-- Every finite simple graph `G` admits an independent set `S : Finset V` of cardinality at least
`|V| / (G.degeneracy + 1)`, stated division-freely as
`Fintype.card V ≤ S.card * (G.degeneracy + 1)`. -/
theorem exists_isIndepSet_card_mul_degeneracy_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Fintype.card V ≤ S.card * (G.degeneracy + 1) := by
  classical
  let d := G.degeneracy
  obtain ⟨C⟩ := G.isSubgraphDegenerate_degeneracy_of_finite.colorable_of_finite
  let cls (c : Fin (d + 1)) : Finset V := Finset.univ.filter fun v ↦ C v = c
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun c ↦ (cls c).card) ⟨0, Finset.mem_univ _⟩
  refine ⟨cls c₀, fun u hu v hv _ hadj ↦ ?_, ?_⟩
  · have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
    have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    exact C.valid hadj (hu'.trans hv'.symm)
  · have hpart : (Finset.univ : Finset V) = Finset.univ.biUnion cls := by
      ext v; simp [cls]
    have hdisj : ∀ c₁ ∈ (Finset.univ : Finset (Fin (d + 1))),
        ∀ c₂ ∈ (Finset.univ : Finset (Fin (d + 1))), c₁ ≠ c₂ → Disjoint (cls c₁) (cls c₂) :=
      fun c₁ _ c₂ _ hne ↦ Finset.disjoint_left.mpr fun v h1 h2 ↦
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ = ∑ c : Fin (d + 1), (cls c).card := by rw [hpart, Finset.card_biUnion hdisj]
      _ ≤ ∑ _ : Fin (d + 1), (cls c₀).card := Finset.sum_le_sum fun c hc ↦ hc₀_max c hc
      _ = (cls c₀).card * (d + 1) := by simp [Nat.mul_comm]

private lemma fractionalCliquePolytope_indepSet_sum_le_one {V : Type*}
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    {x : V → ℝ} (hx : x ∈ integerHull (fractionalCliquePolytope G)) :
    ∑ v ∈ S, x v ≤ 1 := by
  classical
  rw [fractionalCliquePolytope_def,
    integerHull_eq_convexHull_inter_zeroOnePoints (edgeStableSetPolytope_subset_unitCube Gᶜ),
    ← fractionalCliquePolytope_def] at hx
  let f : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v ∈ S, LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  have hsub : fractionalCliquePolytope G ∩ zeroOnePoints V ⊆ f ⁻¹' Set.Iic 1 := by
    rintro z ⟨hzP, hz01⟩
    by_cases hex : ∃ u ∈ S, z u = 1
    · obtain ⟨u, huS, hzu1⟩ := hex
      have hall0 : ∀ v ∈ S, v ≠ u → z v = 0 := fun v hvS hvu ↦ by
        rcases hz01 v with h0 | h1
        · exact h0
        · have hnot_adj : ¬ G.Adj u v := hS huS hvS hvu.symm
          linarith [(mem_fractionalCliquePolytope_iff.mp hzP).2 u v hvu.symm hnot_adj]
      have hsum_eq : ∑ v ∈ S, z v = 1 := by
        rw [Finset.sum_eq_single u (fun v hv hvu ↦ hall0 v hv hvu)
          (fun hu ↦ False.elim (hu huS)), hzu1]
      simp [f, hsum_eq]
    · push Not at hex
      have hsum_eq : ∑ v ∈ S, z v = 0 := Finset.sum_eq_zero fun v hv ↦
        (hz01 v).resolve_right (hex v hv)
      simp [f, hsum_eq]
  simpa [f] using convexHull_min hsub ((convex_Iic 1).linear_preimage f) hx

/-- On any finite simple graph `G` with `3 * (G.degeneracy + 1) ≤ Fintype.card V`, the
Sherali–Adams relaxation at level `Fintype.card V / (G.degeneracy + 1) - 3` strictly contains the
integer hull of `fractionalCliquePolytope G`. -/
theorem fractionalClique_sheraliAdams_ne_integerHull {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 3 * (G.degeneracy + 1) ≤ Fintype.card V) :
    sheraliAdams (Fintype.card V / (G.degeneracy + 1) - 3)
        (graphStableSetMatrix Gᶜ) (graphStableSetRhs Gᶜ) ≠
      integerHull (fractionalCliquePolytope G) := by
  intro heq
  let d := G.degeneracy
  let q := Fintype.card V / (d + 1)
  let t := q - 3
  have hq_ge3 : 3 ≤ q := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr hV
  obtain ⟨S, hS_indep, hS_card⟩ := exists_isIndepSet_card_mul_degeneracy_add_one G
  have hq_le_S : q ≤ S.card := Nat.le_of_mul_le_mul_right
    ((Nat.div_mul_le_self (Fintype.card V) (d + 1)).trans hS_card) (Nat.succ_pos d)
  have ht2_lt_S : t + 2 < S.card := by omega
  let x_SA : V → ℝ := fun v ↦ if v ∈ S then (1 : ℝ) / (t + 2) else 0
  have hx_mem : x_SA ∈ sheraliAdams t (graphStableSetMatrix Gᶜ) (graphStableSetRhs Gᶜ) :=
    indicator_div_mem_sheraliAdams_graphStableSetMatrix Gᶜ S t
  have hsum_gt1 : 1 < ∑ v ∈ S, x_SA v := by
    have hsum : ∑ v ∈ S, x_SA v = (S.card : ℝ) / ((t : ℝ) + 2) := by
      simp [x_SA, div_eq_mul_inv]
    rw [hsum, one_lt_div (by positivity)]
    exact_mod_cast ht2_lt_S
  linarith [fractionalCliquePolytope_indepSet_sum_le_one hS_indep (heq ▸ hx_mem)]

/-- Errata witness for the unboxed nonnegativity formulation `{x ≥ 0 | x_u + x_v ≤ 1 ∀ uv ∉ E}`:
on `G = ⊤` over `Fin 2`, there are no non-edges between distinct vertices, so the set in
`ℝ^2_+` is unbounded (justifying the intersection with `unitCube V` in `fractionalCliquePolytope`).
-/
theorem not_isBounded_nonneg_fractionalCliqueSet_top_fin2 :
    ¬ Bornology.IsBounded
      {x : Fin 2 → ℝ | (∀ i, 0 ≤ x i) ∧
        ∀ u v, ¬ (⊤ : SimpleGraph (Fin 2)).Adj u v → u ≠ v → x u + x v ≤ 1} := by
  intro hbdd
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mp hbdd
  let M : ℝ := max C 0 + 1
  have hM_nn : 0 ≤ M := by positivity
  let x : Fin 2 → ℝ := fun _ ↦ M
  have hx_mem : x ∈ {x : Fin 2 → ℝ | (∀ i, 0 ≤ x i) ∧
      ∀ u v, ¬ (⊤ : SimpleGraph (Fin 2)).Adj u v → u ≠ v → x u + x v ≤ 1} :=
    ⟨fun _ ↦ hM_nn, fun u v hnot hne ↦ False.elim (hnot (by simpa using hne))⟩
  have hdist : dist x 0 ≤ C := Metric.mem_closedBall.mp (hC hx_mem)
  rw [dist_zero_right] at hdist
  have hle_norm : M ≤ ‖x‖ := by
    have h0 := norm_le_pi_norm x (0 : Fin 2)
    rwa [show ‖x 0‖ = M by simp [x, Real.norm_of_nonneg hM_nn]] at h0
  linarith [le_max_left C 0]

/-- Boundary sharpness witness on `G = (⊥ : SimpleGraph (Fin 2))` (`|V| = 2 < 3 * (0 + 1)`):
`sheraliAdams t` equals `integerHull (fractionalCliquePolytope G)` at every level `t : ℕ`. -/
theorem fractionalClique_bot_fin2_sheraliAdams_eq_integerHull (t : ℕ) :
    sheraliAdams t
        (graphStableSetMatrix (⊥ : SimpleGraph (Fin 2))ᶜ)
        (graphStableSetRhs (⊥ : SimpleGraph (Fin 2))ᶜ) =
      integerHull (fractionalCliquePolytope (⊥ : SimpleGraph (Fin 2))) := by
  rw [fractionalCliquePolytope_def, compl_bot]
  exact completeGraph_sheraliAdams_eq_integerHull_of_card_le_two (V := Fin 2) (by simp) t

end Papers.arxiv_2311_00185
