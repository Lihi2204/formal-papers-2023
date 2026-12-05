module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dillon Snyder, "Products of $p$-Adic
   Valuation Trees", arXiv:2308.11718, https://arxiv.org/abs/2308.11718v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11718.Background

import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Defs

/-!
# Section 2.2: $p$-Adic Valuation Trees of Rational Sequences

This module formalizes the general $p$-adic valuation tree definitions, node-splitting structure,
König's lemma, and infinite-branch correspondence with $\mathbb{Z}_p$ from Section 2.2 of Dillon
Snyder, "Products of $p$-Adic Valuation Trees" (`arXiv:2308.11718v1`, `CC BY 4.0`), in Lean under
standard Lean axioms.

## Main declarations

- `nodeTerms`, `digitPrefix`, `appr_eq_digitPrefix`: congruence classes $c + \mathbb{N} p^k$ and
  canonical base-$p$ digit prefixes $\sum_{i < k} d_i p^i$.
- `IsTerminatingNode`, `IsNonTerminatingNode`, `IsTerminatingWithVal`, `HasValuationAtLeast`:
  terminating and non-terminating node predicates and exact/lower valuation predicates.
- `treeNodes`, `terminatingTreeNodes`, `nonTerminatingTreeNodes`, `IsInfiniteTree`, `IsFiniteTree`,
  `IsInfiniteBranch`: the $\mathbb{N}$-indexed $p$-adic valuation tree of $S : \mathbb{N} \to
  \mathbb{Q}$, König's lemma (`isInfiniteTree_iff_exists_isInfiniteBranch`), and the bijection
  between infinite paths and $\mathbb{Z}_p$ (`existsUnique_padicInt_appr_eq_of_branch`).

## Source correspondence

- Tree construction (`Products_of_p-Adic_Valuation_Trees.tex`, line 272): `nodeTerms`,
  `digitPrefix`, `treeNodes`, `terminatingTreeNodes`, `nonTerminatingTreeNodes`.
- Definitions 2.7, 2.8, 2.10 (lines 275–281, 296–298) and infinite-branch prose (line 302):
  `IsTerminatingNode`, `IsNonTerminatingNode`, `IsInfiniteTree`, `IsFiniteTree`,
  `IsInfiniteBranch`, `isInfiniteTree_iff_exists_isInfiniteBranch`,
  `existsUnique_padicInt_appr_eq_of_branch`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_11718

section ValuationTree

/-! ### $p$-adic valuation trees of rational sequences -/

/-- The subset of $\mathbb{N}$ of indices belonging to the level-$k$ node $c + \mathbb{N} p^k$. -/
def nodeTerms (p k c : ℕ) : Set ℕ := {m : ℕ | ∃ n : ℕ, m = c + n * p ^ k}

/-- Definitional unfolding of `nodeTerms`. -/
theorem nodeTerms_def (p k c : ℕ) :
    nodeTerms p k c = {m : ℕ | ∃ n : ℕ, m = c + n * p ^ k} := rfl

/-- Membership characterization for `nodeTerms`. -/
@[simp, grind =]
theorem mem_nodeTerms_iff {p k c m : ℕ} :
    m ∈ nodeTerms p k c ↔ ∃ n : ℕ, m = c + n * p ^ k := Iff.rfl

/-- When $c < p^k$, membership in `nodeTerms p k c` is congruence $m \equiv c \pmod{p^k}$. -/
theorem mem_nodeTerms_iff_modEq {p k c m : ℕ} (hc : c < p ^ k) :
    m ∈ nodeTerms p k c ↔ m ≡ c [MOD p ^ k] := by
  refine ⟨fun ⟨n, hm⟩ ↦ ?_, fun hmod ↦ ?_⟩
  · subst hm; rw [Nat.ModEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · have hrem : m % p ^ k = c := by rwa [Nat.ModEq, Nat.mod_eq_of_lt hc] at hmod
    have hge : c ≤ m := hrem ▸ Nat.mod_le m (p ^ k)
    exact ⟨(m - c) / p ^ k, by rw [Nat.div_mul_cancel ((Nat.modEq_iff_dvd' hge).mp hmod.symm),
      Nat.add_sub_cancel' hge]⟩

/-- At level $0$ and root $0$, `nodeTerms p 0 0` is all of $\mathbb{N}$. -/
@[simp] theorem nodeTerms_zero (p : ℕ) : nodeTerms p 0 0 = Set.univ := by ext m; simp

/-- Every node `nodeTerms p k c` is nonempty. -/
theorem nodeTerms_nonempty (p k c : ℕ) : (nodeTerms p k c).Nonempty := ⟨c, 0, by simp⟩

/-- Child nodes are subsets of their parent node. -/
theorem nodeTerms_child_subset (p k c j : ℕ) :
    nodeTerms p (k + 1) (c + j * p ^ k) ⊆ nodeTerms p k c := by
  rintro m ⟨n, rfl⟩; exact ⟨j + n * p, by rw [pow_succ']; ring⟩

/-- A node at level $k$ partitions into its $p$ child nodes at level $k + 1$. -/
theorem nodeTerms_eq_biUnion_children {p : ℕ} (hp : 1 ≤ p) (k c : ℕ) :
    nodeTerms p k c = ⋃ j ∈ Finset.range p, nodeTerms p (k + 1) (c + j * p ^ k) := by
  ext m; simp only [Set.mem_iUnion, Finset.mem_range, mem_nodeTerms_iff]
  refine ⟨fun ⟨n, hm⟩ ↦ ⟨n % p, Nat.mod_lt n hp, n / p, ?_⟩,
    fun ⟨j, _, n, hm⟩ ↦ ⟨j + n * p, by rw [hm, pow_succ']; ring⟩⟩
  have hdiv : n % p + p * (n / p) = n := Nat.mod_add_div n p
  calc m = c + (n % p + p * (n / p)) * p ^ k := by rw [hm, hdiv]
    _ = c + (n % p) * p ^ k + (n / p) * p ^ (k + 1) := by rw [pow_succ']; ring

/-- Distinct child indices $j_1 \neq j_2 < p$ define disjoint child nodes. -/
theorem disjoint_nodeTerms_children {p : ℕ} (k c : ℕ) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < p) (hj₂ : j₂ < p) (hne : j₁ ≠ j₂) :
    Disjoint (nodeTerms p (k + 1) (c + j₁ * p ^ k))
      (nodeTerms p (k + 1) (c + j₂ * p ^ k)) := by
  rw [Set.disjoint_left]; rintro m ⟨n₁, hm₁⟩ ⟨n₂, hm₂⟩
  have heq : (j₁ + n₁ * p) * p ^ k = (j₂ + n₂ * p) * p ^ k := by
    have hm : c + j₁ * p ^ k + n₁ * p ^ (k + 1) = c + j₂ * p ^ k + n₂ * p ^ (k + 1) :=
      hm₁.symm.trans hm₂
    rw [pow_succ'] at hm; linarith
  have hmod := congrArg (· % p) (Nat.mul_right_cancel (pow_pos (by omega) k) heq)
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
  exact hne hmod

/-- The natural number $\sum_{i < k} d_i p^i$ represented by base-$p$ digits $d : \mathbb{N} \to
\mathbb{N}$. -/
def digitPrefix (p k : ℕ) (d : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range k, d i * p ^ i

/-- Definitional unfolding of `digitPrefix`. -/
theorem digitPrefix_def (p k : ℕ) (d : ℕ → ℕ) :
    digitPrefix p k d = ∑ i ∈ Finset.range k, d i * p ^ i := rfl

/-- `digitPrefix` at level $0$ is $0$. -/
@[simp, grind =]
theorem digitPrefix_zero (p : ℕ) (d : ℕ → ℕ) : digitPrefix p 0 d = 0 := by simp [digitPrefix]

/-- Recursive step for `digitPrefix`. -/
@[simp, grind =]
theorem digitPrefix_succ (p k : ℕ) (d : ℕ → ℕ) :
    digitPrefix p (k + 1) d = digitPrefix p k d + d k * p ^ k := by
  simp [digitPrefix, Finset.sum_range_succ]

/-- When all digits are strictly less than $p$, `digitPrefix p k d < p ^ k`. -/
theorem digitPrefix_lt_pow {p k : ℕ} {d : ℕ → ℕ} (hd : ∀ i < k, d i < p) :
    digitPrefix p k d < p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [digitPrefix_succ]
    have h1 := ih (fun i hi ↦ hd i (Nat.lt_succ_of_lt hi))
    have h2 : d k + 1 ≤ p := hd k (Nat.lt_succ_self k)
    calc digitPrefix p k d + d k * p ^ k < p ^ k + d k * p ^ k := Nat.add_lt_add_right h1 _
      _ = (d k + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ h2
      _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- `digitPrefix p k d` depends only on the digits at indices $i < k$. -/
theorem digitPrefix_congr {p k : ℕ} {d₁ d₂ : ℕ → ℕ} (h : ∀ i < k, d₁ i = d₂ i) :
    digitPrefix p k d₁ = digitPrefix p k d₂ :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- Modulo $p^m$ for $m \le k$, `digitPrefix p k d` equals `digitPrefix p m d`. -/
theorem digitPrefix_mod_pow {p m k : ℕ} {d : ℕ → ℕ} (hmk : m ≤ k) (hd : ∀ i < m, d i < p) :
    digitPrefix p k d % p ^ m = digitPrefix p m d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  induction r with
  | zero => simp [Nat.mod_eq_of_lt (digitPrefix_lt_pow hd)]
  | succ r ih =>
    rw [← add_assoc, digitPrefix_succ, pow_add, mul_left_comm, Nat.add_mul_mod_self_left, ih]

private lemma fin_sum_mul_pow_lt {p m : ℕ} {g : Fin m → ℕ} (hg : ∀ i, g i < p) :
    (∑ i : Fin m, g i * p ^ (i : ℕ)) < p ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have h1 := ih (fun i ↦ hg i.castSucc); have h2 : g (Fin.last m) + 1 ≤ p := hg (Fin.last m)
    calc _ < p ^ m + g (Fin.last m) * p ^ m := Nat.add_lt_add_right h1 _
      _ = (g (Fin.last m) + 1) * p ^ m := by ring
      _ ≤ p * p ^ m := Nat.mul_le_mul_right _ h2
      _ = p ^ (m + 1) := (pow_succ' p m).symm

/-- Every $c < p^k$ has a unique base-$p$ digit representation $d : \mathrm{Fin}\,k \to \mathbb{N}$
with $d_i < p$. -/
theorem existsUnique_finDigits_eq_of_lt_pow {p : ℕ} (hp : 1 ≤ p) {k c : ℕ} (hc : c < p ^ k) :
    ∃! d : Fin k → ℕ, (∀ i, d i < p) ∧ (∑ i : Fin k, d i * p ^ (i : ℕ)) = c := by
  induction k generalizing c with
  | zero =>
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0
    exact ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, by simp⟩, fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    have hdiv_lt : c / p ^ k < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    obtain ⟨d₀, ⟨hd₀_lt, hd₀_sum⟩, hd₀_uniq⟩ := ih (Nat.mod_lt c (pow_pos hp k))
    let d : Fin (k + 1) → ℕ := Fin.snoc d₀ (c / p ^ k)
    have hd_lt : ∀ i, d i < p := Fin.lastCases (by simpa [d] using hdiv_lt)
      fun j ↦ by simpa [d] using hd₀_lt j
    have hd_sum : (∑ i : Fin (k + 1), d i * p ^ (i : ℕ)) = c := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, d,
        Fin.snoc_castSucc, Fin.snoc_last, hd₀_sum, mul_comm (c / p ^ k), Nat.mod_add_div]
    refine ⟨d, ⟨hd_lt, hd_sum⟩, fun d' ⟨hd'_lt, hd'_sum⟩ ↦ ?_⟩
    have hsum_cast : (∑ i : Fin k, d' i.castSucc * p ^ (i : ℕ)) < p ^ k :=
      fin_sum_mul_pow_lt (fun i ↦ hd'_lt i.castSucc)
    have hmod' : c % p ^ k = ∑ i : Fin k, d' i.castSucc * p ^ (i : ℕ) := by
      rw [← hd'_sum, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum_cast]
    have hdiv' : c / p ^ k = d' (Fin.last k) := by
      rw [← hd'_sum, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (pow_pos hp k), Nat.div_eq_of_lt hsum_cast, zero_add]
    have hcast_eq := hd₀_uniq (fun i ↦ d' i.castSucc) ⟨fun i ↦ hd'_lt i.castSucc, hmod'.symm⟩
    exact funext (Fin.lastCases (by simp [d, hdiv']) fun j ↦ by simp [d, ← congrFun hcast_eq j])

/-- For a $p$-adic integer $\alpha \in \mathbb{Z}_p$, `α.appr k` is `digitPrefix p k α.digit`. -/
theorem appr_eq_digitPrefix {p : ℕ} [Fact p.Prime] (α : ℤ_[p]) (k : ℕ) :
    α.appr k = digitPrefix p k α.digit := PadicInt.appr_eq_sum_digit_mul_pow α k

/-- A level-$k$ node $c + \mathbb{N} p^k$ is terminating for $S : \mathbb{N} \to \mathbb{Q}$ at
prime $p$ when all terms in that node have the same extended $p$-adic valuation. -/
def IsTerminatingNode (S : ℕ → ℚ) (p k c : ℕ) : Prop :=
  ∃ v : WithTop ℤ, ∀ n : ℕ, ratExtVal p (S (c + n * p ^ k)) = v

/-- Unfolding identity for `IsTerminatingNode`. -/
theorem isTerminatingNode_def (S : ℕ → ℚ) (p k c : ℕ) :
    IsTerminatingNode S p k c =
      (∃ v : WithTop ℤ, ∀ n : ℕ, ratExtVal p (S (c + n * p ^ k)) = v) := rfl

/-- Characterization of `IsTerminatingNode` via `nodeTerms`. -/
theorem isTerminatingNode_iff_forall_eq {S : ℕ → ℚ} {p k c : ℕ} :
    IsTerminatingNode S p k c ↔
      ∀ m₁ ∈ nodeTerms p k c, ∀ m₂ ∈ nodeTerms p k c, ratExtVal p (S m₁) = ratExtVal p (S m₂) :=
  ⟨fun ⟨v, hv⟩ _ ⟨n₁, hm₁⟩ _ ⟨n₂, hm₂⟩ ↦ by subst hm₁ hm₂; exact (hv n₁).trans (hv n₂).symm,
    fun h ↦ ⟨ratExtVal p (S (c + 0 * p ^ k)), fun n ↦ h _ ⟨n, rfl⟩ _ ⟨0, rfl⟩⟩⟩

/-- A level-$k$ node $c + \mathbb{N} p^k$ is non-terminating when at least two terms within the
same node have different extended $p$-adic valuations. -/
def IsNonTerminatingNode (S : ℕ → ℚ) (p k c : ℕ) : Prop :=
  ∃ n₁ n₂ : ℕ, ratExtVal p (S (c + n₁ * p ^ k)) ≠ ratExtVal p (S (c + n₂ * p ^ k))

/-- Unfolding identity for `IsNonTerminatingNode`. -/
theorem isNonTerminatingNode_def (S : ℕ → ℚ) (p k c : ℕ) :
    IsNonTerminatingNode S p k c =
      (∃ n₁ n₂ : ℕ, ratExtVal p (S (c + n₁ * p ^ k)) ≠ ratExtVal p (S (c + n₂ * p ^ k))) := rfl

/-- A node is non-terminating if and only if it is not terminating. -/
@[simp, grind =]
theorem isNonTerminatingNode_iff_not_isTerminatingNode {S : ℕ → ℚ} {p k c : ℕ} :
    IsNonTerminatingNode S p k c ↔ ¬ IsTerminatingNode S p k c := by
  refine ⟨fun ⟨n₁, n₂, hne⟩ ⟨v, hv⟩ ↦ hne ((hv n₁).trans (hv n₂).symm), fun hnt ↦ ?_⟩
  by_contra h; exact hnt ⟨ratExtVal p (S (c + 0 * p ^ k)), fun n ↦ by
    by_contra hne; exact h ⟨n, 0, hne⟩⟩

/-- Negation of `IsNonTerminatingNode`. -/
theorem not_isNonTerminatingNode_iff {S : ℕ → ℚ} {p k c : ℕ} :
    ¬ IsNonTerminatingNode S p k c ↔ IsTerminatingNode S p k c := by
  rw [isNonTerminatingNode_iff_not_isTerminatingNode, not_not]

/-- A level-$k$ node terminates with finite valuation $v \in \mathbb{Z}$ when every term in the
node is nonzero and has `padicValRat p` equal to $v$. -/
def IsTerminatingWithVal (S : ℕ → ℚ) (p k c : ℕ) (v : ℤ) : Prop :=
  ∀ n : ℕ, S (c + n * p ^ k) ≠ 0 ∧ padicValRat p (S (c + n * p ^ k)) = v

/-- Unfolding identity for `IsTerminatingWithVal`. -/
theorem isTerminatingWithVal_def (S : ℕ → ℚ) (p k c : ℕ) (v : ℤ) :
    IsTerminatingWithVal S p k c v =
      (∀ n : ℕ, S (c + n * p ^ k) ≠ 0 ∧ padicValRat p (S (c + n * p ^ k)) = v) := rfl

/-- Equivalence between `IsTerminatingWithVal` and constant finite `ratExtVal`. -/
theorem isTerminatingWithVal_iff_ratExtVal {S : ℕ → ℚ} {p k c : ℕ} {v : ℤ} :
    IsTerminatingWithVal S p k c v ↔
      ∀ n : ℕ, ratExtVal p (S (c + n * p ^ k)) = (v : WithTop ℤ) :=
  forall_congr' fun n ↦ by
    by_cases h0 : S (c + n * p ^ k) = 0; · simp [h0]
    · simp [ratExtVal_of_ne_zero p h0, h0]

/-- `IsTerminatingWithVal` implies `IsTerminatingNode`. -/
theorem IsTerminatingWithVal.isTerminatingNode {S : ℕ → ℚ} {p k c : ℕ} {v : ℤ}
    (h : IsTerminatingWithVal S p k c v) : IsTerminatingNode S p k c :=
  ⟨(v : WithTop ℤ), isTerminatingWithVal_iff_ratExtVal.mp h⟩

/-- Terminating with finite valuation $v$ passes to every child node. -/
theorem IsTerminatingWithVal.child {S : ℕ → ℚ} {p k c : ℕ} {v : ℤ}
    (h : IsTerminatingWithVal S p k c v) (j : ℕ) :
    IsTerminatingWithVal S p (k + 1) (c + j * p ^ k) v := by
  rw [isTerminatingWithVal_iff_ratExtVal] at h ⊢; intro n
  have heq : c + j * p ^ k + n * p ^ (k + 1) = c + (j + n * p) * p ^ k := by rw [pow_succ']; ring
  rw [heq]; exact h (j + n * p)

/-- If a node terminates with two finite valuations $v_1, v_2$, then $v_1 = v_2$. -/
theorem IsTerminatingWithVal.eq_of_eq {S : ℕ → ℚ} {p k c : ℕ} {v₁ v₂ : ℤ}
    (h₁ : IsTerminatingWithVal S p k c v₁) (h₂ : IsTerminatingWithVal S p k c v₂) : v₁ = v₂ :=
  (h₁ 0).2.symm.trans (h₂ 0).2

/-- Every term in the level-$k$ node $c + \mathbb{N} p^k$ has valuation at least $v \in \mathbb{Z}$.
-/
def HasValuationAtLeast (S : ℕ → ℚ) (p k c : ℕ) (v : ℤ) : Prop :=
  ∀ n : ℕ, (v : WithTop ℤ) ≤ ratExtVal p (S (c + n * p ^ k))

/-- Unfolding identity for `HasValuationAtLeast`. -/
theorem hasValuationAtLeast_def (S : ℕ → ℚ) (p k c : ℕ) (v : ℤ) :
    HasValuationAtLeast S p k c v =
      (∀ n : ℕ, (v : WithTop ℤ) ≤ ratExtVal p (S (c + n * p ^ k))) := rfl

/-- Characterization of `HasValuationAtLeast` on nonzero values. -/
theorem hasValuationAtLeast_iff {S : ℕ → ℚ} {p k c : ℕ} {v : ℤ} :
    HasValuationAtLeast S p k c v ↔
      ∀ n : ℕ, S (c + n * p ^ k) = 0 ∨ v ≤ padicValRat p (S (c + n * p ^ k)) :=
  forall_congr' fun n ↦ by
    by_cases h0 : S (c + n * p ^ k) = 0; · simp [h0]
    · simp [ratExtVal_of_ne_zero p h0, h0]

/-- `HasValuationAtLeast` is implied by a bound on all $p$ children when $p \ge 1$. -/
theorem HasValuationAtLeast.of_children {S : ℕ → ℚ} {p k c : ℕ} (hp : 1 ≤ p) {v : ℤ}
    (h : ∀ j < p, HasValuationAtLeast S p (k + 1) (c + j * p ^ k) v) :
    HasValuationAtLeast S p k c v := fun n ↦ by
  have hdiv : n % p + p * (n / p) = n := Nat.mod_add_div n p
  have heq : c + n * p ^ k = c + (n % p) * p ^ k + (n / p) * p ^ (k + 1) := by
    calc c + n * p ^ k = c + (n % p + p * (n / p)) * p ^ k := by rw [hdiv]
      _ = c + (n % p) * p ^ k + (n / p) * p ^ (k + 1) := by rw [pow_succ']; ring
  rw [heq]; exact h (n % p) (Nat.mod_lt n hp) (n / p)

/-- The canonical set of nodes at level $k$ of the $p$-adic valuation tree of $S$. -/
def treeNodes (S : ℕ → ℚ) (p : ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | k + 1 => {b : ℕ | ∃ c ∈ treeNodes S p k, IsNonTerminatingNode S p k c ∧
      ∃ j < p, b = c + j * p ^ k}

/-- Level $0$ of `treeNodes` is the singleton $\{0\}$. -/
@[simp, grind =] theorem treeNodes_zero (S : ℕ → ℚ) (p : ℕ) : treeNodes S p 0 = {0} := rfl

/-- Recursive step for `treeNodes` at level $k + 1$. -/
@[simp, grind =]
theorem treeNodes_succ (S : ℕ → ℚ) (p k : ℕ) :
    treeNodes S p (k + 1) = {b : ℕ | ∃ c ∈ treeNodes S p k, IsNonTerminatingNode S p k c ∧
      ∃ j < p, b = c + j * p ^ k} := rfl

/-- The set of terminating nodes at level $k$ of the $p$-adic valuation tree of $S$. -/
def terminatingTreeNodes (S : ℕ → ℚ) (p k : ℕ) : Set ℕ :=
  {c ∈ treeNodes S p k | IsTerminatingNode S p k c}

/-- Definitional unfolding of `terminatingTreeNodes`. -/
theorem terminatingTreeNodes_def (S : ℕ → ℚ) (p k : ℕ) :
    terminatingTreeNodes S p k = {c ∈ treeNodes S p k | IsTerminatingNode S p k c} := rfl

/-- Membership characterization for `terminatingTreeNodes`. -/
@[simp, grind =]
theorem mem_terminatingTreeNodes_iff {S : ℕ → ℚ} {p k c : ℕ} :
    c ∈ terminatingTreeNodes S p k ↔ c ∈ treeNodes S p k ∧ IsTerminatingNode S p k c := Iff.rfl

/-- The set of non-terminating nodes at level $k$ of the $p$-adic valuation tree of $S$. -/
def nonTerminatingTreeNodes (S : ℕ → ℚ) (p k : ℕ) : Set ℕ :=
  {c ∈ treeNodes S p k | IsNonTerminatingNode S p k c}

/-- Definitional unfolding of `nonTerminatingTreeNodes`. -/
theorem nonTerminatingTreeNodes_def (S : ℕ → ℚ) (p k : ℕ) :
    nonTerminatingTreeNodes S p k = {c ∈ treeNodes S p k | IsNonTerminatingNode S p k c} := rfl

/-- Membership characterization for `nonTerminatingTreeNodes`. -/
@[simp, grind =]
theorem mem_nonTerminatingTreeNodes_iff {S : ℕ → ℚ} {p k c : ℕ} :
    c ∈ nonTerminatingTreeNodes S p k ↔ c ∈ treeNodes S p k ∧ IsNonTerminatingNode S p k c :=
  Iff.rfl

/-- Every level-$k$ node in `treeNodes S p k` satisfies $c < p^k$. -/
theorem lt_pow_of_mem_treeNodes {S : ℕ → ℚ} {p k c : ℕ}
    (hc : c ∈ treeNodes S p k) : c < p ^ k := by
  induction k generalizing c with
  | zero => simp only [treeNodes_zero, Set.mem_singleton_iff, pow_zero] at hc ⊢; omega
  | succ k ih =>
    rcases hc with ⟨c₀, hc₀, _, j, hj, rfl⟩
    calc c₀ + j * p ^ k < p ^ k + j * p ^ k := Nat.add_lt_add_right (ih hc₀) _
      _ = (j + 1) * p ^ k := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hj
      _ = p ^ (k + 1) := (pow_succ' p k).symm

/-- `treeNodes S p k` is finite at every level $k$. -/
theorem finite_treeNodes (S : ℕ → ℚ) (p k : ℕ) : (treeNodes S p k).Finite := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ((ih.prod (Set.finite_lt_nat p)).image
      (fun q : ℕ × ℕ ↦ q.1 + q.2 * p ^ k)).subset ?_
    rintro b ⟨c, hc, _, j, hj, rfl⟩; exact ⟨(c, j), ⟨hc, hj⟩, rfl⟩

/-- `nonTerminatingTreeNodes S p k` is finite at every level $k$. -/
theorem finite_nonTerminatingTreeNodes (S : ℕ → ℚ) (p k : ℕ) :
    (nonTerminatingTreeNodes S p k).Finite := (finite_treeNodes S p k).subset fun _ hc ↦ hc.1

/-- `terminatingTreeNodes S p k` is finite at every level $k$. -/
theorem finite_terminatingTreeNodes (S : ℕ → ℚ) (p k : ℕ) :
    (terminatingTreeNodes S p k).Finite := (finite_treeNodes S p k).subset fun _ hc ↦ hc.1

/-- Non-termination at a node $c$ implies non-termination at its ancestor $c \bmod p^j$ for every
$j \le k$. -/
theorem isNonTerminatingNode_mod_pow_of_le {S : ℕ → ℚ} {p j k c : ℕ} (hjk : j ≤ k)
    (h : IsNonTerminatingNode S p k c) : IsNonTerminatingNode S p j (c % p ^ j) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk; rcases h with ⟨n₁, n₂, hne⟩
  have heq : ∀ n : ℕ, c + n * p ^ (j + r) = c % p ^ j + (c / p ^ j + n * p ^ r) * p ^ j := by
    intro n; have hdiv : c % p ^ j + p ^ j * (c / p ^ j) = c := Nat.mod_add_div c (p ^ j)
    calc c + n * p ^ (j + r) = c % p ^ j + p ^ j * (c / p ^ j) + n * (p ^ j * p ^ r) := by
          rw [hdiv, pow_add]
      _ = c % p ^ j + (c / p ^ j + n * p ^ r) * p ^ j := by ring
  refine ⟨c / p ^ j + n₁ * p ^ r, c / p ^ j + n₂ * p ^ r, ?_⟩; rwa [← heq n₁, ← heq n₂]

/-- Characterization of level-$k$ tree membership: for $1 \le p$, $c$ is a node at level $k$ iff
$c < p^k$ and every strict ancestor $c \bmod p^j$ ($j < k$) is non-terminating. -/
theorem mem_treeNodes_iff_forall_lt_nonTerminating {S : ℕ → ℚ} {p k c : ℕ} (hp : 1 ≤ p) :
    c ∈ treeNodes S p k ↔ c < p ^ k ∧ ∀ j < k, IsNonTerminatingNode S p j (c % p ^ j) := by
  induction k generalizing c with
  | zero =>
    simp only [treeNodes_zero, Set.mem_singleton_iff, pow_zero, Nat.not_lt_zero, false_imp_iff,
      implies_true, and_true]; omega
  | succ k ih =>
    constructor
    · rintro ⟨c₀, hc₀, hnt, j₀, hj₀, rfl⟩; rcases ih.mp hc₀ with ⟨hc₀_lt, hanc⟩
      have hlt : c₀ + j₀ * p ^ k < p ^ (k + 1) := calc
        c₀ + j₀ * p ^ k < p ^ k + j₀ * p ^ k := Nat.add_lt_add_right hc₀_lt _
        _ = (j₀ + 1) * p ^ k := by ring
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hj₀
        _ = p ^ (k + 1) := (pow_succ' p k).symm
      refine ⟨hlt, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hjk)
        rw [hr, pow_add, mul_left_comm, Nat.add_mul_mod_self_left]; exact hanc j hjk
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc₀_lt]; exact hnt
    · rintro ⟨hc_lt, hanc⟩
      have hc_mod_lt : c % p ^ k < p ^ k := Nat.mod_lt c (pow_pos hp k)
      have hdiv_lt : c / p ^ k < p := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
      have hc_eq : c = c % p ^ k + (c / p ^ k) * p ^ k := by
        rw [mul_comm (c / p ^ k), Nat.mod_add_div]
      refine ⟨c % p ^ k, ih.mpr ⟨hc_mod_lt, fun j hj ↦ ?_⟩, hanc k (Nat.lt_succ_self k),
        c / p ^ k, hdiv_lt, hc_eq⟩
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hj)
      rw [Nat.mod_mod_of_dvd c (by rw [hr, pow_add]; exact dvd_mul_right _ _)]
      exact hanc j (Nat.lt_trans hj (Nat.lt_succ_self k))

/-- Membership characterization for `nonTerminatingTreeNodes` when $1 \le p$. -/
theorem mem_nonTerminatingTreeNodes_iff_forall_le {S : ℕ → ℚ} {p k c : ℕ} (hp : 1 ≤ p) :
    c ∈ nonTerminatingTreeNodes S p k ↔
      c < p ^ k ∧ ∀ j ≤ k, IsNonTerminatingNode S p j (c % p ^ j) := by
  rw [mem_nonTerminatingTreeNodes_iff, mem_treeNodes_iff_forall_lt_nonTerminating hp]
  refine ⟨fun ⟨⟨hc_lt, hanc⟩, hnt⟩ ↦ ⟨hc_lt, fun j hj ↦ ?_⟩,
    fun ⟨hc_lt, hanc⟩ ↦ ⟨⟨hc_lt, fun j hj ↦ hanc j hj.le⟩, ?_⟩⟩
  · rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · exact hanc j hlt
    · rwa [Nat.mod_eq_of_lt hc_lt]
  · have h := hanc k le_rfl; rwa [Nat.mod_eq_of_lt hc_lt] at h

/-- Modulo $p^j$, any non-terminating node at level $k \ge j$ projects to a non-terminating node
at level $j$. -/
theorem mod_pow_mem_nonTerminatingTreeNodes_of_le {S : ℕ → ℚ} {p j k c : ℕ} (hp : 1 ≤ p)
    (hjk : j ≤ k) (hc : c ∈ nonTerminatingTreeNodes S p k) :
    c % p ^ j ∈ nonTerminatingTreeNodes S p j := by
  rw [mem_nonTerminatingTreeNodes_iff_forall_le hp] at hc ⊢
  refine ⟨Nat.mod_lt c (pow_pos hp j), fun i hij ↦ ?_⟩
  rw [Nat.mod_mod_of_dvd c (pow_dvd_pow p hij)]; exact hc.2 i (le_trans hij hjk)

/-- If `ratExtVal p (S₁ n)` and `ratExtVal p (S₂ n)` are related by an injective map
$g : \mathrm{WithTop}\,\mathbb{Z} \to \mathrm{WithTop}\,\mathbb{Z}$, then termination and
non-termination coincide for $S_1$ and $S_2$. -/
theorem treeNodes_eq_of_ratExtVal_comp_inj {S₁ S₂ : ℕ → ℚ} {p : ℕ}
    {g : WithTop ℤ → WithTop ℤ} (hg : Function.Injective g)
    (hval : ∀ n : ℕ, ratExtVal p (S₂ n) = g (ratExtVal p (S₁ n))) :
    (∀ k c, IsTerminatingNode S₁ p k c ↔ IsTerminatingNode S₂ p k c) ∧
      (∀ k c, IsNonTerminatingNode S₁ p k c ↔ IsNonTerminatingNode S₂ p k c) ∧
      (∀ k, treeNodes S₁ p k = treeNodes S₂ p k) ∧
      (∀ k, terminatingTreeNodes S₁ p k = terminatingTreeNodes S₂ p k) ∧
      (∀ k, nonTerminatingTreeNodes S₁ p k = nonTerminatingTreeNodes S₂ p k) := by
  have hnt : ∀ k c, IsNonTerminatingNode S₁ p k c ↔ IsNonTerminatingNode S₂ p k c := fun k c ↦
    ⟨fun ⟨n₁, n₂, hne⟩ ↦ ⟨n₁, n₂, fun heq ↦ hne (hg (by rw [← hval, ← hval, heq]))⟩,
     fun ⟨n₁, n₂, hne⟩ ↦ ⟨n₁, n₂, fun heq ↦ hne (by rw [hval, hval, heq])⟩⟩
  have ht : ∀ k c, IsTerminatingNode S₁ p k c ↔ IsTerminatingNode S₂ p k c := fun k c ↦ by
    rw [← not_isNonTerminatingNode_iff, ← not_isNonTerminatingNode_iff, hnt k c]
  have htree : ∀ k, treeNodes S₁ p k = treeNodes S₂ p k := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => ext b; simp only [treeNodes_succ, Set.mem_ofPred_eq, ih, hnt k]
  refine ⟨ht, hnt, htree,
    fun k ↦ by ext c; simp only [mem_terminatingTreeNodes_iff, htree k, ht k c],
    fun k ↦ by ext c; simp only [mem_nonTerminatingTreeNodes_iff, htree k, hnt k c]⟩

/-- Tree equality transfer when two sequences have identical extended $p$-adic valuations. -/
theorem treeNodes_eq_of_ratExtVal_eq {S₁ S₂ : ℕ → ℚ} {p : ℕ}
    (hval : ∀ n : ℕ, ratExtVal p (S₂ n) = ratExtVal p (S₁ n)) :
    (∀ k c, IsTerminatingNode S₁ p k c ↔ IsTerminatingNode S₂ p k c) ∧
      (∀ k c, IsNonTerminatingNode S₁ p k c ↔ IsNonTerminatingNode S₂ p k c) ∧
      (∀ k, treeNodes S₁ p k = treeNodes S₂ p k) ∧
      (∀ k, terminatingTreeNodes S₁ p k = terminatingTreeNodes S₂ p k) ∧
      (∀ k, nonTerminatingTreeNodes S₁ p k = nonTerminatingTreeNodes S₂ p k) :=
  treeNodes_eq_of_ratExtVal_comp_inj Function.injective_id hval

/-- Tree equality transfer when scaling a sequence by a nonzero rational factor $c \neq 0$. -/
theorem treeNodes_eq_of_const_mul {S : ℕ → ℚ} {p : ℕ} [Fact p.Prime] {c : ℚ} (hc : c ≠ 0) :
    (∀ k a, IsTerminatingNode S p k a ↔ IsTerminatingNode (fun n ↦ c * S n) p k a) ∧
      (∀ k a, IsNonTerminatingNode S p k a ↔
        IsNonTerminatingNode (fun n ↦ c * S n) p k a) ∧
      (∀ k, treeNodes S p k = treeNodes (fun n ↦ c * S n) p k) ∧
      (∀ k, terminatingTreeNodes S p k = terminatingTreeNodes (fun n ↦ c * S n) p k) ∧
      (∀ k, nonTerminatingTreeNodes S p k = nonTerminatingTreeNodes (fun n ↦ c * S n) p k) := by
  have hinj : Function.Injective (fun x : WithTop ℤ ↦ (padicValRat p c : WithTop ℤ) + x) := by
    intro x y hxy; dsimp only at hxy
    cases x <;> cases y
    · rfl
    · rw [WithTop.add_top, ← WithTop.coe_add] at hxy; exact absurd hxy WithTop.top_ne_coe
    · rw [WithTop.add_top, ← WithTop.coe_add] at hxy; exact absurd hxy WithTop.coe_ne_top
    · rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at hxy
      exact_mod_cast add_left_cancel hxy
  exact treeNodes_eq_of_ratExtVal_comp_inj hinj fun n ↦ by
    rw [ratExtVal_mul, ratExtVal_of_ne_zero p hc]

/-- Tree equality transfer when squaring a sequence. -/
theorem treeNodes_eq_of_sq {S : ℕ → ℚ} {p : ℕ} [Fact p.Prime] :
    (∀ k a, IsTerminatingNode S p k a ↔ IsTerminatingNode (fun n ↦ (S n) ^ 2) p k a) ∧
      (∀ k a, IsNonTerminatingNode S p k a ↔
        IsNonTerminatingNode (fun n ↦ (S n) ^ 2) p k a) ∧
      (∀ k, treeNodes S p k = treeNodes (fun n ↦ (S n) ^ 2) p k) ∧
      (∀ k, terminatingTreeNodes S p k = terminatingTreeNodes (fun n ↦ (S n) ^ 2) p k) ∧
      (∀ k, nonTerminatingTreeNodes S p k = nonTerminatingTreeNodes (fun n ↦ (S n) ^ 2) p k) := by
  have hinj : Function.Injective (fun x : WithTop ℤ ↦ 2 • x) := by
    intro x y hxy; dsimp only at hxy
    cases x <;> cases y
    · rfl
    · rw [two_smul, two_smul, WithTop.top_add, ← WithTop.coe_add] at hxy
      exact absurd hxy WithTop.top_ne_coe
    · rw [two_smul, two_smul, WithTop.top_add, ← WithTop.coe_add] at hxy
      exact absurd hxy WithTop.coe_ne_top
    · rw [two_smul, two_smul, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at hxy
      exact_mod_cast (by omega : _ = _)
  exact treeNodes_eq_of_ratExtVal_comp_inj hinj fun n ↦ by rw [ratExtVal_pow]

/-- A $p$-adic valuation tree is infinite if every level has at least one non-terminating node. -/
def IsInfiniteTree (S : ℕ → ℚ) (p : ℕ) : Prop :=
  ∀ k : ℕ, (nonTerminatingTreeNodes S p k).Nonempty

/-- Unfolding identity for `IsInfiniteTree`. -/
theorem isInfiniteTree_def (S : ℕ → ℚ) (p : ℕ) :
    IsInfiniteTree S p = (∀ k : ℕ, (nonTerminatingTreeNodes S p k).Nonempty) := rfl

/-- A $p$-adic valuation tree is finite if it is not infinite. -/
def IsFiniteTree (S : ℕ → ℚ) (p : ℕ) : Prop := ¬ IsInfiniteTree S p

/-- Characterization of `IsFiniteTree` as existence of a level with no non-terminating nodes. -/
theorem isFiniteTree_iff_exists_empty {S : ℕ → ℚ} {p : ℕ} :
    IsFiniteTree S p ↔ ∃ k : ℕ, nonTerminatingTreeNodes S p k = ∅ := by
  rw [IsFiniteTree, isInfiniteTree_def]; push Not; rfl

/-- An infinite branch in the $p$-adic valuation tree of $S$ is a path of non-terminating nodes
starting at $0$ and descending by one digit $< p$ at each level. -/
def IsInfiniteBranch (S : ℕ → ℚ) (p : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 = 0 ∧ (∀ k : ℕ, b k ∈ nonTerminatingTreeNodes S p k) ∧
    ∀ k : ℕ, ∃ j < p, b (k + 1) = b k + j * p ^ k

/-- Unfolding identity for `IsInfiniteBranch`. -/
theorem isInfiniteBranch_def (S : ℕ → ℚ) (p : ℕ) (b : ℕ → ℕ) :
    IsInfiniteBranch S p b =
      (b 0 = 0 ∧ (∀ k : ℕ, b k ∈ nonTerminatingTreeNodes S p k) ∧
        ∀ k : ℕ, ∃ j < p, b (k + 1) = b k + j * p ^ k) := rfl

/-- Compatibility of an infinite branch across levels: $b(m) \bmod p^k = b(k)$ for $k \le m$. -/
theorem isInfiniteBranch_mod_pow {S : ℕ → ℚ} {p : ℕ} {b : ℕ → ℕ}
    (hb : IsInfiniteBranch S p b) {k m : ℕ} (hkm : k ≤ m) : b m % p ^ k = b k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm; clear hkm
  induction r with
  | zero => exact Nat.mod_eq_of_lt (lt_pow_of_mem_treeNodes (hb.2.1 k).1)
  | succ r ih =>
    rcases hb.2.2 (k + r) with ⟨j, _, hj⟩
    rw [← add_assoc, hj, pow_add, mul_left_comm, Nat.add_mul_mod_self_left, ih]

private lemma exists_infinite_child_of_good {S : ℕ → ℚ} {p : ℕ} (hp : 1 ≤ p) (Good : ℕ → Set ℕ)
    (hGood : ∀ k, Good k = {c ∈ nonTerminatingTreeNodes S p k |
      ∀ m ≥ k, ∃ d ∈ nonTerminatingTreeNodes S p m, d % p ^ k = c})
    {k c : ℕ} (hc : c ∈ Good k) : ∃ j < p, c + j * p ^ k ∈ Good (k + 1) := by
  rw [hGood k] at hc
  have hf : ∀ m : ℕ, ∃ j : Fin p, ∃ d ∈ nonTerminatingTreeNodes S p (k + 1 + m),
      d % p ^ (k + 1) = c + (j : ℕ) * p ^ k := fun m ↦ by
    rcases hc.2 (k + 1 + m) (by omega) with ⟨d, hd_nt, hd_mod⟩
    have hdiv_lt : (d % p ^ (k + 1)) / p ^ k < p :=
      Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact Nat.mod_lt d (pow_pos hp (k + 1)))
    have hd1_mod_k : (d % p ^ (k + 1)) % p ^ k = c := by
      rw [Nat.mod_mod_of_dvd d ⟨p, pow_succ p k⟩, hd_mod]
    exact ⟨⟨(d % p ^ (k + 1)) / p ^ k, hdiv_lt⟩, d, hd_nt,
      by rw [← hd1_mod_k, mul_comm ((d % p ^ (k + 1)) / p ^ k), Nat.mod_add_div]⟩
  let g : ℕ → Fin p := fun m ↦ Classical.choose (hf m)
  obtain ⟨j₀, hj₀_inf⟩ := Finite.exists_infinite_fiber g
  refine ⟨j₀.1, j₀.2, ?_⟩; rw [hGood (k + 1)]
  refine ⟨by
    obtain ⟨m, hm⟩ := hj₀_inf.nonempty
    rcases Classical.choose_spec (hf m) with ⟨d, hd_nt, hd_eq⟩
    have hgm : g m = j₀ := hm; dsimp only [g] at hgm; rw [hgm] at hd_eq
    rw [← hd_eq]; exact mod_pow_mem_nonTerminatingTreeNodes_of_le hp (by omega) hd_nt,
    fun m hm ↦ ?_⟩
  have hinf' : {n : ℕ | g n = j₀}.Infinite := Set.infinite_coe_iff.mp hj₀_inf
  have hshift : {m' : ℕ | k + 1 ≤ m' ∧ g (m' - (k + 1)) = j₀}.Infinite :=
    (hinf'.image (add_left_injective (k + 1)).injOn).mono
      (by rintro m' ⟨n, hn, rfl⟩; exact ⟨Nat.le_add_left _ _, by simpa using hn⟩)
  obtain ⟨m', hm'_mem, hm'_nlt⟩ := (hshift.sdiff (Set.finite_lt_nat m)).nonempty
  have hm'_eq : k + 1 + (m' - (k + 1)) = m' := Nat.add_sub_cancel' hm'_mem.1
  rcases Classical.choose_spec (hf (m' - (k + 1))) with ⟨d', hd'_nt, hd'_eq⟩
  have hgm : g (m' - (k + 1)) = j₀ := hm'_mem.2; dsimp only [g] at hgm
  rw [hgm] at hd'_eq; rw [hm'_eq] at hd'_nt
  refine ⟨d' % p ^ m, mod_pow_mem_nonTerminatingTreeNodes_of_le hp (not_lt.mp hm'_nlt) hd'_nt, ?_⟩
  rw [Nat.mod_mod_of_dvd d' (pow_dvd_pow p hm), hd'_eq]

/-- König's lemma for $p$-adic valuation trees: when $1 \le p$, a tree is infinite if and only if
it contains an infinite branch. -/
theorem isInfiniteTree_iff_exists_isInfiniteBranch {S : ℕ → ℚ} {p : ℕ} (hp : 1 ≤ p) :
    IsInfiniteTree S p ↔ ∃ b : ℕ → ℕ, IsInfiniteBranch S p b := by
  classical
  constructor
  · intro hinf
    let Good : ℕ → Set ℕ := fun k ↦ {c ∈ nonTerminatingTreeNodes S p k |
      ∀ m ≥ k, ∃ d ∈ nonTerminatingTreeNodes S p m, d % p ^ k = c}
    have hGood : ∀ k, Good k = {c ∈ nonTerminatingTreeNodes S p k |
      ∀ m ≥ k, ∃ d ∈ nonTerminatingTreeNodes S p m, d % p ^ k = c} := fun _ ↦ rfl
    have h0 : 0 ∈ Good 0 := by
      rcases hinf 0 with ⟨c₀, hc₀⟩
      have hc₀_eq : c₀ = 0 := by simpa using hc₀.1
      subst hc₀_eq
      exact ⟨hc₀, fun m _ ↦ by rcases hinf m with ⟨d, hd⟩; exact ⟨d, hd, by simp [Nat.mod_one]⟩⟩
    let step : ℕ → ℕ → ℕ := fun k c ↦ if hc : c ∈ Good k then
      c + Classical.choose (exists_infinite_child_of_good hp Good hGood hc) * p ^ k else c
    let b : ℕ → ℕ := fun k ↦ Nat.rec 0 step k
    have hb_good : ∀ k, b k ∈ Good k := fun k ↦ by
      induction k with
      | zero => exact h0
      | succ k ih =>
        rw [show b (k + 1) = b k + Classical.choose
          (exists_infinite_child_of_good hp Good hGood ih) * p ^ k from dite_eq_left ih]
        exact (Classical.choose_spec (exists_infinite_child_of_good hp Good hGood ih)).2
    refine ⟨b, rfl, fun k ↦ (hb_good k).1, fun k ↦ ?_⟩
    have ih := hb_good k
    exact ⟨Classical.choose (exists_infinite_child_of_good hp Good hGood ih),
      (Classical.choose_spec (exists_infinite_child_of_good hp Good hGood ih)).1, dite_eq_left ih⟩
  · rintro ⟨b, -, hb_nt, -⟩ k; exact ⟨b k, hb_nt k⟩

/-- Bijection between infinite paths $b : \mathbb{N} \to \mathbb{N}$ satisfying $b(0) = 0$ and
$b(k + 1) = b(k) + j_k p^k$ ($j_k < p$) and $p$-adic integers $\alpha \in \mathbb{Z}_p$ via
$b(k) = \alpha.\mathrm{appr}\,k$. -/
theorem existsUnique_padicInt_appr_eq_of_branch {p : ℕ} [Fact p.Prime] {b : ℕ → ℕ}
    (hb0 : b 0 = 0) (hstep : ∀ k : ℕ, ∃ j < p, b (k + 1) = b k + j * p ^ k) :
    ∃! α : ℤ_[p], ∀ k : ℕ, b k = α.appr k := by
  have hi : ∀ k : ℕ, (p : ℤ) ^ k ∣ ((b (k + 1) : ℤ) - (b k : ℤ)) := fun k ↦ by
    rcases hstep k with ⟨j, _, hj⟩
    have hcast : (b (k + 1) : ℤ) = (b k : ℤ) + (j : ℤ) * (p : ℤ) ^ k := by exact_mod_cast hj
    exact ⟨(j : ℤ), by rw [hcast]; ring⟩
  let α : ℤ_[p] := PadicInt.ofIntSeq (fun k ↦ (b k : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun k ↦ (b k : ℤ)) p hi)
  have hlt : ∀ k : ℕ, b k < p ^ k := fun k ↦ by
    induction k with
    | zero => rw [hb0]; simp
    | succ k ih =>
      rcases hstep k with ⟨j, hj, hjk⟩; rw [hjk]
      calc b k + j * p ^ k < p ^ k + j * p ^ k := Nat.add_lt_add_right ih _
        _ = (j + 1) * p ^ k := by ring
        _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hj
        _ = p ^ (k + 1) := (pow_succ' p k).symm
  have happr : ∀ k : ℕ, b k = α.appr k := fun k ↦ by
    have hzm := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun n ↦ (b n : ℤ)) p hi k
    have hval := congrArg ZMod.val hzm.symm; dsimp only [α]
    rw [PadicInt.val_toZModPow_eq_appr] at hval
    simpa [ZMod.val_natCast_of_lt (hlt k)] using hval
  refine ⟨α, happr, fun α' hα' ↦ PadicInt.ext_of_toZModPow.mp fun k ↦ ?_⟩
  rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, ← hα' k, ← happr k]

end ValuationTree

end Papers.arxiv_2308_11718
