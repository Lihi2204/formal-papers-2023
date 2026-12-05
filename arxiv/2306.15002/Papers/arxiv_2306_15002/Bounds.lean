module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Abbas, Oscar Gustafsson, "Integer
   Linear Programming Modeling of Addition Sequences With Additional Constraints for Evaluation
   of Power Terms", arXiv:2306.15002, https://arxiv.org/abs/2306.15002. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15002.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section I–II: Power Evaluation and Addition-Chain / Addition-Sequence Bounds

Formalizes the foundational properties and bounds from Sections I–II of
Muhammad Abbas and Oscar Gustafsson, *Integer Linear Programming Modeling of Addition Sequences
With Additional Constraints for Evaluation of Power Terms* (`arXiv:2306.15002`,
`main.tex`):

* **Power-term evaluation (`main.tex:26, 33-39`)**: `AdditionDAG.evalMonoid_eq_pow` proves that
  evaluating any `AdditionDAG` on an element `a` of an arbitrary monoid `M` computes `a ^ k`
  for every `k ∈ G.nodes` (with squarers performing `a ^ i * a ^ i`).
* **Combinatorial DAG constructors**: `AdditionDAG.insertStep`, `AdditionDAG.union`,
  `AdditionDAG.powTwoLadder`, `AdditionDAG.baseLadder`, and `exists_dag_computesSet`.
* **Elementary lower bound**: `clog_le_minChainLength` ($\lceil \log_2 n \rceil \le l(n)$) and
  `clog_le_minSeqLength`.
* **Disproof and repair of the literal Section II binary upper bound (`main.tex:61`)**:
  `not_literal_section2_upper_bound` refutes the literal inequality
  $l(n) \le \lfloor \log_2 n \rfloor + \log_2(g(n)) - 1$ at both $n = 3$ and $n = 7$, while
  `minChainLength_le_binary` proves the sharp binary-method upper bound
  $l(n) \le \lfloor \log_2 n \rfloor + g(n) - 1$ for all $n \ge 1$.
* **Brauer's window upper bound (`main.tex:65`)**: exact non-asymptotic bound
  `minChainLength_le_brauer_window` for every $n \ge 1, k \ge 1$ and the explicit logarithmic
  bound `minChainLength_le_brauer_explicit`.
* **Yao's addition-sequence upper bound (`main.tex:73`)**: exact non-asymptotic bucket bound
  `minSeqLength_le_yao_window` for every $N \ge 1$, $T \subseteq \{1, \dots, N\}$, $k \ge 1$,
  and the explicit logarithmic corollary `minSeqLength_le_yao_explicit`.
-/

namespace Papers.arxiv_2306_15002

public section

/-! ### Power-Term Evaluation in an Arbitrary Monoid (`main.tex:26, 33-39`) -/

/-- Evaluating an `AdditionDAG` on any monoid element `a : M` computes `a ^ k` for every
`k ∈ G.nodes` (`main.tex:26, 33-39`). -/
theorem AdditionDAG.evalMonoid_eq_pow {M : Type*} [Monoid M] (G : AdditionDAG) (a : M) :
    ∀ k ∈ G.nodes, G.evalMonoid a k = a ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases h1 : k = 1
    · subst h1
      simp
    · rw [G.evalMonoid_of_mem_ne_one a hk h1]
      have hv := G.parents_valid k hk h1
      have hlt := G.parents_lt hk h1
      rw [ih _ hlt.1 hv.1, ih _ hlt.2 hv.2.1, ← pow_add, hv.2.2.2]

/-- If `G` computes the target exponent set `T`, then `G.evalMonoid a` evaluates every requested
power term `a ^ t` (`t ∈ T`). -/
theorem AdditionDAG.evalMonoid_eq_pow_of_computesSet {M : Type*} [Monoid M]
    (G : AdditionDAG) {T : Finset ℕ} (hT : G.ComputesSet T) (a : M) {t : ℕ} (ht : t ∈ T) :
    G.evalMonoid a t = a ^ t :=
  G.evalMonoid_eq_pow a t ((G.computesSet_iff T).mp hT ht)

/-- At a squarer node (`(G.parents k).1 = (G.parents k).2`), monoid evaluation squares a single
already-computed power. -/
theorem AdditionDAG.evalMonoid_squarer {M : Type*} [Monoid M] (G : AdditionDAG) (a : M)
    {k : ℕ} (hk : k ∈ G.nodes) (hne : k ≠ 1) (hsq : (G.parents k).1 = (G.parents k).2) :
    G.evalMonoid a k = G.evalMonoid a (G.parents k).1 * G.evalMonoid a (G.parents k).1 := by
  rw [G.evalMonoid_of_mem_ne_one a hk hne, ← hsq]

/-! ### Elementary `AdditionDAG` Combinators and Chain-DAG Bridges -/

/-- Adjoin `i + j` to an `AdditionDAG` using parents `(min i j, max i j)` if not already
present. -/
def AdditionDAG.insertStep (G : AdditionDAG) {i j : ℕ}
    (hi : i ∈ G.nodes) (hj : j ∈ G.nodes) : AdditionDAG where
  nodes := insert (i + j) G.nodes
  one_mem := Finset.mem_insert_of_mem G.one_mem
  pos_of_mem := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · have := G.pos_of_mem i hi
      have := G.pos_of_mem j hj
      omega
    · exact G.pos_of_mem k hk'
  parents := fun k ↦ if k = i + j ∧ k ∉ G.nodes then (min i j, max i j) else G.parents k
  parents_valid := fun k hk hne ↦ by
    split_ifs with hc
    · refine ⟨Finset.mem_insert_of_mem ?_, Finset.mem_insert_of_mem ?_, min_le_max, ?_⟩
      · rcases le_total i j with hle | hle
        · rw [min_eq_left hle]; exact hi
        · rw [min_eq_right hle]; exact hj
      · rcases le_total i j with hle | hle
        · rw [max_eq_right hle]; exact hj
        · rw [max_eq_left hle]; exact hi
      · rw [min_add_max, hc.1]
    · have hkG : k ∈ G.nodes := by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · by_contra hnot
          exact hc ⟨rfl, hnot⟩
        · exact hk'
      have hv := G.parents_valid k hkG hne
      exact ⟨Finset.mem_insert_of_mem hv.1, Finset.mem_insert_of_mem hv.2.1, hv.2.2.1, hv.2.2.2⟩
  parents_default := fun k hk ↦ by
    split_ifs with hc
    · rcases hk with hnot | rfl
      · exact absurd (hc.1 ▸ Finset.mem_insert_self (i + j) G.nodes) hnot
      · exact absurd G.one_mem hc.2
    · apply G.parents_default
      rcases hk with hnot | rfl
      · exact Or.inl fun h ↦ hnot (Finset.mem_insert_of_mem h)
      · exact Or.inr rfl

/-- Nodes of `G.insertStep hi hj` equal `insert (i + j) G.nodes`. -/
theorem AdditionDAG.insertStep_nodes (G : AdditionDAG) {i j : ℕ}
    (hi : i ∈ G.nodes) (hj : j ∈ G.nodes) :
    (G.insertStep hi hj).nodes = insert (i + j) G.nodes := by
  rfl

/-- `G.nodes` is a subset of `(G.insertStep hi hj).nodes`. -/
theorem AdditionDAG.subset_insertStep_nodes (G : AdditionDAG) {i j : ℕ}
    (hi : i ∈ G.nodes) (hj : j ∈ G.nodes) :
    G.nodes ⊆ (G.insertStep hi hj).nodes := by
  rw [G.insertStep_nodes]
  exact Finset.subset_insert _ _

/-- `i + j` belongs to `(G.insertStep hi hj).nodes`. -/
theorem AdditionDAG.add_mem_insertStep (G : AdditionDAG) {i j : ℕ}
    (hi : i ∈ G.nodes) (hj : j ∈ G.nodes) :
    i + j ∈ (G.insertStep hi hj).nodes := by
  rw [G.insertStep_nodes]
  exact Finset.mem_insert_self _ _

/-- Adjoining one addition step increases `ops` by at most `1`. -/
theorem AdditionDAG.insertStep_ops_le (G : AdditionDAG) {i j : ℕ}
    (hi : i ∈ G.nodes) (hj : j ∈ G.nodes) :
    (G.insertStep hi hj).ops ≤ G.ops + 1 := by
  have h1 := (G.insertStep hi hj).ops_add_one
  have h2 := G.ops_add_one
  have hc : (G.insertStep hi hj).nodes.card ≤ G.nodes.card + 1 := by
    rw [G.insertStep_nodes]
    exact Finset.card_insert_le _ _
  omega

/-- Union of two `AdditionDAG`s, keeping `G₁`'s parent choices on `G₁.nodes`. -/
def AdditionDAG.union (G₁ G₂ : AdditionDAG) : AdditionDAG where
  nodes := G₁.nodes ∪ G₂.nodes
  one_mem := Finset.mem_union_left _ G₁.one_mem
  pos_of_mem := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with h1 | h2
    · exact G₁.pos_of_mem k h1
    · exact G₂.pos_of_mem k h2
  parents := fun k ↦ if k ∈ G₁.nodes then G₁.parents k else G₂.parents k
  parents_valid := fun k hk hne ↦ by
    split_ifs with h1
    · have hv := G₁.parents_valid k h1 hne
      exact ⟨Finset.mem_union_left _ hv.1, Finset.mem_union_left _ hv.2.1, hv.2.2.1, hv.2.2.2⟩
    · have h2 : k ∈ G₂.nodes := (Finset.mem_union.mp hk).resolve_left h1
      have hv := G₂.parents_valid k h2 hne
      exact ⟨Finset.mem_union_right _ hv.1, Finset.mem_union_right _ hv.2.1, hv.2.2.1, hv.2.2.2⟩
  parents_default := fun k hk ↦ by
    split_ifs with h1
    · apply G₁.parents_default
      rcases hk with hnot | rfl
      · exact absurd (Finset.mem_union_left _ h1) hnot
      · exact Or.inr rfl
    · apply G₂.parents_default
      rcases hk with hnot | rfl
      · exact Or.inl fun h2 ↦ hnot (Finset.mem_union_right _ h2)
      · exact Or.inr rfl

/-- Nodes of `G₁.union G₂` equal `G₁.nodes ∪ G₂.nodes`. -/
theorem AdditionDAG.union_nodes (G₁ G₂ : AdditionDAG) :
    (G₁.union G₂).nodes = G₁.nodes ∪ G₂.nodes := by
  rfl

/-- Operation count of `G₁.union G₂` is at most `G₁.ops + G₂.ops`. -/
theorem AdditionDAG.union_ops_le (G₁ G₂ : AdditionDAG) :
    (G₁.union G₂).ops ≤ G₁.ops + G₂.ops := by
  have h1 := (G₁.union G₂).ops_eq_card_erase_one
  have h2 := G₁.ops_eq_card_erase_one
  have h3 := G₂.ops_eq_card_erase_one
  rw [h1, h2, h3, G₁.union_nodes, Finset.erase_union_distrib]
  exact Finset.card_union_le _ _

/-- If `n ∈ G.nodes` is the maximum node of `G`, then `G.toAdditionChain` computes `n`. -/
theorem AdditionDAG.toAdditionChain_computes (G : AdditionDAG) {n : ℕ}
    (hn : n ∈ G.nodes) (hmax : ∀ k ∈ G.nodes, k ≤ n) :
    G.toAdditionChain.Computes n := by
  rw [AdditionChain.computes_iff]
  have hne : G.toAdditionChain.elems ≠ [] := G.toAdditionChain.elems_ne_nil
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
  have hlast_mem : G.toAdditionChain.elems.getLast hne ∈ G.nodes :=
    (G.mem_toAdditionChain_iff _).mp (List.getLast_mem hne)
  have hle1 : G.toAdditionChain.elems.getLast hne ≤ n := hmax _ hlast_mem
  have hn_mem : n ∈ G.toAdditionChain.elems := (G.mem_toAdditionChain_iff n).mpr hn
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hn_mem
  have hle2 : n ≤ G.toAdditionChain.elems.getLast hne := by
    rw [← hi_eq, List.getLast_eq_getElem]
    exact G.toAdditionChain.getElem_mono hi (by have := G.toAdditionChain.elems_length_pos; omega)
      (by omega)
  omega

/-- Any `AdditionDAG` containing `n` as its largest node upper-bounds `minChainLength n`. -/
theorem minChainLength_le_of_dag (G : AdditionDAG) {n : ℕ}
    (hn : n ∈ G.nodes) (hmax : ∀ k ∈ G.nodes, k ≤ n) :
    minChainLength n ≤ G.ops := by
  rw [← G.toAdditionChain_length]
  exact minChainLength_le (G.toAdditionChain_computes hn hmax)

/-- Any `AdditionDAG` containing `n` upper-bounds `minChainLength n` (via truncation to `≤ n`). -/
theorem minChainLength_le_of_mem_dag (G : AdditionDAG) {n : ℕ} (hn : n ∈ G.nodes) :
    minChainLength n ≤ G.ops := by
  have hpos : 1 ≤ n := G.pos_of_mem n hn
  let htr := G.truncate n hpos
  have hmem : n ∈ htr.nodes := by
    dsimp only [htr]
    rw [G.truncate_nodes]
    exact Finset.mem_filter.mpr ⟨hn, le_rfl⟩
  have hmax : ∀ k ∈ htr.nodes, k ≤ n := fun k hk ↦ by
    dsimp only [htr] at hk
    rw [G.truncate_nodes] at hk
    exact (Finset.mem_filter.mp hk).2
  exact le_trans (minChainLength_le_of_dag htr hmem hmax) (G.truncate_ops_le n hpos)

/-- Any `AdditionDAG` computing `T` upper-bounds `minSeqLength T`. -/
theorem minSeqLength_le_of_dag (G : AdditionDAG) {T : Finset ℕ} (hT : G.ComputesSet T) :
    minSeqLength T ≤ G.ops := by
  rw [← G.toAdditionChain_length]
  apply minSeqLength_le
  rw [AdditionChain.isAdditionSequence_iff]
  intro t ht
  exact (G.mem_toAdditionChain_iff t).mpr ((G.computesSet_iff T).mp hT ht)

private def baseLadderAux : ∀ m : ℕ,
    { G : AdditionDAG //
      (∀ k, 1 ≤ k → k ≤ m + 1 → k ∈ G.nodes) ∧
      (∀ k ∈ G.nodes, k ≤ m + 1) ∧
      G.ops ≤ m }
  | 0 =>
    ⟨AdditionDAG.trivial,
      fun k hk1 hk2 ↦ by
        have hk : k = 1 := by omega
        subst hk
        exact AdditionDAG.trivial.one_mem,
      fun k hk ↦ by
        rw [AdditionDAG.trivial_nodes] at hk
        simp only [Finset.mem_singleton] at hk
        omega,
      by simp⟩
  | m + 1 =>
    let r := baseLadderAux m
    let G := r.1
    have h1 : 1 ∈ G.nodes := G.one_mem
    have hm : m + 1 ∈ G.nodes := r.2.1 (m + 1) (by omega) le_rfl
    ⟨G.insertStep hm h1,
      fun k hk1 hkm ↦ by
        rw [G.insertStep_nodes]
        rcases eq_or_lt_of_le hkm with rfl | hlt
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (r.2.1 k hk1 (by omega)),
      fun k hk ↦ by
        rw [G.insertStep_nodes] at hk
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact le_rfl
        · exact le_trans (r.2.2.1 k hk') (by omega),
      le_trans (G.insertStep_ops_le hm h1) (Nat.add_le_add_right r.2.2.2 1)⟩

/-- Linear ladder `1, 2, ..., B` computing `{1, ..., B}` in `B - 1` additions (`B ≥ 1`). -/
def AdditionDAG.baseLadder (B : ℕ) : AdditionDAG :=
  (baseLadderAux (B - 1)).1

/-- `AdditionDAG.baseLadder B` contains every integer in `1 .. B`. -/
theorem AdditionDAG.mem_baseLadder {B k : ℕ} (hk1 : 1 ≤ k) (hkB : k ≤ B) :
    k ∈ (AdditionDAG.baseLadder B).nodes :=
  (baseLadderAux (B - 1)).2.1 k hk1 (by omega)

/-- Every node of `AdditionDAG.baseLadder B` is at most `B` (for `1 ≤ B`). -/
theorem AdditionDAG.le_of_mem_baseLadder {B : ℕ} (hB : 1 ≤ B) {k : ℕ}
    (hk : k ∈ (AdditionDAG.baseLadder B).nodes) : k ≤ B := by
  have h := (baseLadderAux (B - 1)).2.2.1 k hk
  omega

/-- `AdditionDAG.baseLadder B` uses at most `B - 1` operations. -/
theorem AdditionDAG.baseLadder_ops_le (B : ℕ) :
    (AdditionDAG.baseLadder B).ops ≤ B - 1 :=
  (baseLadderAux (B - 1)).2.2.2

/-- Every positive integer `n ≥ 1` is computed by some addition chain. -/
theorem exists_additionChain_computes {n : ℕ} (hn : 1 ≤ n) :
    ∃ c : AdditionChain, c.Computes n := by
  let G := AdditionDAG.baseLadder n
  refine ⟨G.toAdditionChain, G.toAdditionChain_computes ?_ ?_⟩
  · exact AdditionDAG.mem_baseLadder hn le_rfl
  · exact fun k hk ↦ AdditionDAG.le_of_mem_baseLadder hn hk

/-- Every finite set `T ⊆ {1, ..., nMax}` (`1 ≤ nMax`) is computed by some `AdditionDAG` with
nodes in `1 .. nMax` and hence admits an addition sequence. -/
theorem exists_dag_computesSet {nMax : ℕ} (hn : 1 ≤ nMax) {T : Finset ℕ}
    (hT : T ⊆ indexSetK nMax) :
    ∃ G : AdditionDAG, G.ComputesSet T ∧ ∀ k ∈ G.nodes, k ≤ nMax := by
  refine ⟨AdditionDAG.baseLadder nMax, ?_, fun k hk ↦ AdditionDAG.le_of_mem_baseLadder hn hk⟩
  rw [AdditionDAG.computesSet_iff]
  intro t ht
  have hmem := mem_indexSetK_iff.mp (hT ht)
  exact AdditionDAG.mem_baseLadder hmem.1 hmem.2

/-- Every finite set of positive integers admits an addition sequence. -/
theorem exists_additionSequence {T : Finset ℕ} (hpos : ∀ t ∈ T, 1 ≤ t) :
    ∃ c : AdditionChain, c.IsAdditionSequence T := by
  let nMax := max 1 (T.sup id)
  have hn : 1 ≤ nMax := le_max_left _ _
  have hsub : T ⊆ indexSetK nMax := by
    intro t ht
    rw [mem_indexSetK_iff]
    exact ⟨hpos t ht, le_trans (Finset.le_sup (f := id) ht) (le_max_right _ _)⟩
  obtain ⟨G, hG, _⟩ := exists_dag_computesSet hn hsub
  refine ⟨G.toAdditionChain, ?_⟩
  rw [AdditionChain.isAdditionSequence_iff]
  intro t ht
  exact (G.mem_toAdditionChain_iff t).mpr ((G.computesSet_iff T).mp hG ht)

/-! ### Elementary Lower Bound: `⌈log₂ n⌉ ≤ l(n)` -/

/-- Entry `i` of any addition chain is bounded by `2 ^ i`. -/
theorem AdditionChain.getElem_le_two_pow (c : AdditionChain) :
    ∀ (i : ℕ) (hi : i < c.elems.length), c.elems[i] ≤ 2 ^ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases h0 : i = 0
    · subst h0
      rw [c.getElem_zero]
      simp
    · obtain ⟨j, k, hjk, hki, heq⟩ := c.step_add i hi (by omega)
      rw [heq]
      have hj_le : c.elems[j]'(by omega) ≤ 2 ^ j := ih j (by omega) (by omega)
      have hk_le : c.elems[k]'(by omega) ≤ 2 ^ k := ih k hki (by omega)
      have hp1 : 2 ^ j ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ k ≤ 2 ^ (i - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2 ^ (i - 1) + 2 ^ (i - 1) = 2 ^ i := by
        have hi1 : i = (i - 1) + 1 := by omega
        conv_rhs => rw [hi1, pow_succ]
        omega
      omega

/-- Every member of an addition chain is at most `2 ^ c.length`. -/
theorem AdditionChain.mem_le_two_pow_length (c : AdditionChain) {k : ℕ} (hk : k ∈ c.elems) :
    k ≤ 2 ^ c.length := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
  have hlen := c.length_add_one
  exact le_trans (c.getElem_le_two_pow i hi) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Elementary lower bound: `⌈log₂ n⌉ ≤ l(n)` for every `n ≥ 1`. -/
theorem clog_le_minChainLength {n : ℕ} (hn : 1 ≤ n) :
    Nat.clog 2 n ≤ minChainLength n := by
  apply le_minChainLength (exists_additionChain_computes hn)
  intro c hc
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact c.mem_le_two_pow_length (c.mem_of_computes hc)

/-- Elementary lower bound for addition sequences: if `n ∈ T`, then `⌈log₂ n⌉ ≤ l(T)`. -/
theorem clog_le_minSeqLength {T : Finset ℕ} (hpos : ∀ t ∈ T, 1 ≤ t) {n : ℕ} (hn : n ∈ T) :
    Nat.clog 2 n ≤ minSeqLength T := by
  apply le_minSeqLength (exists_additionSequence hpos)
  intro c hc
  rw [Nat.clog_le_iff_le_pow (by decide)]
  exact c.mem_le_two_pow_length ((c.isAdditionSequence_iff T).mp hc n hn)

/-! ### Binary Method Upper Bound (Repaired `main.tex:61`) and Disproof of Literal Typo -/

/-- Inductive specification of the binary-method addition DAG computing `n ≥ 1`. -/
theorem exists_binaryDAG {n : ℕ} (hn : 1 ≤ n) :
    ∃ G : AdditionDAG, n ∈ G.nodes ∧ (∀ k ∈ G.nodes, k ≤ n) ∧
      G.ops ≤ Nat.log 2 n + binaryOnes n - 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hgt
    · refine ⟨AdditionDAG.trivial, AdditionDAG.trivial.one_mem, ?_, ?_⟩
      · intro k hk
        rw [AdditionDAG.trivial_nodes] at hk
        simp only [Finset.mem_singleton] at hk
        omega
      · rw [AdditionDAG.trivial_ops]
        exact Nat.zero_le _
    · have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
      have hhalf_pos : 1 ≤ n / 2 := by omega
      obtain ⟨G, hmem, hle, hops⟩ := ih (n / 2) hhalf_lt hhalf_pos
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
        have hlo := Nat.pow_log_le_self 2 (by omega : n / 2 ≠ 0)
        have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / 2)
        have h1 : Nat.log 2 (n / 2) + 1 ≤ Nat.log 2 n := by
          rw [Nat.le_log_iff_pow_le (by decide) (by omega), pow_succ]
          omega
        have h2 : Nat.log 2 n < Nat.log 2 (n / 2) + 2 := by
          rw [Nat.log_lt_iff_lt_pow (by decide) (by omega), pow_succ, pow_succ]
          rw [pow_succ] at hhi
          omega
        omega
      have hones_pos : 1 ≤ binaryOnes (n / 2) := binaryOnes_pos hhalf_pos
      let G₁ := G.insertStep hmem hmem
      have h2m_mem : n / 2 + n / 2 ∈ G₁.nodes := G.add_mem_insertStep hmem hmem
      have hG1_ops : G₁.ops ≤ G.ops + 1 := G.insertStep_ops_le hmem hmem
      by_cases heven : n % 2 = 0
      · have hEq : n / 2 + n / 2 = n := by omega
        have hones : binaryOnes n = binaryOnes (n / 2) := by
          have hmul : n = 2 * (n / 2) := by omega
          conv_lhs => rw [hmul]
          exact binaryOnes_two_mul (by omega)
        refine ⟨G₁, hEq ▸ h2m_mem, ?_, ?_⟩
        · intro k hk
          dsimp only [G₁] at hk
          rw [G.insertStep_nodes] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · omega
          · exact le_trans (hle k hk') (by omega)
        · omega
      · have hEq : n / 2 + n / 2 + 1 = n := by omega
        have hones : binaryOnes n = binaryOnes (n / 2) + 1 := by
          have hmul : n = 2 * (n / 2) + 1 := by omega
          conv_lhs => rw [hmul]
          exact binaryOnes_two_mul_add_one (n / 2)
        let G₂ := G₁.insertStep h2m_mem G₁.one_mem
        have hG2_ops : G₂.ops ≤ G₁.ops + 1 := G₁.insertStep_ops_le h2m_mem G₁.one_mem
        refine ⟨G₂, hEq ▸ G₁.add_mem_insertStep h2m_mem G₁.one_mem, ?_, ?_⟩
        · intro k hk
          dsimp only [G₂] at hk
          rw [G₁.insertStep_nodes] at hk
          rcases Finset.mem_insert.mp hk with rfl | hk1
          · omega
          · dsimp only [G₁] at hk1
            rw [G.insertStep_nodes] at hk1
            rcases Finset.mem_insert.mp hk1 with rfl | hk'
            · omega
            · exact le_trans (hle k hk') (by omega)
        · omega

/-- Repaired binary-method upper bound (`main.tex:61`, Knuth Vol. 2):
for every $n \ge 1$, $l(n) \le \lfloor \log_2 n \rfloor + g(n) - 1$. -/
theorem minChainLength_le_binary {n : ℕ} (hn : 1 ≤ n) :
    minChainLength n ≤ Nat.log 2 n + binaryOnes n - 1 := by
  obtain ⟨G, hmem, hle, hops⟩ := exists_binaryDAG hn
  exact le_trans (minChainLength_le_of_dag G hmem hle) hops

/-- Exact minimal addition-chain length `l(3) = 2`. -/
theorem minChainLength_three : minChainLength 3 = 2 := by
  have hlo : 2 ≤ minChainLength 3 := by
    have h := clog_le_minChainLength (n := 3) (by decide)
    have hc : Nat.clog 2 3 = 2 := by decide
    omega
  have hhi : minChainLength 3 ≤ 2 := by
    have h := minChainLength_le_binary (n := 3) (by decide)
    have hlog : Nat.log 2 3 = 1 := by decide
    have hones : binaryOnes 3 = 2 := by
      have : (3 : ℕ) = 2 * 1 + 1 := by decide
      rw [this, binaryOnes_two_mul_add_one, binaryOnes_one]
    omega
  omega

/-- Exact minimal addition-chain length `l(7) = 4`. -/
theorem minChainLength_seven : minChainLength 7 = 4 := by
  have hhi : minChainLength 7 ≤ 4 := by
    have h := minChainLength_le_binary (n := 7) (by decide)
    have hlog : Nat.log 2 7 = 2 := by decide
    have hones : binaryOnes 7 = 3 := by
      have h7 : (7 : ℕ) = 2 * 3 + 1 := by decide
      have h3 : (3 : ℕ) = 2 * 1 + 1 := by decide
      rw [h7, binaryOnes_two_mul_add_one, h3, binaryOnes_two_mul_add_one, binaryOnes_one]
    omega
  have hlo : 4 ≤ minChainLength 7 := by
    apply le_minChainLength (exists_additionChain_computes (n := 7) (by decide))
    intro c hc
    by_contra hlt
    have h7_le : 7 ≤ 2 ^ c.length := c.mem_le_two_pow_length (c.mem_of_computes hc)
    have hlen_eq : c.length = 3 := by
      have : ¬ (c.length ≤ 2) := by
        intro h2
        have hp : 2 ^ c.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) h2
        omega
      omega
    have hlen4 : c.elems.length = 4 := by
      have := c.length_add_one
      omega
    have h0 : c.elems[0]'(by omega) = 1 := c.getElem_zero
    have h1 : c.elems[1]'(by omega) = 2 := by
      obtain ⟨j, k, hjk, hki, heq⟩ := c.step_add 1 (by omega) (by decide)
      have hj0 : j = 0 := by omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0
      omega
    have h3 : c.elems[3]'(by omega) = 7 := by
      have hne : c.elems ≠ [] := c.elems_ne_nil
      have hg := hc
      rw [AdditionChain.computes_iff, List.getLast?_eq_some_getLast hne, Option.some.injEq,
        List.getLast_eq_getElem] at hg
      simpa [hlen4] using hg
    have h2_val : c.elems[2]'(by omega) = 3 ∨ c.elems[2]'(by omega) = 4 := by
      obtain ⟨j, k, hjk, hki, heq⟩ := c.step_add 2 (by omega) (by decide)
      have hlt2 : c.elems[1]'(by omega) < c.elems[2]'(by omega) :=
        c.getElem_strictMono (by omega) (by omega) (by decide)
      have hj_lt : j < 2 := by omega
      interval_cases j <;> interval_cases k <;> omega
    obtain ⟨j, k, hjk, hki, heq⟩ := c.step_add 3 (by omega) (by decide)
    have hj_lt : j < 3 := by omega
    rcases h2_val with h2 | h2 <;>
      (interval_cases j <;> interval_cases k <;> omega)
  omega

/-- Disproof of the literal Section II upper bound (`main.tex:61`) at `n = 3`:
since `binaryOnes 3 = 2 = 2 ^ 1`, `log₂(g(3)) = 1 = Nat.clog 2 (binaryOnes 3)` exactly and
`⌊log₂ 3⌋ = 1 = Nat.log 2 3`, so the literal right-hand side equals `1 < 2 = minChainLength 3`. -/
theorem not_literal_section2_upper_bound_at_three :
    binaryOnes 3 = 2 ^ 1 ∧
      Nat.log 2 3 + Nat.clog 2 (binaryOnes 3) - 1 < minChainLength 3 := by
  have hones : binaryOnes 3 = 2 := by
    have : (3 : ℕ) = 2 * 1 + 1 := by decide
    rw [this, binaryOnes_two_mul_add_one, binaryOnes_one]
  refine ⟨by rw [hones]; rfl, ?_⟩
  rw [minChainLength_three, hones]
  decide

/-- Second disproof of the literal Section II upper bound (`main.tex:61`) at `n = 7`:
since `binaryOnes 7 = 3 < 2 ^ 2`, even replacing `log₂(g(7))` by its integer ceiling
`Nat.clog 2 3 = 2` yields `2 + 2 - 1 = 3 < 4 = minChainLength 7`. -/
theorem not_literal_section2_upper_bound_at_seven :
    binaryOnes 7 = 3 ∧
      Nat.log 2 7 + Nat.clog 2 (binaryOnes 7) - 1 < minChainLength 7 := by
  have hones : binaryOnes 7 = 3 := by
    have h7 : (7 : ℕ) = 2 * 3 + 1 := by decide
    have h3 : (3 : ℕ) = 2 * 1 + 1 := by decide
    rw [h7, binaryOnes_two_mul_add_one, h3, binaryOnes_two_mul_add_one, binaryOnes_one]
  refine ⟨hones, ?_⟩
  rw [minChainLength_seven, hones]
  decide

/-- Universal disproof of the literal Section II upper bound (`main.tex:61`), even when
weakened by taking the integer ceiling `Nat.clog 2 (binaryOnes n) ≥ log₂(g(n))`. -/
theorem not_literal_section2_upper_bound :
    ¬ (∀ n : ℕ, 1 ≤ n →
        minChainLength n ≤ Nat.log 2 n + Nat.clog 2 (binaryOnes n) - 1) := by
  intro h
  have h3 := h 3 (by decide)
  have hlt := not_literal_section2_upper_bound_at_three.2
  omega

/-! ### Brauer's $2^k$-ary Window Upper Bound (`main.tex:65`) -/

/-- Repeatedly double a node `x` in `G` `k` times, computing `x * 2^k` in at most `k` steps. -/
private theorem exists_double_steps (G : AdditionDAG) {x : ℕ} (hx : x ∈ G.nodes) :
    ∀ k : ℕ, ∃ G' : AdditionDAG,
      G.nodes ⊆ G'.nodes ∧
      x * 2 ^ k ∈ G'.nodes ∧
      G'.ops ≤ G.ops + k := by
  intro k
  induction k with
  | zero =>
    exact ⟨G, Finset.Subset.refl _, by simpa using hx, by omega⟩
  | succ k ih =>
    obtain ⟨G₁, hsub, hmem, hops⟩ := ih
    have hEq : x * 2 ^ k + x * 2 ^ k = x * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    refine ⟨G₁.insertStep hmem hmem,
      Finset.Subset.trans hsub (G₁.subset_insertStep_nodes hmem hmem),
      hEq ▸ G₁.add_mem_insertStep hmem hmem, ?_⟩
    have hstep := G₁.insertStep_ops_le hmem hmem
    omega

/-- Auxiliary Brauer $2^k$-ary recursion on top of `baseLadder (2^k - 1)`. -/
private theorem exists_brauer_aux {k : ℕ} (hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ G : AdditionDAG,
        (AdditionDAG.baseLadder (2 ^ k - 1)).nodes ⊆ G.nodes ∧
        n ∈ G.nodes ∧
        G.ops ≤ (2 ^ k - 2) + (k + 1) * (Nat.log 2 n / k) := by
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let B0 := AdditionDAG.baseLadder (2 ^ k - 1)
  have hB0_ops : B0.ops ≤ 2 ^ k - 2 := by
    have h := AdditionDAG.baseLadder_ops_le (2 ^ k - 1)
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hsmall : n < 2 ^ k
    · refine ⟨B0, Finset.Subset.refl _, AdditionDAG.mem_baseLadder hn (by omega), by omega⟩
    · have hge : 2 ^ k ≤ n := Nat.le_of_not_lt hsmall
      set q := n / 2 ^ k
      set r := n % 2 ^ k
      have hq_pos : 1 ≤ q := Nat.div_pos hge (by omega)
      have hq_lt : q < n := Nat.div_lt_self (by omega) (by omega)
      have hlog_q : Nat.log 2 q + k ≤ Nat.log 2 n := by
        rw [Nat.le_log_iff_pow_le (by decide) (by omega), pow_add]
        have hpq : 2 ^ Nat.log 2 q ≤ q := Nat.pow_log_le_self 2 (by omega)
        have hmul : 2 ^ Nat.log 2 q * 2 ^ k ≤ q * 2 ^ k := Nat.mul_le_mul_right _ hpq
        have hdiv : q * 2 ^ k ≤ n := Nat.div_mul_le_self n (2 ^ k)
        exact le_trans hmul hdiv
      have hdiv_step : Nat.log 2 q / k + 1 ≤ Nat.log 2 n / k := by
        have h1 : (Nat.log 2 q + k) / k ≤ Nat.log 2 n / k := Nat.div_le_div_right hlog_q
        rw [Nat.add_div_right _ (by omega)] at h1
        exact h1
      obtain ⟨G₀, hBsub, hq_mem, hops₀⟩ := ih q hq_lt hq_pos
      obtain ⟨G₁, hsub₁, hq2k_mem, hops₁⟩ := exists_double_steps G₀ hq_mem k
      have hqr : q * 2 ^ k + r = n := by
        dsimp only [q, r]
        rw [Nat.mul_comm (n / 2 ^ k) (2 ^ k)]
        exact Nat.div_add_mod n (2 ^ k)
      by_cases hr0 : r = 0
      · have hEq : q * 2 ^ k = n := by omega
        refine ⟨G₁, Finset.Subset.trans hBsub hsub₁, hEq ▸ hq2k_mem, ?_⟩
        have hmul_le : (k + 1) * (Nat.log 2 q / k + 1) ≤ (k + 1) * (Nat.log 2 n / k) :=
          Nat.mul_le_mul_left (k + 1) hdiv_step
        linarith
      · have hr_mem : r ∈ G₁.nodes :=
          hsub₁ (hBsub (AdditionDAG.mem_baseLadder (by omega) (by
            have := Nat.mod_lt n (by omega : 0 < 2 ^ k)
            omega)))
        let G₂ := G₁.insertStep hq2k_mem hr_mem
        refine ⟨G₂, Finset.Subset.trans (Finset.Subset.trans hBsub hsub₁)
            (G₁.subset_insertStep_nodes hq2k_mem hr_mem),
          hqr ▸ G₁.add_mem_insertStep hq2k_mem hr_mem, ?_⟩
        have hops₂ := G₁.insertStep_ops_le hq2k_mem hr_mem
        have hmul_le : (k + 1) * (Nat.log 2 q / k + 1) ≤ (k + 1) * (Nat.log 2 n / k) :=
          Nat.mul_le_mul_left (k + 1) hdiv_step
        linarith

/-- Non-asymptotic Brauer $2^k$-ary window upper bound (`main.tex:65`, Brauer 1939):
for every $n \ge 1$ and window width $k \ge 1$,
$l(n) \le \lfloor \log_2 n \rfloor + \lfloor \lfloor \log_2 n \rfloor / k \rfloor + 2^k - 2$. -/
theorem minChainLength_le_brauer_window {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    minChainLength n ≤ Nat.log 2 n + Nat.log 2 n / k + (2 ^ k - 2) := by
  obtain ⟨G, _, hmem, hops⟩ := exists_brauer_aux hk n hn
  have hle := minChainLength_le_of_mem_dag G hmem
  have hkmul : k * (Nat.log 2 n / k) ≤ Nat.log 2 n := Nat.mul_div_le (Nat.log 2 n) k
  have hexp : (k + 1) * (Nat.log 2 n / k) = k * (Nat.log 2 n / k) + Nat.log 2 n / k := by
    ring
  omega

/-- Explicit logarithmic Brauer upper bound (`main.tex:65`, Brauer 1939): for every $n \ge 16$,
$l(n) \le \lfloor \log_2 n \rfloor +
  4 \cdot \lfloor \log_2 n \rfloor / \lfloor \log_2 \lfloor \log_2 n \rfloor \rfloor$,
matching $l(n) \le \log_2 n + \log_2 n / \log_2 \log_2 n + O(\log_2 n / \log_2 \log_2 n)$. -/
theorem minChainLength_le_brauer_explicit {n : ℕ} (hn : 16 ≤ n) :
    (minChainLength n : ℝ) ≤
      (Nat.log 2 n : ℝ) +
        4 * ((Nat.log 2 n : ℝ) / (Nat.log 2 (Nat.log 2 n) : ℝ)) := by
  set L := Nat.log 2 n
  have hL_ge4 : 4 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  set M := Nat.log 2 L
  have hM_ge2 : 2 ≤ M := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  set k := M / 2
  have hk_ge1 : 1 ≤ k := by omega
  have hwin := minChainLength_le_brauer_window (n := n) (k := k) (by omega) hk_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_le_3k : (M : ℝ) ≤ 3 * (k : ℝ) := by
    have hnat : M ≤ 3 * k := by omega
    exact_mod_cast hnat
  have hdiv_bound : ((L / k : ℕ) : ℝ) ≤ 3 * ((L : ℝ) / (M : ℝ)) := by
    have h1 : ((L / k : ℕ) : ℝ) * (k : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self L k
    have h2 : ((L / k : ℕ) : ℝ) * (M : ℝ) ≤ 3 * (L : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (L / k)]
    rw [mul_div_assoc', le_div_iff₀ hM_pos]
    exact h2
  have h2k_bound : ((2 ^ k - 2 : ℕ) : ℝ) ≤ (L : ℝ) / (M : ℝ) := by
    have hkey : (2 ^ k - 2) * M ≤ 2 ^ M := by
      by_cases hk1 : k = 1
      · rw [hk1]
        have h0 : 2 ^ 1 - 2 = 0 := by decide
        rw [h0, zero_mul]
        exact Nat.zero_le _
      · have hmk2 : 2 ≤ M - k := by omega
        have hM_le : M ≤ 2 ^ (M - k) := by
          by_cases hmk3 : 3 ≤ M - k
          · have hpow3 : ∀ t : ℕ, 3 ≤ t → 2 * t + 1 ≤ 2 ^ t := by
              intro t
              induction t with
              | zero => intro h; omega
              | succ t iht =>
                intro ht
                by_cases ht3 : t < 3
                · have ht_eq : t = 2 := by omega
                  rw [ht_eq]; decide
                · have := iht (by omega)
                  rw [pow_succ]
                  omega
            have := hpow3 (M - k) hmk3
            omega
          · have hM_eq : M = 4 := by omega
            have hk_eq : k = 2 := by omega
            rw [hM_eq, hk_eq]
            decide
        have hsub : k + (M - k) = M := by omega
        calc (2 ^ k - 2) * M ≤ 2 ^ k * 2 ^ (M - k) := Nat.mul_le_mul (Nat.sub_le _ _) hM_le
          _ = 2 ^ (k + (M - k)) := (pow_add 2 k (M - k)).symm
          _ = 2 ^ M := by rw [hsub]
    have h2M_le_L : 2 ^ M ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hprod : ((2 ^ k - 2 : ℕ) : ℝ) * (M : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans hkey h2M_le_L
    exact (le_div_iff₀ hM_pos).mpr hprod
  have hwin_real : (minChainLength n : ℝ) ≤
      (L : ℝ) + ((L / k : ℕ) : ℝ) + ((2 ^ k - 2 : ℕ) : ℝ) := by
    exact_mod_cast hwin
  linarith

/-! ### Yao's Addition-Sequence Upper Bound (`main.tex:73`) -/

private def powTwoLadderAux : ∀ L : ℕ,
    { G : AdditionDAG // (∀ j ≤ L, 2 ^ j ∈ G.nodes) ∧ G.ops ≤ L }
  | 0 =>
    ⟨AdditionDAG.trivial,
      fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        simp,
      by simp⟩
  | L + 1 =>
    let r := powTwoLadderAux L
    let G := r.1
    have hmem : 2 ^ L ∈ G.nodes := r.2.1 L le_rfl
    ⟨G.insertStep hmem hmem,
      fun j hj ↦ by
        rw [G.insertStep_nodes]
        rcases eq_or_lt_of_le hj with rfl | hlt
        · have hEq : 2 ^ L + 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ]; ring
          rw [← hEq]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (r.2.1 j (by omega)),
      le_trans (G.insertStep_ops_le hmem hmem) (Nat.add_le_add_right r.2.2 1)⟩

/-- Powers-of-two ladder `{1, 2, 4, ..., 2^L}` computed in `L` squarings. -/
def AdditionDAG.powTwoLadder (L : ℕ) : AdditionDAG :=
  (powTwoLadderAux L).1

/-- Every power `2 ^ j` (`j ≤ L`) belongs to `AdditionDAG.powTwoLadder L`. -/
theorem AdditionDAG.pow_mem_powTwoLadder {L j : ℕ} (hj : j ≤ L) :
    2 ^ j ∈ (AdditionDAG.powTwoLadder L).nodes :=
  (powTwoLadderAux L).2.1 j hj

/-- `AdditionDAG.powTwoLadder L` uses at most `L` operations. -/
theorem AdditionDAG.powTwoLadder_ops_le (L : ℕ) :
    (AdditionDAG.powTwoLadder L).ops ≤ L :=
  (powTwoLadderAux L).2.2

private theorem list_map_toList_sum {α : Type*} (s : Finset α) (f : α → ℕ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Summing a nonempty finite list of already-available nodes adds at most `l.length - 1`
operations to an `AdditionDAG`. -/
private theorem exists_sum_list_steps (G : AdditionDAG) :
    ∀ (l : List ℕ), l ≠ [] → (∀ a ∈ l, a ∈ G.nodes) →
      ∃ G' : AdditionDAG,
        G.nodes ⊆ G'.nodes ∧
        l.sum ∈ G'.nodes ∧
        G'.ops ≤ G.ops + (l.length - 1) := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hall
    cases t with
    | nil =>
      refine ⟨G, Finset.Subset.refl _, ?_, by simp⟩
      simpa using hall a (by simp)
    | cons b t' =>
      obtain ⟨G₁, hsub₁, hsum₁, hops₁⟩ := ih (by simp) (fun x hx ↦ hall x (by simp [hx]))
      have ha₁ : a ∈ G₁.nodes := hsub₁ (hall a (by simp))
      refine ⟨G₁.insertStep ha₁ hsum₁,
        Finset.Subset.trans hsub₁ (G₁.subset_insertStep_nodes ha₁ hsum₁), ?_, ?_⟩
      · simpa [List.sum_cons] using G₁.add_mem_insertStep ha₁ hsum₁
      · have hstep := G₁.insertStep_ops_le ha₁ hsum₁
        simp only [List.length_cons] at hops₁ ⊢
        omega

/-- Summing a finite list of optional sums (representing bucket sums for `u = 1, ..., B`):
given `G` containing every nonzero bucket value `S u` for `1 ≤ u ≤ B`, we can compute
`∑ u ∈ Icc 1 B, u * S u` (when positive) using at most `2 * B` extra operations via the
Yao suffix-sum identity `∑_{u=1}^B u * S u = ∑_{u=1}^B (∑_{v=u}^B S v)`. -/
private theorem exists_yao_bucket_combine (G : AdditionDAG) (S : ℕ → ℕ) :
    ∀ B : ℕ, (∀ u, 1 ≤ u → u ≤ B → S u = 0 ∨ S u ∈ G.nodes) →
      ∃ G' : AdditionDAG,
        G.nodes ⊆ G'.nodes ∧
        (∀ u, 1 ≤ u → u ≤ B →
          (∑ v ∈ Finset.Icc u B, S v) = 0 ∨ (∑ v ∈ Finset.Icc u B, S v) ∈ G'.nodes) ∧
        G'.ops ≤ G.ops + B := by
  intro B
  induction B with
  | zero =>
    intro _
    exact ⟨G, Finset.Subset.refl _, fun u hu1 hu0 ↦ by omega, by omega⟩
  | succ B _ =>
    intro hS
    -- Build suffix sums from B+1 down to 1 by induction on m = B + 1 - u
    suffices haux : ∀ m ≤ B + 1,
        ∃ G' : AdditionDAG,
          G.nodes ⊆ G'.nodes ∧
          (∀ u, B + 2 - m ≤ u → u ≤ B + 1 →
            (∑ v ∈ Finset.Icc u (B + 1), S v) = 0 ∨
              (∑ v ∈ Finset.Icc u (B + 1), S v) ∈ G'.nodes) ∧
          G'.ops ≤ G.ops + m by
      obtain ⟨G', hsub, hmem, hops⟩ := haux (B + 1) le_rfl
      refine ⟨G', hsub, fun u hu1 huB ↦ hmem u (by omega) huB, hops⟩
    intro m hm
    induction m with
    | zero =>
      exact ⟨G, Finset.Subset.refl _, fun u hu1 hu2 ↦ by omega, by omega⟩
    | succ m ihm =>
      obtain ⟨G₁, hsub₁, hmem₁, hops₁⟩ := ihm (by omega)
      set u₀ := B + 1 - m
      have hu₀_ge : 1 ≤ u₀ := by omega
      have hu₀_le : u₀ ≤ B + 1 := by omega
      have hsplit : ∑ v ∈ Finset.Icc u₀ (B + 1), S v =
          S u₀ + ∑ v ∈ Finset.Icc (u₀ + 1) (B + 1), S v := by
        have hIcc : Finset.Icc u₀ (B + 1) = insert u₀ (Finset.Icc (u₀ + 1) (B + 1)) := by
          ext v
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have htail : (∑ v ∈ Finset.Icc (u₀ + 1) (B + 1), S v) = 0 ∨
          (∑ v ∈ Finset.Icc (u₀ + 1) (B + 1), S v) ∈ G₁.nodes := by
        by_cases hm0 : m = 0
        · left
          have hEmpty : Finset.Icc (u₀ + 1) (B + 1) = ∅ := by
            ext v
            simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
            omega
          rw [hEmpty, Finset.sum_empty]
        · exact hmem₁ (u₀ + 1) (by omega) (by omega)
      have hhead : S u₀ = 0 ∨ S u₀ ∈ G₁.nodes := by
        rcases hS u₀ hu₀_ge hu₀_le with h0 | hm_g
        · exact Or.inl h0
        · exact Or.inr (hsub₁ hm_g)
      rcases hhead with hS0 | hSmem
      · refine ⟨G₁, hsub₁, fun u hu1 hu2 ↦ ?_, by omega⟩
        rcases eq_or_lt_of_le (by omega : u₀ ≤ u) with rfl | hgt
        · rw [hsplit, hS0, zero_add]
          exact htail
        · exact hmem₁ u (by omega) hu2
      · rcases htail with hT0 | hTmem
        · refine ⟨G₁, hsub₁, fun u hu1 hu2 ↦ ?_, by omega⟩
          rcases eq_or_lt_of_le (by omega : u₀ ≤ u) with rfl | hgt
          · rw [hsplit, hT0, add_zero]
            exact Or.inr hSmem
          · exact hmem₁ u (by omega) hu2
        · refine ⟨G₁.insertStep hSmem hTmem,
            Finset.Subset.trans hsub₁ (G₁.subset_insertStep_nodes hSmem hTmem),
            fun u hu1 hu2 ↦ ?_, ?_⟩
          · rcases eq_or_lt_of_le (by omega : u₀ ≤ u) with rfl | hgt
            · rw [hsplit]
              exact Or.inr (G₁.add_mem_insertStep hSmem hTmem)
            · rcases hmem₁ u (by omega) hu2 with h0 | hM
              · exact Or.inl h0
              · exact Or.inr (G₁.subset_insertStep_nodes hSmem hTmem hM)
          · have hstep := G₁.insertStep_ops_le hSmem hTmem
            omega

/-- Summation-by-parts identity:
`∑ u ∈ Icc 1 B, ∑ v ∈ Icc u B, S v = ∑ v ∈ Icc 1 B, v * S v`. -/
private theorem sum_suffix_eq_weighted (S : ℕ → ℕ) (B : ℕ) :
    ∑ u ∈ Finset.Icc 1 B, ∑ v ∈ Finset.Icc u B, S v =
      ∑ v ∈ Finset.Icc 1 B, v * S v := by
  induction B with
  | zero => simp
  | succ B ih =>
    have hIcc : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : B + 1 ∉ Finset.Icc 1 B := by simp
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hself : Finset.Icc (B + 1) (B + 1) = {B + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hself, Finset.sum_singleton]
    have hinner : ∀ u ∈ Finset.Icc 1 B,
        ∑ v ∈ Finset.Icc u (B + 1), S v =
          (∑ v ∈ Finset.Icc u B, S v) + S (B + 1) := by
      intro u hu
      have hu' := Finset.mem_Icc.mp hu
      have hI : Finset.Icc u (B + 1) = insert (B + 1) (Finset.Icc u B) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih]
    have hcard : (Finset.Icc 1 B).card = B := by simp
    rw [Finset.sum_const, hcard, smul_eq_mul]
    ring

/-- Base-$2^k$ decomposition of any `t < (2 ^ k) ^ m`. -/
private theorem base_pow_two_decomp {k : ℕ} :
    ∀ (m t : ℕ), t < (2 ^ k) ^ m →
      t = ∑ j ∈ Finset.range m, ((t / (2 ^ k) ^ j) % 2 ^ k) * (2 ^ k) ^ j := by
  intro m
  induction m with
  | zero =>
    intro t ht
    simp at ht
    simp [ht]
  | succ m ih =>
    intro t ht
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hq_lt : t / 2 ^ k < (2 ^ k) ^ m := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ] at ht
    have hih := ih (t / 2 ^ k) hq_lt
    have hterm : ∀ j ∈ Finset.range m,
        ((t / (2 ^ k) ^ (j + 1)) % 2 ^ k) * (2 ^ k) ^ (j + 1) =
          (((t / 2 ^ k) / (2 ^ k) ^ j) % 2 ^ k * (2 ^ k) ^ j) * 2 ^ k := by
      intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← hih]
    have := Nat.div_add_mod t (2 ^ k)
    linarith [Nat.mul_comm (2 ^ k) (t / 2 ^ k)]

/-- Adding a single target `t ∈ [1, N]` to any `AdditionDAG` that already contains the powers
`{2^0, ..., 2^(Nat.log 2 N)}` takes at most `Nat.log 2 N / k + 2 ^ (k + 1)` extra operations
(Yao 1976 bucket method, `main.tex:73`). -/
private theorem exists_yao_single_target (G : AdditionDAG) {N t k : ℕ}
    (ht1 : 1 ≤ t) (htN : t ≤ N) (hk : 1 ≤ k)
    (hpow : ∀ j ≤ Nat.log 2 N, 2 ^ j ∈ G.nodes) :
    ∃ G' : AdditionDAG,
      G.nodes ⊆ G'.nodes ∧
      t ∈ G'.nodes ∧
      G'.ops ≤ G.ops + (Nat.log 2 N / k + 2 ^ (k + 1)) := by
  set L := Nat.log 2 N
  set m := L / k + 1
  set B := 2 ^ k - 1
  have hlt_pow : t < (2 ^ k) ^ m := by
    have ht_lt : t < 2 ^ (L + 1) :=
      lt_of_le_of_lt htN (Nat.lt_pow_succ_log_self (by decide) N)
    have hkm : L + 1 ≤ k * m := by
      have hmod := Nat.div_add_mod L k
      have hmlt := Nat.mod_lt L (by omega : 0 < k)
      have : k * m = k * (L / k) + k := by dsimp [m]; ring
      omega
    calc t < 2 ^ (L + 1) := ht_lt
      _ ≤ 2 ^ (k * m) := Nat.pow_le_pow_right (by decide) hkm
      _ = (2 ^ k) ^ m := by rw [pow_mul]
  let d : ℕ → ℕ := fun j ↦ (t / (2 ^ k) ^ j) % 2 ^ k
  let S : ℕ → ℕ := fun u ↦
    ∑ j ∈ (Finset.range m).filter (fun j ↦ d j = u), 2 ^ (k * j)
  -- Every j < m with d j > 0 has k * j ≤ L (hence 2 ^ (k * j) ∈ G.nodes)
  have hkj_le : ∀ j ∈ Finset.range m, 1 ≤ d j → k * j ≤ L := by
    intro j _ hdj
    by_contra hgt
    have hge : L + 1 ≤ k * j := by omega
    have hdiv0 : t / (2 ^ k) ^ j = 0 := by
      apply Nat.div_eq_of_lt
      have ht_lt : t < 2 ^ (L + 1) :=
        lt_of_le_of_lt htN (Nat.lt_pow_succ_log_self (by decide) N)
      calc t < 2 ^ (L + 1) := ht_lt
        _ ≤ 2 ^ (k * j) := Nat.pow_le_pow_right (by decide) hge
        _ = (2 ^ k) ^ j := by rw [pow_mul]
    have : d j = 0 := by dsimp [d]; rw [hdiv0]; simp
    omega
  -- Step 1: Build all bucket sums S u for 1 ≤ u ≤ B
  have hstep1 : ∀ r ≤ B,
      ∃ G₁ : AdditionDAG,
        G.nodes ⊆ G₁.nodes ∧
        (∀ u, 1 ≤ u → u ≤ r → S u = 0 ∨ S u ∈ G₁.nodes) ∧
        G₁.ops ≤ G.ops +
          ∑ u ∈ Finset.Icc 1 r, ((Finset.range m).filter (fun j ↦ d j = u)).card := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨G, Finset.Subset.refl _, fun u hu1 hu0 ↦ by omega, by simp⟩
    | succ r ihr =>
      intro hr
      obtain ⟨G₁, hsub₁, hmem₁, hops₁⟩ := ihr (by omega)
      set J := (Finset.range m).filter (fun j ↦ d j = r + 1)
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      by_cases hJ : J = ∅
      · refine ⟨G₁, hsub₁, fun u hu1 hur ↦ ?_, by omega⟩
        rcases eq_or_lt_of_le hur with rfl | hlt
        · left
          dsimp [S]
          have : (Finset.range m).filter (fun j ↦ d j = r + 1) = ∅ := hJ
          rw [this, Finset.sum_empty]
        · exact hmem₁ u hu1 (by omega)
      · let l := (J.toList).map (fun j ↦ 2 ^ (k * j))
        have hl_ne : l ≠ [] := by
          intro h
          have : J.toList = [] := List.map_eq_nil_iff.mp h
          exact hJ (Finset.toList_eq_nil.mp this)
        have hl_mem : ∀ a ∈ l, a ∈ G₁.nodes := by
          intro a ha
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
          have hjJ : j ∈ J := Finset.mem_toList.mp hj
          have hjf := Finset.mem_filter.mp hjJ
          exact hsub₁ (hpow (k * j) (hkj_le j hjf.1 (by omega)))
        obtain ⟨G₂, hsub₂, hsum₂, hops₂⟩ := exists_sum_list_steps G₁ l hl_ne hl_mem
        have hl_sum : l.sum = S (r + 1) := by
          dsimp [l, S, J]
          exact list_map_toList_sum _ _
        have hl_len : l.length = J.card := by
          dsimp [l]
          rw [List.length_map, Finset.length_toList]
        refine ⟨G₂, Finset.Subset.trans hsub₁ hsub₂, fun u hu1 hur ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hur with rfl | hlt
          · exact Or.inr (hl_sum ▸ hsum₂)
          · rcases hmem₁ u hu1 (by omega) with h0 | hm1
            · exact Or.inl h0
            · exact Or.inr (hsub₂ hm1)
        · dsimp only [J] at hl_len
          omega
  obtain ⟨G₁, hsub₁, hS₁, hops₁⟩ := hstep1 B le_rfl
  -- Bound the total card of disjoint buckets ≤ m = L / k + 1
  have hsum_card : ∑ u ∈ Finset.Icc 1 B,
      ((Finset.range m).filter (fun j ↦ d j = u)).card ≤ m := by
    have hbi : (Finset.Icc 1 B).biUnion (fun u ↦ (Finset.range m).filter (fun j ↦ d j = u)) ⊆
        Finset.range m := by
      intro j hj
      obtain ⟨_, _, hjf⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hjf).1
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 B : Set ℕ)
        (fun u ↦ (Finset.range m).filter (fun j ↦ d j = u)) := by
      intro u₁ _ u₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      exact hne (h1.symm.trans h2)
    rw [← Finset.card_biUnion hdisj]
    exact le_trans (Finset.card_le_card hbi) (by simp)
  -- Step 2: Build suffix sums T u = ∑_{v=u}^B S v in ≤ B ops
  obtain ⟨G₂, hsub₂, hT₂, hops₂⟩ := exists_yao_bucket_combine G₁ S B hS₁
  -- Step 3: Sum all nonzero T u for u ∈ Icc 1 B in ≤ B ops
  let Tval : ℕ → ℕ := fun u ↦ ∑ v ∈ Finset.Icc u B, S v
  have ht_eq_sum : t = ∑ u ∈ Finset.Icc 1 B, Tval u := by
    rw [sum_suffix_eq_weighted S B]
    rw [base_pow_two_decomp m t hlt_pow]
    have hpow_eq : ∀ j ∈ Finset.range m, d j * (2 ^ k) ^ j = d j * 2 ^ (k * j) := by
      intro j _; rw [pow_mul]
    rw [Finset.sum_congr rfl hpow_eq]
    have hpart : ∑ j ∈ Finset.range m, d j * 2 ^ (k * j) =
        ∑ u ∈ Finset.range (2 ^ k),
          ∑ j ∈ (Finset.range m).filter (fun j ↦ d j = u), d j * 2 ^ (k * j) := by
      symm
      apply Finset.sum_fiberwise_of_maps_to
      intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [hpart]
    have hrange : Finset.range (2 ^ k) = insert 0 (Finset.Icc 1 B) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hzero : ∑ j ∈ (Finset.range m).filter (fun j ↦ d j = 0), d j * 2 ^ (k * j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [(Finset.mem_filter.mp hj).2, zero_mul]
    rw [hzero, zero_add]
    apply Finset.sum_congr rfl
    intro u _
    have hconst : ∀ j ∈ (Finset.range m).filter (fun j ↦ d j = u),
        d j * 2 ^ (k * j) = u * 2 ^ (k * j) := by
      intro j hj; rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum]
  let nonz := ((Finset.Icc 1 B).filter (fun u ↦ Tval u ≠ 0)).toList.map Tval
  have hnonz_sum : nonz.sum = t := by
    rw [ht_eq_sum]
    dsimp [nonz]
    rw [list_map_toList_sum]
    exact Finset.sum_filter_ne_zero (s := Finset.Icc 1 B) (f := Tval)
  have hnonz_ne : nonz ≠ [] := by
    intro h
    rw [h, List.sum_nil] at hnonz_sum
    omega
  have hnonz_mem : ∀ a ∈ nonz, a ∈ G₂.nodes := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have huf := Finset.mem_filter.mp (Finset.mem_toList.mp hu)
    have huIcc := Finset.mem_Icc.mp huf.1
    exact (hT₂ u huIcc.1 huIcc.2).resolve_left huf.2
  obtain ⟨G₃, hsub₃, hsum₃, hops₃⟩ := exists_sum_list_steps G₂ nonz hnonz_ne hnonz_mem
  have hnonz_len : nonz.length ≤ B := by
    dsimp [nonz]
    rw [List.length_map, Finset.length_toList]
    exact le_trans (Finset.card_filter_le _ _) (by simp)
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  refine ⟨G₃, Finset.Subset.trans (Finset.Subset.trans hsub₁ hsub₂) hsub₃,
    hnonz_sum ▸ hsum₃, ?_⟩
  omega

/-- Non-asymptotic Yao addition-sequence upper bound (`main.tex:73`, Yao 1976):
for every $N$, target set $T \subseteq \{1, \dots, N\}$, and window width $k \ge 1$,
$l(T) \le \lfloor \log_2 N \rfloor +
  |T| \cdot (\lfloor \lfloor \log_2 N \rfloor / k \rfloor + 2^{k+1})$. -/
theorem minSeqLength_le_yao_window {N k : ℕ} (hk : 1 ≤ k)
    {T : Finset ℕ} (hT : T ⊆ indexSetK N) :
    minSeqLength T ≤ Nat.log 2 N + T.card * (Nat.log 2 N / k + 2 ^ (k + 1)) := by
  suffices hdag : ∀ S : Finset ℕ, S ⊆ indexSetK N →
      ∃ G : AdditionDAG,
        (AdditionDAG.powTwoLadder (Nat.log 2 N)).nodes ⊆ G.nodes ∧
        G.ComputesSet S ∧
        G.ops ≤ Nat.log 2 N + S.card * (Nat.log 2 N / k + 2 ^ (k + 1)) by
    obtain ⟨G, _, hcomp, hops⟩ := hdag T hT
    exact le_trans (minSeqLength_le_of_dag G hcomp) hops
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _
    refine ⟨AdditionDAG.powTwoLadder (Nat.log 2 N), Finset.Subset.refl _, ?_,
      by simpa using AdditionDAG.powTwoLadder_ops_le (Nat.log 2 N)⟩
    rw [AdditionDAG.computesSet_iff]
    exact Finset.empty_subset _
  | insert t S htS ih =>
    intro hsub
    have hS : S ⊆ indexSetK N := Finset.Subset.trans (Finset.subset_insert t S) hsub
    have ht : t ∈ indexSetK N := hsub (Finset.mem_insert_self t S)
    have ht_bounds := mem_indexSetK_iff.mp ht
    obtain ⟨G₁, hpow₁, hcomp₁, hops₁⟩ := ih hS
    obtain ⟨G₂, hsub₂, ht₂, hops₂⟩ := exists_yao_single_target G₁ ht_bounds.1 ht_bounds.2 hk
      (fun j hj ↦ hpow₁ (AdditionDAG.pow_mem_powTwoLadder hj))
    refine ⟨G₂, Finset.Subset.trans hpow₁ hsub₂, ?_, ?_⟩
    · rw [AdditionDAG.computesSet_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact ht₂
      · exact hsub₂ ((G₁.computesSet_iff S).mp hcomp₁ hxS)
    · rw [Finset.card_insert_of_notMem htS]
      have hmul : (S.card + 1) * (Nat.log 2 N / k + 2 ^ (k + 1)) =
          S.card * (Nat.log 2 N / k + 2 ^ (k + 1)) + (Nat.log 2 N / k + 2 ^ (k + 1)) := by
        ring
      omega

/-- Explicit logarithmic Yao upper bound (`main.tex:73`): for every $N \ge 16$ and
$T \subseteq \{1, \dots, N\}$,
$l(T) \le \lfloor \log_2 N \rfloor +
  7 \cdot (\lfloor \log_2 N \rfloor /
    \lfloor \log_2 \lfloor \log_2 N \rfloor \rfloor) \cdot |T|$. -/
theorem minSeqLength_le_yao_explicit {N : ℕ} (hN : 16 ≤ N)
    {T : Finset ℕ} (hT : T ⊆ indexSetK N) :
    (minSeqLength T : ℝ) ≤
      (Nat.log 2 N : ℝ) +
        7 * ((Nat.log 2 N : ℝ) / (Nat.log 2 (Nat.log 2 N) : ℝ)) * (T.card : ℝ) := by
  set L := Nat.log 2 N
  have hL_ge4 : 4 ≤ L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  set M := Nat.log 2 L
  have hM_ge2 : 2 ≤ M := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  set k := M / 2
  have hk_ge1 : 1 ≤ k := by omega
  have hwin := minSeqLength_le_yao_window (N := N) (k := k) hk_ge1 hT
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hdiv_bound : ((L / k : ℕ) : ℝ) ≤ 3 * ((L : ℝ) / (M : ℝ)) := by
    have h1 : ((L / k : ℕ) : ℝ) * (k : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self L k
    have hM_le_3k : (M : ℝ) ≤ 3 * (k : ℝ) := by
      have hnat : M ≤ 3 * k := by omega
      exact_mod_cast hnat
    have h2 : ((L / k : ℕ) : ℝ) * (M : ℝ) ≤ 3 * (L : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (L / k)]
    rw [mul_div_assoc', le_div_iff₀ hM_pos]
    exact h2
  have h2k_bound : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 4 * ((L : ℝ) / (M : ℝ)) := by
    have hkey : 2 ^ (k + 1) * M ≤ 4 * 2 ^ M := by
      have hsub : k + (M - k) = M := by omega
      have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      have hM_le : M ≤ 2 * 2 ^ (M - k) := by
        have hpow : ∀ t : ℕ, 1 ≤ t → 2 * t + 1 ≤ 2 * 2 ^ t := by
          intro t
          induction t with
          | zero => intro h; omega
          | succ t iht =>
            intro ht
            by_cases ht1 : t = 0
            · subst ht1; decide
            · have := iht (by omega)
              rw [pow_succ]
              omega
        have hmk1 : 1 ≤ M - k := by omega
        have := hpow (M - k) hmk1
        omega
      calc 2 ^ (k + 1) * M = 2 * 2 ^ k * M := by rw [h2k1]
        _ ≤ 2 * 2 ^ k * (2 * 2 ^ (M - k)) := Nat.mul_le_mul_left _ hM_le
        _ = 4 * (2 ^ k * 2 ^ (M - k)) := by ring
        _ = 4 * 2 ^ (k + (M - k)) := by rw [← pow_add]
        _ = 4 * 2 ^ M := by rw [hsub]
    have h2M_le_L : 2 ^ M ≤ L := Nat.pow_log_le_self 2 (by omega)
    have hprod : ((2 ^ (k + 1) : ℕ) : ℝ) * (M : ℝ) ≤ 4 * (L : ℝ) := by
      exact_mod_cast le_trans hkey (Nat.mul_le_mul_left 4 h2M_le_L)
    rw [mul_div_assoc', le_div_iff₀ hM_pos]
    exact hprod
  have hper_term : ((L / k + 2 ^ (k + 1) : ℕ) : ℝ) ≤ 7 * ((L : ℝ) / (M : ℝ)) := by
    rw [Nat.cast_add]
    linarith
  have hwin_real : (minSeqLength T : ℝ) ≤
      (L : ℝ) + (T.card : ℝ) * ((L / k + 2 ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hwin
  nlinarith [Nat.cast_nonneg (α := ℝ) T.card]

end

end Papers.arxiv_2306_15002
