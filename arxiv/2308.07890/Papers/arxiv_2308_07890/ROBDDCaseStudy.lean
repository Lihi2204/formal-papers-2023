module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiqi Zhao, Ziyan An, Meiyi Ma, Taylor
   Johnson, "EduSAT: A Pedagogical Tool for Theory and Applications of Boolean Satisfiability",
   arXiv:2308.07890, https://arxiv.org/abs/2308.07890. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07890.ROBDD
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Section 4 ROBDD Variable-Ordering Case Study

Formalizes the Section 4 ROBDD case study (`main.tex:165-184`) of `arXiv:2308.07890` for the
formula
`f(x₀, …, x₇) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ (x₄ ∧ x₅) ∨ (x₆ ∧ x₇)`
and its general `2k`-variable family `pairOrFormula k = ⋁_{i < k} (x_{2i} ∧ x_{2i+1})`.

Using Bryant's canonicity theorem (`robdd_card_eq`), we prove exact canonical ROBDD node counts
under three variable orderings:

* Forward adjacent order `x₀, …, x_{2k-1}` (`fig:image3`): exactly `2k + 2` nodes (`10` at `k = 4`).
* Reverse adjacent order `x_{2k-1}, …, x₀` (`fig:image4`): exactly `2k + 2` nodes (`10` at `k = 4`).
* Interleaved order `x₀, x₂, …, x_{2k-2}, x₁, x₃, …, x_{2k-1}`: exactly `2^(k + 1)` nodes
  (`32` at `k = 4`), contrasting with the `2^(2k)` (`256`) truth-table rows (`main.tex:167`).

## Main definitions

* `Papers.arxiv_2308_07890.pairOrFormula`, `Papers.arxiv_2308_07890.edusatCaseStudyFormula`:
  the general `k`-pair disjunction of conjunctions and EduSAT's 8-variable instance.
* `Papers.arxiv_2308_07890.orderForward`, `Papers.arxiv_2308_07890.orderReverse`,
  `Papers.arxiv_2308_07890.orderInterleaved`: the three variable orderings.

## Main results

* `Papers.arxiv_2308_07890.pairOrFormula_robdd_card_forward`,
  `Papers.arxiv_2308_07890.pairOrFormula_robdd_card_reverse`,
  `Papers.arxiv_2308_07890.pairOrFormula_robdd_card_interleaved`: exact canonical ROBDD sizes
  for all `k ≥ 1`.
* `Papers.arxiv_2308_07890.edusatCaseStudy_robdd_sizes`: exact Section 4 specialization
  (`10`, `10`, `32` ROBDD nodes vs `256` truth-table rows).
-/

public section

namespace Papers.arxiv_2308_07890

open Cslib.BranchingPrograms

/-! ### The Section 4 formula family and variable orderings (`main.tex:167`) -/

/-- The `2k`-variable paired-conjunction formula
`f_k(x) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ … ∨ (x_{2k-2} ∧ x_{2k-1})`. -/
def pairOrFormula (k : ℕ) (x : Fin (2 * k) → Bool) : Bool :=
  (List.finRange k).any fun i => x ⟨2 * i.val, by omega⟩ && x ⟨2 * i.val + 1, by omega⟩

/-- Characterization of `pairOrFormula k x = true`. -/
theorem pairOrFormula_eq_true_iff (k : ℕ) (x : Fin (2 * k) → Bool) :
    pairOrFormula k x = true ↔
      ∃ i : Fin k, x ⟨2 * i.val, by omega⟩ = true ∧ x ⟨2 * i.val + 1, by omega⟩ = true := by
  simp [pairOrFormula]

/-- EduSAT's exact Section 4 case-study formula (`main.tex:167`):
`f(x₀, …, x₇) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ (x₄ ∧ x₅) ∨ (x₆ ∧ x₇)`. -/
def edusatCaseStudyFormula (x : Fin 8 → Bool) : Bool :=
  (x 0 && x 1) || (x 2 && x 3) || (x 4 && x 5) || (x 6 && x 7)

/-- `edusatCaseStudyFormula` is the `k = 4` instance of `pairOrFormula`. -/
theorem edusatCaseStudyFormula_eq_pairOrFormula :
    edusatCaseStudyFormula = pairOrFormula 4 := by
  funext x
  simp only [edusatCaseStudyFormula, pairOrFormula]
  simp [List.finRange, Bool.or_assoc]

/-- Forward variable ordering `x₀, x₁, …, x_{2k-1}` (`fig:image3`, `main.tex:175`). -/
def orderForward (k : ℕ) : Equiv.Perm (Fin (2 * k)) :=
  Equiv.refl (Fin (2 * k))

/-- Reversed variable ordering `x_{2k-1}, …, x₁, x₀` (`fig:image4`, `main.tex:181`). -/
def orderReverse (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun i := ⟨2 * k - 1 - i.val, by omega⟩
  invFun i := ⟨2 * k - 1 - i.val, by omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv i := by ext; dsimp; omega

/-- Interleaved variable ordering `x₀, x₂, …, x_{2k-2}, x₁, x₃, …, x_{2k-1}` placing all even
variables before all odd variables. -/
def orderInterleaved (k : ℕ) : Equiv.Perm (Fin (2 * k)) where
  toFun i :=
    if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩
    else ⟨k + i.val / 2, by omega⟩
  invFun j :=
    if hj : j.val < k then ⟨2 * j.val, by omega⟩
    else ⟨2 * (j.val - k) + 1, by have := j.isLt; omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceIte]
      have hlt : i.val / 2 < k := by omega
      simp only [hlt, ↓reduceDIte]
      omega
    · simp only [h, ↓reduceIte]
      have hge : ¬ k + i.val / 2 < k := by omega
      simp only [hge, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    dsimp only
    by_cases h : j.val < k
    · simp only [h, ↓reduceDIte]
      have hev : (2 * j.val) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      omega
    · simp only [h, ↓reduceDIte]
      have hodd : ¬ (2 * (j.val - k) + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte]
      omega

/-- Level of an even variable under `orderInterleaved k`. -/
theorem orderInterleaved_even (k : ℕ) (r : Fin k) :
    (orderInterleaved k ⟨2 * r.val, by omega⟩).val = r.val := by
  simp only [orderInterleaved, Equiv.coe_fn_mk]
  have hev : (2 * r.val) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  omega

/-- Level of an odd variable under `orderInterleaved k`. -/
theorem orderInterleaved_odd (k : ℕ) (r : Fin k) :
    (orderInterleaved k ⟨2 * r.val + 1, by omega⟩).val = k + r.val := by
  simp only [orderInterleaved, Equiv.coe_fn_mk]
  have hodd : ¬ (2 * r.val + 1) % 2 = 0 := by omega
  simp only [hodd, ↓reduceIte]
  omega

/-- `pairOrFormula k` is invariant under reversing the variable order. -/
theorem pairOrFormula_comp_orderReverse (k : ℕ) (x : Fin (2 * k) → Bool) :
    pairOrFormula k (x ∘ orderReverse k) = pairOrFormula k x := by
  rw [Bool.eq_iff_iff, pairOrFormula_eq_true_iff, pairOrFormula_eq_true_iff]
  constructor
  · rintro ⟨i, h₁, h₂⟩
    refine ⟨⟨k - 1 - i.val, by omega⟩, ?_, ?_⟩
    · have heq : (⟨2 * (k - 1 - i.val), by omega⟩ : Fin (2 * k)) =
          orderReverse k ⟨2 * i.val + 1, by omega⟩ := by
        ext; simp only [orderReverse, Equiv.coe_fn_mk]; omega
      rw [heq]; exact h₂
    · have heq : (⟨2 * (k - 1 - i.val) + 1, by omega⟩ : Fin (2 * k)) =
          orderReverse k ⟨2 * i.val, by omega⟩ := by
        ext; simp only [orderReverse, Equiv.coe_fn_mk]; omega
      rw [heq]; exact h₁
  · rintro ⟨i, h₁, h₂⟩
    refine ⟨⟨k - 1 - i.val, by omega⟩, ?_, ?_⟩
    · have heq : orderReverse k ⟨2 * (k - 1 - i.val), by omega⟩ =
          ⟨2 * i.val + 1, by omega⟩ := by
        ext; simp only [orderReverse, Equiv.coe_fn_mk]; omega
      simpa [Function.comp_apply, heq] using h₂
    · have heq : orderReverse k ⟨2 * (k - 1 - i.val) + 1, by omega⟩ =
          ⟨2 * i.val, by omega⟩ := by
        ext; simp only [orderReverse, Equiv.coe_fn_mk]; omega
      simpa [Function.comp_apply, heq] using h₁

/-! ### Exact `2k + 2`-node ROBDD for adjacent forward and reverse orders -/

/-- Nodes of the canonical forward-order ROBDD for `pairOrFormula k`. -/
inductive PairForwardNode (k : ℕ) : Type
  /-- Terminal node (`⊥` or `⊤`). -/
  | terminal (b : Bool)
  /-- Decision node testing `x_{2i}`. -/
  | first (i : Fin k)
  /-- Decision node testing `x_{2i+1}` given `x_{2i} = true`. -/
  | second (i : Fin k)
  deriving DecidableEq

/-- Explicit equivalence `PairForwardNode k ≃ Bool ⊕ (Fin k ⊕ Fin k)` for cardinality. -/
def pairForwardNodeEquiv (k : ℕ) : PairForwardNode k ≃ Bool ⊕ (Fin k ⊕ Fin k) where
  toFun
    | .terminal b => .inl b
    | .first i => .inr (.inl i)
    | .second i => .inr (.inr i)
  invFun
    | .inl b => .terminal b
    | .inr (.inl i) => .first i
    | .inr (.inr i) => .second i
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with b | (i | i) <;> rfl

instance instFintypePairForwardNode (k : ℕ) : Fintype (PairForwardNode k) :=
  Fintype.ofEquiv _ (pairForwardNodeEquiv k).symm

/-- `PairForwardNode k` has exactly `2 * k + 2` nodes (`2k` decision nodes plus `2` terminals). -/
theorem card_pairForwardNode (k : ℕ) : Fintype.card (PairForwardNode k) = 2 * k + 2 := by
  rw [Fintype.card_congr (pairForwardNodeEquiv k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin]
  omega

private def nextFirst (k : ℕ) (j : ℕ) : PairForwardNode k :=
  if h : j < k then .first ⟨j, h⟩ else .terminal false

private def pairForwardStep (k : ℕ) :
    PairForwardNode k → BranchingProgram.Step (Fin (2 * k)) Bool (PairForwardNode k)
  | .terminal b => .sink b
  | .first i =>
    .branch ⟨2 * i.val, by omega⟩ fun b => if b then .second i else nextFirst k (i.val + 1)
  | .second i =>
    .branch ⟨2 * i.val + 1, by omega⟩ fun b =>
      if b then .terminal true else nextFirst k (i.val + 1)

private theorem reach_first_of_le (k : ℕ) (hk : 1 ≤ k) :
    ∀ j (hj : j < k), BDDReachable (pairForwardStep k) (.first ⟨0, hk⟩) (.first ⟨j, hj⟩)
  | 0, _ => .refl _
  | j + 1, hj => by
    have ih := reach_first_of_le k hk j (by omega)
    have hstep : BDDReachable (pairForwardStep k) (.first ⟨j, by omega⟩) (.first ⟨j + 1, hj⟩) := by
      refine .step false (i := ⟨2 * j, by omega⟩)
        (next := fun b => if b then .second ⟨j, by omega⟩ else nextFirst k (j + 1)) rfl ?_
      simp only [Bool.false_eq_true, ↓reduceIte, nextFirst, hj, ↓reduceDIte]
      exact .refl _
    exact ih.trans hstep

/-- Explicit canonical `(2k + 2)`-node ROBDD for `pairOrFormula k` under `orderForward k`
(`fig:image3`). -/
def pairOrForwardROBDD (k : ℕ) (hk : 1 ≤ k) :
    ROBDDGraph (2 * k) (orderForward k) (PairForwardNode k) where
  start := .first ⟨0, hk⟩
  node := pairForwardStep k
  ordered := isOrderedBDD_iff.mpr fun v i next b hv => by
    cases v with
    | terminal c => simp [pairForwardStep] at hv
    | first j =>
      simp only [pairForwardStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, nextFirst]
        split_ifs with hlt
        · simp [pairForwardStep, orderForward]
        · simp only [pairForwardStep, stepLevel_sink, orderForward, Equiv.refl_apply]; omega
      · simp [pairForwardStep, orderForward]
    | second j =>
      simp only [pairForwardStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, nextFirst]
        split_ifs with hlt
        · simp only [pairForwardStep, stepLevel_branch, orderForward, Equiv.refl_apply]; omega
        · simp only [pairForwardStep, stepLevel_sink, orderForward, Equiv.refl_apply]; omega
      · simp only [↓reduceIte, pairForwardStep, stepLevel_sink, orderForward, Equiv.refl_apply]
        omega
  elim := satisfiesEliminationRule_iff.mpr fun v i next hv => by
    cases v with
    | terminal c => simp [pairForwardStep] at hv
    | first j =>
      simp only [pairForwardStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [Bool.false_eq_true, ↓reduceIte, nextFirst]
      split_ifs <;> simp
    | second j =>
      simp only [pairForwardStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [Bool.false_eq_true, ↓reduceIte, nextFirst]
      split_ifs <;> simp
  iso := satisfiesIsomorphicRule_iff.mpr fun u v huv => by
    cases u <;> cases v
    · simp only [pairForwardStep, BranchingProgram.Step.sink.injEq] at huv
      subst huv; rfl
    · simp only [pairForwardStep, reduceCtorEq] at huv
    · simp only [pairForwardStep, reduceCtorEq] at huv
    · simp only [pairForwardStep, reduceCtorEq] at huv
    · simp only [pairForwardStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      congr 1; ext; omega
    · simp only [pairForwardStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      omega
    · simp only [pairForwardStep, reduceCtorEq] at huv
    · simp only [pairForwardStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      omega
    · simp only [pairForwardStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      congr 1; ext; omega
  reachable := allReachable_iff.mpr fun v => by
    cases v with
    | first j => exact reach_first_of_le k hk j.val j.isLt
    | second j =>
      exact (reach_first_of_le k hk j.val j.isLt).trans
        (.step true (i := ⟨2 * j.val, by omega⟩) rfl (.refl _))
    | terminal b =>
      cases b
      · have hlast := reach_first_of_le k hk (k - 1) (by omega)
        refine hlast.trans (.step false (i := ⟨2 * (k - 1), by omega⟩) rfl ?_)
        simp only [Bool.false_eq_true, ↓reduceIte, nextFirst]
        have hnot : ¬ k - 1 + 1 < k := by omega
        simp only [hnot, ↓reduceDIte]
        exact .refl _
      · exact (.step true (i := ⟨0, by omega⟩) rfl
          (.step true (i := ⟨1, by omega⟩) rfl (.refl _)))

private theorem evalNode_pairOrForwardROBDD_nextFirst (k : ℕ) (hk : 1 ≤ k)
    (x : Fin (2 * k) → Bool) :
    ∀ j, j ≤ k →
      ((pairOrForwardROBDD k hk).evalNode x (nextFirst k j) = true ↔
        ∃ i : Fin k, j ≤ i.val ∧
          x ⟨2 * i.val, by omega⟩ = true ∧ x ⟨2 * i.val + 1, by omega⟩ = true) := by
  intro j _hj
  induction hd : k - j generalizing j with
  | zero =>
    have hjk : ¬ j < k := by omega
    have hnf : nextFirst k j = .terminal false := by simp [nextFirst, hjk]
    rw [hnf, (pairOrForwardROBDD k hk).evalNode_sink x rfl]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i hi
    omega
  | succ d ih =>
    have hlt : j < k := by omega
    have hnf : nextFirst k j = .first ⟨j, hlt⟩ := by simp [nextFirst, hlt]
    rw [hnf, (pairOrForwardROBDD k hk).evalNode_branch x (i := ⟨2 * j, by omega⟩) rfl]
    cases hx0 : x ⟨2 * j, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (j + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        exact ⟨i, by omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        have hne : i.val ≠ j := by
          intro heq
          have : x ⟨2 * j, by omega⟩ = true := by simpa [heq] using h1
          rw [hx0] at this; cases this
        exact ⟨i, by omega, h1, h2⟩
    · simp only [↓reduceIte]
      rw [(pairOrForwardROBDD k hk).evalNode_branch x (i := ⟨2 * j + 1, by omega⟩) rfl]
      cases hx1 : x ⟨2 * j + 1, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih (j + 1) (by omega) (by omega)]
        constructor
        · rintro ⟨i, hi, h1, h2⟩
          exact ⟨i, by omega, h1, h2⟩
        · rintro ⟨i, hi, h1, h2⟩
          have hne : i.val ≠ j := by
            intro heq
            have : x ⟨2 * j + 1, by omega⟩ = true := by simpa [heq] using h2
            rw [hx1] at this; cases this
          exact ⟨i, by omega, h1, h2⟩
      · simp only [↓reduceIte]
        rw [(pairOrForwardROBDD k hk).evalNode_sink x rfl]
        exact ⟨fun _ => ⟨⟨j, hlt⟩, le_rfl, hx0, hx1⟩, fun _ => rfl⟩

/-- `pairOrForwardROBDD k hk` computes `pairOrFormula k`. -/
theorem eval_pairOrForwardROBDD (k : ℕ) (hk : 1 ≤ k) (x : Fin (2 * k) → Bool) :
    (pairOrForwardROBDD k hk).eval x = pairOrFormula k x := by
  rw [Bool.eq_iff_iff, pairOrFormula_eq_true_iff, ROBDDGraph.eval_eq_evalNode]
  have hpos : 0 < k := by omega
  have h0 : (pairOrForwardROBDD k hk).start = nextFirst k 0 := by
    simp [pairOrForwardROBDD, nextFirst, hpos]
  rw [h0, evalNode_pairOrForwardROBDD_nextFirst k hk x 0 (Nat.zero_le k)]
  simp

/-- **Exact canonical ROBDD size for forward order `x₀, …, x_{2k-1}`** (`fig:image3`,
`main.tex:167, 175`): every ROBDD computing `pairOrFormula k` under `orderForward k` has
exact node count `2 * k + 2`. -/
theorem pairOrFormula_robdd_card_forward {k : ℕ} (hk : 1 ≤ k) {Node : Type*} [Fintype Node]
    (G : ROBDDGraph (2 * k) (orderForward k) Node)
    (hG : ∀ x, G.eval x = pairOrFormula k x) :
    Fintype.card Node = 2 * k + 2 := by
  have h := robdd_card_eq G (pairOrForwardROBDD k hk) fun x =>
    (hG x).trans (eval_pairOrForwardROBDD k hk x).symm
  exact h.trans (card_pairForwardNode k)

/-- **Exact canonical ROBDD size for reverse order `x_{2k-1}, …, x₀`** (`fig:image4`,
`main.tex:167, 181`): every ROBDD computing `pairOrFormula k` under `orderReverse k` also has
exact node count `2 * k + 2`. -/
theorem pairOrFormula_robdd_card_reverse {k : ℕ} (hk : 1 ≤ k) {Node : Type*} [Fintype Node]
    (G : ROBDDGraph (2 * k) (orderReverse k) Node)
    (hG : ∀ x, G.eval x = pairOrFormula k x) :
    Fintype.card Node = 2 * k + 2 := by
  have hord_eq : orderReverse k = (orderReverse k).symm.trans (orderForward k) := by
    ext i
    simp [orderReverse, orderForward]
  let Grev := (pairOrForwardROBDD k hk).renameVars (orderReverse k)
  have hGrev : ∀ x, Grev.eval x = pairOrFormula k x := fun x => by
    rw [ROBDDGraph.eval_renameVars, eval_pairOrForwardROBDD, pairOrFormula_comp_orderReverse]
  exact (robdd_card_eq_of_ord_eq hord_eq G Grev
    fun x => (hG x).trans (hGrev x).symm).trans (card_pairForwardNode k)

/-! ### Exact `2^(k + 1)`-node ROBDD for interleaved variable ordering -/

/-- Nodes of the canonical interleaved-order ROBDD for `pairOrFormula k`. -/
inductive PairInterleavedNode (k : ℕ) : Type
  /-- Terminal node (`⊥` or `⊤`). -/
  | terminal (b : Bool)
  /-- Upper-half node at even variable `x_{2r}`, remembering the truth values `mask` of
  `x₀, x₂, …, x_{2(r-1)}`. -/
  | upper (r : Fin k) (mask : Fin r.val → Bool)
  /-- Lower-half node remembering the nonempty subset `S ⊆ Fin k` of active odd variables. -/
  | lower (S : Finset (Fin k)) (hS : S.Nonempty)
  deriving DecidableEq

/-- Explicit equivalence decomposing `PairInterleavedNode k` into terminals, upper-half binary
tree, and nonempty subsets of `Fin k`. -/
def pairInterleavedNodeEquiv (k : ℕ) :
    PairInterleavedNode k ≃
      Bool ⊕ ((r : Fin k) × (Fin r.val → Bool)) ⊕ {S : Finset (Fin k) // S.Nonempty} where
  toFun
    | .terminal b => .inl b
    | .upper r mask => .inr (.inl ⟨r, mask⟩)
    | .lower S hS => .inr (.inr ⟨S, hS⟩)
  invFun
    | .inl b => .terminal b
    | .inr (.inl ⟨r, mask⟩) => .upper r mask
    | .inr (.inr ⟨S, hS⟩) => .lower S hS
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with b | (⟨r, mask⟩ | ⟨S, hS⟩) <;> rfl

instance instFintypePairInterleavedNode (k : ℕ) : Fintype (PairInterleavedNode k) :=
  Fintype.ofEquiv _ (pairInterleavedNodeEquiv k).symm

private theorem sum_pow_two_fin (k : ℕ) :
    ∑ r : Fin k, 2 ^ r.val = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    omega

/-- `PairInterleavedNode k` has exact cardinality `2 ^ (k + 1)` for every `k : ℕ`. -/
theorem card_pairInterleavedNode (k : ℕ) :
    Fintype.card (PairInterleavedNode k) = 2 ^ (k + 1) := by
  rw [Fintype.card_congr (pairInterleavedNodeEquiv k), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_sigma]
  have hupper : ∑ r : Fin k, Fintype.card (Fin r.val → Bool) = 2 ^ k - 1 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact sum_pow_two_fin k
  have hlower : Fintype.card {S : Finset (Fin k) // S.Nonempty} = 2 ^ k - 1 := by
    have hcompl := Fintype.card_subtype_compl (fun S : Finset (Fin k) => S.Nonempty)
    have hle := Fintype.card_subtype_le (fun S : Finset (Fin k) => S.Nonempty)
    have hempty : Fintype.card {S : Finset (Fin k) // ¬ S.Nonempty} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨∅, by simp⟩, fun ⟨S, hS⟩ => ?_⟩
      ext1
      exact Finset.not_nonempty_iff_eq_empty.mp hS
    have htot : Fintype.card (Finset (Fin k)) = 2 ^ k := by
      rw [Fintype.card_finset, Fintype.card_fin]
    omega
  rw [hupper, hlower]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
  omega

private def extendMask {r : ℕ} (mask : Fin r → Bool) (b : Bool) : Fin (r + 1) → Bool :=
  fun j => if hj : j.val < r then mask ⟨j.val, hj⟩ else b

private def maskToFinset {k : ℕ} (r : Fin k) (mask : Fin r.val → Bool) (b : Bool) :
    Finset (Fin k) :=
  Finset.univ.filter fun j => if hj : j.val < r.val then mask ⟨j.val, hj⟩ = true else b = true

private def upperNext (k : ℕ) (r : Fin k) (mask : Fin r.val → Bool) (b : Bool) :
    PairInterleavedNode k :=
  if hr : r.val + 1 < k then
    .upper ⟨r.val + 1, hr⟩ (extendMask mask b)
  else
    let S := maskToFinset r mask b
    if hS : S.Nonempty then .lower S hS else .terminal false

private def lowerLow (k : ℕ) (S : Finset (Fin k)) (hS : S.Nonempty) :
    PairInterleavedNode k :=
  let S' := S.erase (S.min' hS)
  if hS' : S'.Nonempty then .lower S' hS' else .terminal false

private def pairInterleavedStep (k : ℕ) :
    PairInterleavedNode k → BranchingProgram.Step (Fin (2 * k)) Bool (PairInterleavedNode k)
  | .terminal b => .sink b
  | .upper r mask => .branch ⟨2 * r.val, by omega⟩ (upperNext k r mask)
  | .lower S hS =>
    .branch ⟨2 * (S.min' hS).val + 1, by omega⟩ fun b =>
      if b then .terminal true else lowerLow k S hS

private theorem reach_upper (k : ℕ) (hk : 1 ≤ k) :
    ∀ (r : ℕ) (hr : r < k) (mask : Fin r → Bool),
      BDDReachable (pairInterleavedStep k) (.upper ⟨0, hk⟩ Fin.elim0) (.upper ⟨r, hr⟩ mask)
  | 0, hr, mask => by
    have hmask : mask = Fin.elim0 := funext fun j => j.elim0
    subst hmask
    exact .refl _
  | r + 1, hr, mask => by
    let prev : Fin r → Bool := fun j => mask ⟨j.val, by omega⟩
    have ih := reach_upper k hk r (by omega) prev
    have hext : extendMask prev (mask ⟨r, Nat.lt_succ_self r⟩) = mask := by
      funext j
      simp only [extendMask, prev]
      by_cases hj : j.val < r
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have : j = ⟨r, Nat.lt_succ_self r⟩ := by ext; dsimp; omega
        rw [this]
    have hstep : BDDReachable (pairInterleavedStep k)
        (.upper ⟨r, by omega⟩ prev) (.upper ⟨r + 1, hr⟩ mask) := by
      refine .step (mask ⟨r, Nat.lt_succ_self r⟩) (i := ⟨2 * r, by omega⟩) rfl ?_
      simp only [upperNext, hr, ↓reduceDIte, hext]
      exact .refl _
    exact ih.trans hstep

private theorem maskToFinset_of_finset {k : ℕ} (hk : 1 ≤ k) (S : Finset (Fin k)) :
    maskToFinset ⟨k - 1, by omega⟩
      (fun j => decide ((⟨j.val, by omega⟩ : Fin k) ∈ S))
      (decide ((⟨k - 1, by omega⟩ : Fin k) ∈ S)) = S := by
  ext j
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : j.val < k - 1
  · simp [hj]
  · simp only [hj, ↓reduceDIte, decide_eq_true_eq]
    have : (⟨k - 1, by omega⟩ : Fin k) = j := by ext; dsimp; omega
    rw [this]

/-- Explicit canonical `2^(k + 1)`-node ROBDD for `pairOrFormula k` under `orderInterleaved k`. -/
def pairOrInterleavedROBDD (k : ℕ) (hk : 1 ≤ k) :
    ROBDDGraph (2 * k) (orderInterleaved k) (PairInterleavedNode k) where
  start := .upper ⟨0, hk⟩ Fin.elim0
  node := pairInterleavedStep k
  ordered := isOrderedBDD_iff.mpr fun v i next b hv => by
    cases v with
    | terminal c => simp [pairInterleavedStep] at hv
    | upper r mask =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rw [orderInterleaved_even]
      simp only [upperNext]
      split_ifs with hr hS
      · simp only [pairInterleavedStep, stepLevel_branch]
        have hev := orderInterleaved_even k ⟨r.val + 1, hr⟩
        dsimp only at hev
        rw [hev]
        omega
      · simp only [pairInterleavedStep, stepLevel_branch, orderInterleaved_odd]
        omega
      · simp only [pairInterleavedStep, stepLevel_sink]
        omega
    | lower S hS =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      rw [orderInterleaved_odd]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, lowerLow]
        split_ifs with hS'
        · simp only [pairInterleavedStep, stepLevel_branch, orderInterleaved_odd]
          have hmem : (S.erase (S.min' hS)).min' hS' ∈ S.erase (S.min' hS) :=
            Finset.min'_mem _ hS'
          obtain ⟨hne, hmemS⟩ := Finset.mem_erase.mp hmem
          have hle : S.min' hS ≤ (S.erase (S.min' hS)).min' hS' := Finset.min'_le S _ hmemS
          have hlt : (S.min' hS).val < ((S.erase (S.min' hS)).min' hS').val :=
            lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
          omega
        · simp only [pairInterleavedStep, stepLevel_sink]
          have := (S.min' hS).isLt
          omega
      · simp only [↓reduceIte, pairInterleavedStep, stepLevel_sink]
        have := (S.min' hS).isLt
        omega
  elim := satisfiesEliminationRule_iff.mpr fun v i next hv => by
    cases v with
    | terminal c => simp [pairInterleavedStep] at hv
    | upper r mask =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [upperNext]
      split_ifs with hr hSf hSt hSt
      · intro heq
        simp only [PairInterleavedNode.upper.injEq, heq_eq_eq, true_and] at heq
        have hval := congrFun heq ⟨r.val, Nat.lt_succ_self r.val⟩
        simp [extendMask] at hval
      · intro heq
        simp only [PairInterleavedNode.lower.injEq] at heq
        have hmem_t : r ∈ maskToFinset r mask true := by
          simp [maskToFinset]
        have hmem_f : r ∉ maskToFinset r mask false := by
          simp [maskToFinset]
        exact hmem_f (heq ▸ hmem_t)
      · exact absurd ⟨r, by simp [maskToFinset]⟩ hSt
      · simp
      · exact absurd ⟨r, by simp [maskToFinset]⟩ hSt
    | lower S hS =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      simp only [Bool.false_eq_true, ↓reduceIte, lowerLow]
      split_ifs <;> simp
  iso := satisfiesIsomorphicRule_iff.mpr fun u v huv => by
    match u, v with
    | .terminal b₁, .terminal b₂ =>
      simp only [pairInterleavedStep, BranchingProgram.Step.sink.injEq] at huv
      subst huv; rfl
    | .terminal _, .upper _ _ => simp only [pairInterleavedStep, reduceCtorEq] at huv
    | .terminal _, .lower _ _ => simp only [pairInterleavedStep, reduceCtorEq] at huv
    | .upper _ _, .terminal _ => simp only [pairInterleavedStep, reduceCtorEq] at huv
    | .upper r₁ mask₁, .upper r₂ mask₂ =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      obtain ⟨hr_eq, hnext⟩ := huv
      have hr : r₁ = r₂ := Fin.ext (by omega)
      subst hr
      congr 1
      have hfls := congrFun hnext false
      simp only [upperNext] at hfls
      by_cases hlt : r₁.val + 1 < k
      · simp only [hlt, ↓reduceDIte, PairInterleavedNode.upper.injEq, heq_eq_eq, true_and] at hfls
        funext j
        have hj := congrFun hfls ⟨j.val, by omega⟩
        simpa [extendMask, j.isLt] using hj
      · simp only [hlt, ↓reduceDIte] at hfls
        by_cases hS₁ : (maskToFinset r₁ mask₁ false).Nonempty <;>
          by_cases hS₂ : (maskToFinset r₁ mask₂ false).Nonempty
        · simp only [hS₁, hS₂, ↓reduceDIte, PairInterleavedNode.lower.injEq] at hfls
          funext j
          have hiff : (⟨j.val, by omega⟩ : Fin k) ∈ maskToFinset r₁ mask₁ false ↔
              (⟨j.val, by omega⟩ : Fin k) ∈ maskToFinset r₁ mask₂ false := by rw [hfls]
          simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, j.isLt,
            ↓reduceDIte] at hiff
          exact Bool.eq_iff_iff.mpr hiff
        · simp [hS₁, hS₂] at hfls
        · simp [hS₁, hS₂] at hfls
        · funext j
          have hempty₁ := Finset.not_nonempty_iff_eq_empty.mp hS₁
          have hempty₂ := Finset.not_nonempty_iff_eq_empty.mp hS₂
          have hiff : (⟨j.val, by omega⟩ : Fin k) ∈ maskToFinset r₁ mask₁ false ↔
              (⟨j.val, by omega⟩ : Fin k) ∈ maskToFinset r₁ mask₂ false := by
            rw [hempty₁, hempty₂]
          simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, j.isLt,
            ↓reduceDIte] at hiff
          exact Bool.eq_iff_iff.mpr hiff
    | .upper _ _, .lower _ _ =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      omega
    | .lower _ _, .terminal _ => simp only [pairInterleavedStep, reduceCtorEq] at huv
    | .lower _ _, .upper _ _ =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      omega
    | .lower S₁ hS₁, .lower S₂ hS₂ =>
      simp only [pairInterleavedStep, BranchingProgram.Step.branch.injEq, Fin.mk.injEq] at huv
      obtain ⟨hmin_val, hnext⟩ := huv
      have hmin : S₁.min' hS₁ = S₂.min' hS₂ := Fin.ext (by omega)
      have hfls := congrFun hnext false
      simp only [Bool.false_eq_true, ↓reduceIte, lowerLow] at hfls
      have herase : S₁.erase (S₁.min' hS₁) = S₂.erase (S₂.min' hS₂) := by
        by_cases h₁ : (S₁.erase (S₁.min' hS₁)).Nonempty <;>
          by_cases h₂ : (S₂.erase (S₂.min' hS₂)).Nonempty
        · simp only [h₁, h₂, ↓reduceDIte, PairInterleavedNode.lower.injEq] at hfls
          exact hfls
        · simp [h₁, h₂] at hfls
        · simp [h₁, h₂] at hfls
        · rw [Finset.not_nonempty_iff_eq_empty.mp h₁, Finset.not_nonempty_iff_eq_empty.mp h₂]
      have hS_eq : S₁ = S₂ := by
        rw [← Finset.insert_erase (Finset.min'_mem S₁ hS₁),
          ← Finset.insert_erase (Finset.min'_mem S₂ hS₂), herase, hmin]
      subst hS_eq
      rfl
  reachable := allReachable_iff.mpr fun v => by
    cases v with
    | upper r mask => exact reach_upper k hk r.val r.isLt mask
    | lower S hS =>
      let mask : Fin (k - 1) → Bool := fun j => decide ((⟨j.val, by omega⟩ : Fin k) ∈ S)
      let b : Bool := decide ((⟨k - 1, by omega⟩ : Fin k) ∈ S)
      have hreach := reach_upper k hk (k - 1) (by omega) mask
      refine hreach.trans (.step b (i := ⟨2 * (k - 1), by omega⟩) rfl ?_)
      have hnot : ¬ k - 1 + 1 < k := by omega
      simp only [upperNext, hnot, ↓reduceDIte, mask, b, maskToFinset_of_finset hk S, hS]
      exact .refl _
    | terminal b =>
      cases b
      · have hreach := reach_upper k hk (k - 1) (by omega) (fun _ => false)
        refine hreach.trans (.step false (i := ⟨2 * (k - 1), by omega⟩) rfl ?_)
        have hnot : ¬ k - 1 + 1 < k := by omega
        have hempty : ¬ (maskToFinset (⟨k - 1, by omega⟩ : Fin k)
            (fun _ => false) false).Nonempty := by
          simp [maskToFinset, Finset.Nonempty]
        simp only [upperNext, hnot, ↓reduceDIte, hempty]
        exact .refl _
      · let S₀ : Finset (Fin k) := {⟨0, hk⟩}
        have hS₀ : S₀.Nonempty := Finset.singleton_nonempty _
        let mask : Fin (k - 1) → Bool := fun j => decide ((⟨j.val, by omega⟩ : Fin k) ∈ S₀)
        let b₀ : Bool := decide ((⟨k - 1, by omega⟩ : Fin k) ∈ S₀)
        have hreach := reach_upper k hk (k - 1) (by omega) mask
        have hreachS : BDDReachable (pairInterleavedStep k)
            (.upper ⟨0, hk⟩ Fin.elim0) (.lower S₀ hS₀) := by
          refine hreach.trans (.step b₀ (i := ⟨2 * (k - 1), by omega⟩) rfl ?_)
          have hnot : ¬ k - 1 + 1 < k := by omega
          simp only [upperNext, hnot, ↓reduceDIte, mask, b₀, maskToFinset_of_finset hk S₀, hS₀]
          exact .refl _
        exact hreachS.trans (.step true (i := ⟨2 * (S₀.min' hS₀).val + 1, by omega⟩) rfl (.refl _))

private theorem evalNode_pairOrInterleavedROBDD_lower (k : ℕ) (hk : 1 ≤ k)
    (x : Fin (2 * k) → Bool) (S : Finset (Fin k)) (hS : S.Nonempty) :
    (pairOrInterleavedROBDD k hk).evalNode x (.lower S hS) = true ↔
      ∃ j ∈ S, x ⟨2 * j.val + 1, by omega⟩ = true := by
  induction hc : S.card using Nat.strong_induction_on generalizing S with
  | ind c ih =>
    rw [(pairOrInterleavedROBDD k hk).evalNode_branch x
      (i := ⟨2 * (S.min' hS).val + 1, by omega⟩) rfl]
    cases hxm : x ⟨2 * (S.min' hS).val + 1, by omega⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, lowerLow]
      by_cases hS' : (S.erase (S.min' hS)).Nonempty
      · simp only [hS', ↓reduceDIte]
        have hcard_lt : (S.erase (S.min' hS)).card < c := by
          rw [← hc]
          exact Finset.card_erase_lt_of_mem (Finset.min'_mem S hS)
        rw [ih _ hcard_lt (S.erase (S.min' hS)) hS' rfl]
        constructor
        · rintro ⟨j, hj, hxj⟩
          exact ⟨j, Finset.mem_of_mem_erase hj, hxj⟩
        · rintro ⟨j, hj, hxj⟩
          have hne : j ≠ S.min' hS := by
            intro heq
            rw [heq, hxm] at hxj
            cases hxj
          exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hxj⟩
      · simp only [hS', ↓reduceDIte]
        rw [(pairOrInterleavedROBDD k hk).evalNode_sink x rfl]
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro j hj hxj
        have heq : j = S.min' hS := by
          by_contra hne
          exact hS' ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩⟩
        rw [heq, hxm] at hxj
        cases hxj
    · simp only [↓reduceIte]
      rw [(pairOrInterleavedROBDD k hk).evalNode_sink x rfl]
      exact ⟨fun _ => ⟨S.min' hS, Finset.min'_mem S hS, hxm⟩, fun _ => rfl⟩

private theorem evalNode_pairOrInterleavedROBDD_upper (k : ℕ) (hk : 1 ≤ k)
    (x : Fin (2 * k) → Bool) (r : Fin k) (mask : Fin r.val → Bool) :
    (pairOrInterleavedROBDD k hk).evalNode x (.upper r mask) = true ↔
      (∃ j : Fin r.val, mask j = true ∧ x ⟨2 * j.val + 1, by omega⟩ = true) ∨
        (∃ j : Fin k, r.val ≤ j.val ∧
          x ⟨2 * j.val, by omega⟩ = true ∧ x ⟨2 * j.val + 1, by omega⟩ = true) := by
  induction hd : k - 1 - r.val generalizing r mask with
  | zero =>
    have hnot : ¬ r.val + 1 < k := by omega
    rw [(pairOrInterleavedROBDD k hk).evalNode_branch x (i := ⟨2 * r.val, by omega⟩) rfl]
    simp only [upperNext, hnot, ↓reduceDIte]
    by_cases hS : (maskToFinset r mask (x ⟨2 * r.val, by omega⟩)).Nonempty
    · simp only [hS, ↓reduceDIte]
      rw [evalNode_pairOrInterleavedROBDD_lower k hk x _ hS]
      constructor
      · rintro ⟨j, hj, hxj⟩
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        by_cases hjr : j.val < r.val
        · simp only [hjr, ↓reduceDIte] at hj
          exact Or.inl ⟨⟨j.val, hjr⟩, hj, hxj⟩
        · simp only [hjr, ↓reduceDIte] at hj
          have hjeq : j = r := by ext; omega
          rw [hjeq] at hxj
          exact Or.inr ⟨r, le_rfl, hj, hxj⟩
      · rintro (⟨j, hmj, hxj⟩ | ⟨j, hge, h0, h1⟩)
        · refine ⟨⟨j.val, by omega⟩, ?_, hxj⟩
          simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, j.isLt,
            ↓reduceDIte]
          exact hmj
        · have hjeq : j = r := by ext; omega
          rw [hjeq] at h0 h1
          refine ⟨r, ?_, h1⟩
          simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl,
            ↓reduceDIte]
          exact h0
    · simp only [hS, ↓reduceDIte]
      rw [(pairOrInterleavedROBDD k hk).evalNode_sink x rfl]
      simp only [Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
      refine ⟨fun j hmj _ => hS ⟨⟨j.val, by omega⟩, by
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, j.isLt,
          ↓reduceDIte]
        exact hmj⟩, fun j hge h0 _ => ?_⟩
      have hjeq : j = r := by ext; omega
      rw [hjeq] at h0
      exact hS ⟨r, by
        simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl,
          ↓reduceDIte]
        exact h0⟩
  | succ d ih =>
    have hlt : r.val + 1 < k := by omega
    rw [(pairOrInterleavedROBDD k hk).evalNode_branch x (i := ⟨2 * r.val, by omega⟩) rfl]
    simp only [upperNext, hlt, ↓reduceDIte]
    rw [ih ⟨r.val + 1, hlt⟩ (extendMask mask (x ⟨2 * r.val, by omega⟩)) (by dsimp; omega)]
    dsimp only
    constructor
    · rintro (⟨j, hmj, hxj⟩ | ⟨j, hge, h0, h1⟩)
      · simp only [extendMask] at hmj
        by_cases hjr : j.val < r.val
        · simp only [hjr, ↓reduceDIte] at hmj
          exact Or.inl ⟨⟨j.val, hjr⟩, hmj, hxj⟩
        · simp only [hjr, ↓reduceDIte] at hmj
          have hjval : j.val = r.val := by have := j.isLt; omega
          refine Or.inr ⟨r, le_rfl, hmj, ?_⟩
          simpa [hjval] using hxj
      · exact Or.inr ⟨j, by omega, h0, h1⟩
    · rintro (⟨j, hmj, hxj⟩ | ⟨j, hge, h0, h1⟩)
      · refine Or.inl ⟨⟨j.val, by omega⟩, ?_, hxj⟩
        simp [extendMask, j.isLt, hmj]
      · by_cases hjeq : j.val = r.val
        · refine Or.inl ⟨⟨r.val, Nat.lt_succ_self r.val⟩, ?_, ?_⟩
          · simp only [extendMask, lt_irrefl, ↓reduceDIte]
            simpa [hjeq] using h0
          · simpa [hjeq] using h1
        · exact Or.inr ⟨j, by omega, h0, h1⟩

/-- `pairOrInterleavedROBDD k hk` computes `pairOrFormula k`. -/
theorem eval_pairOrInterleavedROBDD (k : ℕ) (hk : 1 ≤ k) (x : Fin (2 * k) → Bool) :
    (pairOrInterleavedROBDD k hk).eval x = pairOrFormula k x := by
  rw [Bool.eq_iff_iff, pairOrFormula_eq_true_iff, ROBDDGraph.eval_eq_evalNode]
  change (pairOrInterleavedROBDD k hk).evalNode x (.upper ⟨0, hk⟩ Fin.elim0) = true ↔ _
  rw [evalNode_pairOrInterleavedROBDD_upper]
  simp

/-- **Exact canonical ROBDD size for interleaved order `x₀, x₂, …, x_{2k-2}, x₁, x₃, …, x_{2k-1}`**:
every ROBDD computing `pairOrFormula k` under `orderInterleaved k` has exact node count
`2 ^ (k + 1)` (exponential in `k`). -/
theorem pairOrFormula_robdd_card_interleaved {k : ℕ} (hk : 1 ≤ k) {Node : Type*} [Fintype Node]
    (G : ROBDDGraph (2 * k) (orderInterleaved k) Node)
    (hG : ∀ x, G.eval x = pairOrFormula k x) :
    Fintype.card Node = 2 ^ (k + 1) := by
  have h := robdd_card_eq G (pairOrInterleavedROBDD k hk) fun x =>
    (hG x).trans (eval_pairOrInterleavedROBDD k hk x).symm
  exact h.trans (card_pairInterleavedNode k)

/-- **Section 4 Case Study summary (`main.tex:167, 175, 181`)**: for EduSAT's 8-variable formula
`f(x₀, …, x₇) = (x₀ ∧ x₁) ∨ (x₂ ∧ x₃) ∨ (x₄ ∧ x₅) ∨ (x₆ ∧ x₇)`, the canonical ROBDD has exact
size `10` (`8` decision nodes + `2` terminals) under both forward order `x₀, …, x₇` and reverse
order `x₇, …, x₀`, exact size `32` (`30` decision nodes + `2` terminals) under interleaved order
`x₀, x₂, x₄, x₆, x₁, x₃, x₅, x₇`, and the truth table has `256` rows (`10 < 32 < 256`). -/
theorem edusatCaseStudy_robdd_sizes
    {N₁ N₂ N₃ : Type*} [Fintype N₁] [Fintype N₂] [Fintype N₃]
    (Gfwd : ROBDDGraph 8 (orderForward 4) N₁)
    (hGf : ∀ x, Gfwd.eval x = edusatCaseStudyFormula x)
    (Grev : ROBDDGraph 8 (orderReverse 4) N₂)
    (hGr : ∀ x, Grev.eval x = edusatCaseStudyFormula x)
    (Gint : ROBDDGraph 8 (orderInterleaved 4) N₃)
    (hGi : ∀ x, Gint.eval x = edusatCaseStudyFormula x) :
    Fintype.card N₁ = 10 ∧
      Fintype.card N₂ = 10 ∧
      Fintype.card N₃ = 32 ∧
      Fintype.card (Fin 8 → Bool) = 256 ∧
      Fintype.card N₁ < Fintype.card N₃ ∧
      Fintype.card N₃ < Fintype.card (Fin 8 → Bool) := by
  have h1 : Fintype.card N₁ = 10 := by
    simpa [edusatCaseStudyFormula_eq_pairOrFormula] using
      pairOrFormula_robdd_card_forward (k := 4) (by decide) Gfwd
        (fun x => (hGf x).trans (congrFun edusatCaseStudyFormula_eq_pairOrFormula x))
  have h2 : Fintype.card N₂ = 10 := by
    simpa [edusatCaseStudyFormula_eq_pairOrFormula] using
      pairOrFormula_robdd_card_reverse (k := 4) (by decide) Grev
        (fun x => (hGr x).trans (congrFun edusatCaseStudyFormula_eq_pairOrFormula x))
  have h3 : Fintype.card N₃ = 32 := by
    simpa [edusatCaseStudyFormula_eq_pairOrFormula] using
      pairOrFormula_robdd_card_interleaved (k := 4) (by decide) Gint
        (fun x => (hGi x).trans (congrFun edusatCaseStudyFormula_eq_pairOrFormula x))
  have htt : Fintype.card (Fin 8 → Bool) = 256 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  refine ⟨h1, h2, h3, htt, by omega, by omega⟩

/-- Concrete non-vacuity witness instantiating `edusatCaseStudy_robdd_sizes` on the three
explicit canonical ROBDD constructions for `edusatCaseStudyFormula`. -/
theorem edusatCaseStudy_nonvacuity_witness :
    ∃ (Gfwd : ROBDDGraph 8 (orderForward 4) (PairForwardNode 4))
      (Gint : ROBDDGraph 8 (orderInterleaved 4) (PairInterleavedNode 4)),
      (∀ x, Gfwd.eval x = edusatCaseStudyFormula x) ∧
      (∀ x, Gint.eval x = edusatCaseStudyFormula x) ∧
      Gfwd.toBranchingProgram.size = 10 ∧
      Gint.toBranchingProgram.size = 32 := by
  refine ⟨pairOrForwardROBDD 4 (by decide), pairOrInterleavedROBDD 4 (by decide), ?_, ?_, ?_, ?_⟩
  · intro x
    rw [eval_pairOrForwardROBDD, edusatCaseStudyFormula_eq_pairOrFormula]
  · intro x
    rw [eval_pairOrInterleavedROBDD, edusatCaseStudyFormula_eq_pairOrFormula]
  · rw [ROBDDGraph.size_toBranchingProgram, card_pairForwardNode]
  · rw [ROBDDGraph.size_toBranchingProgram, card_pairInterleavedNode 4]
    rfl

end Papers.arxiv_2308_07890
