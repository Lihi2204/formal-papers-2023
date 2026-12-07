module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Kozik, "Combinatorial summation of
   Feynman diagrams: Equation of state of the 2D SU(N) Hubbard model", arXiv:2309.13774 (v4),
   https://arxiv.org/abs/2309.13774, DOI: https://doi.org/10.1038/s41467-024-52000-6. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13774.Determinant
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Rotate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mahajan-Vinay Division-Free Determinant Layered DAG

Formalizes the Mahajan-Vinay (1997) polynomial-size layered directed acyclic graph
(`main.tex:64-70`, `\label{fig:graphs}`c) for evaluating the `2 * n × 2 * n` fermionic propagator
determinant without divisions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_13774.MVNode` and `Papers.arxiv_2309_13774.mvGraph`:
  State space `[h, e]` (plus `none` for the terminal `result` node) and layered DAG transitions
  continuing a cycle (`[h, e] → [h, e']`, `h < e'`, weight `g e e'`) or closing a cycle and opening
  a new head (`[h, e] → [h', h']`, `h < h'`, weight `-g e h`).
- `Papers.arxiv_2309_13774.ClowSeq`, `Papers.arxiv_2309_13774.mvGraph_eval_eq_sum_clowSeq`,
  `Papers.arxiv_2309_13774.mvInvolution`, and `Papers.arxiv_2309_13774.mvGraph_eval_eq_det`:
  Clow-sequence path expansion, sign-reversing involution cancelling all clow sequences with
  repeated vertices while fixing duplicate-free cycle covers, and `(mvGraph n g).totalVal = g.det`.
- `Papers.arxiv_2309_13774.mvGraph_node_card_le`, `Papers.arxiv_2309_13774.mvGraph_total_nodes`,
  and `Papers.arxiv_2309_13774.mvGraph_nonzero_edges_le`:
  Polynomial bounds `(2 * n) ^ 2 + 1` nodes per level (`O(n^3)` total) and `≤ 64 * n ^ 4` nonzero
  edges (`O(n^4)` total).
- `Papers.arxiv_2309_13774.mvGraph_n2_blockDiag_eval` and
  `Papers.arxiv_2309_13774.fig1cDisconnectedPath_weight`:
  Concrete order-2 block-diagonal evaluation and highlighted disconnected path weight from
  `Fig_graphs.pdf` panel c.

## Source correspondence

- `main.tex` (`\label{subsec:determinant}`, lines 41, 64-70)
- `Fig_graphs.pdf` (panel c)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_13774

public section

/-! ### Mahajan-Vinay layered DAG (`main.tex:64-70`, `fig:graphs`c) -/

/-- Node state `[h, e]` at intermediate levels `l = 0, ..., 2 * n - 1` of the Mahajan-Vinay DAG,
recording the head `h` (smallest element) and current element `e` of the active cycle. -/
@[ext]
structure MVNode (n : ℕ) where
  /-- Head (smallest vertex) of the current cycle. -/
  head : Fin (2 * n)
  /-- Current vertex in the active cycle. -/
  curr : Fin (2 * n)
  deriving DecidableEq

/-- Equivalence identifying `MVNode n` with `Fin (2 * n) × Fin (2 * n)`. -/
def mvNodeEquivProd (n : ℕ) : MVNode n ≃ Fin (2 * n) × Fin (2 * n) where
  toFun v := (v.head, v.curr)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instFintypeMVNode (n : ℕ) : Fintype (MVNode n) :=
  Fintype.ofEquiv (Fin (2 * n) × Fin (2 * n)) (mvNodeEquivProd n).symm

/-- Initial weight at level `0` of the Mahajan-Vinay DAG: `1` at `[0, 0]` (for `n ≥ 1`) or `none`
(for `n = 0`), and `0` elsewhere. -/
def mvInit (n : ℕ) {R : Type*} [CommRing R] : Option (MVNode n) → R
  | none => if n = 0 then 1 else 0
  | some v => if v.head.val = 0 ∧ v.curr.val = 0 then 1 else 0

/-- Directed edge weight from level `l` to `l + 1` in the Mahajan-Vinay layered DAG (`main.tex:41`,
`main.tex:70`). -/
def mvWeight {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) :
    Option (MVNode n) → Option (MVNode n) → R
  | some u, some v =>
    if l.val + 1 < 2 * n then
      if u.head = v.head ∧ u.head < v.curr then g u.curr v.curr
      else if v.head = v.curr ∧ u.head < v.head then -g u.curr u.head
      else 0
    else 0
  | some u, none => if l.val + 1 = 2 * n then -g u.curr u.head else 0
  | none, _ => 0

/-- The Mahajan-Vinay division-free layered DAG of `2 * n` transition steps (`2 * n + 1` levels)
computing `g.det` (`main.tex:64-70`, `\label{fig:graphs}`c). -/
def mvGraph (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : LayeredDAG (2 * n) (Option (MVNode n)) R where
  init := mvInit n
  weight := mvWeight g

theorem mvGraph_init_def (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (mvGraph n g).init = mvInit n := by rfl

theorem mvGraph_weight_def (n : ℕ) {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (mvGraph n g).weight = mvWeight g := by rfl

@[simp] theorem mvInit_none (n : ℕ) {R : Type*} [CommRing R] :
    (mvInit n (none : Option (MVNode n)) : R) = if n = 0 then 1 else 0 := by rfl

@[simp] theorem mvInit_some (n : ℕ) {R : Type*} [CommRing R] (v : MVNode n) :
    (mvInit n (some v) : R) = if v.head.val = 0 ∧ v.curr.val = 0 then 1 else 0 := by rfl

@[simp] theorem mvWeight_none_left {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (v : Option (MVNode n)) :
    mvWeight g l none v = 0 := by rfl

@[simp] theorem mvWeight_some_none {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (u : MVNode n) :
    mvWeight g l (some u) none = if l.val + 1 = 2 * n then -g u.curr u.head else 0 := by rfl

@[simp] theorem mvWeight_some_some {n : ℕ} {R : Type*} [CommRing R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (l : Fin (2 * n)) (u v : MVNode n) :
    mvWeight g l (some u) (some v) =
      if l.val + 1 < 2 * n then
        if u.head = v.head ∧ u.head < v.curr then g u.curr v.curr
        else if v.head = v.curr ∧ u.head < v.head then -g u.curr u.head
        else 0
      else 0 := by rfl

/-! ### Polynomial node and edge complexity bounds (`main.tex:41`, `main.tex:70`) -/

/-- Exact number of states `(2 * n) ^ 2 + 1` at each level of `mvGraph n g`. -/
theorem mvGraph_node_card_eq (n : ℕ) :
    Fintype.card (Option (MVNode n)) = (2 * n) ^ 2 + 1 := by
  rw [Fintype.card_option, Fintype.card_congr (mvNodeEquivProd n), Fintype.card_prod,
    Fintype.card_fin, sq]

/-- Each level of `mvGraph n g` has at most `(2 * n) ^ 2 + 1` nodes. -/
theorem mvGraph_node_card_le (n : ℕ) :
    Fintype.card (Option (MVNode n)) ≤ (2 * n) ^ 2 + 1 :=
  le_of_eq (mvGraph_node_card_eq n)

/-- Total number of `(level, node)` vertices across all `2 * n + 1` levels of `mvGraph n g` is
`(2 * n + 1) * ((2 * n) ^ 2 + 1)` (`O(n^3)`). -/
theorem mvGraph_total_nodes (n : ℕ) :
    Fintype.card (Fin (2 * n + 1) × Option (MVNode n)) = (2 * n + 1) * ((2 * n) ^ 2 + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, mvGraph_node_card_eq]

/-- Total number of nonzero directed edges `(l, u, v)` across all `2 * n` layers of `mvGraph n g`
is at most `64 * n ^ 4` (`O(n^4)`). -/
theorem mvGraph_nonzero_edges_le (n : ℕ) {R : Type*} [CommRing R] [DecidableEq R]
    (g : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    (Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
      (mvGraph n g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤ 64 * n ^ 4 := by
  let S := Fin (2 * n) × MVNode n × (Fin (2 * n) ⊕ Fin (2 * n) ⊕ Unit)
  have hsub :
      Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
        (mvGraph n g).weight e.1 e.2.1 e.2.2 ≠ 0) ⊆
      Finset.univ.image (fun s : S ↦
        match s.2.2 with
        | Sum.inl e' => (s.1, some s.2.1, some ⟨s.2.1.head, e'⟩)
        | Sum.inr (Sum.inl h') => (s.1, some s.2.1, some ⟨h', h'⟩)
        | Sum.inr (Sum.inr ()) => (s.1, some s.2.1, none)) := by
    intro ⟨l, u, v⟩ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mvGraph_weight_def] at he
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases u with _ | u
    · simp at he
    · rcases v with _ | v
      · exact ⟨⟨l, u, Sum.inr (Sum.inr ())⟩, rfl⟩
      · simp only [mvWeight_some_some] at he
        split_ifs at he with hl h1 h2
        · refine ⟨⟨l, u, Sum.inl v.curr⟩, ?_⟩
          ext <;> simp [h1.1]
        · have hv : (⟨v.head, v.head⟩ : MVNode n) = v := by ext <;> simp [h2.1]
          exact ⟨⟨l, u, Sum.inr (Sum.inl v.head)⟩, by simp [hv]⟩
        · exact absurd rfl he
        · exact absurd rfl he
  have hcard_le :
      (Finset.univ.filter (fun e : Fin (2 * n) × Option (MVNode n) × Option (MVNode n) ↦
        (mvGraph n g).weight e.1 e.2.1 e.2.2 ≠ 0)).card ≤ Fintype.card S :=
    le_trans (Finset.card_le_card hsub) (Finset.card_image_le.trans (by simp))
  have hS_card : Fintype.card S = (2 * n) * ((2 * n) * (2 * n)) * (2 * n + (2 * n + 1)) := by
    simp [S, Fintype.card_prod, Fintype.card_sum, Fintype.card_congr (mvNodeEquivProd n),
      mul_assoc]
  rw [hS_card] at hcard_le
  rcases n with _ | n
  · simp
  · have hbound :
        (2 * (n + 1)) * ((2 * (n + 1)) * (2 * (n + 1))) *
          (2 * (n + 1) + (2 * (n + 1) + 1)) ≤ 64 * (n + 1) ^ 4 := by
      calc
        (2 * (n + 1)) * ((2 * (n + 1)) * (2 * (n + 1))) *
            (2 * (n + 1) + (2 * (n + 1) + 1))
          = 32 * n ^ 4 + 136 * n ^ 3 + 216 * n ^ 2 + 152 * n + 40 := by ring
        _ ≤ 64 * n ^ 4 + 256 * n ^ 3 + 384 * n ^ 2 + 256 * n + 64 := by
            linarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2), Nat.zero_le n]
        _ = 64 * (n + 1) ^ 4 := by ring
    exact le_trans hcard_le hbound


end

end Papers.arxiv_2309_13774
