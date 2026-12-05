module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Ioan Todinca,
   "On the Power of Threshold-Based Algorithms for Detecting Cycles in the CONGEST Model",
   arXiv:2304.02360, https://arxiv.org/abs/2304.02360. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02360.C12C14
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample to Literal Lemma 8 (`lem_i3`) and Non-Vacuity Witness

This module constructs an explicit `54`-vertex finite graph `counterexI3Graph` satisfying all
standing hypotheses of Section 4 of Fraigniaud, Luce, and Todinca (`arXiv:2304.02360`):
* `counterexI3Cycle` is a well-colored `14`-cycle `C* = (u_0, ..., u_{13})` with `u_0` of maximum
  degree `12` in `C*` (in fact, maximum degree in the entire graph);
* `u_0` and every color-`0` neighbor `x_0^{(r)}` (`r ∈ Fin 10`) of `s_0, s_1` are heavy with
  respect to the degree threshold `n^{1/7} = 54^{1/7} < 2`;
* `f1214 3 = 10`, and both `s_0, s_1 ∈ N(u_0)` are colored `-1` (`none`), have `11 > 10`
  internally disjoint well-colored paths to `u_3`, and lie in no `12`-cycle or `14`-cycle
  (every cycle through `s_0` or `s_1` has length in `{4, 8, 10, 16, 18}`).

Consequently, `|B(3)| = 2 > (1 / 8) * 12 = 3 / 2`, refuting the literal bound
`|B(3)| ≤ (1 / 8) deg(u_0)` of Lemma 8 (`lem_i3`, `main.tex:472–474`) in the low-degree regime
`deg(u_0) < 16` where Claim 5 (`|B(3)| ≥ 3`) does not apply, and proving sharpness of the
unconditional repair `lemma_i3_repaired` (`|B(3)| ≤ max 2 ((1 / 8) deg(u_0))` and
`|B(3)| ≤ (1 / 8) deg(u_0) + 1 / 2`). Because `B(1) = ∅` whenever `deg(u_0) < 16`, Proposition 1
(`prop_res_1214`) holds unconditionally on this graph and all graphs.

## Main results

* `Papers.arxiv_2304_02360.lemma_i3_literal_counterexample`: refutes the literal inequality
  `|B(3)| ≤ (1 / 8) deg(u_0)` under all standing hypotheses of Section 4.
* `Papers.arxiv_2304_02360.counterexI3_satisfies_prop_res_1214_hyps`: joint non-vacuity witness
  for `prop_res_1214` and `lemma_i3_repaired`.
-/

public section

namespace Papers.arxiv_2304_02360

open SimpleGraph Finset

/-! ### Explicit `54`-vertex counterexample graph -/

/-- Vertex type of the `54`-vertex counterexample to literal Lemma 8 (`lem_i3`):
* `u j` (`j : Fin 14`): the well-colored `14`-cycle `C*`;
* `s a` (`a : Fin 2`): the two bad neighbors of `u_0` colored `-1`;
* `x0 r, x1 r, x2 r` (`r : Fin 10`): ten internally disjoint well-colored paths of colors
  `(0, 1, 2)` shared by `s_0` and `s_1` leading to `u_3`;
* `leaf l` (`l : Fin 8`): eight pendant leaves on `u_0` so `deg(u_0) = deg(u_3) = 12`. -/
inductive CounterexI3V : Type
  | u (j : Fin 14)
  | s (a : Fin 2)
  | x0 (r : Fin 10)
  | x1 (r : Fin 10)
  | x2 (r : Fin 10)
  | leaf (l : Fin 8)
  deriving DecidableEq

/-- Equivalence between `CounterexI3V` and an explicit sum of `Fin` types of total size `54`. -/
def counterexI3VEquiv :
    CounterexI3V ≃ Fin 14 ⊕ Fin 2 ⊕ Fin 10 ⊕ Fin 10 ⊕ Fin 10 ⊕ Fin 8 where
  toFun
    | .u j => Sum.inl j
    | .s a => Sum.inr (Sum.inl a)
    | .x0 r => Sum.inr (Sum.inr (Sum.inl r))
    | .x1 r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
    | .x2 r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r))))
    | .leaf l => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))
  invFun
    | Sum.inl j => .u j
    | Sum.inr (Sum.inl a) => .s a
    | Sum.inr (Sum.inr (Sum.inl r)) => .x0 r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .x1 r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))) => .x2 r
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr l)))) => .leaf l
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with j | a | r | r | r | l <;> rfl

instance instFintypeCounterexI3V : Fintype CounterexI3V :=
  Fintype.ofEquiv _ counterexI3VEquiv.symm

lemma card_counterexI3V : Fintype.card CounterexI3V = 54 := by
  rw [Fintype.card_congr counterexI3VEquiv]
  decide

/-- Decidable Boolean adjacency function of `counterexI3Graph`. -/
def counterexI3AdjBool : CounterexI3V → CounterexI3V → Bool
  | .u i, .u j => (i.val + 1) % 14 == j.val || (j.val + 1) % 14 == i.val
  | .u i, .s _ => i.val == 0
  | .s _, .u i => i.val == 0
  | .u i, .leaf _ => i.val == 0
  | .leaf _, .u i => i.val == 0
  | .s _, .x0 _ => true
  | .x0 _, .s _ => true
  | .x0 r, .x1 r' => r == r'
  | .x1 r', .x0 r => r == r'
  | .x1 r, .x2 r' => r == r'
  | .x2 r', .x1 r => r == r'
  | .x2 _, .u i => i.val == 3
  | .u i, .x2 _ => i.val == 3
  | _, _ => false

/-- The `54`-vertex counterexample graph to literal Lemma 8 (`lem_i3`). -/
def counterexI3Graph : SimpleGraph CounterexI3V where
  Adj v w := counterexI3AdjBool v w = true
  symm := ⟨fun v w h ↦ by
    cases v <;> cases w <;> simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at h ⊢
    all_goals first | exact h | exact h.symm⟩
  loopless := ⟨fun v h ↦ by
    cases v with
    | u i =>
      simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq, or_self] at h
      have hi := i.isLt
      omega
    | s _ | x0 _ | x1 _ | x2 _ | leaf _ => simp [counterexI3AdjBool] at h⟩

instance instDecidableRelCounterexI3Graph : DecidableRel counterexI3Graph.Adj :=
  fun v w ↦ inferInstanceAs (Decidable (counterexI3AdjBool v w = true))

/-- Coloring `col : CounterexI3V → Option (Fin 14)` for the counterexample. -/
def counterexI3Col : CounterexI3V → Option (Fin 14)
  | .u j => some j
  | .s _ => none
  | .x0 _ => some ⟨0, by omega⟩
  | .x1 _ => some ⟨1, by omega⟩
  | .x2 _ => some ⟨2, by omega⟩
  | .leaf _ => none

/-- The well-colored `14`-cycle `C* = (u_0, ..., u_{13})` in `counterexI3Graph`. -/
def counterexI3Cycle : SimpleGraph.Copy (SimpleGraph.cycleGraph 14) counterexI3Graph where
  toHom :=
    { toFun := CounterexI3V.u
      map_rel' := fun {i j} hij ↦ by
        change counterexI3AdjBool (.u i) (.u j) = true
        simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq]
        rw [SimpleGraph.cycleGraph_adj] at hij
        have hilt := i.isLt; have hjlt := j.isLt
        rcases hij with h | h
        · right
          have hv : (i - j : Fin 14).val = 1 := congrArg Fin.val h
          rw [Fin.val_sub] at hv
          omega
        · left
          have hv : (j - i : Fin 14).val = 1 := congrArg Fin.val h
          rw [Fin.val_sub] at hv
          omega }
  injective' _ _ h := CounterexI3V.u.inj h

lemma counterexI3Cycle_apply (j : Fin 14) : counterexI3Cycle j = .u j := by
  rfl

lemma counterexI3_wellColored (j : Fin 14) :
    counterexI3Col (counterexI3Cycle j) = some j := by
  rw [counterexI3Cycle_apply]
  rfl

/-! ### Exact degrees and heaviness -/

private lemma counterexI3_adj_u0_iff (v : CounterexI3V) :
    counterexI3Graph.Adj (.u ⟨0, by decide⟩) v ↔
      v = .u ⟨1, by decide⟩ ∨ v = .u ⟨13, by decide⟩ ∨
      (∃ a : Fin 2, v = .s a) ∨ (∃ l : Fin 8, v = .leaf l) := by
  cases v with
  | u j =>
    change counterexI3AdjBool (.u ⟨0, by decide⟩) (.u j) = true ↔ _
    simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq, CounterexI3V.u.injEq,
      Fin.ext_iff, reduceCtorEq, exists_false, or_false]
    have hj := j.isLt
    omega
  | s a =>
    change counterexI3AdjBool (.u ⟨0, by decide⟩) (.s a) = true ↔ _
    simp [counterexI3AdjBool]
  | leaf l =>
    change counterexI3AdjBool (.u ⟨0, by decide⟩) (.leaf l) = true ↔ _
    simp [counterexI3AdjBool]
  | x0 _ | x1 _ | x2 _ =>
    change counterexI3AdjBool (.u ⟨0, by decide⟩) _ = true ↔ _
    simp [counterexI3AdjBool]

lemma counterexI3_degree_u0 :
    counterexI3Graph.degree (.u ⟨0, by decide⟩) = 12 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let S : Finset CounterexI3V :=
    ({.u ⟨1, by decide⟩, .u ⟨13, by decide⟩} : Finset CounterexI3V) ∪
    (Finset.univ.image CounterexI3V.s) ∪ (Finset.univ.image CounterexI3V.leaf)
  have hEq : counterexI3Graph.neighborFinset (.u ⟨0, by decide⟩) = S := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, counterexI3_adj_u0_iff]
    simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (h | h | ⟨a, rfl⟩ | ⟨l, rfl⟩)
      · left; left; left; exact h
      · left; left; right; exact h
      · left; right; exact ⟨a, rfl⟩
      · right; exact ⟨l, rfl⟩
    · rintro (((h | h) | ⟨a, rfl⟩) | ⟨l, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  rw [hEq]
  have hd1 : Disjoint ({.u ⟨1, by decide⟩, .u ⟨13, by decide⟩} : Finset CounterexI3V)
      (Finset.univ.image CounterexI3V.s) := by
    rw [Finset.disjoint_left]; intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    rcases hx with h | h <;> cases h
  have hd2 : Disjoint (({.u ⟨1, by decide⟩, .u ⟨13, by decide⟩} : Finset CounterexI3V) ∪
      Finset.univ.image CounterexI3V.s) (Finset.univ.image CounterexI3V.leaf) := by
    rw [Finset.disjoint_left]; intro x hx hy
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with (h | h) | ⟨_, h⟩ <;> cases h
  dsimp only [S]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_pair (by decide),
    Finset.card_image_of_injective _ (fun _ _ h ↦ CounterexI3V.s.inj h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ CounterexI3V.leaf.inj h),
    Finset.card_fin, Finset.card_fin]

lemma counterexI3_degree_u_le (j : Fin 14) :
    counterexI3Graph.degree (counterexI3Cycle j) ≤
      counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩) := by
  rw [counterexI3Cycle_apply, counterexI3Cycle_apply, counterexI3_degree_u0,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hj0 : j.val = 0
  · have : j = ⟨0, by decide⟩ := Fin.ext hj0
    rw [this, SimpleGraph.card_neighborFinset_eq_degree, counterexI3_degree_u0]
  · by_cases hj3 : j.val = 3
    · have hj3' : j = ⟨3, by decide⟩ := Fin.ext hj3
      rw [hj3']
      have hsub : counterexI3Graph.neighborFinset (.u ⟨3, by decide⟩) ⊆
          ({.u ⟨2, by decide⟩, .u ⟨4, by decide⟩} : Finset CounterexI3V) ∪
          Finset.univ.image CounterexI3V.x2 := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        cases v with
        | u i =>
          change counterexI3AdjBool (.u ⟨3, by decide⟩) (.u i) = true at hv
          simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at hv
          have hi := i.isLt
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
            CounterexI3V.u.injEq, Fin.ext_iff]
          left; omega
        | x2 r =>
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        | s _ | x0 _ | x1 _ | leaf _ =>
          change counterexI3AdjBool (.u ⟨3, by decide⟩) _ = true at hv
          simp [counterexI3AdjBool] at hv
      calc (counterexI3Graph.neighborFinset (.u ⟨3, by decide⟩)).card
          ≤ (({.u ⟨2, by decide⟩, .u ⟨4, by decide⟩} : Finset CounterexI3V) ∪
              Finset.univ.image CounterexI3V.x2).card := Finset.card_le_card hsub
        _ ≤ ({.u ⟨2, by decide⟩, .u ⟨4, by decide⟩} : Finset CounterexI3V).card +
              (Finset.univ.image CounterexI3V.x2).card := Finset.card_union_le _ _
        _ ≤ 2 + 10 := Nat.add_le_add Finset.card_le_two
            ((Finset.card_image_le).trans (by simp))
        _ = 12 := rfl
    · have hsub : counterexI3Graph.neighborFinset (.u j) ⊆
          {.u ⟨(j.val + 1) % 14, Nat.mod_lt _ (by omega)⟩,
           .u ⟨(j.val + 13) % 14, Nat.mod_lt _ (by omega)⟩} := by
        intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        cases v with
        | u i =>
          change counterexI3AdjBool (.u j) (.u i) = true at hv
          simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at hv
          have hi := i.isLt; have hj := j.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton, CounterexI3V.u.injEq, Fin.ext_iff]
          omega
        | s _ | leaf _ | x2 _ | x0 _ | x1 _ =>
          change counterexI3AdjBool (.u j) _ = true at hv
          simp only [counterexI3AdjBool, beq_iff_eq] at hv
          first | cases hv | omega
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

lemma counterexI3_degree_x0 (r : Fin 10) :
    counterexI3Graph.degree (.x0 r) = 3 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hEq : counterexI3Graph.neighborFinset (.x0 r) =
      {.s ⟨0, by decide⟩, .s ⟨1, by decide⟩, .x1 r} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset]
    cases v with
    | s a =>
      change counterexI3AdjBool (.x0 r) (.s a) = true ↔ _
      simp only [counterexI3AdjBool, true_iff, Finset.mem_insert, Finset.mem_singleton,
        CounterexI3V.s.injEq, Fin.ext_iff, reduceCtorEq, or_false]
      have ha := a.isLt; omega
    | x1 r' =>
      change counterexI3AdjBool (.x0 r) (.x1 r') = true ↔ _
      simp only [counterexI3AdjBool, beq_iff_eq, Finset.mem_insert, Finset.mem_singleton,
        reduceCtorEq, false_or, CounterexI3V.x1.injEq]
      exact eq_comm
    | u _ | x0 _ | x2 _ | leaf _ =>
      change counterexI3AdjBool (.x0 r) _ = true ↔ _
      simp [counterexI3AdjBool]
  rw [hEq, Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by intro h; cases h)]

lemma counterexI3_heavy_thresh_lt_two :
    ((Fintype.card CounterexI3V : ℝ) ^ ((1 : ℝ) / 7)) < 2 := by
  rw [card_counterexI3V]
  have h54 : (54 : ℝ) < (2 : ℝ) ^ (7 : ℝ) := by norm_num
  have h1 : (54 : ℝ) ^ ((1 : ℝ) / 7) < ((2 : ℝ) ^ (7 : ℝ)) ^ ((1 : ℝ) / 7) :=
    Real.rpow_lt_rpow (by norm_num) h54 (by norm_num)
  rw [← Real.rpow_mul (by norm_num)] at h1
  norm_num at h1
  exact h1

lemma counterexI3_u0_heavy :
    IsHeavy counterexI3Graph ((Fintype.card CounterexI3V : ℝ) ^ ((1 : ℝ) / 7))
      (counterexI3Cycle ⟨0, by decide⟩) := by
  rw [isHeavy_iff, counterexI3Cycle_apply, counterexI3_degree_u0]
  have h := counterexI3_heavy_thresh_lt_two
  linarith

lemma counterexI3_x0_heavy (r : Fin 10) :
    IsHeavy counterexI3Graph ((Fintype.card CounterexI3V : ℝ) ^ ((1 : ℝ) / 7)) (.x0 r) := by
  rw [isHeavy_iff, counterexI3_degree_x0]
  have h := counterexI3_heavy_thresh_lt_two
  linarith

/-! ### Cycle-length exclusion for `s_0, s_1` via bipartite double counting -/

private def isL : CounterexI3V → Bool
  | .s _ => true
  | _ => false

private def isR : CounterexI3V → Bool
  | .u j => j.val == 0
  | .x0 _ => true
  | _ => false

private def isEntry : CounterexI3V → Bool
  | .u j => j.val == 1 || j.val == 13
  | .x1 _ => true
  | _ => false

private def isExit : CounterexI3V → Bool
  | .u j => j.val == 2 || j.val == 4
  | .x2 _ => true
  | _ => false

private lemma mod_succ_pred {m a : ℕ} (hm : 0 < m) (ha : a < m) :
    ((a + 1) % m + m - 1) % m = a := by
  by_cases h : a + 1 < m
  · rw [Nat.mod_eq_of_lt h, show a + 1 + m - 1 = a + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  · have ha' : a + 1 = m := by omega
    rw [ha', Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_pred_succ {m a : ℕ} (hm : 0 < m) (ha : a < m) :
    ((a + m - 1) % m + 1) % m = a := by
  by_cases h : a = 0
  · subst h; simp only [Nat.zero_add]
    rw [Nat.mod_eq_of_lt (a := m - 1) (by omega), show m - 1 + 1 = m by omega, Nat.mod_self]
  · rw [show a + m - 1 = (a - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (a := a - 1) (by omega), show a - 1 + 1 = a by omega, Nat.mod_eq_of_lt ha]

private lemma mod_succ_ne_pred {m a : ℕ} (hm : 3 ≤ m) (ha : a < m) :
    (a + 1) % m ≠ (a + m - 1) % m := by
  by_cases h0 : a = 0
  · subst h0
    rw [Nat.zero_add, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases h1 : a + 1 < m
    · rw [Nat.mod_eq_of_lt h1, show a + m - 1 = (a - 1) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have ha' : a + 1 = m := by omega
      rw [ha', Nat.mod_self, show a + m - 1 = (a - 1) + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega

private lemma cycleGraph_adj_mod_succ {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
  have hi := i.isLt
  by_cases h : i.val + 1 < m
  · have hidx : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val + 1, h⟩ :=
      Fin.ext (Nat.mod_eq_of_lt h)
    rw [hidx]
    exact cycleGraph_adj_succ hm h
  · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx : (⟨(m - 1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ := by
      ext; dsimp only; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    simp only [hi_eq, hidx]
    exact (cycleGraph_adj_zero_last hm).symm

private lemma cycle_not_mem_of_deg_le_one {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) counterexI3Graph)
    {v w : CounterexI3V} (hdeg : ∀ x, counterexI3Graph.Adj v x → x = w) (i : Fin m) :
    f i ≠ v := by
  intro hfi
  let i1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne : i1 ≠ i2 := fun heq ↦ mod_succ_ne_pred hm i.isLt (congrArg Fin.val heq)
  have hadj1 : counterexI3Graph.Adj v (f i1) := by
    rw [← hfi]; exact f.toHom.map_rel (cycleGraph_adj_mod_succ hm i)
  have hadj2 : counterexI3Graph.Adj v (f i2) := by
    rw [← hfi]
    have h := cycleGraph_adj_mod_succ hm i2
    have hfin : (⟨(i2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
      Fin.ext (mod_pred_succ (by omega) i.isLt)
    rw [hfin] at h
    exact (f.toHom.map_rel h).symm
  exact hne (f.injective ((hdeg _ hadj1).trans (hdeg _ hadj2).symm))

private lemma cycle_both_neighbors_of_deg_two {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) counterexI3Graph)
    {v w₁ w₂ : CounterexI3V} (hdeg : ∀ x, counterexI3Graph.Adj v x → x = w₁ ∨ x = w₂)
    {i : Fin m} (hfi : f i = v) :
    (∃ j, f j = w₁) ∧ (∃ j, f j = w₂) := by
  let i1 : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hne : f i1 ≠ f i2 := fun heq ↦
    mod_succ_ne_pred hm i.isLt (congrArg Fin.val (f.injective heq))
  have h1 : f i1 = w₁ ∨ f i1 = w₂ := hdeg _ (by
    rw [← hfi]; exact f.toHom.map_rel (cycleGraph_adj_mod_succ hm i))
  have h2 : f i2 = w₁ ∨ f i2 = w₂ := hdeg _ (by
    rw [← hfi]
    have h := cycleGraph_adj_mod_succ hm i2
    have hfin : (⟨(i2.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
      Fin.ext (mod_pred_succ (by omega) i.isLt)
    rw [hfin] at h; exact (f.toHom.map_rel h).symm)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
  · exact ⟨⟨i2, h2⟩, ⟨i1, h1⟩⟩
  · exact absurd (h1.trans h2.symm) hne

private lemma deg_two_u_mid (j : Fin 14) (hj0 : j.val ≠ 0) (hj3 : j.val ≠ 3) (x : CounterexI3V)
    (h : counterexI3Graph.Adj (.u j) x) :
    x = .u ⟨(j.val + 1) % 14, Nat.mod_lt _ (by omega)⟩ ∨
    x = .u ⟨(j.val + 13) % 14, Nat.mod_lt _ (by omega)⟩ := by
  cases x with
  | u i =>
    change counterexI3AdjBool (.u j) (.u i) = true at h
    simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at h
    have hi := i.isLt; have hj := j.isLt
    simp only [CounterexI3V.u.injEq, Fin.ext_iff]; omega
  | s _ | leaf _ | x2 _ | x0 _ | x1 _ =>
    change counterexI3AdjBool (.u j) _ = true at h
    simp only [counterexI3AdjBool, beq_iff_eq] at h
    first | cases h | omega

private lemma deg_two_x1 (r : Fin 10) (x : CounterexI3V) (h : counterexI3Graph.Adj (.x1 r) x) :
    x = .x0 r ∨ x = .x2 r := by
  cases x with
  | x0 r' | x2 r' =>
    change counterexI3AdjBool (.x1 r) _ = true at h
    simp only [counterexI3AdjBool, beq_iff_eq] at h
    subst h; simp
  | u _ | s _ | x1 _ | leaf _ =>
    change counterexI3AdjBool (.x1 r) _ = true at h
    simp [counterexI3AdjBool] at h

private lemma deg_two_x2 (r : Fin 10) (x : CounterexI3V) (h : counterexI3Graph.Adj (.x2 r) x) :
    x = .x1 r ∨ x = .u ⟨3, by decide⟩ := by
  cases x with
  | x1 r' =>
    change counterexI3AdjBool (.x2 r) (.x1 r') = true at h
    simp only [counterexI3AdjBool, beq_iff_eq] at h
    subst h; simp
  | u i =>
    change counterexI3AdjBool (.x2 r) (.u i) = true at h
    simp only [counterexI3AdjBool, beq_iff_eq] at h
    right; congr 1; exact Fin.ext h
  | s _ | x0 _ | x2 _ | leaf _ =>
    change counterexI3AdjBool (.x2 r) _ = true at h
    simp [counterexI3AdjBool] at h

/-- Every simple cycle in `counterexI3Graph` containing `s_0` or `s_1` satisfies
`m = 2 * cntL + 6 * c3 + 8 * cB` with `1 ≤ cntL ≤ 2`, `c3 ≤ 1`, `cB ≤ c3`, hence
`m ∈ {2, 4, 8, 10, 16, 18}` and in particular `m ≠ 12` and `m ≠ 14`. -/
theorem counterexI3_cycle_ne_12_14 {m : ℕ} (hm : 3 ≤ m)
    (f : SimpleGraph.Copy (SimpleGraph.cycleGraph m) counterexI3Graph)
    (a : Fin 2) (hs : ∃ i : Fin m, f i = .s a) :
    m ≠ 12 ∧ m ≠ 14 := by
  let S : Finset CounterexI3V := Finset.univ.image f
  have hfinj : Function.Injective (fun i : Fin m ↦ f i) := fun _ _ h ↦ f.injective h
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hmemS : ∀ v, v ∈ S ↔ ∃ i : Fin m, f i = v := fun v ↦ by simp [S]
  have hno_leaf : ∀ l : Fin 8, CounterexI3V.leaf l ∉ S := by
    intro l hl
    obtain ⟨i, hi⟩ := (hmemS _).mp hl
    exact cycle_not_mem_of_deg_le_one hm f (v := .leaf l) (w := .u ⟨0, by decide⟩) (fun x hx ↦ by
      cases x with
      | u j =>
        change counterexI3AdjBool (.leaf l) (.u j) = true at hx
        simp only [counterexI3AdjBool, beq_iff_eq] at hx
        congr 1; exact Fin.ext hx
      | s _ | x0 _ | x1 _ | x2 _ | leaf _ =>
        change counterexI3AdjBool (.leaf l) _ = true at hx
        simp [counterexI3AdjBool] at hx) i hi
  have hA_iff : CounterexI3V.u ⟨1, by decide⟩ ∈ S ↔ CounterexI3V.u ⟨2, by decide⟩ ∈ S := by
    constructor <;> intro h
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      have h1 := (cycle_both_neighbors_of_deg_two hm f
        (deg_two_u_mid ⟨1, by decide⟩ (by decide) (by decide)) hi).1
      exact (hmemS _).mpr h1
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      have h2 := (cycle_both_neighbors_of_deg_two hm f
        (deg_two_u_mid ⟨2, by decide⟩ (by decide) (by decide)) hi).2
      exact (hmemS _).mpr h2
  have hP_iff : ∀ r : Fin 10, CounterexI3V.x1 r ∈ S ↔ CounterexI3V.x2 r ∈ S := fun r ↦ by
    constructor <;> intro h
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      exact (hmemS _).mpr (cycle_both_neighbors_of_deg_two hm f (deg_two_x1 r) hi).2
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      exact (hmemS _).mpr (cycle_both_neighbors_of_deg_two hm f (deg_two_x2 r) hi).1
  have hB_step : ∀ (j : ℕ) (hj4 : 4 ≤ j) (hj13 : j < 13),
      CounterexI3V.u ⟨j, by omega⟩ ∈ S ↔ CounterexI3V.u ⟨j + 1, by omega⟩ ∈ S := by
    intro j hj4 hj13
    constructor <;> intro h
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      have h1 := (cycle_both_neighbors_of_deg_two hm f
        (deg_two_u_mid ⟨j, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hi).1
      convert (hmemS _).mpr h1 using 2; ext; dsimp only; omega
    · obtain ⟨i, hi⟩ := (hmemS _).mp h
      have h2 := (cycle_both_neighbors_of_deg_two hm f
        (deg_two_u_mid ⟨j + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)) hi).2
      convert (hmemS _).mpr h2 using 2; ext; dsimp only; omega
  have hB_all : ∀ (j : Fin 14), 4 ≤ j.val →
      (CounterexI3V.u j ∈ S ↔ CounterexI3V.u ⟨4, by decide⟩ ∈ S) := by
    intro j hj4
    obtain ⟨val, hlt⟩ := j
    dsimp only at hj4
    have : ∀ k, (hk : 4 + k < 14) →
        (CounterexI3V.u ⟨4 + k, hk⟩ ∈ S ↔ CounterexI3V.u ⟨4, by decide⟩ ∈ S) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        exact (hB_step (4 + k) (by omega) (by omega)).symm.trans (ih (by omega))
    have hval : (⟨val, hlt⟩ : Fin 14) = ⟨4 + (val - 4), by omega⟩ := by ext; dsimp only; omega
    rw [hval]
    exact this (val - 4) (by omega)
  have hB_to_u3 : CounterexI3V.u ⟨4, by decide⟩ ∈ S → CounterexI3V.u ⟨3, by decide⟩ ∈ S := by
    intro h
    obtain ⟨i, hi⟩ := (hmemS _).mp h
    have h2 := (cycle_both_neighbors_of_deg_two hm f
      (deg_two_u_mid ⟨4, by decide⟩ (by decide) (by decide)) hi).2
    exact (hmemS _).mpr h2
  let succE : Fin m ≃ Fin m :=
    { toFun := fun i ↦ ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun i ↦ ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext (mod_succ_pred (by omega) i.isLt)
      right_inv := fun i ↦ Fin.ext (mod_pred_succ (by omega) i.isLt) }
  have hadj_succ : ∀ i : Fin m, counterexI3Graph.Adj (f i) (f (succE i)) := fun i ↦
    f.toHom.map_rel (cycleGraph_adj_mod_succ hm i)
  have hcnt_eq : ∀ P : CounterexI3V → Bool,
      (Finset.univ.filter fun i : Fin m ↦ P (f i) = true).card =
      (S.filter fun v ↦ P v = true).card := fun P ↦ by
    have hEq : (Finset.univ.filter fun i : Fin m ↦ P (f i) = true).image f =
        S.filter fun v ↦ P v = true := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, hi⟩
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, hi, rfl⟩
    rw [← hEq, Finset.card_image_of_injective _ hfinj]
  have hshift : ∀ P Q : CounterexI3V → Bool,
      (Finset.univ.filter fun i : Fin m ↦ P (f i) = true ∧ Q (f (succE i)) = true).card =
      (Finset.univ.filter fun i : Fin m ↦ P (f (succE.symm i)) = true ∧ Q (f i) = true).card :=
    fun P Q ↦ by
      refine Finset.card_bij (fun i _ ↦ succE i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa using hi
      · intro _ _ _ _ h; exact succE.injective h
      · intro j hj
        refine ⟨succE.symm j, ?_, succE.apply_symm_apply j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        simpa using hj
  have hdir_full : ∀ P Q : CounterexI3V → Bool,
      (∀ v w, v ∈ S → w ∈ S → P v = true → counterexI3Graph.Adj v w → Q w = true) →
      (Finset.univ.filter fun i : Fin m ↦ P (f i) = true ∧ Q (f (succE i)) = true).card =
        (S.filter fun v ↦ P v = true).card ∧
      (Finset.univ.filter fun i : Fin m ↦ Q (f i) = true ∧ P (f (succE i)) = true).card =
        (S.filter fun v ↦ P v = true).card := fun P Q hPQ ↦ by
    constructor
    · rw [← hcnt_eq P]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      intro hp
      exact hPQ (f i) (f (succE i)) ((hmemS _).mpr ⟨i, rfl⟩) ((hmemS _).mpr ⟨succE i, rfl⟩)
        hp (hadj_succ i)
    · rw [hshift Q P, ← hcnt_eq P]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hp
      exact hPQ (f i) (f (succE.symm i)) ((hmemS _).mpr ⟨i, rfl⟩)
        ((hmemS _).mpr ⟨succE.symm i, rfl⟩) hp (by
          have h := hadj_succ (succE.symm i)
          rw [succE.apply_symm_apply] at h; exact h.symm)
  have hdir_deg2_split : ∀ P Q : CounterexI3V → Bool,
      (∀ v, Q v = true → ∃ w₁ w₂, P w₁ = true ∧ P w₂ = false ∧
        ∀ x, counterexI3Graph.Adj v x → x = w₁ ∨ x = w₂) →
      (Finset.univ.filter fun i : Fin m ↦ Q (f i) = true ∧ P (f (succE i)) = true).card +
      (Finset.univ.filter fun i : Fin m ↦ P (f i) = true ∧ Q (f (succE i)) = true).card =
        (S.filter fun v ↦ Q v = true).card := fun P Q hQ ↦ by
    rw [hshift P Q, ← hcnt_eq Q]
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin m ↦ Q (f i) = true ∧ P (f (succE i)) = true)
        (Finset.univ.filter fun i : Fin m ↦ P (f (succE.symm i)) = true ∧ Q (f i) = true) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      obtain ⟨w₁, w₂, hw₁, hw₂, hdeg⟩ := hQ (f i) hi1.1
      have hne : f (succE i) ≠ f (succE.symm i) := fun heq ↦
        mod_succ_ne_pred hm i.isLt (congrArg Fin.val (f.injective heq))
      have ha1 : f (succE i) = w₁ ∨ f (succE i) = w₂ := hdeg _ (hadj_succ i)
      have ha2 : f (succE.symm i) = w₁ ∨ f (succE.symm i) = w₂ := hdeg _ (by
        have h := hadj_succ (succE.symm i); rw [succE.apply_symm_apply] at h; exact h.symm)
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
      · exact hne (h1.trans h2.symm)
      · rw [h2, hw₂] at hi2; exact Bool.false_ne_true hi2.1
      · rw [h1, hw₂] at hi1; exact Bool.false_ne_true hi1.2
      · exact hne (h1.trans h2.symm)
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨hq, _⟩ | ⟨_, hq⟩) <;> exact hq
    · intro hq
      obtain ⟨w₁, w₂, hw₁, hw₂, hdeg⟩ := hQ (f i) hq
      have hne : f (succE i) ≠ f (succE.symm i) := fun heq ↦
        mod_succ_ne_pred hm i.isLt (congrArg Fin.val (f.injective heq))
      have ha1 := hdeg _ (hadj_succ i)
      have ha2 := hdeg _ (by
        have h := hadj_succ (succE.symm i); rw [succE.apply_symm_apply] at h; exact h.symm)
      rcases ha1 with h1 | h1 <;> rcases ha2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · left; exact ⟨hq, h1 ▸ hw₁⟩
      · right; exact ⟨h2 ▸ hw₁, hq⟩
      · exact absurd (h1.trans h2.symm) hne
  have hLR := hdir_full isL isR (fun v w _ _ hv hadj ↦ by
    cases v <;> cases w <;> simp only [isL, isR, beq_iff_eq] at hv ⊢
    all_goals try exact False.elim (Bool.false_ne_true hv)
    all_goals change counterexI3AdjBool _ _ = true at hadj
    all_goals simp only [counterexI3AdjBool, beq_iff_eq] at hadj
    all_goals exact hadj)
  have hREntry := hdir_deg2_split isR isEntry (fun v hv ↦ by
    cases v with
    | u j =>
      simp only [isEntry, Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with h1 | h13
      · refine ⟨.u ⟨0, by decide⟩, .u ⟨2, by decide⟩, rfl, rfl, fun x hx ↦ ?_⟩
        have h := deg_two_u_mid j (by omega) (by omega) x hx
        rcases h with rfl | rfl
        · right; congr 1; ext; dsimp only; omega
        · left; congr 1; ext; dsimp only; omega
      · refine ⟨.u ⟨0, by decide⟩, .u ⟨12, by decide⟩, rfl, rfl, fun x hx ↦ ?_⟩
        have h := deg_two_u_mid j (by omega) (by omega) x hx
        rcases h with rfl | rfl
        · left; congr 1; ext; dsimp only; omega
        · right; congr 1; ext; dsimp only; omega
    | x1 r => exact ⟨.x0 r, .x2 r, rfl, rfl, deg_two_x1 r⟩
    | s _ | x0 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv))
  have hR_split : ∀ v w, v ∈ S → w ∈ S → isR v = true → counterexI3Graph.Adj v w →
      (isL w = true ∨ isEntry w = true) := fun v w _ hwS hv hadj ↦ by
    cases v with
    | u j =>
      simp only [isR, beq_iff_eq] at hv
      cases w with
      | u i =>
        change counterexI3AdjBool (.u j) (.u i) = true at hadj
        simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at hadj
        have hi := i.isLt; right
        simp only [isEntry, Bool.or_eq_true, beq_iff_eq]; omega
      | s _ => left; rfl
      | leaf l => exact absurd hwS (hno_leaf l)
      | x2 _ =>
        change counterexI3AdjBool (.u j) _ = true at hadj
        simp only [counterexI3AdjBool, beq_iff_eq] at hadj; omega
      | x0 _ | x1 _ =>
        change counterexI3AdjBool (.u j) _ = true at hadj; simp [counterexI3AdjBool] at hadj
    | x0 r =>
      cases w with
      | s _ => left; rfl
      | x1 _ => right; rfl
      | u _ | x0 _ | x2 _ | leaf _ =>
        change counterexI3AdjBool (.x0 r) _ = true at hadj; simp [counterexI3AdjBool] at hadj
    | s _ | x1 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv)
  have hLEntry_disj : ∀ w, ¬ (isL w = true ∧ isEntry w = true) := fun w ↦ by
    cases w <;> simp [isL, isEntry]
  have hR_out : (S.filter fun v ↦ isR v = true).card =
      (Finset.univ.filter fun i : Fin m ↦ isR (f i) = true ∧ isL (f (succE i)) = true).card +
      (Finset.univ.filter fun i : Fin m ↦
        isR (f i) = true ∧ isEntry (f (succE i)) = true).card := by
    rw [← hcnt_eq isR, ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hLEntry_disj _ ⟨h1.2, h2.2⟩)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hr
      rcases hR_split (f i) (f (succE i)) ((hmemS _).mpr ⟨i, rfl⟩)
        ((hmemS _).mpr ⟨succE i, rfl⟩) hr (hadj_succ i) with hl | he
      · exact Or.inl ⟨hr, hl⟩
      · exact Or.inr ⟨hr, he⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hR_in : (S.filter fun v ↦ isR v = true).card =
      (Finset.univ.filter fun i : Fin m ↦ isL (f i) = true ∧ isR (f (succE i)) = true).card +
      (Finset.univ.filter fun i : Fin m ↦
        isEntry (f i) = true ∧ isR (f (succE i)) = true).card := by
    rw [hshift isL isR, hshift isEntry isR, ← hcnt_eq isR, ← Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hLEntry_disj _ ⟨h1.1, h2.1⟩)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hr
      have hadj : counterexI3Graph.Adj (f i) (f (succE.symm i)) := by
        have h := hadj_succ (succE.symm i); rw [succE.apply_symm_apply] at h; exact h.symm
      rcases hR_split (f i) (f (succE.symm i)) ((hmemS _).mpr ⟨i, rfl⟩)
        ((hmemS _).mpr ⟨succE.symm i, rfl⟩) hr hadj with hl | he
      · exact Or.inl ⟨hl, hr⟩
      · exact Or.inr ⟨he, hr⟩
    · rintro (⟨_, hr⟩ | ⟨_, hr⟩) <;> exact hr
  have heq_R : 2 * (S.filter fun v ↦ isR v = true).card =
      2 * (S.filter fun v ↦ isL v = true).card + (S.filter fun v ↦ isEntry v = true).card := by
    omega
  let isU3 : CounterexI3V → Bool := fun v ↦ decide (v = .u ⟨3, by decide⟩)
  have hU3Exit_full := hdir_full isU3 isExit (fun v w _ _ hv hadj ↦ by
    have hv' : v = .u ⟨3, by decide⟩ := by simpa [isU3] using hv
    subst hv'
    cases w with
    | u j =>
      change counterexI3AdjBool (.u ⟨3, by decide⟩) (.u j) = true at hadj
      simp only [counterexI3AdjBool, Bool.or_eq_true, beq_iff_eq] at hadj
      have hj := j.isLt
      simp only [isExit, Bool.or_eq_true, beq_iff_eq]; omega
    | x2 _ => rfl
    | s _ | x0 _ | x1 _ | leaf _ =>
      change counterexI3AdjBool (.u ⟨3, by decide⟩) _ = true at hadj
      simp [counterexI3AdjBool] at hadj)
  have hU3Exit_deg2 := hdir_deg2_split isU3 isExit (fun v hv ↦ by
    cases v with
    | u j =>
      simp only [isExit, Bool.or_eq_true, beq_iff_eq] at hv
      rcases hv with h2 | h4
      · refine ⟨.u ⟨3, by decide⟩, .u ⟨1, by decide⟩, by simp [isU3], by simp [isU3], fun x hx ↦ ?_⟩
        have h := deg_two_u_mid j (by omega) (by omega) x hx
        rcases h with rfl | rfl
        · left; congr 1; ext; dsimp only; omega
        · right; congr 1; ext; dsimp only; omega
      · refine ⟨.u ⟨3, by decide⟩, .u ⟨5, by decide⟩, by simp [isU3], by simp [isU3], fun x hx ↦ ?_⟩
        have h := deg_two_u_mid j (by omega) (by omega) x hx
        rcases h with rfl | rfl
        · right; congr 1; ext; dsimp only; omega
        · left; congr 1; ext; dsimp only; omega
    | x2 r =>
      refine ⟨.u ⟨3, by decide⟩, .x1 r, by simp [isU3], by simp [isU3], fun x hx ↦ ?_⟩
      exact (deg_two_x2 r x hx).symm
    | s _ | x0 _ | x1 _ | leaf _ => exact False.elim (Bool.false_ne_true hv))
  have heq_exit : (S.filter fun v ↦ isExit v = true).card =
      2 * (S.filter fun v ↦ isU3 v = true).card := by
    omega
  have heq_entry_exit : (S.filter fun v ↦ isEntry v = true).card =
      (S.filter fun v ↦ isExit v = true).card := by
    let phi : CounterexI3V → CounterexI3V
      | .u j => if j.val = 1 then .u ⟨2, by decide⟩ else .u ⟨4, by decide⟩
      | .x1 r => .x2 r
      | v => v
    refine Finset.card_bij (fun v _ ↦ phi v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      cases v with
      | u j =>
        simp only [isEntry, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv.2 with h1 | h13
        · have hj1 : j = ⟨1, by decide⟩ := Fin.ext h1
          rw [hj1] at hv ⊢
          exact ⟨hA_iff.mp hv.1, by simp [phi, isExit]⟩
        · have hj13 : j = ⟨13, by decide⟩ := Fin.ext h13
          rw [hj13] at hv ⊢
          exact ⟨(hB_all ⟨13, by decide⟩ (by decide)).mp hv.1, by simp [phi, isExit]⟩
      | x1 r => exact ⟨(hP_iff r).mp hv.1, rfl⟩
      | s _ | x0 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv.2)
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [Finset.mem_filter] at hv₁ hv₂
      cases v₁ with
      | u j₁ =>
        simp only [isEntry, Bool.or_eq_true, beq_iff_eq] at hv₁
        cases v₂ with
        | u j₂ =>
          simp only [isEntry, Bool.or_eq_true, beq_iff_eq] at hv₂
          rcases hv₁.2 with h1 | h13 <;> rcases hv₂.2 with h2 | h23
          · congr 1; exact Fin.ext (h1.trans h2.symm)
          · simp [phi, h1, h23] at hEq
          · simp [phi, h13, h2] at hEq
          · congr 1; exact Fin.ext (h13.trans h23.symm)
        | x1 _ =>
          rcases hv₁.2 with h1 | h13
          · simp [phi, h1] at hEq
          · simp [phi, h13] at hEq
        | s _ | x0 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv₂.2)
      | x1 r₁ =>
        cases v₂ with
        | x1 r₂ => simp only [phi, CounterexI3V.x2.injEq] at hEq; rw [hEq]
        | u j₂ =>
          simp only [isEntry, Bool.or_eq_true, beq_iff_eq] at hv₂
          rcases hv₂.2 with h2 | h23
          · simp [phi, h2] at hEq
          · simp [phi, h23] at hEq
        | s _ | x0 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv₂.2)
      | s _ | x0 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hv₁.2)
    · intro w hw
      simp only [Finset.mem_filter] at hw
      cases w with
      | u j =>
        simp only [isExit, Bool.or_eq_true, beq_iff_eq] at hw
        rcases hw.2 with h2 | h4
        · have hj2 : j = ⟨2, by decide⟩ := Fin.ext h2
          rw [hj2] at hw ⊢
          refine ⟨.u ⟨1, by decide⟩, Finset.mem_filter.mpr ⟨hA_iff.mpr hw.1, by simp [isEntry]⟩,
            by simp [phi]⟩
        · have hj4 : j = ⟨4, by decide⟩ := Fin.ext h4
          rw [hj4] at hw ⊢
          refine ⟨.u ⟨13, by decide⟩,
            Finset.mem_filter.mpr ⟨(hB_all ⟨13, by decide⟩ (by decide)).mpr hw.1,
              by simp [isEntry]⟩, by simp [phi]⟩
      | x2 r =>
        exact ⟨.x1 r, Finset.mem_filter.mpr ⟨(hP_iff r).mpr hw.1, rfl⟩, rfl⟩
      | s _ | x0 _ | x1 _ | leaf _ => exact False.elim (Bool.false_ne_true hw.2)
  let isBMid : CounterexI3V → Bool := fun v ↦ match v with
    | .u j => decide (5 ≤ j.val ∧ j.val ≤ 12)
    | _ => false
  have hS_part : m =
      (S.filter fun v ↦ isL v = true).card +
      (S.filter fun v ↦ isR v = true).card +
      (S.filter fun v ↦ isU3 v = true).card +
      (S.filter fun v ↦ isEntry v = true).card +
      (S.filter fun v ↦ isExit v = true).card +
      (S.filter fun v ↦ isBMid v = true).card := by
    have hsum_part : ∀ v ∈ S,
        (if isL v = true then 1 else 0) + (if isR v = true then 1 else 0) +
        (if isU3 v = true then 1 else 0) + (if isEntry v = true then 1 else 0) +
        (if isExit v = true then 1 else 0) + (if isBMid v = true then 1 else 0) = 1 := by
      intro v hv
      cases v with
      | u j => fin_cases j <;> simp [isL, isR, isU3, isEntry, isExit, isBMid]
      | s _ | x0 _ | x1 _ | x2 _ => simp [isL, isR, isU3, isEntry, isExit, isBMid]
      | leaf l => exact absurd hv (hno_leaf l)
    calc m = S.card := hScard.symm
      _ = ∑ _v ∈ S, 1 := by simp
      _ = ∑ v ∈ S, ((if isL v = true then 1 else 0) + (if isR v = true then 1 else 0) +
            (if isU3 v = true then 1 else 0) + (if isEntry v = true then 1 else 0) +
            (if isExit v = true then 1 else 0) + (if isBMid v = true then 1 else 0)) :=
          Finset.sum_congr rfl fun v hv ↦ (hsum_part v hv).symm
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
  have hL_ge : 1 ≤ (S.filter fun v ↦ isL v = true).card := by
    have hmem : CounterexI3V.s a ∈ S.filter fun v ↦ isL v = true :=
      Finset.mem_filter.mpr ⟨(hmemS _).mpr hs, rfl⟩
    exact Finset.one_le_card.mpr ⟨_, hmem⟩
  have hL_le : (S.filter fun v ↦ isL v = true).card ≤ 2 := by
    have hsub : (S.filter fun v ↦ isL v = true) ⊆ {.s ⟨0, by decide⟩, .s ⟨1, by decide⟩} := by
      intro v hv
      have hlv := (Finset.mem_filter.mp hv).2
      cases v with
      | s b =>
        simp only [Finset.mem_insert, Finset.mem_singleton, CounterexI3V.s.injEq, Fin.ext_iff]
        have hb := b.isLt; omega
      | u _ | x0 _ | x1 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hlv)
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hU3_le : (S.filter fun v ↦ isU3 v = true).card ≤ 1 := by
    have hsub : (S.filter fun v ↦ isU3 v = true) ⊆ {.u ⟨3, by decide⟩} := by
      intro v hv; have := (Finset.mem_filter.mp hv).2
      simp only [isU3, decide_eq_true_eq] at this; simp [this]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hBMid_cases :
      ((S.filter fun v ↦ isBMid v = true).card = 0) ∨
      ((S.filter fun v ↦ isBMid v = true).card = 8 ∧
        (S.filter fun v ↦ isU3 v = true).card = 1) := by
    by_cases hu4 : CounterexI3V.u ⟨4, by decide⟩ ∈ S
    · right
      have hU3_mem : CounterexI3V.u ⟨3, by decide⟩ ∈ S.filter fun v ↦ isU3 v = true :=
        Finset.mem_filter.mpr ⟨hB_to_u3 hu4, by simp [isU3]⟩
      have hU3_eq : (S.filter fun v ↦ isU3 v = true).card = 1 :=
        le_antisymm hU3_le (Finset.one_le_card.mpr ⟨_, hU3_mem⟩)
      have hEq : (S.filter fun v ↦ isBMid v = true) =
          (Finset.univ : Finset (Fin 8)).image fun k ↦ .u ⟨k.val + 5, by omega⟩ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, hbm⟩
          cases v with
          | u j =>
            simp only [isBMid, decide_eq_true_eq] at hbm
            exact ⟨⟨j.val - 5, by omega⟩, by congr 1; ext; dsimp only; omega⟩
          | s _ | x0 _ | x1 _ | x2 _ | leaf _ => exact False.elim (Bool.false_ne_true hbm)
        · rintro ⟨k, rfl⟩
          refine ⟨(hB_all ⟨k.val + 5, by omega⟩ (by dsimp only; omega)).mpr hu4, ?_⟩
          simp only [isBMid, decide_eq_true_eq]; have hk := k.isLt; omega
      rw [hEq, Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg Fin.val (CounterexI3V.u.inj h); dsimp only at this
        exact Fin.ext (by omega)), Finset.card_fin]
      exact ⟨rfl, hU3_eq⟩
    · left
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨hvS, hbm⟩ := Finset.mem_filter.mp hv
      cases v with
      | u j =>
        simp only [isBMid, decide_eq_true_eq] at hbm
        exact hu4 ((hB_all j (by omega)).mp hvS)
      | s _ | x0 _ | x1 _ | x2 _ | leaf _ => exact Bool.false_ne_true hbm
  rcases hBMid_cases with h0 | ⟨h8, hu3⟩ <;> omega

/-! ### `11` internally disjoint well-colored paths from `s_a` to `u_3` -/

private lemma counterexI3_eleven_paths (a : Fin 2) :
    10 < maxDisjointPaths counterexI3Graph (leftLayer 7 counterexI3Col) 3
      (.s a) (.u ⟨3, by decide⟩) := by
  rw [lt_maxDisjointPaths_iff (by omega), hasDisjointWellColoredPaths_iff]
  let P : Fin 11 → WellColoredPath counterexI3Graph (leftLayer 7 counterexI3Col) 3
      (.s a) (.u ⟨3, by decide⟩) := fun idx ↦
    if h : idx.val < 10 then
      { vert := fun r ↦
          match r.val with
          | 0 => .x0 ⟨idx.val, h⟩
          | 1 => .x1 ⟨idx.val, h⟩
          | _ => .x2 ⟨idx.val, h⟩
        color_vert := fun r ↦ by
          fin_cases r <;> exact (leftLayer_eq_some_iff (by omega)).mpr ⟨_, rfl, rfl⟩
        adj_start := fun _ ↦ by
          change counterexI3AdjBool (.s a) (.x0 ⟨idx.val, h⟩) = true; rfl
        adj_step := fun j hj ↦ by
          have hj2 : j = 0 ∨ j = 1 := by omega
          rcases hj2 with rfl | rfl <;>
            · change counterexI3AdjBool _ _ = true; simp [counterexI3AdjBool]
        adj_end := fun _ ↦ by
          change counterexI3AdjBool (.x2 ⟨idx.val, h⟩) (.u ⟨3, by decide⟩) = true; rfl }
    else
      { vert := fun r ↦
          match r.val with
          | 0 => .u ⟨0, by decide⟩
          | 1 => .u ⟨1, by decide⟩
          | _ => .u ⟨2, by decide⟩
        color_vert := fun r ↦ by
          fin_cases r <;> exact (leftLayer_eq_some_iff (by omega)).mpr ⟨_, rfl, rfl⟩
        adj_start := fun _ ↦ by
          change counterexI3AdjBool (.s a) (.u ⟨0, by decide⟩) = true; rfl
        adj_step := fun j hj ↦ by
          have hj2 : j = 0 ∨ j = 1 := by omega
          rcases hj2 with rfl | rfl <;>
            · change counterexI3AdjBool _ _ = true; simp [counterexI3AdjBool]
        adj_end := fun _ ↦ by
          change counterexI3AdjBool (.u ⟨2, by decide⟩) (.u ⟨3, by decide⟩) = true
          simp [counterexI3AdjBool] }
  refine ⟨P, fun i j hij ↦ ?_⟩
  rw [WellColoredPath.internallyDisjoint_iff]
  intro r
  have hilt := i.isLt; have hjlt := j.isLt
  by_cases hi : i.val < 10 <;> by_cases hj : j.val < 10
  · dsimp only [P]; simp only [hi, hj, ↓reduceDIte]
    fin_cases r <;> (intro heq; dsimp only at heq)
    · exact hij (Fin.ext (congrArg (Fin.val (n := 10)) (CounterexI3V.x0.inj heq)))
    · exact hij (Fin.ext (congrArg (Fin.val (n := 10)) (CounterexI3V.x1.inj heq)))
    · exact hij (Fin.ext (congrArg (Fin.val (n := 10)) (CounterexI3V.x2.inj heq)))
  · dsimp only [P]; simp only [hi, hj, ↓reduceDIte]
    fin_cases r <;> simp
  · dsimp only [P]; simp only [hi, hj, ↓reduceDIte]
    fin_cases r <;> simp
  · exact absurd (Fin.ext (by omega)) hij

lemma counterexI3_s_mem_badSet3 (a : Fin 2) :
    CounterexI3V.s a ∈ badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3
      (by omega) := by
  rw [mem_badSet14_iff, counterexI3Cycle_apply, counterexI3Cycle_apply, f1214_values.2.2.1]
  refine ⟨by change counterexI3AdjBool (.u ⟨0, by decide⟩) (.s a) = true; rfl,
    rfl, ?_, ?_, counterexI3_eleven_paths a⟩
  · intro h
    obtain ⟨f, i, hi⟩ := (inCycle_iff _ _ _).mp h
    exact (counterexI3_cycle_ne_12_14 (by omega) f a ⟨i, hi⟩).1 rfl
  · intro h
    obtain ⟨f, i, hi⟩ := (inCycle_iff _ _ _).mp h
    exact (counterexI3_cycle_ne_12_14 (by omega) f a ⟨i, hi⟩).2 rfl

lemma counterexI3_card_badSet3_ge_two :
    2 ≤ (badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3 (by omega)).card := by
  have hsub : ({.s ⟨0, by decide⟩, .s ⟨1, by decide⟩} : Finset CounterexI3V) ⊆
      badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3 (by omega) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact counterexI3_s_mem_badSet3 _
  have := Finset.card_le_card hsub
  rw [Finset.card_pair (by decide)] at this
  exact this

/-! ### Main counterexample and non-vacuity witness theorems -/

/-- **Counterexample to literal Lemma 8 (`lem_i3`, `main.tex:472–474`)**:
Under ALL standing hypotheses of Section 4 (`counterexI3Cycle` well-colored, `u_0` of maximum
degree in `C*`, `u_0` and every color-`0` neighbor `x_0^{(r)}` heavy for threshold `n^{1/7}`,
and `f1214 3 = 10 ≥ 10`), the literal inequality `|B(3)| ≤ (1 / 8) deg(u_0)` fails because
`|B(3)| = 2 > (1 / 8) * 12 = 3 / 2`. Moreover, `|B(3)| = (1 / 8) deg(u_0) + 1 / 2`, showing the
sharpness of `lemma_i3_repaired`. -/
theorem lemma_i3_literal_counterexample :
    (∀ j : Fin 14, counterexI3Col (counterexI3Cycle j) = some j) ∧
    (∀ j : Fin 14, counterexI3Graph.degree (counterexI3Cycle j) ≤
      counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩)) ∧
    IsHeavy counterexI3Graph ((Fintype.card CounterexI3V : ℝ) ^ ((1 : ℝ) / 7))
      (counterexI3Cycle ⟨0, by decide⟩) ∧
    (∀ r : Fin 10, IsHeavy counterexI3Graph ((Fintype.card CounterexI3V : ℝ) ^ ((1 : ℝ) / 7))
      (.x0 r)) ∧
    10 ≤ f1214 3 ∧
    counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩) = 12 ∧
    (badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3 (by omega)).card = 2 ∧
    ¬ (((badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3 (by omega)).card : ℝ) ≤
        (1 / 8 : ℝ) * (counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩) : ℝ)) := by
  have hge2 := counterexI3_card_badSet3_ge_two
  have hdeg0 : counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩) = 12 := by
    rw [counterexI3Cycle_apply]; exact counterexI3_degree_u0
  have hf3 : 10 ≤ f1214 3 := by rw [f1214_values.2.2.1]
  have hrep := (lemma_i3_repaired counterexI3_wellColored
    (counterexI3_degree_u_le ⟨3, by decide⟩) (f := f1214) hf3).2
  rw [hdeg0] at hrep
  have hle2 : (badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3
      (by omega)).card ≤ 2 := by
    by_contra hgt
    have h3 : (3 : ℝ) ≤ ((badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3
        (by omega)).card : ℝ) := by exact_mod_cast (show 3 ≤ _ by omega)
    linarith
  have hcard2 : (badSet14 counterexI3Graph counterexI3Col counterexI3Cycle f1214 3
      (by omega)).card = 2 := le_antisymm hle2 hge2
  refine ⟨counterexI3_wellColored, counterexI3_degree_u_le, counterexI3_u0_heavy,
    counterexI3_x0_heavy, hf3, hdeg0, hcard2, ?_⟩
  rw [hcard2, hdeg0]
  norm_num

/-- Joint non-vacuity witness showing that all hypotheses of `prop_res_1214` and
`lemma_i3_repaired` are jointly inhabited on a non-degenerate `54`-vertex graph with a heavy
well-colored `14`-cycle and nonempty `B(3)`. -/
theorem counterexI3_satisfies_prop_res_1214_hyps :
    ((badUnion14Left counterexI3Graph counterexI3Col counterexI3Cycle).card : ℝ) ≤
      (35 / 72 : ℝ) * (counterexI3Graph.degree (counterexI3Cycle ⟨0, by decide⟩) : ℝ) + 3 :=
  prop_res_1214 counterexI3_wellColored counterexI3_degree_u_le

end Papers.arxiv_2304_02360
