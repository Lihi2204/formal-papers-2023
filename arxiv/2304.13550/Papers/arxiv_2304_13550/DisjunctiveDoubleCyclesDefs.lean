module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.TangentialCycleChains

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases

/-!
# Disjunctive Double Cycles: Definitions, Canonical Form, and Conjugacy (Section 5)

This module defines disjunctive double cycles `DC(s, s', a, b)` from Section 5 (,
`main.tex:1142-1191`) of Pacôme Perrotin and Sylvain Sené, *Turning block-sequential automata
networks into smaller parallel networks with isomorphic limit dynamics* (`arXiv:2304.13550`),
constructs their canonical realization `canonicalDC s s' a b`, proves that all realizations with the
same parameters `(s, s', a, b)` have conjugate dynamics, and establishes the De Morgan duality with
conjunctive double cycles (`main.tex:1147-1149`).

## Main definitions

* `literalEval`, `literalEvalEquiv`, `boolEquivSign`: Signed Boolean literals and signs of unary
  Boolean bijections (`true` = positive / identity, `false` = negative / negation).
* `DisjunctiveDoubleCycle F s s' a b`: A Boolean tangential cycle of two cycles of lengths `a, b`
  intersecting in a single central automaton, with disjunctive central clause and signs `s, s'`.
* `canonicalDC s s' a b`: Canonical realization of `DC(s, s', a, b)` on
  `Fin (1 + (a - 1) + (b - 1))` (also well-defined as the 1-node degenerate network at `a = b = 1`).

## Main results

* `not_exists_disjunctiveDoubleCycle_one_one`: No simple-digraph `DisjunctiveDoubleCycle` exists
  with `(a, b) = (1, 1)`.
* `canonicalDC_disjunctiveDoubleCycle`: `canonicalDC s s' a b` is a genuine
  `DisjunctiveDoubleCycle` whenever `1 ≤ a`, `1 ≤ b`, and `¬(a = 1 ∧ b = 1)`.
* `disjunctiveDoubleCycle_conj_canonicalDC`, `disjunctiveDoubleCycle_limitDynamicsIso`: Every
  realization of `DC(s, s', a, b)` is dynamically conjugate to `canonicalDC s s' a b`.
* `conjunctive_disjunctive_dual_iso`: Bitwise complementation conjugates any disjunctive double
  cycle to the corresponding conjunctive double cycle under every periodic schedule.
-/

public section

namespace Papers.arxiv_2304_13550

universe u v

/-! ### Signed Boolean literals and signs of `Bool ≃ Bool` -/

/-- Signed Boolean literal: `literalEval true b = b` (positive) and
`literalEval false b = !b` (negative). -/
@[expose]
def literalEval (pos : Bool) (b : Bool) : Bool :=
  if pos then b else !b

/-- Bijection `Bool ≃ Bool` associated to a literal sign (`true` = id, `false` = negation). -/
@[expose]
def literalEvalEquiv (pos : Bool) : Bool ≃ Bool where
  toFun := literalEval pos
  invFun := literalEval pos
  left_inv b := by cases pos <;> cases b <;> rfl
  right_inv b := by cases pos <;> cases b <;> rfl

/-- Sign of a Boolean bijection `e : Bool ≃ Bool`: `true` for the identity (positive edge),
`false` for negation (negative edge). -/
@[expose]
def boolEquivSign (e : Bool ≃ Bool) : Bool :=
  !(e false)

/-- Every Boolean bijection is evaluation of its signed literal. -/
theorem boolEquiv_eq_literalEval (e : Bool ≃ Bool) (b : Bool) :
    e b = literalEval (boolEquivSign e) b := by
  unfold boolEquivSign literalEval
  cases h0 : e false <;> cases h1 : e true
  · exfalso; exact Bool.false_ne_true (e.injective (h0.trans h1.symm))
  · cases b <;> simp [h0, h1]
  · cases b <;> simp [h0, h1]
  · exfalso; exact Bool.false_ne_true (e.injective (h0.trans h1.symm))

/-- The sign of `literalEvalEquiv pos` is `pos`. -/
@[simp]
theorem boolEquivSign_literalEvalEquiv (pos : Bool) :
    boolEquivSign (literalEvalEquiv pos) = pos := by
  cases pos <;> rfl

/-- The identity bijection has positive sign. -/
@[simp]
theorem boolEquivSign_refl : boolEquivSign (Equiv.refl Bool) = true := rfl

/-- Composition of Boolean bijections multiplies their signs (`==`). -/
theorem boolEquivSign_trans (e₁ e₂ : Bool ≃ Bool) :
    boolEquivSign (e₁.trans e₂) = (boolEquivSign e₁ == boolEquivSign e₂) := by
  have h1 := boolEquiv_eq_literalEval e₁ false
  have h2 := boolEquiv_eq_literalEval e₂ (e₁ false)
  change (!(e₂ (e₁ false))) = (boolEquivSign e₁ == boolEquivSign e₂)
  rw [h2, h1]
  cases boolEquivSign e₁ <;> cases boolEquivSign e₂ <;> rfl

/-- Every Boolean bijection is its own inverse. -/
theorem boolEquiv_symm_eq (e : Bool ≃ Bool) (b : Bool) : e.symm b = e b := by
  apply e.injective
  rw [Equiv.apply_symm_apply, boolEquiv_eq_literalEval e (e b), boolEquiv_eq_literalEval e b]
  cases boolEquivSign e <;> cases b <;> rfl

/-- Taking the inverse preserves `boolEquivSign`. -/
@[simp]
theorem boolEquivSign_symm (e : Bool ≃ Bool) : boolEquivSign e.symm = boolEquivSign e := by
  unfold boolEquivSign
  rw [boolEquiv_symm_eq]

/-- Two Boolean bijections are equal iff they have the same sign. -/
theorem boolEquiv_eq_iff_sign (e₁ e₂ : Bool ≃ Bool) :
    e₁ = e₂ ↔ boolEquivSign e₁ = boolEquivSign e₂ := by
  constructor
  · intro h; rw [h]
  · intro h
    ext b
    rw [boolEquiv_eq_literalEval e₁ b, boolEquiv_eq_literalEval e₂ b, h]

/-- A disjunctive clause over two distinct coordinates depends on precisely those two
coordinates. -/
theorem dependsOnCoord_disj_literals {S : Type u} (s₀ s₁ : Bool) {u₀ u₁ : S} (hne : u₀ ≠ u₁)
    (w : S) :
    DependsOnCoord (fun x : S → Bool ↦ literalEval s₀ (x u₀) || literalEval s₁ (x u₁)) w ↔
      w = u₀ ∨ w = u₁ := by
  classical
  constructor
  · intro hdep
    rw [dependsOnCoord_iff_exists_update] at hdep
    rcases hdep with ⟨x, a, hne_val⟩
    by_contra hnot
    push Not at hnot
    apply hne_val
    simp only [Function.update_of_ne (Ne.symm hnot.1), Function.update_of_ne (Ne.symm hnot.2)]
  · rintro (rfl | rfl)
    · rw [dependsOnCoord_iff_exists_update]
      refine ⟨fun k ↦ if k = u₁ then !s₁ else !s₀, s₀, ?_⟩
      simp only [Function.update_self, Function.update_of_ne hne.symm, hne, ↓reduceIte]
      cases s₀ <;> cases s₁ <;> decide
    · rw [dependsOnCoord_iff_exists_update]
      refine ⟨fun k ↦ if k = u₀ then !s₀ else !s₁, s₁, ?_⟩
      simp only [Function.update_self, Function.update_of_ne hne, hne.symm, ↓reduceIte]
      cases s₀ <;> cases s₁ <;> decide

/-- Indexing `(c :: xs ++ [c])` at `xs.length` recovers the last element of a nonempty `xs`. -/
private theorem getElem_cons_append_last {T : Type u} (c : T) (xs : List T) (hne : xs ≠ []) :
    (c :: xs ++ [c])[xs.length]'(by simp; omega) =
      xs[xs.length - 1]'(by have := List.length_pos_of_ne_nil hne; omega) := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons y ys =>
    change ((y :: ys) ++ [c])[ys.length]'(by simp; omega) = (y :: ys)[ys.length]'(by simp)
    exact List.getElem_append_left (by simp)

/-- One-step unfolding of `pathEquiv` at any positive index `m ≥ 1`. -/
private theorem pathEquiv_step {S : Type u} {A : Type v} {F : AutomataNetwork S A}
    (tc : TangentialCycle F) (hbij : tc.IsNonCentralBijective)
    (L : List S) (hnc : ∀ k (hk : k + 1 < L.length), L[k + 1]'hk ≠ tc.central)
    {m : ℕ} (hm_pos : 1 ≤ m) (hm : m < L.length) :
    pathEquiv tc hbij L hnc m hm =
      (pathEquiv tc hbij L hnc (m - 1) (by omega)).trans
        (nonCentralEquiv tc hbij (L[m]'hm) (by
          have h := hnc (m - 1) (by omega)
          have heq : m - 1 + 1 = m := by omega
          simpa [heq] using h)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rfl

/-! ### Disjunctive double cycles `DC(s, s', a, b)` and canonical realization -/

/-- A disjunctive double cycle `DC(s, s', a, b)` (`main.tex:1159-1190`): a Boolean tangential cycle
composed of two cycles of lengths `a, b` intersecting in a single central automaton, whose central
local function is a disjunctive clause and whose cycle signs (parity of negative edges) are
`s, s'`. -/
structure DisjunctiveDoubleCycle {S : Type u} [Finite S] (F : AutomataNetwork S Bool)
    (s s' : Bool) (a b : ℕ) where
  /-- Underlying tangential cycle decomposition of `F`. -/
  tc : TangentialCycle F
  /-- The network consists of exactly two cycles. -/
  numCycles_eq : tc.numCycles = 2
  /-- The two cycles intersect in a single central automaton (`tangentLength = 0`). -/
  tangentLength_eq : tc.tangentLength = 0
  /-- Length of the first cycle (`a`). -/
  cycleLength_zero : tc.cycleLength ⟨0, by omega⟩ = a
  /-- Length of the second cycle (`b`). -/
  cycleLength_one : tc.cycleLength ⟨1, by omega⟩ = b
  /-- Sign of the edge entering `tc.central` from cycle `0`. -/
  centralSign₀ : Bool
  /-- Sign of the edge entering `tc.central` from cycle `1`. -/
  centralSign₁ : Bool
  /-- The central local function is a disjunctive clause over its two in-neighbors. -/
  central_eq : ∀ x : S → Bool,
    F x tc.central =
      (literalEval centralSign₀ (x (tc.branchLast ⟨0, by omega⟩)) ||
        literalEval centralSign₁ (x (tc.branchLast ⟨1, by omega⟩)))
  /-- Overall sign of cycle `0` equals `s`. -/
  sign_zero :
    boolEquivSign ((cyclePathEquiv tc tc.isNonCentralBijective_of_bool ⟨0, by omega⟩).trans
      (literalEvalEquiv centralSign₀)) = s
  /-- Overall sign of cycle `1` equals `s'`. -/
  sign_one :
    boolEquivSign ((cyclePathEquiv tc tc.isNonCentralBijective_of_bool ⟨1, by omega⟩).trans
      (literalEvalEquiv centralSign₁)) = s'

namespace DisjunctiveDoubleCycle

variable {S : Type u} [Finite S] {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}

/-- In a disjunctive double cycle, `tangent` is the singleton `[central]`. -/
theorem tangent_eq (D : DisjunctiveDoubleCycle F s s' a b) :
    D.tc.tangent = [D.tc.central] := by
  have hlen : D.tc.tangent.length = 1 := by
    have hpos := List.length_pos_of_ne_nil D.tc.tangent_nonempty
    have ht0 := D.tangentLength_eq
    rw [TangentialCycle.tangentLength_eq] at ht0
    omega
  obtain ⟨c, rest, htc⟩ := List.exists_cons_of_ne_nil D.tc.tangent_nonempty
  have hrest : rest = [] := by
    rw [htc, List.length_cons] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  subst hrest
  have hc : D.tc.central = c := by rw [TangentialCycle.central_eq_head]; simp [htc]
  rw [hc, htc]

/-- In a disjunctive double cycle, `tangentEnd = central`. -/
theorem tangentEnd_eq_central (D : DisjunctiveDoubleCycle F s s' a b) :
    D.tc.tangentEnd = D.tc.central := by
  rw [TangentialCycle.tangentEnd_eq_getLast]
  simp [D.tangent_eq]

/-- Length of branch `0` is `a - 1` and `1 ≤ a`. -/
theorem length_branch_zero (D : DisjunctiveDoubleCycle F s s' a b) :
    (D.tc.branches ⟨0, by have := D.numCycles_eq; omega⟩).length = a - 1 ∧ 1 ≤ a := by
  have hcl := D.cycleLength_zero
  rw [TangentialCycle.cycleLength_eq, D.tangent_eq] at hcl
  simp only [List.length_singleton] at hcl
  omega

/-- Length of branch `1` is `b - 1` and `1 ≤ b`. -/
theorem length_branch_one (D : DisjunctiveDoubleCycle F s s' a b) :
    (D.tc.branches ⟨1, by have := D.numCycles_eq; omega⟩).length = b - 1 ∧ 1 ≤ b := by
  have hcl := D.cycleLength_one
  rw [TangentialCycle.cycleLength_eq, D.tangent_eq] at hcl
  simp only [List.length_singleton] at hcl
  omega

/-- No disjunctive double cycle has both cycles of length `1` (two distinct simple-digraph cycles
sharing one vertex cannot both be the same self-loop). -/
theorem not_one_one (D : DisjunctiveDoubleCycle F s s' a b) : ¬ (a = 1 ∧ b = 1) := by
  rintro ⟨ha, hb⟩
  have h0 : D.tc.branches ⟨0, by have := D.numCycles_eq; omega⟩ = [] :=
    List.eq_nil_of_length_eq_zero (by have := D.length_branch_zero.1; omega)
  have h1 : D.tc.branches ⟨1, by have := D.numCycles_eq; omega⟩ = [] :=
    List.eq_nil_of_length_eq_zero (by have := D.length_branch_one.1; omega)
  have heq := D.tc.at_most_one_empty_branch ⟨0, by have := D.numCycles_eq; omega⟩
    ⟨1, by have := D.numCycles_eq; omega⟩ h0 h1
  have : (0 : ℕ) = 1 := congrArg Fin.val heq
  omega

end DisjunctiveDoubleCycle

/-- **Boundary Disproof**: There is no simple-digraph disjunctive double cycle with
`(a, b) = (1, 1)`. -/
theorem not_exists_disjunctiveDoubleCycle_one_one {S : Type u} [Finite S]
    (F : AutomataNetwork S Bool) (s s' : Bool) :
    IsEmpty (DisjunctiveDoubleCycle F s s' 1 1) :=
  ⟨fun D ↦ D.not_one_one ⟨rfl, rfl⟩⟩

/-- Canonical realization of `DC(s, s', a, b)` on `Fin (1 + (a - 1) + (b - 1))`.
Vertex `0` is central with local function `literalEval s (x end₀) || literalEval s' (x end₁)`;
vertices `1, ..., a - 1` form branch `0` with identity local maps; vertices
`1 + (a - 1), ..., 1 + (a - 1) + (b - 2)` form branch `1` with identity local maps.
When `a = b = 1`, this is the degenerate 1-node network `x 0 ↦ literalEval s (x 0) ||
literalEval s' (x 0)`. -/
@[expose]
def canonicalDC (s s' : Bool) (a b : ℕ) :
    AutomataNetwork (Fin (1 + (a - 1) + (b - 1))) Bool :=
  fun x k ↦
    if k.val = 0 then
      let end₀ : Fin (1 + (a - 1) + (b - 1)) := ⟨a - 1, by omega⟩
      let end₁ : Fin (1 + (a - 1) + (b - 1)) :=
        if hb1 : b ≤ 1 then ⟨0, by omega⟩ else ⟨1 + (a - 1) + (b - 2), by omega⟩
      literalEval s (x end₀) || literalEval s' (x end₁)
    else if k.val = 1 + (a - 1) then
      x ⟨0, by omega⟩
    else
      x ⟨k.val - 1, by omega⟩

/-- Pointwise evaluation formula for `canonicalDC`. -/
theorem canonicalDC_apply (s s' : Bool) (a b : ℕ)
    (x : Fin (1 + (a - 1) + (b - 1)) → Bool) (k : Fin (1 + (a - 1) + (b - 1))) :
    canonicalDC s s' a b x k =
      if k.val = 0 then
        let end₀ : Fin (1 + (a - 1) + (b - 1)) := ⟨a - 1, by omega⟩
        let end₁ : Fin (1 + (a - 1) + (b - 1)) :=
          if _hb1 : b ≤ 1 then ⟨0, by omega⟩ else ⟨1 + (a - 1) + (b - 2), by omega⟩
        literalEval s (x end₀) || literalEval s' (x end₁)
      else if k.val = 1 + (a - 1) then
        x ⟨0, by omega⟩
      else
        x ⟨k.val - 1, by omega⟩ :=
  rfl

/-- Whenever `1 ≤ a`, `1 ≤ b`, and `¬(a = 1 ∧ b = 1)`, `canonicalDC s s' a b` is a genuine
`DisjunctiveDoubleCycle`. -/
def canonicalDC_disjunctiveDoubleCycle (s s' : Bool) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hne : ¬ (a = 1 ∧ b = 1)) :
    DisjunctiveDoubleCycle (canonicalDC s s' a b) s s' a b := by
  let n := 1 + (a - 1) + (b - 1)
  let c : Fin n := ⟨0, by omega⟩
  let b0 : List (Fin n) := (List.finRange (a - 1)).map fun j ↦ ⟨1 + j.val, by omega⟩
  let b1 : List (Fin n) := (List.finRange (b - 1)).map fun j ↦ ⟨1 + (a - 1) + j.val, by omega⟩
  let end₀ : Fin n := ⟨a - 1, by omega⟩
  let end₁ : Fin n := if hb1 : b ≤ 1 then ⟨0, by omega⟩ else ⟨1 + (a - 1) + (b - 2), by omega⟩
  have hb0_len : b0.length = a - 1 := by simp [b0]
  have hb1_len : b1.length = b - 1 := by simp [b1]
  have hend_ne : end₀ ≠ end₁ := by
    intro heq
    have hv := congrArg Fin.val heq
    dsimp only [end₀, end₁] at hv
    split_ifs at hv with hb1
    · dsimp only at hv; exact hne ⟨by omega, by omega⟩
    · dsimp only at hv; omega
  have hb0_mem : ∀ k : Fin n, k ∈ b0 ↔ 1 ≤ k.val ∧ k.val ≤ a - 1 := by
    intro k
    simp only [b0, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, rfl⟩; dsimp only; have := j.isLt; omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k.val - 1, by omega⟩, by ext; simp; omega⟩
  have hb1_mem : ∀ k : Fin n, k ∈ b1 ↔ 1 + (a - 1) ≤ k.val := by
    intro k
    have hk_lt : k.val < 1 + (a - 1) + (b - 1) := k.isLt
    simp only [b1, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨j, rfl⟩; dsimp only; omega
    · intro h1
      exact ⟨⟨k.val - (1 + (a - 1)), by omega⟩, by ext; simp; omega⟩
  have hb0_nd : b0.Nodup :=
    (List.nodup_finRange (a - 1)).map (fun i j hij ↦ by
      have hv := congrArg Fin.val hij; ext; dsimp at hv; omega)
  have hb1_nd : b1.Nodup :=
    (List.nodup_finRange (b - 1)).map (fun i j hij ↦ by
      have hv := congrArg Fin.val hij; ext; dsimp at hv; omega)
  have hpe_b0 : ∀ u v : Fin n,
      PathEdge (c :: b0 ++ [c]) u v ↔
        (v = c ∧ u = end₀) ∨ (1 ≤ v.val ∧ v.val ≤ a - 1 ∧ u.val = v.val - 1) := by
    intro u v
    rw [pathEdge_iff]
    have hlen : (c :: b0 ++ [c]).length = a + 1 := by simp [hb0_len]; omega
    have hget : ∀ (idx : ℕ) (hidx : idx < (c :: b0 ++ [c]).length),
        ((c :: b0 ++ [c])[idx]'hidx).val = if idx = a then 0 else idx := by
      intro idx hidx
      cases idx with
      | zero => simp [c, show (0 : ℕ) ≠ a by omega]
      | succ j =>
        by_cases hja : j < a - 1
        · have hjlen : j < b0.length := by omega
          have hcons : (c :: b0 ++ [c])[j + 1]'hidx = (b0 ++ [c])[j]'(by simp [hb0_len]; omega) :=
            rfl
          rw [hcons, List.getElem_append_left hjlen]
          simp [b0, show j + 1 ≠ a by omega]
          omega
        · have hjeq : j = a - 1 := by omega
          have hcons : (c :: b0 ++ [c])[j + 1]'hidx = (b0 ++ [c])[j]'(by simp [hb0_len]; omega) :=
            rfl
          rw [hcons, List.getElem_append_right (by omega)]
          have hsub : j - b0.length = 0 := by omega
          simp [hsub, c, show j + 1 = a by omega]
    constructor
    · rintro ⟨idx, hidx, rfl, rfl⟩
      have h1 := hget idx (by omega)
      have h2 := hget (idx + 1) hidx
      by_cases hia : idx + 1 = a
      · left
        refine ⟨by ext; rw [h2]; simp [hia, c], by ext; rw [h1]; dsimp [end₀]; split_ifs <;> omega⟩
      · right
        have hlt : idx + 1 < a := by omega
        refine ⟨by rw [h2]; simp [hia], by rw [h2]; simp [hia]; omega, ?_⟩
        rw [h1, h2]
        simp only [hia, show idx ≠ a by omega, ↓reduceIte]
        omega
    · rintro (⟨rfl, rfl⟩ | ⟨hv1, hv2, huv⟩)
      · refine ⟨a - 1, by omega, ?_, ?_⟩
        · ext; rw [hget (a - 1) (by omega)]; dsimp [end₀]; split_ifs <;> omega
        · ext; rw [hget (a - 1 + 1) (by omega)]; simp [c, show a - 1 + 1 = a by omega]
      · refine ⟨v.val - 1, by omega, ?_, ?_⟩
        · ext; rw [hget (v.val - 1) (by omega)]; split_ifs <;> omega
        · ext; rw [hget (v.val - 1 + 1) (by omega)]; split_ifs <;> omega
  have hpe_b1 : ∀ u v : Fin n,
      PathEdge (c :: b1 ++ [c]) u v ↔
        (v = c ∧ u = end₁) ∨ (v.val = 1 + (a - 1) ∧ u = c) ∨
        (1 + (a - 1) < v.val ∧ u.val = v.val - 1) := by
    intro u v
    have hv_lt : v.val < 1 + (a - 1) + (b - 1) := v.isLt
    rw [pathEdge_iff]
    have hlen : (c :: b1 ++ [c]).length = b + 1 := by simp [hb1_len]; omega
    have hget : ∀ (idx : ℕ) (hidx : idx < (c :: b1 ++ [c]).length),
        ((c :: b1 ++ [c])[idx]'hidx).val =
          if idx = 0 ∨ idx = b then 0 else (a - 1) + idx := by
      intro idx hidx
      cases idx with
      | zero => simp [c]
      | succ j =>
        by_cases hjb : j < b - 1
        · have hjlen : j < b1.length := by omega
          have hcons : (c :: b1 ++ [c])[j + 1]'hidx = (b1 ++ [c])[j]'(by simp [hb1_len]; omega) :=
            rfl
          rw [hcons, List.getElem_append_left hjlen]
          simp [b1, show j + 1 ≠ b by omega]
          omega
        · have hjeq : j = b - 1 := by omega
          have hcons : (c :: b1 ++ [c])[j + 1]'hidx = (b1 ++ [c])[j]'(by simp [hb1_len]; omega) :=
            rfl
          rw [hcons, List.getElem_append_right (by omega)]
          have hsub : j - b1.length = 0 := by omega
          simp [hsub, c, show j + 1 = b by omega]
    constructor
    · rintro ⟨idx, hidx, rfl, rfl⟩
      have h1 := hget idx (by omega)
      have h2 := hget (idx + 1) hidx
      by_cases hib : idx + 1 = b
      · left
        refine ⟨by ext; rw [h2]; simp [hib, c], ?_⟩
        ext
        rw [h1]
        dsimp [end₁]
        split_ifs <;> dsimp <;> omega
      · right
        by_cases hi0 : idx = 0
        · left
          subst hi0
          refine ⟨by rw [h2]; simp [hib]; omega, by ext; rw [h1]; simp [c]⟩
        · right
          refine ⟨by rw [h2]; simp [hib]; omega, ?_⟩
          rw [h1, h2]
          simp only [hi0, hib, show idx ≠ b by omega, or_self, Nat.succ_ne_zero,
            ↓reduceIte]
          omega
    · rintro (⟨rfl, rfl⟩ | ⟨hv1, rfl⟩ | ⟨hv1, huv⟩)
      · refine ⟨b - 1, by omega, ?_, ?_⟩
        · ext; rw [hget (b - 1) (by omega)]; dsimp [end₁]; split_ifs <;> dsimp <;> omega
        · ext; rw [hget (b - 1 + 1) (by omega)]; simp [c, show b - 1 + 1 = b by omega]
      · refine ⟨0, by omega, ?_, ?_⟩
        · ext; rw [hget 0 (by omega)]; simp [c]
        · ext
          rw [hget 1 (by omega)]
          have hne_b : ¬ (1 = 0 ∨ 1 = b) := by omega
          simp only [hne_b, ↓reduceIte]
          omega
      · refine ⟨v.val - (a - 1) - 1, by omega, ?_, ?_⟩
        · ext
          rw [hget (v.val - (a - 1) - 1) (by omega)]
          have hne_b : ¬ (v.val - (a - 1) - 1 = 0 ∨ v.val - (a - 1) - 1 = b) := by omega
          simp only [hne_b, ↓reduceIte]
          omega
        · ext
          rw [hget (v.val - (a - 1) - 1 + 1) (by omega)]
          have hne_b : ¬ (v.val - (a - 1) - 1 + 1 = 0 ∨ v.val - (a - 1) - 1 + 1 = b) := by omega
          simp only [hne_b, ↓reduceIte]
          omega
  let tc : TangentialCycle (canonicalDC s s' a b) :=
    { numCycles := 2
      numCycles_pos := by omega
      tangent := [c]
      tangent_nonempty := List.cons_ne_nil c []
      tangent_nodup := List.nodup_singleton c
      branches := fun i ↦ if i.val = 0 then b0 else b1
      branches_nodup := fun i ↦ by fin_cases i <;> simp [hb0_nd, hb1_nd]
      tangent_disjoint_branch := fun i x hx hxb ↦ by
        simp only [List.mem_singleton] at hx
        subst hx
        fin_cases i
        · simp only [↓reduceIte, hb0_mem] at hxb
          dsimp [c] at hxb; omega
        · simp only [one_ne_zero, ↓reduceIte, hb1_mem] at hxb
          dsimp [c] at hxb; omega
      branches_pairwise_disjoint := fun i j hij x hxi hxj ↦ by
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · simp only [↓reduceIte, hb0_mem] at hxi
          simp only [one_ne_zero, ↓reduceIte, hb1_mem] at hxj
          omega
        · simp only [one_ne_zero, ↓reduceIte, hb1_mem] at hxi
          simp only [↓reduceIte, hb0_mem] at hxj
          omega
        · exact hij rfl
      at_most_one_empty_branch := fun i j hi hj ↦ by
        fin_cases i <;> fin_cases j
        · rfl
        · exfalso
          simp only [↓reduceIte] at hi
          simp only [one_ne_zero, ↓reduceIte] at hj
          have h0 : b0.length = 0 := by rw [hi]; rfl
          have h1 : b1.length = 0 := by rw [hj]; rfl
          exact hne ⟨by omega, by omega⟩
        · exfalso
          simp only [one_ne_zero, ↓reduceIte] at hi
          simp only [↓reduceIte] at hj
          have h0 : b0.length = 0 := by rw [hj]; rfl
          have h1 : b1.length = 0 := by rw [hi]; rfl
          exact hne ⟨by omega, by omega⟩
        · rfl
      covers := fun k ↦ by
        by_cases hk0 : k.val = 0
        · left; simp [show k = c by ext; exact hk0]
        · right
          by_cases hka : k.val ≤ a - 1
          · exact ⟨⟨0, by omega⟩, by simp [(hb0_mem k).mpr ⟨by omega, hka⟩]⟩
          · exact ⟨⟨1, by omega⟩, by simp [(hb1_mem k).mpr (by omega)]⟩
      adj_iff := fun u v ↦ by
        have hv_lt : v.val < 1 + (a - 1) + (b - 1) := v.isLt
        rw [interactionDigraph_adj, influences_iff_dependsOnCoord]
        simp only [pathEdge_singleton, false_or, List.getLast_singleton, List.head_cons,
          Fin.exists_fin_two, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero,
          hpe_b0, hpe_b1]
        by_cases hv0 : v.val = 0
        · have hvc : v = c := by ext; exact hv0
          subst hvc
          have hfn : (fun x ↦ canonicalDC s s' a b x c) =
              fun x ↦ literalEval s (x end₀) || literalEval s' (x end₁) := by
            funext x; simp [canonicalDC, c, end₀, end₁]
          rw [hfn, dependsOnCoord_disj_literals s s' hend_ne u]
          dsimp [c]
          constructor
          · rintro (rfl | rfl)
            · left; left; exact ⟨rfl, rfl⟩
            · right; left; exact ⟨rfl, rfl⟩
          · rintro ((⟨_, rfl⟩ | ⟨h1, _, _⟩) | (⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩))
            · left; rfl
            · omega
            · right; rfl
            · omega
            · omega
        · by_cases hv1 : v.val = 1 + (a - 1)
          · have hfn : (fun x ↦ canonicalDC s s' a b x v) = fun x ↦ id (x c) := by
              funext x; simp [canonicalDC, hv1, c]
            rw [hfn, dependsOnCoord_comp_eval ⟨false, true, by decide⟩ u c]
            constructor
            · rintro rfl; right; right; left; exact ⟨hv1, rfl⟩
            · rintro ((⟨hvc, _⟩ | ⟨_, hle, _⟩) | (⟨hvc, _⟩ | ⟨_, rfl⟩ | ⟨hlt, _⟩))
              · exact absurd (congrArg Fin.val hvc) hv0
              · omega
              · exact absurd (congrArg Fin.val hvc) hv0
              · rfl
              · omega
          · have hfn : (fun x ↦ canonicalDC s s' a b x v) =
                fun x ↦ id (x ⟨v.val - 1, by omega⟩) := by
              funext x; simp [canonicalDC, hv0, hv1]
            rw [hfn, dependsOnCoord_comp_eval ⟨false, true, by decide⟩ u ⟨v.val - 1, by omega⟩]
            constructor
            · rintro rfl
              by_cases hva : v.val ≤ a - 1
              · left; right; exact ⟨by omega, hva, rfl⟩
              · right; right; right; exact ⟨by omega, rfl⟩
            · rintro ((⟨hvc, _⟩ | ⟨_, _, huv⟩) | (⟨hvc, _⟩ | ⟨hv1', _⟩ | ⟨_, huv⟩))
              · exact absurd (congrArg Fin.val hvc) hv0
              · ext; exact huv
              · exact absurd (congrArg Fin.val hvc) hv0
              · exact absurd hv1' hv1
              · ext; exact huv }
  have hbl0 : tc.branchLast ⟨0, by change 0 < 2; decide⟩ = end₀ := by
    change (c :: b0 ++ [c])[b0.length]'(by simp [hb0_len]; omega) = end₀
    by_cases ha1 : a = 1
    · have hb0_nil : b0 = [] := List.eq_nil_of_length_eq_zero (by omega)
      ext; simp [hb0_nil, c, end₀, ha1]
    · have hb0_ne : b0 ≠ [] := by
        intro h
        have h0 : b0.length = 0 := by rw [h]; rfl
        omega
      rw [getElem_cons_append_last c b0 hb0_ne]
      ext; simp [b0, hb0_len, end₀]; omega
  have hbl1 : tc.branchLast ⟨1, by change 1 < 2; decide⟩ = end₁ := by
    change (c :: b1 ++ [c])[b1.length]'(by simp [hb1_len]; omega) = end₁
    by_cases hb1 : b = 1
    · have hb1_nil : b1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      ext; simp [hb1_nil, c, end₁, hb1]
    · have hb1_ne : b1 ≠ [] := by
        intro h
        have h0 : b1.length = 0 := by rw [h]; rfl
        omega
      rw [getElem_cons_append_last c b1 hb1_ne]
      ext; simp [b1, hb1_len, end₁, show ¬ b ≤ 1 by omega]; omega
  have hnce_id : ∀ (v : Fin n) (hv : v ≠ tc.central),
      nonCentralEquiv tc tc.isNonCentralBijective_of_bool v hv = Equiv.refl Bool := by
    intro v hv
    have hv0 : v.val ≠ 0 := fun h ↦ hv (by ext; exact h)
    ext t
    have h1 := apply_nonCentralEquiv tc tc.isNonCentralBijective_of_bool hv (fun _ ↦ t)
    have h2 : canonicalDC s s' a b (fun _ ↦ t) v = t := by
      simp [canonicalDC, hv0]
    exact h1.symm.trans h2
  have hcpe_id : ∀ i : Fin tc.numCycles,
      cyclePathEquiv tc tc.isNonCentralBijective_of_bool i = Equiv.refl Bool := by
    intro i
    rw [cyclePathEquiv_eq]
    have ht : pathEquiv tc tc.isNonCentralBijective_of_bool tc.tangent (tangent_noncentral tc)
        (tc.tangent.length - 1) (by simp [tc]) = Equiv.refl Bool := rfl
    have hb_eq : pathEquiv tc tc.isNonCentralBijective_of_bool (branchPrefix tc i)
        (branchPrefix_noncentral tc i) (tc.branches i).length
        (by rw [length_branchPrefix]; omega) = Equiv.refl Bool := by
      have hfold := pathEquiv_cons_eq_foldl tc tc.isNonCentralBijective_of_bool tc.tangentEnd
        (tc.branches i) (branchPrefix_noncentral tc i) (fun _ ↦ Equiv.refl Bool)
        (fun k hk ↦ hnce_id _ _)
      change pathEquiv tc tc.isNonCentralBijective_of_bool
        (tc.tangentEnd :: tc.branches i) _ _ _ = _
      rw [hfold]
      clear hfold
      induction (tc.branches i) with
      | nil => rfl
      | cons y ys ih => rw [List.foldl_cons, Equiv.refl_trans]; exact ih
    rw [ht, hb_eq, Equiv.refl_trans]
  exact
    { tc := tc
      numCycles_eq := rfl
      tangentLength_eq := rfl
      cycleLength_zero := by rw [TangentialCycle.cycleLength_eq]; simp [tc, hb0_len]; omega
      cycleLength_one := by rw [TangentialCycle.cycleLength_eq]; simp [tc, hb1_len]; omega
      centralSign₀ := s
      centralSign₁ := s'
      central_eq := fun x ↦ by
        rw [hbl0, hbl1]
        change canonicalDC s s' a b x c = (literalEval s (x end₀) || literalEval s' (x end₁))
        simp [canonicalDC, c, end₀, end₁]
      sign_zero := by rw [hcpe_id, Equiv.refl_trans, boolEquivSign_literalEvalEquiv]
      sign_one := by rw [hcpe_id, Equiv.refl_trans, boolEquivSign_literalEvalEquiv] }

/-! ### Conjugacy of all realizations of `DC(s, s', a, b)` -/

/-- Any disjunctive double cycle `D : DisjunctiveDoubleCycle F s s' a b` is dynamically conjugate
to the canonical realization `canonicalDC s s' a b` via a vertex reindexing and signed coordinate
flips along the two branches. -/
theorem disjunctiveDoubleCycle_conj_canonicalDC {S : Type u} [Finite S]
    {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}
    (D : DisjunctiveDoubleCycle F s s' a b) :
    ∃ φ : (S → Bool) ≃ (Fin (1 + (a - 1) + (b - 1)) → Bool),
      ∀ x : S → Bool, φ (F x) = canonicalDC s s' a b (φ x) := by
  classical
  let n := 1 + (a - 1) + (b - 1)
  have hnum := D.numCycles_eq
  let i0 : Fin D.tc.numCycles := ⟨0, by omega⟩
  let i1 : Fin D.tc.numCycles := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hlen0 : (D.tc.branches i0).length = a - 1 := D.length_branch_zero.1
  have ha : 1 ≤ a := D.length_branch_zero.2
  have hlen1 : (D.tc.branches i1).length = b - 1 := D.length_branch_one.1
  have hb : 1 ≤ b := D.length_branch_one.2
  let hbij := D.tc.isNonCentralBijective_of_bool
  let σFun : Fin n → S := fun k ↦
    if hk0 : k.val = 0 then D.tc.central
    else if hka : k.val ≤ a - 1 then (D.tc.branches i0)[k.val - 1]'(by omega)
    else (D.tc.branches i1)[k.val - (1 + (a - 1))]'(by have := k.isLt; dsimp [n] at this; omega)
  have hσ_bij : Function.Bijective σFun := by
    constructor
    · intro k₁ k₂ heq
      have hk1_lt : k₁.val < 1 + (a - 1) + (b - 1) := k₁.isLt
      have hk2_lt : k₂.val < 1 + (a - 1) + (b - 1) := k₂.isLt
      dsimp only [σFun] at heq
      split_ifs at heq with h10 h20 h2a h1a h20' h2a' h20'' h2a''
      · ext; omega
      · exfalso; exact D.tc.central_notMem_branch i0 (heq ▸ List.getElem_mem _)
      · exfalso; exact D.tc.central_notMem_branch i1 (heq ▸ List.getElem_mem _)
      · exfalso; exact D.tc.central_notMem_branch i0 (heq.symm ▸ List.getElem_mem _)
      · have := (List.Nodup.getElem_inj_iff (D.tc.branches_nodup i0)).mp heq
        ext; omega
      · exfalso
        exact D.tc.branches_pairwise_disjoint i0 i1 h01 _ (List.getElem_mem _)
          (heq.symm ▸ List.getElem_mem _)
      · exfalso; exact D.tc.central_notMem_branch i1 (heq.symm ▸ List.getElem_mem _)
      · exfalso
        exact D.tc.branches_pairwise_disjoint i1 i0 h01.symm _ (List.getElem_mem _)
          (heq.symm ▸ List.getElem_mem _)
      · have := (List.Nodup.getElem_inj_iff (D.tc.branches_nodup i1)).mp heq
        ext; omega
    · intro v
      rcases D.tc.covers v with hvt | ⟨i, hvb⟩
      · rw [D.tangent_eq, List.mem_singleton] at hvt
        exact ⟨⟨0, by omega⟩, by simp [σFun, hvt]⟩
      · have hi01 : i = i0 ∨ i = i1 := by
          rcases lt_or_eq_of_le (show i.val ≤ 1 by omega) with hlt | heq
          · left; exact Fin.ext (by dsimp [i0]; omega)
          · right; exact Fin.ext heq
        rcases hi01 with rfl | rfl
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvb
          refine ⟨⟨1 + j, by omega⟩, ?_⟩
          simp [σFun, show 1 + j ≤ a - 1 by omega]
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvb
          refine ⟨⟨1 + (a - 1) + j, by omega⟩, ?_⟩
          have hsub : 1 + (a - 1) + j - (1 + (a - 1)) = j := by omega
          simp [σFun, show ¬ 1 + (a - 1) + j ≤ a - 1 by omega, hsub]
  let σ : Fin n ≃ S := Equiv.ofBijective σFun hσ_bij
  let coordEq : Fin n → (Bool ≃ Bool) := fun k ↦
    if hk0 : k.val = 0 then Equiv.refl Bool
    else if hka : k.val ≤ a - 1 then
      (pathEquiv D.tc hbij (branchPrefix D.tc i0) (branchPrefix_noncentral D.tc i0) k.val
        (by rw [length_branchPrefix]; omega)).symm
    else
      (pathEquiv D.tc hbij (branchPrefix D.tc i1) (branchPrefix_noncentral D.tc i1)
        (k.val - (a - 1))
        (by have := k.isLt; dsimp [n] at this; rw [length_branchPrefix]; omega)).symm
  let φ : (S → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun x k ↦ coordEq k (x (σ k))
      invFun := fun y s ↦ (coordEq (σ.symm s)).symm (y (σ.symm s))
      left_inv := fun x ↦ by funext s; simp
      right_inv := fun y ↦ by funext k; simp }
  have hσ_branch0 : ∀ (j : ℕ) (hj : j ≤ a - 1),
      σ ⟨j, by omega⟩ = (branchPrefix D.tc i0)[j]'(by rw [length_branchPrefix]; omega) := by
    intro j hj
    cases j with
    | zero =>
      change σFun ⟨0, by omega⟩ = D.tc.tangentEnd
      simp [σFun, D.tangentEnd_eq_central]
    | succ j' =>
      change σFun ⟨j' + 1, by omega⟩ = (D.tc.branches i0)[j']'(by omega)
      simp [σFun, show j' + 1 ≤ a - 1 by omega]
  have hσ_branch1 : ∀ (j : ℕ) (hj : j ≤ b - 1),
      (if h0 : j = 0 then σ ⟨0, by omega⟩ else σ ⟨(a - 1) + j, by omega⟩) =
        (branchPrefix D.tc i1)[j]'(by rw [length_branchPrefix]; omega) := by
    intro j hj
    cases j with
    | zero =>
      simp only [↓reduceDIte]
      change σFun ⟨0, by omega⟩ = D.tc.tangentEnd
      simp [σFun, D.tangentEnd_eq_central]
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceDIte]
      change σFun ⟨(a - 1) + (j' + 1), by omega⟩ = (D.tc.branches i1)[j']'(by omega)
      have hsub : (a - 1) + (j' + 1) - (1 + (a - 1)) = j' := by omega
      simp [σFun, show ¬ (a - 1) + (j' + 1) ≤ a - 1 by omega, hsub]
  have hbl0_eq : D.tc.branchLast i0 = σ ⟨a - 1, by omega⟩ := by
    have h1 := hσ_branch0 (a - 1) le_rfl
    have h2 : (branchPrefix D.tc i0)[a - 1]'(by rw [length_branchPrefix]; omega) =
        D.tc.branchLast i0 := by
      have hbp := branchPrefix_getElem D.tc i0 (k := a - 1) (by rw [length_branchPrefix]; omega)
      rw [hbp, TangentialCycle.branchLast_eq]
      congr 1
      omega
    exact h2.symm.trans h1.symm
  have hbl1_eq : D.tc.branchLast i1 =
      σ (if hb1 : b ≤ 1 then ⟨0, by omega⟩ else ⟨1 + (a - 1) + (b - 2), by omega⟩) := by
    have h1 := hσ_branch1 (b - 1) le_rfl
    have h2 : (branchPrefix D.tc i1)[b - 1]'(by rw [length_branchPrefix]; omega) =
        D.tc.branchLast i1 := by
      have hbp := branchPrefix_getElem D.tc i1 (k := b - 1) (by rw [length_branchPrefix]; omega)
      rw [hbp, TangentialCycle.branchLast_eq]
      congr 1
      omega
    rw [← h2, ← h1]
    split_ifs with h0 hb1 hb1'
    · rfl
    · omega
    · omega
    · congr 1; ext; dsimp; omega
  have htan_pe : pathEquiv D.tc hbij D.tc.tangent (tangent_noncentral D.tc)
      (D.tc.tangent.length - 1)
      (by have := List.length_pos_of_ne_nil D.tc.tangent_nonempty; omega) =
      Equiv.refl Bool := by
    have hlen : D.tc.tangent.length - 1 = 0 := by rw [D.tangent_eq]; rfl
    simp [hlen]
  refine ⟨φ, fun x ↦ ?_⟩
  funext k
  have hk_lt : k.val < 1 + (a - 1) + (b - 1) := k.isLt
  change coordEq k (F x (σ k)) = canonicalDC s s' a b (fun m ↦ coordEq m (x (σ m))) k
  by_cases hk0 : k.val = 0
  · have hk0' : k = 0 := by ext; exact hk0
    have hσ0 : σ k = D.tc.central := by change σFun k = _; simp [σFun, hk0']
    have hce0 : coordEq k = Equiv.refl Bool := by simp [coordEq, hk0']
    rw [hce0, Equiv.refl_apply, hσ0, D.central_eq x]
    simp only [canonicalDC, hk0, ↓reduceIte]
    have hterm0 : literalEval D.centralSign₀ (x (D.tc.branchLast i0)) =
        literalEval s (coordEq ⟨a - 1, by omega⟩ (x (σ ⟨a - 1, by omega⟩))) := by
      rw [hbl0_eq]
      have hpe0 : (coordEq ⟨a - 1, by omega⟩).symm = cyclePathEquiv D.tc hbij i0 := by
        rw [cyclePathEquiv_eq, htan_pe, Equiv.refl_trans]
        by_cases ha1 : a - 1 = 0
        · simp [coordEq, ha1, hlen0]
        · simp [coordEq, ha1, hlen0]
      have hstep : literalEval D.centralSign₀ (x (σ ⟨a - 1, by omega⟩)) =
          ((cyclePathEquiv D.tc hbij i0).trans (literalEvalEquiv D.centralSign₀))
            (coordEq ⟨a - 1, by omega⟩ (x (σ ⟨a - 1, by omega⟩))) := by
        rw [← hpe0]
        change literalEval D.centralSign₀ _ = literalEval D.centralSign₀ _
        simp
      rw [hstep, boolEquiv_eq_literalEval, D.sign_zero]
    let e1Idx : Fin n := if hb1 : b ≤ 1 then ⟨0, by omega⟩ else ⟨1 + (a - 1) + (b - 2), by omega⟩
    have hterm1 : literalEval D.centralSign₁ (x (D.tc.branchLast i1)) =
        literalEval s' (coordEq e1Idx (x (σ e1Idx))) := by
      rw [hbl1_eq]
      have hpe1 : (coordEq e1Idx).symm = cyclePathEquiv D.tc hbij i1 := by
        rw [cyclePathEquiv_eq, htan_pe, Equiv.refl_trans]
        by_cases hb1 : b ≤ 1
        · have hb0 : b - 1 = 0 := by omega
          simp [e1Idx, hb1, coordEq, hlen1, hb0]
        · have hsub : 1 + (a - 1) + (b - 2) - (a - 1) = b - 1 := by omega
          simp [e1Idx, hb1, coordEq, hlen1, show ¬ 1 + (a - 1) + (b - 2) ≤ a - 1 by omega, hsub]
      have hstep : literalEval D.centralSign₁ (x (σ e1Idx)) =
          ((cyclePathEquiv D.tc hbij i1).trans (literalEvalEquiv D.centralSign₁))
            (coordEq e1Idx (x (σ e1Idx))) := by
        rw [← hpe1]
        change literalEval D.centralSign₁ _ = literalEval D.centralSign₁ _
        simp
      rw [hstep, boolEquiv_eq_literalEval, D.sign_one]
    rw [hterm0, hterm1]
  · by_cases hka : k.val ≤ a - 1
    · have hne1 : k.val ≠ 1 + (a - 1) := by omega
      simp only [canonicalDC, hk0, hne1, ↓reduceIte]
      have hσk : σ k = (branchPrefix D.tc i0)[k.val]'(by rw [length_branchPrefix]; omega) := by
        have := hσ_branch0 k.val hka; simpa using this
      have hσprev : σ ⟨k.val - 1, by omega⟩ =
          (branchPrefix D.tc i0)[k.val - 1]'(by rw [length_branchPrefix]; omega) :=
        hσ_branch0 (k.val - 1) (by omega)
      have hsucc : k.val - 1 + 1 = k.val := by omega
      have hnc : σ k ≠ D.tc.central := by
        rw [hσk]
        have h := branchPrefix_noncentral D.tc i0 (k.val - 1) (by rw [length_branchPrefix]; omega)
        simpa [hsucc] using h
      have hpred : D.tc.uniquePred (σ k) hnc = σ ⟨k.val - 1, by omega⟩ := by
        rw [hσprev]
        have hp := branchPrefix_pred D.tc i0 (k.val - 1) (by rw [length_branchPrefix]; omega)
        have hv : (branchPrefix D.tc i0)[k.val - 1 + 1]'(by rw [length_branchPrefix]; omega) =
            σ k := by rw [hσk]; congr 1
        simpa [hv] using hp
      have hF : F x (σ k) = nonCentralEquiv D.tc hbij (σ k) hnc (x (σ ⟨k.val - 1, by omega⟩)) := by
        rw [← hpred]; exact apply_nonCentralEquiv D.tc hbij hnc x
      have hpe_step :
          pathEquiv D.tc hbij (branchPrefix D.tc i0) (branchPrefix_noncentral D.tc i0) k.val
            (by rw [length_branchPrefix]; omega) =
          (pathEquiv D.tc hbij (branchPrefix D.tc i0) (branchPrefix_noncentral D.tc i0) (k.val - 1)
            (by rw [length_branchPrefix]; omega)).trans (nonCentralEquiv D.tc hbij (σ k) hnc) := by
        rw [pathEquiv_step D.tc hbij _ _ (by omega) (by rw [length_branchPrefix]; omega)]
        congr 1
        ext t
        have heq1 := apply_nonCentralEquiv D.tc hbij (v := (branchPrefix D.tc i0)[k.val]'(by
          rw [length_branchPrefix]; omega)) (by
          have h := branchPrefix_noncentral D.tc i0 (k.val - 1) (by rw [length_branchPrefix]; omega)
          simpa [hsucc] using h) (fun _ ↦ t)
        have heq2 := apply_nonCentralEquiv D.tc hbij hnc (fun _ ↦ t)
        rw [← heq1, ← heq2, hσk]
      have hce_k : coordEq k = (pathEquiv D.tc hbij (branchPrefix D.tc i0)
          (branchPrefix_noncentral D.tc i0) k.val (by rw [length_branchPrefix]; omega)).symm := by
        have hk0' : k ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
        simp [coordEq, hk0', hka]
      have hce_prev : coordEq ⟨k.val - 1, by omega⟩ =
          (pathEquiv D.tc hbij (branchPrefix D.tc i0) (branchPrefix_noncentral D.tc i0) (k.val - 1)
            (by rw [length_branchPrefix]; omega)).symm := by
        by_cases hk1 : k.val - 1 = 0
        · simp [coordEq, hk1]
        · simp [coordEq, hk1, show k.val - 1 ≤ a - 1 by omega]
      rw [hF, hce_k, hce_prev, hpe_step, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    · let j := k.val - (a - 1)
      have hj_pos : 1 ≤ j := by omega
      have hj_le : j ≤ b - 1 := by omega
      have hσk : σ k = (branchPrefix D.tc i1)[j]'(by rw [length_branchPrefix]; omega) := by
        have := hσ_branch1 j hj_le
        have hkeq : (⟨(a - 1) + j, by omega⟩ : Fin n) = k := by ext; dsimp [j]; omega
        simpa [show j ≠ 0 by omega, hkeq] using this
      let prevIdx : Fin n := if k.val = 1 + (a - 1) then ⟨0, by omega⟩ else ⟨k.val - 1, by omega⟩
      have hσprev : σ prevIdx =
          (branchPrefix D.tc i1)[j - 1]'(by rw [length_branchPrefix]; omega) := by
        have := hσ_branch1 (j - 1) (by omega)
        dsimp only [prevIdx]
        split_ifs with hk1
        · have hj1 : j - 1 = 0 := by omega
          simpa [hj1] using this
        · have hj1 : j - 1 ≠ 0 := by omega
          have hkeq : (⟨(a - 1) + (j - 1), by omega⟩ : Fin n) = ⟨k.val - 1, by omega⟩ := by
            ext; dsimp [j]; omega
          simpa [hj1, hkeq] using this
      have hsucc : j - 1 + 1 = j := by omega
      have hnc : σ k ≠ D.tc.central := by
        rw [hσk]
        have h := branchPrefix_noncentral D.tc i1 (j - 1) (by rw [length_branchPrefix]; omega)
        simpa [hsucc] using h
      have hpred : D.tc.uniquePred (σ k) hnc = σ prevIdx := by
        rw [hσprev]
        have hp := branchPrefix_pred D.tc i1 (j - 1) (by rw [length_branchPrefix]; omega)
        have hv : (branchPrefix D.tc i1)[j - 1 + 1]'(by rw [length_branchPrefix]; omega) =
            σ k := by rw [hσk]; congr 1
        simpa [hv] using hp
      have hF : F x (σ k) = nonCentralEquiv D.tc hbij (σ k) hnc (x (σ prevIdx)) := by
        rw [← hpred]; exact apply_nonCentralEquiv D.tc hbij hnc x
      have hpe_step :
          pathEquiv D.tc hbij (branchPrefix D.tc i1) (branchPrefix_noncentral D.tc i1) j
            (by rw [length_branchPrefix]; omega) =
          (pathEquiv D.tc hbij (branchPrefix D.tc i1) (branchPrefix_noncentral D.tc i1) (j - 1)
            (by rw [length_branchPrefix]; omega)).trans (nonCentralEquiv D.tc hbij (σ k) hnc) := by
        rw [pathEquiv_step D.tc hbij _ _ hj_pos (by rw [length_branchPrefix]; omega)]
        congr 1
        ext t
        have heq1 := apply_nonCentralEquiv D.tc hbij (v := (branchPrefix D.tc i1)[j]'(by
          rw [length_branchPrefix]; omega)) (by
          have h := branchPrefix_noncentral D.tc i1 (j - 1) (by rw [length_branchPrefix]; omega)
          simpa [hsucc] using h) (fun _ ↦ t)
        have heq2 := apply_nonCentralEquiv D.tc hbij hnc (fun _ ↦ t)
        rw [← heq1, ← heq2, hσk]
      have hce_k : coordEq k = (pathEquiv D.tc hbij (branchPrefix D.tc i1)
          (branchPrefix_noncentral D.tc i1) j (by rw [length_branchPrefix]; omega)).symm := by
        have hk0' : k ≠ 0 := fun h ↦ hk0 (congrArg Fin.val h)
        simp [coordEq, hk0', hka, j]
      have hce_prev : coordEq prevIdx =
          (pathEquiv D.tc hbij (branchPrefix D.tc i1) (branchPrefix_noncentral D.tc i1) (j - 1)
            (by rw [length_branchPrefix]; omega)).symm := by
        dsimp only [prevIdx]
        split_ifs with hk1
        · have hj1 : j - 1 = 0 := by omega
          simp [coordEq, hj1]
        · have hsub : k.val - 1 - (a - 1) = j - 1 := by omega
          simp [coordEq, show k.val - 1 ≠ 0 by omega, show ¬ k.val - 1 ≤ a - 1 by omega, hsub]
      have hrhs : canonicalDC s s' a b (fun m ↦ coordEq m (x (σ m))) k =
          coordEq prevIdx (x (σ prevIdx)) := by
        simp only [canonicalDC, hk0, ↓reduceIte, prevIdx]
        split_ifs <;> rfl
      rw [hrhs, hF, hce_k, hce_prev, hpe_step, Equiv.symm_trans_apply, Equiv.symm_apply_apply]

/-- Every disjunctive double cycle `DC(s, s', a, b)` has parallel limit dynamics isomorphic to
`canonicalDC s s' a b`. -/
theorem disjunctiveDoubleCycle_limitDynamicsIso_canonicalDC {S : Type u} [Finite S]
    {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}
    (D : DisjunctiveDoubleCycle F s s' a b) :
    LimitDynamicsIso F (canonicalDC s s' a b) := by
  obtain ⟨φ, hφ⟩ := disjunctiveDoubleCycle_conj_canonicalDC D
  exact limitDynamicsIso_of_conj φ hφ

/-- Any two disjunctive double cycles with the same parameters `(s, s', a, b)` have isomorphic
parallel limit dynamics. -/
theorem disjunctiveDoubleCycle_limitDynamicsIso {S₁ : Type u} {S₂ : Type v}
    [Finite S₁] [Finite S₂] {F₁ : AutomataNetwork S₁ Bool} {F₂ : AutomataNetwork S₂ Bool}
    {s s' : Bool} {a b : ℕ}
    (D₁ : DisjunctiveDoubleCycle F₁ s s' a b) (D₂ : DisjunctiveDoubleCycle F₂ s s' a b) :
    LimitDynamicsIso F₁ F₂ :=
  limitDynamicsIso_trans (disjunctiveDoubleCycle_limitDynamicsIso_canonicalDC D₁)
    (limitDynamicsIso_symm (disjunctiveDoubleCycle_limitDynamicsIso_canonicalDC D₂))

/-! ### Conjunctive–disjunctive De Morgan duality (`main.tex:1147-1149`) -/

/-- **Conjunctive–Disjunctive Duality** (`main.tex:1147-1149`): Bitwise complementation
`x ↦ (!x ·)` conjugates any disjunctive double cycle `F` (under any periodic schedule `blocks`) to
the conjunctive double cycle `F_conj x s := !(F (fun k ↦ !(x k)) s)`, which has the exact same
interaction digraph, the exact same non-central local functions (hence identical edge signs), and
conjunctive central clause `literalEval D.centralSign₀ (x b₀) && literalEval D.centralSign₁ (x b₁)`.
In particular, conjunctive and disjunctive double cycles with the same parameters have isomorphic
dynamics and limit dynamics under every periodic schedule. -/
theorem conjunctive_disjunctive_dual_iso {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}
    (D : DisjunctiveDoubleCycle F s s' a b) (blocks : List (Finset S)) :
    let F_conj : AutomataNetwork S Bool := fun x u ↦ !(F (fun k ↦ !(x k)) u)
    (∀ x : S → Bool,
      F_conj x D.tc.central =
        (literalEval D.centralSign₀ (x (D.tc.branchLast ⟨0, by have := D.numCycles_eq; omega⟩)) &&
          literalEval D.centralSign₁
            (x (D.tc.branchLast ⟨1, by have := D.numCycles_eq; omega⟩)))) ∧
    (∀ (v : S), v ≠ D.tc.central → ∀ x : S → Bool, F_conj x v = F x v) ∧
    (∀ u v : S, (interactionDigraph F_conj).Adj u v ↔ (interactionDigraph F).Adj u v) ∧
    LimitDynamicsIso (scheduleUpdate F blocks) (scheduleUpdate F_conj blocks) := by
  intro F_conj
  have hneg_lit : ∀ (p c : Bool), literalEval p (!c) = !(literalEval p c) := by
    intro p c; cases p <;> cases c <;> rfl
  have hcent : ∀ x : S → Bool,
      F_conj x D.tc.central =
        (literalEval D.centralSign₀ (x (D.tc.branchLast ⟨0, by have := D.numCycles_eq; omega⟩)) &&
          literalEval D.centralSign₁
            (x (D.tc.branchLast ⟨1, by have := D.numCycles_eq; omega⟩))) := by
    intro x
    change (!(F (fun k ↦ !(x k)) D.tc.central)) = _
    rw [D.central_eq, hneg_lit, hneg_lit, Bool.not_or, Bool.not_not, Bool.not_not]
  have hnoncent : ∀ (v : S), v ≠ D.tc.central → ∀ x : S → Bool, F_conj x v = F x v := by
    intro v hv x
    change (!(F (fun k ↦ !(x k)) v)) = F x v
    rw [apply_nonCentralEquiv D.tc D.tc.isNonCentralBijective_of_bool hv (fun k ↦ !(x k)),
      apply_nonCentralEquiv D.tc D.tc.isNonCentralBijective_of_bool hv x,
      boolEquiv_eq_literalEval, boolEquiv_eq_literalEval, hneg_lit, Bool.not_not]
  let negEquiv : (S → Bool) ≃ (S → Bool) :=
    { toFun := fun x u ↦ !(x u)
      invFun := fun x u ↦ !(x u)
      left_inv := fun x ↦ by funext u; exact Bool.not_not (x u)
      right_inv := fun x ↦ by funext u; exact Bool.not_not (x u) }
  have hblock : ∀ (B : Finset S) (x : S → Bool),
      negEquiv (blockUpdate F B x) = blockUpdate F_conj B (negEquiv x) := by
    intro B x
    funext u
    by_cases hu : u ∈ B
    · simp only [negEquiv, Equiv.coe_fn_mk, blockUpdate_apply_of_mem F hu,
        blockUpdate_apply_of_mem F_conj hu, F_conj]
      congr 2
      funext k
      exact (Bool.not_not (x k)).symm
    · simp only [negEquiv, Equiv.coe_fn_mk, blockUpdate_apply_of_notMem F hu,
        blockUpdate_apply_of_notMem F_conj hu]
  have hsched : ∀ (bs : List (Finset S)) (x : S → Bool),
      negEquiv (scheduleUpdate F bs x) = scheduleUpdate F_conj bs (negEquiv x) := by
    intro bs
    induction bs with
    | nil => intro x; simp [scheduleUpdate_nil]
    | cons B rest ih =>
      intro x
      rw [scheduleUpdate_cons, scheduleUpdate_cons, ih, hblock]
  have hadj : ∀ u v : S, (interactionDigraph F_conj).Adj u v ↔ (interactionDigraph F).Adj u v := by
    intro u v
    rw [interactionDigraph_adj, interactionDigraph_adj,
      influences_iff_dependsOnCoord, influences_iff_dependsOnCoord]
    have hfn : (fun x ↦ F_conj x v) = (fun b ↦ !b) ∘ (fun x ↦ F (fun k ↦ !(x k)) v) := rfl
    have hnot_inj : Function.Injective (fun b : Bool ↦ !b) := fun x y h ↦ by
      cases x <;> cases y <;> simp_all
    rw [hfn, dependsOnCoord_comp_iff_of_injective hnot_inj]
    exact dependsOnCoord_precomp_coordEquiv (fun x ↦ F x v)
      (fun _ ↦ literalEvalEquiv false) u
  exact ⟨hcent, hnoncent, hadj, limitDynamicsIso_of_conj negEquiv (hsched blocks)⟩

end Papers.arxiv_2304_13550

end
