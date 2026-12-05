module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13498.UniversalTree
import Mathlib.Tactic.Linarith

/-!
# Universal Ordered Tree Embedding (`PTree` into `UTree h b`)

Constructs the Jurdziński–Lazić (2017) order-preserving universal tree embedding of any uniform
ordered tree `T : PTree α` of height `h` with `< 2 ^ (b + 1)` leaves into `UTree h b`, and proves
that it preserves strict (`PTree.LeftOf`) and weak (`PTree.WeakLeftOf`) lowest-common-ancestor
order at every depth `k ≤ h`.

## Main definitions

* `Papers.arxiv_2310_13498.PTree`, `Papers.arxiv_2310_13498.PTree.IsUniform`: uniform ordered
  trees with leaf labels in `α`.
* `Papers.arxiv_2310_13498.PTree.LeftOf`, `Papers.arxiv_2310_13498.PTree.WeakLeftOf`:
  strict and weak depth-bounded tree ordering relations.
* `Papers.arxiv_2310_13498.embedPTree`: structural universal embedding into `UTree h b`.

## Main results

* `Papers.arxiv_2310_13498.embedPTree_valid`: `embedPTree` produces valid leaves of `UTree h b`
  preserving leaf order.
* `Papers.arxiv_2310_13498.embedPTree_order`: `embedPTree` maps `LeftOf k` to strict `<` on
  length-`k` prefixes and `WeakLeftOf k` to weak `≤` on length-`k` prefixes.
-/

public section

namespace Papers.arxiv_2310_13498

/-- Ordered tree with leaf labels in `α`, used to represent Zielonka winning trees. -/
inductive PTree (α : Type*) : Type _ where
  /-- Leaf labelled by `a : α`. -/
  | leaf (a : α) : PTree α
  /-- Internal node with an ordered list of child subtrees. -/
  | node (children : List (PTree α)) : PTree α

mutual
/-- Number of leaves of an ordered tree. -/
@[expose] def PTree.numLeaves {α : Type*} : PTree α → ℕ
  | .leaf _ => 1
  | .node cs => PTree.numLeavesList cs

/-- Total number of leaves across a list of ordered trees. -/
@[expose] def PTree.numLeavesList {α : Type*} : List (PTree α) → ℕ
  | [] => 0
  | c :: cs => c.numLeaves + PTree.numLeavesList cs
end

theorem PTree.numLeavesList_eq_sum {α : Type*} (cs : List (PTree α)) :
    PTree.numLeavesList cs = (cs.map PTree.numLeaves).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [PTree.numLeavesList, ih]

mutual
/-- Leaves of a `PTree` in left-to-right order. -/
@[expose] def PTree.leaves {α : Type*} : PTree α → List α
  | .leaf a => [a]
  | .node cs => PTree.leavesList cs

/-- Concatenated leaves across a list of ordered trees. -/
@[expose] def PTree.leavesList {α : Type*} : List (PTree α) → List α
  | [] => []
  | c :: cs => c.leaves ++ PTree.leavesList cs
end

theorem PTree.leavesList_eq_flatMap {α : Type*} (cs : List (PTree α)) :
    PTree.leavesList cs = cs.flatMap PTree.leaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [PTree.leavesList, ih]

/-- Leaves of a single leaf node `PTree.leaf a` is `[a]`. -/
@[simp] theorem PTree.leaves_leaf {α : Type*} (a : α) :
    (PTree.leaf a).leaves = [a] := rfl

/-- Leaves of an internal node `PTree.node cs` is `cs.flatMap PTree.leaves`. -/
@[simp] theorem PTree.leaves_node {α : Type*} (cs : List (PTree α)) :
    (PTree.node cs).leaves = cs.flatMap PTree.leaves :=
  PTree.leavesList_eq_flatMap cs

theorem PTree.length_leaves_eq_numLeaves {α : Type*} (T : PTree α) :
    T.leaves.length = T.numLeaves := by
  match T with
  | .leaf _ => rfl
  | .node cs =>
    simp only [PTree.leaves, PTree.numLeaves, PTree.leavesList_eq_flatMap,
      PTree.numLeavesList_eq_sum]
    have hmem : ∀ c ∈ cs, c.leaves.length = c.numLeaves :=
      fun c _ ↦ PTree.length_leaves_eq_numLeaves c
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      rw [hmem c List.mem_cons_self, ih (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))]

/-- Predicate asserting that every root-to-leaf path in `T` has exact length `h` and every internal
node has at least one child. -/
@[expose] def PTree.IsUniform {α : Type*} : ℕ → PTree α → Prop
  | 0, .leaf _ => True
  | 0, .node _ => False
  | _ + 1, .leaf _ => False
  | h + 1, .node cs => cs ≠ [] ∧ ∀ c ∈ cs, PTree.IsUniform h c

/-- Single-leaf uniform tree of height `h` carrying label `a`. -/
@[expose] def PTree.singleLeaf {α : Type*} : ℕ → α → PTree α
  | 0, a => .leaf a
  | h + 1, a => .node [PTree.singleLeaf h a]

theorem PTree.isUniform_singleLeaf {α : Type*} (h : ℕ) (a : α) :
    (PTree.singleLeaf h a).IsUniform h := by
  induction h with
  | zero => trivial
  | succ h ih =>
    refine ⟨List.cons_ne_nil _ _, fun c hc ↦ ?_⟩
    simp only [List.mem_singleton] at hc; subst hc; exact ih

theorem PTree.leaves_singleLeaf {α : Type*} (h : ℕ) (a : α) :
    (PTree.singleLeaf h a).leaves = [a] := by
  induction h with
  | zero => rfl
  | succ h ih => simp [PTree.singleLeaf, ih]

theorem PTree.numLeaves_singleLeaf {α : Type*} (h : ℕ) (a : α) :
    (PTree.singleLeaf h a).numLeaves = 1 := by
  rw [← PTree.length_leaves_eq_numLeaves, PTree.leaves_singleLeaf]; rfl

theorem PTree.numLeaves_pos {α : Type*} {h : ℕ} {T : PTree α} (hT : T.IsUniform h) :
    0 < T.numLeaves := by
  induction h generalizing T with
  | zero =>
    cases T with
    | leaf _ => exact Nat.one_pos
    | node _ => exact False.elim hT
  | succ h ih =>
    cases T with
    | leaf _ => exact False.elim hT
    | node cs =>
      obtain ⟨hne, hcs⟩ := hT
      cases cs with
      | nil => exact absurd rfl hne
      | cons c rest =>
        simp only [PTree.numLeaves, PTree.numLeavesList]
        have := ih (hcs c List.mem_cons_self)
        omega

/-- `u` appears strictly to the left of `v` at branching depth `< k` in `T`. -/
@[expose] def PTree.LeftOf {α : Type*} : ℕ → PTree α → α → α → Prop
  | 0, _, _, _ => False
  | _ + 1, .leaf _, _, _ => False
  | k + 1, .node cs, u, v =>
      (∃ cs₁ c₁ cs₂ c₂ cs₃, cs = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) ∧
        u ∈ c₁.leaves ∧ v ∈ c₂.leaves) ∨
      (∃ c ∈ cs, PTree.LeftOf k c u v)

/-- `u` appears weakly to the left of `v` at branching depth `≤ k` in `T` (either strictly left at
depth `< k`, or sharing a subtree at depth `k`). -/
@[expose] def PTree.WeakLeftOf {α : Type*} : ℕ → PTree α → α → α → Prop
  | 0, T, u, v => u ∈ T.leaves ∧ v ∈ T.leaves
  | _ + 1, .leaf _, _, _ => False
  | k + 1, .node cs, u, v =>
      (∃ cs₁ c₁ cs₂ c₂ cs₃, cs = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) ∧
        u ∈ c₁.leaves ∧ v ∈ c₂.leaves) ∨
      (∃ c ∈ cs, PTree.WeakLeftOf k c u v)

/-- Characterization of `PTree.WeakLeftOf 0`. -/
theorem PTree.weakLeftOf_zero_iff {α : Type*} (T : PTree α) (u v : α) :
    T.WeakLeftOf 0 u v ↔ u ∈ T.leaves ∧ v ∈ T.leaves := Iff.rfl

/-- `PTree.WeakLeftOf (k + 1)` never holds on a leaf. -/
@[simp] theorem PTree.not_weakLeftOf_succ_leaf {α : Type*} (k : ℕ) (a u v : α) :
    ¬ (PTree.leaf a).WeakLeftOf (k + 1) u v := id

/-- Characterization of `PTree.WeakLeftOf (k + 1)` on an internal node. -/
theorem PTree.weakLeftOf_succ_node_iff {α : Type*} (k : ℕ) (cs : List (PTree α)) (u v : α) :
    (PTree.node cs).WeakLeftOf (k + 1) u v ↔
      (∃ cs₁ c₁ cs₂ c₂ cs₃, cs = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) ∧
        u ∈ c₁.leaves ∧ v ∈ c₂.leaves) ∨
      (∃ c ∈ cs, PTree.WeakLeftOf k c u v) := Iff.rfl

theorem PTree.weakLeftOf_of_leftOf {α : Type*} {k : ℕ} {T : PTree α} {u v : α}
    (h : T.LeftOf k u v) : T.WeakLeftOf k u v := by
  induction k generalizing T with
  | zero => exact False.elim h
  | succ k ih =>
    cases T with
    | leaf _ => exact False.elim h
    | node cs =>
      rcases h with h1 | ⟨c, hc, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, hc, ih h2⟩

theorem PTree.weakLeftOf_refl {α : Type*} {h k : ℕ} {T : PTree α} (hT : T.IsUniform h)
    (hkh : k ≤ h) {u : α} (hu : u ∈ T.leaves) : T.WeakLeftOf k u u := by
  induction k generalizing h T with
  | zero => exact ⟨hu, hu⟩
  | succ k ih =>
    cases h with
    | zero => omega
    | succ h =>
      cases T with
      | leaf _ => exact False.elim hT
      | node cs =>
        rw [PTree.leaves, PTree.leavesList_eq_flatMap, List.mem_flatMap] at hu
        obtain ⟨c, hc, huc⟩ := hu
        exact Or.inr ⟨c, hc, ih (hT.2 c hc) (by omega) huc⟩

theorem PTree.leftOf_of_suffix {α : Type*} {k : ℕ} {pre cs : List (PTree α)} {u v : α}
    (h : (PTree.node cs).LeftOf k u v) : (PTree.node (pre ++ cs)).LeftOf k u v := by
  cases k with
  | zero => exact False.elim h
  | succ k =>
    rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu, hv⟩ | ⟨c, hc, hsub⟩
    · left
      exact ⟨pre ++ cs₁, c₁, cs₂, c₂, cs₃, by rw [heq, List.append_assoc], hu, hv⟩
    · right
      exact ⟨c, List.mem_append_right pre hc, hsub⟩

theorem PTree.weakLeftOf_of_suffix {α : Type*} {k : ℕ} {pre cs : List (PTree α)} {u v : α}
    (h : (PTree.node cs).WeakLeftOf k u v) : (PTree.node (pre ++ cs)).WeakLeftOf k u v := by
  cases k with
  | zero =>
    obtain ⟨hu, hv⟩ := h
    simp only [PTree.WeakLeftOf, PTree.leaves, PTree.leavesList_eq_flatMap, List.flatMap_append,
      List.mem_append] at hu hv ⊢
    exact ⟨Or.inr hu, Or.inr hv⟩
  | succ k =>
    rcases h with ⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu, hv⟩ | ⟨c, hc, hsub⟩
    · left
      exact ⟨pre ++ cs₁, c₁, cs₂, c₂, cs₃, by rw [heq, List.append_assoc], hu, hv⟩
    · right
      exact ⟨c, List.mem_append_right pre hc, hsub⟩

/-- Split a list of trees `cs` at the first element `mid` where the cumulative leaf count reaches
`≥ target`. -/
@[expose] def splitAtTarget {α : Type*} (target : ℕ) :
    List (PTree α) → List (PTree α) × Option (PTree α × List (PTree α))
  | [] => ([], none)
  | c :: cs =>
      if target ≤ c.numLeaves then
        ([], some (c, cs))
      else
        let (l, r) := splitAtTarget (target - c.numLeaves) cs
        (c :: l, r)

private theorem splitAtTarget_spec {α : Type*} (target : ℕ) (cs : List (PTree α))
    (htot : target ≤ (cs.map PTree.numLeaves).sum) (htpos : 0 < target) :
    ∃ left mid right,
      splitAtTarget target cs = (left, some (mid, right)) ∧
      cs = left ++ mid :: right ∧
      (left.map PTree.numLeaves).sum < target ∧
      target ≤ (left.map PTree.numLeaves).sum + mid.numLeaves := by
  induction cs generalizing target with
  | nil => simp at htot; omega
  | cons c rest ih =>
    simp only [splitAtTarget]
    by_cases hc : target ≤ c.numLeaves
    · rw [ite_eq_left hc]
      exact ⟨[], c, rest, rfl, rfl, by simpa using htpos, by simpa using hc⟩
    · rw [ite_eq_right hc]
      simp only [List.map_cons, List.sum_cons] at htot
      obtain ⟨l, mid, r, hsp, hcat, hl_lt, hl_ge⟩ := ih (target - c.numLeaves) (by omega) (by omega)
      rw [hsp]
      refine ⟨c :: l, mid, r, rfl, by simp [hcat], ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simp only [List.map_cons, List.sum_cons]; omega

/-- Structural forest embedder parameterized by the height-`h` tree embedder `recTree`. -/
@[expose] def embedPForestWith {α : Type*}
    (recTree : ℕ → PTree α → List (α × List (List Bool))) :
    ℕ → List (PTree α) → List (α × List (List Bool))
  | _, [] => []
  | 0, c :: _ => (recTree 0 c).map fun p ↦ (p.1, [] :: p.2)
  | b + 1, cs =>
      if (cs.map PTree.numLeaves).sum < 2 ^ (b + 1) then
        embedPForestWith recTree b cs
      else
        match splitAtTarget (2 ^ (b + 1)) cs with
        | (left, some (mid, right)) =>
            (embedPForestWith recTree b left).map (fun p ↦ (p.1, prependHeadBit false p.2)) ++
            (recTree (b + 1) mid).map (fun p ↦ (p.1, [] :: p.2)) ++
            (embedPForestWith recTree b right).map (fun p ↦ (p.1, prependHeadBit true p.2))
        | (_, none) => []

/-- Universal embedding of a uniform tree `T` of height `h` with `< 2 ^ (b + 1)` leaves into
`UTree h b`, returning `(label, code)` pairs in left-to-right leaf order. -/
@[expose] def embedPTree {α : Type*} : ℕ → ℕ → PTree α → List (α × List (List Bool))
  | 0, _, .leaf a => [(a, [])]
  | 0, _, .node _ => []
  | _ + 1, _, .leaf _ => []
  | h + 1, b, .node cs => embedPForestWith (embedPTree h) b cs

/-- Inductive step for `embedPForestWith`: given validity of `recTree` at height `h`, establishes
validity and child-splitting order preservation for all budgets `b`. -/
private theorem embedPForestWith_spec {α : Type*} (h : ℕ)
    (recTree : ℕ → PTree α → List (α × List (List Bool)))
    (htree : ∀ (b : ℕ) (T : PTree α), T.IsUniform h → T.numLeaves < 2 ^ (b + 1) →
      (recTree b T).map Prod.fst = T.leaves ∧ ∀ p ∈ recTree b T, IsUTreeLeaf h b p.2) :
    ∀ (b : ℕ) (cs : List (PTree α)),
      (∀ c ∈ cs, c.IsUniform h) → (cs.map PTree.numLeaves).sum < 2 ^ (b + 1) →
      (embedPForestWith recTree b cs).map Prod.fst = cs.flatMap PTree.leaves ∧
        (∀ p ∈ embedPForestWith recTree b cs, IsUTreeLeaf (h + 1) b p.2) ∧
        (∀ (cs₁ : List (PTree α)) (c : PTree α) (cs₂ : List (PTree α)),
          cs = cs₁ ++ c :: cs₂ →
          ∃ (s₀ : List Bool) (b' : ℕ), b' ≤ b ∧ c.numLeaves < 2 ^ (b' + 1) ∧
            (embedPForestWith recTree b cs) =
              (embedPForestWith recTree b cs).take (cs₁.flatMap PTree.leaves).length ++
              (recTree b' c).map (fun p ↦ (p.1, s₀ :: p.2)) ++
              (embedPForestWith recTree b cs).drop
                ((cs₁.flatMap PTree.leaves).length + c.leaves.length) ∧
            (∀ p ∈ (embedPForestWith recTree b cs).take (cs₁.flatMap PTree.leaves).length,
              bitStrLt (p.2.headD []) s₀) ∧
            (∀ p ∈ (embedPForestWith recTree b cs).drop
                ((cs₁.flatMap PTree.leaves).length + c.leaves.length),
              bitStrLt s₀ (p.2.headD []))) := by
  intro b
  induction b with
  | zero =>
    intro cs hcs hsum
    cases cs with
    | nil =>
      exact ⟨rfl, by simp [embedPForestWith], fun cs₁ c cs₂ heq ↦ by simp at heq⟩
    | cons c rest =>
      have hcpos : 0 < c.numLeaves := PTree.numLeaves_pos (hcs c List.mem_cons_self)
      have hrest_nil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons c₂ r₂ =>
          have h2 := PTree.numLeaves_pos (hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.map_cons, List.sum_cons] at hsum; omega
      subst hrest_nil
      have hT := htree 0 c (hcs c List.mem_cons_self) (by simpa using hsum)
      refine ⟨by simp [embedPForestWith, List.map_map, Function.comp_def, hT.1], ?_, ?_⟩
      · intro p hp
        simp only [embedPForestWith, List.mem_map] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        obtain ⟨hl, hs⟩ := hT.2 q hq
        exact ⟨by simp [hl], by simpa [bitsSum_cons] using hs⟩
      · intro cs₁ c' cs₂ heq
        cases cs₁ with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          have hlen : (recTree 0 c).length = c.leaves.length := by
            have := congrArg List.length hT.1; simpa using this
          refine ⟨[], 0, le_rfl, by simpa using hsum, ?_, by simp, ?_⟩
          · simp [embedPForestWith, hlen]
          · intro p hp
            simp only [embedPForestWith, List.flatMap_nil, List.length_nil, Nat.zero_add] at hp
            rw [List.drop_eq_nil_of_le (by simp [hlen])] at hp
            simp at hp
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact absurd heq.2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)).symm
  | succ b ih_b =>
    intro cs hcs hsum
    cases cs with
    | nil =>
      exact ⟨rfl, by simp [embedPForestWith], fun cs₁ c cs₂ heq ↦ by simp at heq⟩
    | cons c₀ rest₀ =>
      set cs : List (PTree α) := c₀ :: rest₀
      have hunf : embedPForestWith recTree (b + 1) cs =
          if (cs.map PTree.numLeaves).sum < 2 ^ (b + 1) then embedPForestWith recTree b cs
          else match splitAtTarget (2 ^ (b + 1)) cs with
            | (left, some (mid, right)) =>
                (embedPForestWith recTree b left).map (fun p ↦ (p.1, prependHeadBit false p.2)) ++
                (recTree (b + 1) mid).map (fun p ↦ (p.1, [] :: p.2)) ++
                (embedPForestWith recTree b right).map (fun p ↦ (p.1, prependHeadBit true p.2))
            | (_, none) => [] := rfl
      rw [hunf]
      by_cases hlt : (cs.map PTree.numLeaves).sum < 2 ^ (b + 1)
      · rw [ite_eq_left hlt]
        obtain ⟨hmap, hval, hsplit⟩ := ih_b cs hcs hlt
        refine ⟨hmap, fun p hp ↦ ⟨(hval p hp).1, (hval p hp).2.trans (Nat.le_succ b)⟩, ?_⟩
        intro cs₁ c cs₂ heq
        obtain ⟨s₀, b', hb', hcb', hdecomp, hL, hR⟩ := hsplit cs₁ c cs₂ heq
        exact ⟨s₀, b', hb'.trans (Nat.le_succ b), hcb', hdecomp, hL, hR⟩
      · rw [ite_eq_right hlt]
        obtain ⟨left, mid, right, hsp, hcat, hl_lt, hl_ge⟩ :=
          splitAtTarget_spec (2 ^ (b + 1)) cs (by omega) (Nat.two_pow_pos _)
        rw [hsp]
        have hleft_u : ∀ x ∈ left, x.IsUniform h := fun x hx ↦
          hcs x (hcat ▸ List.mem_append_left _ hx)
        have hmid_u : mid.IsUniform h := hcs mid (hcat ▸ List.mem_append_right _ List.mem_cons_self)
        have hright_u : ∀ x ∈ right, x.IsUniform h := fun x hx ↦
          hcs x (hcat ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx))
        have hsum_eq : (cs.map PTree.numLeaves).sum =
            (left.map PTree.numLeaves).sum + mid.numLeaves + (right.map PTree.numLeaves).sum := by
          rw [hcat]; simp [List.map_append, List.sum_append, add_assoc]
        have hr_lt : (right.map PTree.numLeaves).sum < 2 ^ (b + 1) := by
          rw [pow_succ'] at hsum; omega
        have hm_lt : mid.numLeaves < 2 ^ (b + 1 + 1) := by omega
        obtain ⟨hLm, hLv, hLs⟩ := ih_b left hleft_u hl_lt
        obtain ⟨hMm, hMv⟩ := htree (b + 1) mid hmid_u hm_lt
        obtain ⟨hRm, hRv, hRs⟩ := ih_b right hright_u hr_lt
        set EL := (embedPForestWith recTree b left).map fun p ↦ (p.1, prependHeadBit false p.2)
        set EM := (recTree (b + 1) mid).map fun p ↦ (p.1, [] :: p.2)
        set ER := (embedPForestWith recTree b right).map fun p ↦ (p.1, prependHeadBit true p.2)
        have hEL_len : EL.length = (left.flatMap PTree.leaves).length := by
          have := congrArg List.length hLm; simpa [EL] using this
        have hEM_len : EM.length = mid.leaves.length := by
          have := congrArg List.length hMm; simpa [EM] using this
        have hEL_head : ∀ p ∈ EL, ∃ bs, p.2.headD [] = false :: bs := by
          intro p hp
          simp only [EL, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          obtain ⟨hlq, _⟩ := hLv q hq
          cases hq2 : q.2 with
          | nil => simp [hq2] at hlq
          | cons s ts => exact ⟨s, by simp⟩
        have hEM_head : ∀ p ∈ EM, p.2.headD [] = [] := by
          intro p hp
          simp only [EM, List.mem_map] at hp
          obtain ⟨q, _, rfl⟩ := hp; rfl
        have hER_head : ∀ p ∈ ER, ∃ bs, p.2.headD [] = true :: bs := by
          intro p hp
          simp only [ER, List.mem_map] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          obtain ⟨hlq, _⟩ := hRv q hq
          cases hq2 : q.2 with
          | nil => simp [hq2] at hlq
          | cons s ts => exact ⟨s, by simp⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hcat]
          simp [List.map_append, List.map_map, Function.comp_def, hLm, hMm, hRm,
            List.flatMap_append]
        · intro p hp
          simp only [List.mem_append] at hp
          rcases hp with (h1 | h2) | h3
          · simp only [List.mem_map] at h1
            obtain ⟨q, hq, rfl⟩ := h1
            obtain ⟨hlq, hsq⟩ := hLv q hq
            cases hq2 : q.2 with
            | nil => simp [hq2] at hlq
            | cons s ts =>
              rw [hq2] at hlq hsq
              exact ⟨by simpa using hlq,
                by simp only [prependHeadBit_cons, bitsSum_cons, List.length_cons] at hsq ⊢; omega⟩
          · simp only [List.mem_map] at h2
            obtain ⟨q, hq, rfl⟩ := h2
            obtain ⟨hlq, hsq⟩ := hMv q hq
            exact ⟨by simp [hlq], by simpa [bitsSum_cons] using hsq⟩
          · simp only [List.mem_map] at h3
            obtain ⟨q, hq, rfl⟩ := h3
            obtain ⟨hlq, hsq⟩ := hRv q hq
            cases hq2 : q.2 with
            | nil => simp [hq2] at hlq
            | cons s ts =>
              rw [hq2] at hlq hsq
              exact ⟨by simpa using hlq,
                by simp only [prependHeadBit_cons, bitsSum_cons, List.length_cons] at hsq ⊢; omega⟩
        · intro cs₁ c cs₂ heq
          have hcmp_len : cs₁.length < left.length ∨ cs₁.length = left.length ∨
              left.length < cs₁.length := by omega
          rcases hcmp_len with h1 | h2 | h3
          · let left₂ := cs₂.take (left.length - cs₁.length - 1)
            have hleft_eq : left = cs₁ ++ c :: left₂ := by
              have htake : cs.take left.length = left := by rw [hcat]; simp
              have htake2 : (cs₁ ++ c :: cs₂).take left.length = cs₁ ++ c :: left₂ := by
                rw [List.take_append, List.take_of_length_le (by omega),
                  show left.length - cs₁.length = (left.length - cs₁.length - 1) + 1 by omega,
                  List.take_succ_cons]
              rw [← htake, heq, htake2]
            obtain ⟨s₀, b', hb', hcb', hdec, hLt, hRt⟩ := hLs cs₁ c left₂ hleft_eq
            set EL1 := ((embedPForestWith recTree b left).take
              (cs₁.flatMap PTree.leaves).length).map (fun p ↦ (p.1, prependHeadBit false p.2))
            set EL2 := (recTree b' c).map (fun p ↦ (p.1, (false :: s₀) :: p.2))
            set EL3 := ((embedPForestWith recTree b left).drop
              ((cs₁.flatMap PTree.leaves).length + c.leaves.length)).map
              (fun p ↦ (p.1, prependHeadBit false p.2))
            have hEL_dec : EL = EL1 ++ EL2 ++ EL3 := by
              dsimp only [EL, EL1, EL2, EL3]
              conv_lhs => rw [hdec]
              simp only [List.map_append, List.map_map, Function.comp_def, prependHeadBit_cons]
            have hEL1_len : EL1.length = (cs₁.flatMap PTree.leaves).length := by
              dsimp only [EL1]
              rw [List.length_map, List.length_take, Nat.min_eq_left]
              have hlm_len : (embedPForestWith recTree b left).length =
                  (left.flatMap PTree.leaves).length := by simpa using congrArg List.length hLm
              rw [hlm_len, hleft_eq, List.flatMap_append, List.length_append]; omega
            have hEL2_len : EL2.length = c.leaves.length := by
              have hc_u : c.IsUniform h := hleft_u c (hleft_eq ▸ by simp)
              dsimp only [EL2]
              simpa using congrArg List.length (htree b' c hc_u hcb').1
            have htake_eq : (EL ++ EM ++ ER).take (cs₁.flatMap PTree.leaves).length = EL1 := by
              rw [hEL_dec, ← hEL1_len, List.append_assoc, List.append_assoc, List.append_assoc,
                List.take_left]
            have hdrop_eq : (EL ++ EM ++ ER).drop
                ((cs₁.flatMap PTree.leaves).length + c.leaves.length) = EL3 ++ EM ++ ER := by
              rw [hEL_dec, ← hEL1_len, ← hEL2_len, ← List.length_append,
                List.append_assoc (EL1 ++ EL2), List.append_assoc (EL1 ++ EL2), List.drop_left,
                List.append_assoc]
            refine ⟨false :: s₀, b', hb'.trans (Nat.le_succ b), hcb', ?_, ?_, ?_⟩
            · rw [htake_eq, hdrop_eq]
              change EL ++ EM ++ ER = EL1 ++ EL2 ++ (EL3 ++ EM ++ ER)
              rw [hEL_dec]; simp only [List.append_assoc]
            · rw [htake_eq]
              intro p hp
              simp only [EL1, List.mem_map] at hp
              obtain ⟨q, hq, rfl⟩ := hp
              have hq_mem : q ∈ embedPForestWith recTree b left := List.mem_of_mem_take hq
              have hq_len := (hLv q hq_mem).1
              have hlt_q := hLt q hq
              cases hq2 : q.2 with
              | nil => simp [hq2] at hq_len
              | cons s ts =>
                rw [hq2] at hlt_q
                simpa using hlt_q
            · rw [hdrop_eq]
              intro p hp
              simp only [List.mem_append] at hp
              rcases hp with (h1' | h2') | h3'
              · simp only [EL3, List.mem_map] at h1'
                obtain ⟨q, hq, rfl⟩ := h1'
                have hq_mem : q ∈ embedPForestWith recTree b left := List.mem_of_mem_drop hq
                have hq_len := (hLv q hq_mem).1
                have hlt_q := hRt q hq
                cases hq2 : q.2 with
                | nil => simp [hq2] at hq_len
                | cons s ts =>
                  rw [hq2] at hlt_q
                  simpa using hlt_q
              · rw [hEM_head p h2']; rfl
              · obtain ⟨bs, hbs⟩ := hER_head p h3'; rw [hbs]; rfl
          · have hpair : cs₁ = left ∧ c = mid ∧ cs₂ = right := by
              have h1' : cs₁ = left := by
                have := congrArg (List.take left.length) (hcat.symm.trans heq)
                simpa [List.take_left, h2] using this.symm
              subst h1'
              have h2' := List.append_cancel_left (hcat.symm.trans heq)
              simp only [List.cons.injEq] at h2'
              exact ⟨rfl, h2'.1.symm, h2'.2.symm⟩
            rcases hpair with ⟨rfl, rfl, rfl⟩
            have htake_eq : (EL ++ EM ++ ER).take (cs₁.flatMap PTree.leaves).length = EL := by
              rw [← hEL_len, List.append_assoc, List.take_left]
            have hdrop_eq : (EL ++ EM ++ ER).drop
                ((cs₁.flatMap PTree.leaves).length + c.leaves.length) = ER := by
              rw [← hEL_len, ← hEM_len, ← List.length_append, List.drop_left]
            refine ⟨[], b + 1, le_rfl, hm_lt, ?_, ?_, ?_⟩
            · rw [htake_eq, hdrop_eq]
            · rw [htake_eq]; intro p hp; obtain ⟨bs, hbs⟩ := hEL_head p hp; rw [hbs]; rfl
            · rw [hdrop_eq]; intro p hp; obtain ⟨bs, hbs⟩ := hER_head p hp; rw [hbs]; rfl
          · let r₁ := cs₁.drop (left.length + 1)
            have hcs₁_eq : cs₁ = left ++ mid :: r₁ := by
              have htake_cs₁ : cs₁.take (left.length + 1) = left ++ [mid] := by
                have := congrArg (List.take (left.length + 1)) (heq.symm.trans hcat)
                rw [List.take_append_of_le_length (by omega)] at this
                rw [List.take_append, List.take_of_length_le (Nat.le_succ _)] at this
                have hsub : left.length + 1 - left.length = 1 := by omega
                rw [hsub] at this
                simpa using this
              have := (List.take_append_drop (left.length + 1) cs₁).symm
              rw [htake_cs₁] at this
              simpa [r₁] using this
            have hright_eq : right = r₁ ++ c :: cs₂ := by
              have := hcat.symm.trans heq
              rw [hcs₁_eq, List.append_assoc, List.cons_append] at this
              have h2' := List.append_cancel_left this
              simp only [List.cons.injEq] at h2'
              exact h2'.2
            obtain ⟨s₀, b', hb', hcb', hdec, hLt, hRt⟩ := hRs r₁ c cs₂ hright_eq
            set ER1 := ((embedPForestWith recTree b right).take
              (r₁.flatMap PTree.leaves).length).map (fun p ↦ (p.1, prependHeadBit true p.2))
            set ER2 := (recTree b' c).map (fun p ↦ (p.1, (true :: s₀) :: p.2))
            set ER3 := ((embedPForestWith recTree b right).drop
              ((r₁.flatMap PTree.leaves).length + c.leaves.length)).map
              (fun p ↦ (p.1, prependHeadBit true p.2))
            have hER_dec : ER = ER1 ++ ER2 ++ ER3 := by
              dsimp only [ER, ER1, ER2, ER3]
              conv_lhs => rw [hdec]
              simp only [List.map_append, List.map_map, Function.comp_def, prependHeadBit_cons]
            have hER1_len : ER1.length = (r₁.flatMap PTree.leaves).length := by
              dsimp only [ER1]
              rw [List.length_map, List.length_take, Nat.min_eq_left]
              have hrm_len : (embedPForestWith recTree b right).length =
                  (right.flatMap PTree.leaves).length := by simpa using congrArg List.length hRm
              rw [hrm_len, hright_eq, List.flatMap_append, List.length_append]; omega
            have hER2_len : ER2.length = c.leaves.length := by
              have hc_u : c.IsUniform h := hright_u c (hright_eq ▸ by simp)
              dsimp only [ER2]
              simpa using congrArg List.length (htree b' c hc_u hcb').1
            have hcs₁_len : (cs₁.flatMap PTree.leaves).length =
                (EL ++ EM).length + ER1.length := by
              rw [hcs₁_eq, List.flatMap_append, List.flatMap_cons, List.length_append,
                List.length_append, List.length_append, hEL_len, hEM_len, hER1_len, add_assoc]
            have htake_eq : (EL ++ EM ++ ER).take (cs₁.flatMap PTree.leaves).length =
                EL ++ EM ++ ER1 := by
              rw [hER_dec, hcs₁_len, ← List.length_append,
                show EL ++ EM ++ (ER1 ++ ER2 ++ ER3) = (EL ++ EM ++ ER1) ++ (ER2 ++ ER3) by
                  simp only [List.append_assoc],
                List.take_left]
            have hdrop_eq : (EL ++ EM ++ ER).drop
                ((cs₁.flatMap PTree.leaves).length + c.leaves.length) = ER3 := by
              rw [hER_dec, hcs₁_len, ← hER2_len, ← List.length_append, ← List.length_append,
                ← List.append_assoc (EL ++ EM), ← List.append_assoc (EL ++ EM), List.drop_left]
            refine ⟨true :: s₀, b', hb'.trans (Nat.le_succ b), hcb', ?_, ?_, ?_⟩
            · rw [htake_eq, hdrop_eq]
              change EL ++ EM ++ ER = EL ++ EM ++ ER1 ++ ER2 ++ ER3
              rw [hER_dec]; simp only [List.append_assoc]
            · rw [htake_eq]
              intro p hp
              simp only [List.mem_append] at hp
              rcases hp with (h1' | h2') | h3'
              · obtain ⟨bs, hbs⟩ := hEL_head p h1'; rw [hbs]; rfl
              · rw [hEM_head p h2']; rfl
              · simp only [ER1, List.mem_map] at h3'
                obtain ⟨q, hq, rfl⟩ := h3'
                have hq_mem : q ∈ embedPForestWith recTree b right := List.mem_of_mem_take hq
                have hq_len := (hRv q hq_mem).1
                have hlt_q := hLt q hq
                cases hq2 : q.2 with
                | nil => simp [hq2] at hq_len
                | cons s ts =>
                  rw [hq2] at hlt_q
                  simpa using hlt_q
            · rw [hdrop_eq]
              intro p hp
              simp only [ER3, List.mem_map] at hp
              obtain ⟨q, hq, rfl⟩ := hp
              have hq_mem : q ∈ embedPForestWith recTree b right := List.mem_of_mem_drop hq
              have hq_len := (hRv q hq_mem).1
              have hlt_q := hRt q hq
              cases hq2 : q.2 with
              | nil => simp [hq2] at hq_len
              | cons s ts =>
                rw [hq2] at hlt_q
                simpa using hlt_q

/-- Universal embedding theorem: any uniform ordered tree `T` of height `h` with `< 2 ^ (b + 1)`
leaves embeds into `UTree h b` preserving leaf order. -/
theorem embedPTree_valid {α : Type*} {h b : ℕ} {T : PTree α}
    (hT : T.IsUniform h) (hlt : T.numLeaves < 2 ^ (b + 1)) :
    (embedPTree h b T).map Prod.fst = T.leaves ∧
      ∀ p ∈ embedPTree h b T, IsUTreeLeaf h b p.2 := by
  induction h generalizing b T with
  | zero =>
    cases T with
    | leaf a => simp [embedPTree]
    | node _ => exact False.elim hT
  | succ h ih =>
    cases T with
    | leaf _ => exact False.elim hT
    | node cs =>
      have hspec := embedPForestWith_spec h (embedPTree h)
        (fun b' T' hT' hlt' ↦ ih hT' hlt') b cs hT.2
        (by simpa [PTree.numLeaves, PTree.numLeavesList_eq_sum] using hlt)
      refine ⟨?_, hspec.2.1⟩
      simpa [embedPTree, PTree.leaves, PTree.leavesList_eq_flatMap] using hspec.1

/-- **Order preservation of `embedPTree`:** on any uniform tree `T` of height `h` with
`T.numLeaves < 2 ^ (b + 1)` and duplicate-free leaves `T.leaves.Nodup`, the code map
`embedPTree h b T` satisfies:
* `T.LeftOf k u v → utLt (cu.take k) (cv.take k)`
* `T.WeakLeftOf k u v → utLe (cu.take k) (cv.take k)`
for every pair `(u, cu), (v, cv) ∈ embedPTree h b T`. -/
theorem embedPTree_order {α : Type*} {h b : ℕ} {T : PTree α}
    (hT : T.IsUniform h) (hlt : T.numLeaves < 2 ^ (b + 1)) (hnd : T.leaves.Nodup) :
    ∀ {k u v cu cv},
      (u, cu) ∈ embedPTree h b T → (v, cv) ∈ embedPTree h b T →
      (T.LeftOf k u v → utLt (cu.take k) (cv.take k)) ∧
      (T.WeakLeftOf k u v → utLe (cu.take k) (cv.take k)) := by
  induction h generalizing b T with
  | zero =>
    intro k u v cu cv hcu hcv
    cases T with
    | node _ => exact False.elim hT
    | leaf a =>
      simp only [embedPTree, List.mem_singleton, Prod.mk.injEq] at hcu hcv
      obtain ⟨rfl, rfl⟩ := hcu; obtain ⟨rfl, rfl⟩ := hcv
      cases k with
      | zero => exact ⟨False.elim, fun _ ↦ utLe_refl []⟩
      | succ k => exact ⟨False.elim, False.elim⟩
  | succ h ih =>
    intro k u v cu cv hcu hcv
    cases T with
    | leaf _ => exact False.elim hT
    | node cs =>
      cases k with
      | zero => exact ⟨False.elim, fun _ ↦ utLe_refl []⟩
      | succ k =>
        have hsum : (cs.map PTree.numLeaves).sum < 2 ^ (b + 1) := by
          simpa [PTree.numLeaves, PTree.numLeavesList_eq_sum] using hlt
        have hspec := embedPForestWith_spec h (embedPTree h)
          (fun _ _ hT' hlt' ↦ embedPTree_valid hT' hlt') b cs hT.2 hsum
        have hnd_fm : (cs.flatMap PTree.leaves).Nodup := by
          simpa [PTree.leaves, PTree.leavesList_eq_flatMap] using hnd
        have hsplit_pair : ∀ {cs₁ c₁ cs₂ c₂ cs₃}, cs = cs₁ ++ c₁ :: (cs₂ ++ c₂ :: cs₃) →
            u ∈ c₁.leaves → v ∈ c₂.leaves →
            utLt (cu.take (k + 1)) (cv.take (k + 1)) := by
          intro cs₁ c₁ cs₂ c₂ cs₃ heq hu1 hv2
          obtain ⟨s₀, b', _, hc1_lt, hdec, hLt, hRt⟩ := hspec.2.2 cs₁ c₁ (cs₂ ++ c₂ :: cs₃) heq
          have hu_in_c1 : (u, cu) ∈ (embedPTree h b' c₁).map (fun p ↦ (p.1, s₀ :: p.2)) := by
            -- By nodup of `T.leaves` and `u ∈ c₁.leaves`, `(u, cu)` is in the middle slice.
            have hmem := hcu
            change (u, cu) ∈ embedPForestWith (embedPTree h) b cs at hmem
            rw [hdec] at hmem
            simp only [List.mem_append] at hmem
            have hmap_all : (embedPForestWith (embedPTree h) b cs).map Prod.fst =
                cs.flatMap PTree.leaves := hspec.1
            have hmap_take : ((embedPForestWith (embedPTree h) b cs).take
                (cs₁.flatMap PTree.leaves).length).map Prod.fst = cs₁.flatMap PTree.leaves := by
              rw [List.map_take, hmap_all, heq, List.flatMap_append, List.take_left]
            have hmap_drop : ((embedPForestWith (embedPTree h) b cs).drop
                ((cs₁.flatMap PTree.leaves).length + c₁.leaves.length)).map Prod.fst =
                (cs₂ ++ c₂ :: cs₃).flatMap PTree.leaves := by
              rw [List.map_drop, hmap_all, heq, List.flatMap_append, List.flatMap_cons,
                ← List.append_assoc, List.drop_left' (by simp)]
            rcases hmem with (htk | hmid) | hdr
            · exfalso
              have hu_tk : u ∈ cs₁.flatMap PTree.leaves :=
                hmap_take ▸ List.mem_map.mpr ⟨(u, cu), htk, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_fm
              exact hnd_fm.2.2 u hu_tk u (List.mem_append_left _ hu1) rfl
            · exact hmid
            · exfalso
              have hu_dr : u ∈ (cs₂ ++ c₂ :: cs₃).flatMap PTree.leaves :=
                hmap_drop ▸ List.mem_map.mpr ⟨(u, cu), hdr, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append,
                List.nodup_append] at hnd_fm
              exact hnd_fm.2.1.2.2 u hu1 u hu_dr rfl
          have hv_in_drop : (v, cv) ∈ (embedPForestWith (embedPTree h) b cs).drop
              ((cs₁.flatMap PTree.leaves).length + c₁.leaves.length) := by
            have hmem := hcv
            change (v, cv) ∈ embedPForestWith (embedPTree h) b cs at hmem
            rw [hdec] at hmem
            simp only [List.mem_append] at hmem
            have hmap_all := hspec.1
            have hmap_take : ((embedPForestWith (embedPTree h) b cs).take
                (cs₁.flatMap PTree.leaves).length).map Prod.fst = cs₁.flatMap PTree.leaves := by
              rw [List.map_take, hmap_all, heq, List.flatMap_append, List.take_left]
            have hmap_mid : ((embedPTree h b' c₁).map (fun p ↦ (p.1, s₀ :: p.2))).map Prod.fst =
                c₁.leaves := by
              simp only [List.map_map, Function.comp_def]
              exact (embedPTree_valid (hT.2 c₁ (heq ▸ by simp)) hc1_lt).1
            have hv_dr_set : v ∈ (cs₂ ++ c₂ :: cs₃).flatMap PTree.leaves := by
              simp only [List.flatMap_append, List.flatMap_cons, List.mem_append]
              exact Or.inr (Or.inl hv2)
            rcases hmem with (htk | hmid) | hdr
            · exfalso
              have hv_tk : v ∈ cs₁.flatMap PTree.leaves :=
                hmap_take ▸ List.mem_map.mpr ⟨(v, cv), htk, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_fm
              exact hnd_fm.2.2 v hv_tk v (List.mem_append_right _ hv_dr_set) rfl
            · exfalso
              have hv_mid : v ∈ c₁.leaves :=
                hmap_mid ▸ List.mem_map.mpr ⟨(v, cv), hmid, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append,
                List.nodup_append] at hnd_fm
              exact hnd_fm.2.1.2.2 v hv_mid v hv_dr_set rfl
            · exact hdr
          simp only [List.mem_map, Prod.mk.injEq] at hu_in_c1
          obtain ⟨⟨_, cu'⟩, _, rfl, rfl⟩ := hu_in_c1
          have hcv_len := (hspec.2.1 (v, cv) hcv).1
          have hlt_hd := hRt (v, cv) hv_in_drop
          cases hcv_eq : cv with
          | nil => simp [hcv_eq] at hcv_len
          | cons sv cv' =>
            rw [hcv_eq] at hlt_hd
            simp only [List.headD_cons] at hlt_hd
            simp only [List.take_succ_cons]
            exact utLt_cons_cons_of_lt hlt_hd
        have hsame_child : ∀ {c}, c ∈ cs →
            (c.LeftOf k u v → utLt (cu.take (k + 1)) (cv.take (k + 1))) ∧
            (c.WeakLeftOf k u v → utLe (cu.take (k + 1)) (cv.take (k + 1))) := by
          intro c hc
          obtain ⟨cs₁, cs₂, heq⟩ := List.append_of_mem hc
          obtain ⟨s₀, b', _, hc_lt, hdec, _, _⟩ := hspec.2.2 cs₁ c cs₂ heq
          have hc_u : c.IsUniform h := hT.2 c hc
          have hmap_all := hspec.1
          have hmap_take : ((embedPForestWith (embedPTree h) b cs).take
              (cs₁.flatMap PTree.leaves).length).map Prod.fst = cs₁.flatMap PTree.leaves := by
            rw [List.map_take, hmap_all, heq, List.flatMap_append, List.take_left]
          have hmap_drop : ((embedPForestWith (embedPTree h) b cs).drop
              ((cs₁.flatMap PTree.leaves).length + c.leaves.length)).map Prod.fst =
              cs₂.flatMap PTree.leaves := by
            rw [List.map_drop, hmap_all, heq, List.flatMap_append, List.flatMap_cons,
              ← List.append_assoc, List.drop_left' (by simp)]
          have hmem_c_of_leaves : ∀ {x cx}, (x, cx) ∈ embedPForestWith (embedPTree h) b cs →
              x ∈ c.leaves → ∃ cx', (x, cx') ∈ embedPTree h b' c ∧ cx = s₀ :: cx' := by
            intro x cx hx hx_l
            rw [hdec] at hx
            simp only [List.mem_append] at hx
            rcases hx with (htk | hmid) | hdr
            · exfalso
              have hx_tk : x ∈ cs₁.flatMap PTree.leaves :=
                hmap_take ▸ List.mem_map.mpr ⟨(x, cx), htk, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd_fm
              exact hnd_fm.2.2 x hx_tk x (List.mem_append_left _ hx_l) rfl
            · simp only [List.mem_map, Prod.mk.injEq] at hmid
              obtain ⟨⟨_, cx'⟩, hmem', rfl, rfl⟩ := hmid
              exact ⟨cx', hmem', rfl⟩
            · exfalso
              have hx_dr : x ∈ cs₂.flatMap PTree.leaves :=
                hmap_drop ▸ List.mem_map.mpr ⟨(x, cx), hdr, rfl⟩
              rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append,
                List.nodup_append] at hnd_fm
              exact hnd_fm.2.1.2.2 x hx_l x hx_dr rfl
          have hc_nd : c.leaves.Nodup := by
            rw [heq, List.flatMap_append, List.flatMap_cons, List.nodup_append,
              List.nodup_append] at hnd_fm
            exact hnd_fm.2.1.1
          have hleaves_of_weak : ∀ {k' : ℕ} {T' : PTree α} {x y : α}, PTree.WeakLeftOf k' T' x y →
              x ∈ T'.leaves ∧ y ∈ T'.leaves := by
            intro k'
            induction k' with
            | zero => intro T' x y h; exact h
            | succ k' ihk =>
              intro T' x y h
              cases T' with
              | leaf _ => exact False.elim h
              | node ds =>
                simp only [PTree.leaves, PTree.leavesList_eq_flatMap, List.mem_flatMap]
                rcases h with ⟨ds₁, d₁, ds₂, d₂, ds₃, rfl, hx1, hy2⟩ | ⟨d, hd, hsub⟩
                · exact ⟨⟨d₁, by simp, hx1⟩, ⟨d₂, by simp, hy2⟩⟩
                · obtain ⟨hx, hy⟩ := ihk hsub
                  exact ⟨⟨d, hd, hx⟩, ⟨d, hd, hy⟩⟩
          constructor
          · intro hl
            obtain ⟨hu_l, hv_l⟩ := hleaves_of_weak (PTree.weakLeftOf_of_leftOf hl)
            obtain ⟨cu', hcu', rfl⟩ := hmem_c_of_leaves hcu hu_l
            obtain ⟨cv', hcv', rfl⟩ := hmem_c_of_leaves hcv hv_l
            have hrec := (ih hc_u hc_lt hc_nd hcu' hcv').1 hl
            simpa [List.take_succ_cons] using hrec
          · intro hw
            obtain ⟨hu_l, hv_l⟩ := hleaves_of_weak hw
            obtain ⟨cu', hcu', rfl⟩ := hmem_c_of_leaves hcu hu_l
            obtain ⟨cv', hcv', rfl⟩ := hmem_c_of_leaves hcv hv_l
            have hrec := (ih hc_u hc_lt hc_nd hcu' hcv').2 hw
            simpa [List.take_succ_cons] using hrec
        constructor
        · rintro (⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu1, hv2⟩ | ⟨c, hc, hsub⟩)
          · exact hsplit_pair heq hu1 hv2
          · exact (hsame_child hc).1 hsub
        · rintro (⟨cs₁, c₁, cs₂, c₂, cs₃, heq, hu1, hv2⟩ | ⟨c, hc, hsub⟩)
          · exact (utLe_iff_lt_or_eq _ _).mpr (Or.inl (hsplit_pair heq hu1 hv2))
          · exact (hsame_child hc).2 hsub

end Papers.arxiv_2310_13498
