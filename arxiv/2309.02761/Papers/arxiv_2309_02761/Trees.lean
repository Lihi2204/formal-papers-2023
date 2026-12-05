module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreea-Teodora Nász, "Solving the Weighted
   HOM-Problem With the Help of Unambiguity", arXiv:2309.02761,
   https://arxiv.org/abs/2309.02761, DOI: https://doi.org/10.4204/EPTCS.386.16. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Ranked Trees and Tree Homomorphisms

This file formalizes Section 2 (Trees, Semirings and Tree Series, Tree Homomorphisms) and
Section 4 (Tetris-freeness) of Andreea-Teodora Nász, *Solving the Weighted HOM-Problem With
the Help of Unambiguity* (`arXiv:2309.02761`).

## Main definitions

* `Papers.arxiv_2309_02761.Pos`: Tree positions as finite lists of child indices `List ℕ`,
  ordered lexicographically via Mathlib's `List.Lex`.
* `Papers.arxiv_2309_02761.RankedTree`: Ranked trees over an alphabet `Γ` with rank function
  `rk : Γ → ℕ` and leaf/variable set `Z`, with `GroundTree` specializing to `Z = Empty`.
* `Papers.arxiv_2309_02761.TreeHom`: Tree homomorphisms between ranked alphabets, with
  `IsNonerasing`, `IsNondeleting`, `IsInputFinitary`, `homImage`, and `IsTetrisFree`.

## Main results

* `Papers.arxiv_2309_02761.TreeHom.size_le_eval`: For a nonerasing and nondeleting tree
  homomorphism `h`, `s.size ≤ (h.eval s).size`.
* `Papers.arxiv_2309_02761.TreeHom.isInputFinitary_of_nonerasing_nondeleting`: Every
  nonerasing and nondeleting tree homomorphism over a finite ranked alphabet is input-finitary.
-/

public section

namespace Papers.arxiv_2309_02761

universe u v w

/-- Tree positions represented as `0`-indexed paths in `ℕ^*`, inheriting the lexicographic
order `List.Lex (· < ·)` from Mathlib. -/
abbrev Pos : Type := List ℕ

/-- Ranked trees over an alphabet `Γ` with rank function `rk : Γ → ℕ` and leaf/variable set
`Z`. Nullary symbols (`rk σ = 0`) are represented as nodes with empty child tuple
`Fin 0 → RankedTree rk Z`. -/
inductive RankedTree {Γ : Type u} (rk : Γ → ℕ) (Z : Type v) : Type (max u v)
  | var : Z → RankedTree rk Z
  | node (σ : Γ) (children : Fin (rk σ) → RankedTree rk Z) : RankedTree rk Z

/-- Ground ranked trees `T_Σ = T_Σ(∅)`. -/
abbrev GroundTree {Γ : Type u} (rk : Γ → ℕ) : Type u := RankedTree rk Empty

namespace RankedTree

variable {Γ : Type u} {rk : Γ → ℕ} {Z : Type v} {Z' : Type w}

/-- Computable decidable equality on `RankedTree rk Z`. -/
@[expose]
def decEq [DecidableEq Γ] [DecidableEq Z] : (t₁ t₂ : RankedTree rk Z) → Decidable (t₁ = t₂)
  | .var z₁, .var z₂ =>
    if h : z₁ = z₂ then isTrue (h ▸ rfl)
    else isFalse fun heq ↦ h (by cases heq; rfl)
  | .var _, .node _ _ => isFalse fun h ↦ by cases h
  | .node _ _, .var _ => isFalse fun h ↦ by cases h
  | .node σ₁ ch₁, .node σ₂ ch₂ =>
    if hσ : σ₁ = σ₂ then by
      subst hσ
      have : ∀ i : Fin (rk σ₁), Decidable (ch₁ i = ch₂ i) := fun i ↦ decEq (ch₁ i) (ch₂ i)
      exact decidable_of_iff (∀ i, ch₁ i = ch₂ i)
        ⟨fun h ↦ by rw [funext h], fun h i ↦ by cases h; rfl⟩
    else isFalse fun heq ↦ hσ (by cases heq; rfl)

instance instDecidableEq [DecidableEq Γ] [DecidableEq Z] : DecidableEq (RankedTree rk Z) :=
  decEq

/-- Predicate checking whether a tree is a bare variable/leaf from `Z`. -/
@[expose]
def isVar : RankedTree rk Z → Bool
  | .var _ => true
  | .node _ _ => false

@[simp]
theorem isVar_var (z : Z) : (RankedTree.var (rk := rk) z).isVar = true := rfl

@[simp]
theorem isVar_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).isVar = false := rfl

/-- Number of nodes (size `|t|`) of a tree. -/
@[expose]
def size : RankedTree rk Z → ℕ
  | .var _ => 1
  | .node _ ch => 1 + ∑ i, (ch i).size

@[simp]
theorem size_var (z : Z) : (RankedTree.var (rk := rk) z).size = 1 := rfl

@[simp]
theorem size_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).size = 1 + ∑ i, (ch i).size := rfl

theorem one_le_size : ∀ t : RankedTree rk Z, 1 ≤ t.size
  | .var _ => le_rfl
  | .node _ _ => Nat.le_add_right 1 _

theorem size_pos (t : RankedTree rk Z) : 0 < t.size :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_size t)

theorem size_child_lt (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (i : Fin (rk σ)) :
    (ch i).size < (RankedTree.node σ ch).size := by
  rw [size_node]
  have hle : (ch i).size ≤ ∑ j, (ch j).size :=
    Finset.single_le_sum (f := fun j ↦ (ch j).size) (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Height `ht(t)` of a tree: `0` for variables and nullary symbols, and
`1 + max_i ht(ch i)` for nodes of positive rank. -/
@[expose]
def height : RankedTree rk Z → ℕ
  | .var _ => 0
  | .node _ ch => Finset.univ.sup fun i ↦ (ch i).height + 1

@[simp]
theorem height_var (z : Z) : (RankedTree.var (rk := rk) z).height = 0 := rfl

@[simp]
theorem height_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).height = Finset.univ.sup fun i ↦ (ch i).height + 1 := rfl

theorem height_child_lt (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (i : Fin (rk σ)) :
    (ch i).height < (RankedTree.node σ ch).height := by
  rw [height_node]
  exact Nat.lt_of_succ_le (Finset.le_sup (f := fun j ↦ (ch j).height + 1) (Finset.mem_univ i))

theorem height_lt_size : ∀ t : RankedTree rk Z, t.height < t.size
  | .var _ => by simp
  | .node σ ch => by
    rw [height_node, size_node]
    have hsup : (Finset.univ.sup fun i : Fin (rk σ) ↦ (ch i).height + 1) ≤
        ∑ i, (ch i).size := by
      refine Finset.sup_le fun i _ ↦ ?_
      have hi : (ch i).height + 1 ≤ (ch i).size := height_lt_size (ch i)
      exact hi.trans
        (Finset.single_le_sum (f := fun j ↦ (ch j).size) (fun j _ ↦ Nat.zero_le _)
          (Finset.mem_univ i))
    omega

/-- The finite set of all positions `pos(t)` of a tree `t`. -/
@[expose]
def pos : RankedTree rk Z → Finset Pos
  | .var _ => {[]}
  | .node _ ch =>
    insert [] (Finset.univ.biUnion fun i ↦ (ch i).pos.image (List.cons i.val))

@[simp]
theorem pos_var (z : Z) : (RankedTree.var (rk := rk) z).pos = {[]} := rfl

@[simp]
theorem pos_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).pos =
      insert [] (Finset.univ.biUnion fun i ↦ (ch i).pos.image (List.cons i.val)) := rfl

@[simp]
theorem nil_mem_pos : ∀ t : RankedTree rk Z, [] ∈ t.pos
  | .var _ => Finset.mem_singleton_self []
  | .node _ _ => Finset.mem_insert_self [] _

theorem cons_mem_pos_node_iff (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    a :: p ∈ (RankedTree.node σ ch).pos ↔ ∃ h : a < rk σ, p ∈ (ch ⟨a, h⟩).pos := by
  simp only [pos_node, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨i, q, hq, rfl, rfl⟩
    exact ⟨i.isLt, hq⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨a, h⟩, p, hp, rfl, rfl⟩

theorem length_le_height_of_mem_pos :
    ∀ {t : RankedTree rk Z} {p : Pos}, p ∈ t.pos → p.length ≤ t.height
  | .var _, _, hp => by
    simp only [pos_var, Finset.mem_singleton] at hp
    simp [hp]
  | .node _ _, [], _ => Nat.zero_le _
  | .node σ ch, a :: p, hp => by
    obtain ⟨ha, hp'⟩ := (cons_mem_pos_node_iff σ ch a p).mp hp
    have ih := length_le_height_of_mem_pos hp'
    have hlt := height_child_lt σ ch ⟨a, ha⟩
    simp only [List.length_cons]
    omega

theorem exists_mem_pos_length_eq_height :
    ∀ t : RankedTree rk Z, ∃ p ∈ t.pos, p.length = t.height
  | .var _ => ⟨[], by simp, rfl⟩
  | .node σ ch => by
    by_cases h0 : rk σ = 0
    · refine ⟨[], nil_mem_pos _, ?_⟩
      rw [height_node, List.length_nil]
      exact (Nat.le_zero.mp (Finset.sup_le fun i _ ↦ Fin.elim0 (h0 ▸ i))).symm
    · have hne : (Finset.univ : Finset (Fin (rk σ))).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun j ↦ (ch j).height + 1)
      obtain ⟨p, hp, hlen⟩ := exists_mem_pos_length_eq_height (ch i)
      refine ⟨i.val :: p, (cons_mem_pos_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩, ?_⟩
      rw [height_node, hi, List.length_cons, hlen]

theorem card_pos_eq_size : ∀ t : RankedTree rk Z, t.pos.card = t.size
  | .var _ => by simp
  | .node σ ch => by
    rw [pos_node, size_node]
    have hnil : [] ∉ Finset.univ.biUnion
        fun i : Fin (rk σ) ↦ (ch i).pos.image (List.cons i.val) := by
      simp
    rw [Finset.card_insert_of_notMem hnil, Nat.add_comm 1]
    congr 1
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_image_of_injective _ (List.cons_injective), card_pos_eq_size (ch i)]
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨q₁, _, rfl⟩ := hp₁
      obtain ⟨q₂, _, heq⟩ := hp₂
      exact hij (Fin.ext (List.cons.inj heq).1.symm)

/-- The finite set of positions `pos_Z(t)` labeled by variables from `Z`. -/
@[expose]
def posVar : RankedTree rk Z → Finset Pos
  | .var _ => {[]}
  | .node _ ch => Finset.univ.biUnion fun i ↦ (ch i).posVar.image (List.cons i.val)

@[simp]
theorem posVar_var (z : Z) : (RankedTree.var (rk := rk) z).posVar = {[]} := rfl

@[simp]
theorem posVar_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).posVar =
      Finset.univ.biUnion fun i ↦ (ch i).posVar.image (List.cons i.val) := rfl

theorem posVar_subset_pos : ∀ t : RankedTree rk Z, t.posVar ⊆ t.pos
  | .var _ => Finset.Subset.rfl
  | .node σ ch => by
    intro p hp
    simp only [posVar_node, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hp
    obtain ⟨i, q, hq, rfl⟩ := hp
    exact (cons_mem_pos_node_iff σ ch i.val q).mpr ⟨i.isLt, posVar_subset_pos (ch i) hq⟩

theorem cons_mem_posVar_node_iff (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    a :: p ∈ (RankedTree.node σ ch).posVar ↔ ∃ h : a < rk σ, p ∈ (ch ⟨a, h⟩).posVar := by
  simp only [posVar_node, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, List.cons.injEq]
  constructor
  · rintro ⟨i, q, hq, rfl, rfl⟩
    exact ⟨i.isLt, hq⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨a, h⟩, p, hp, rfl, rfl⟩

theorem nil_notMem_posVar_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    [] ∉ (RankedTree.node σ ch).posVar := by
  simp

theorem posVar_eq_empty_of_ground (t : GroundTree rk) : t.posVar = ∅ := by
  induction t with
  | var z => exact Empty.elim z
  | node σ ch ih =>
    ext p
    simp [posVar_node, ih]

/-- Label `t(p)` at position `p`: `some (Sum.inl σ)` for a symbol, `some (Sum.inr z)` for a
variable, and `none` if `p ∉ pos(t)`. -/
@[expose]
def label : RankedTree rk Z → Pos → Option (Γ ⊕ Z)
  | .var z, [] => some (.inr z)
  | .var _, _ :: _ => none
  | .node σ _, [] => some (.inl σ)
  | .node σ ch, a :: p => if h : a < rk σ then (ch ⟨a, h⟩).label p else none

/-- The variable label at position `p`, if `p` is a variable position. -/
@[expose]
def varAt (t : RankedTree rk Z) (p : Pos) : Option Z :=
  match t.label p with
  | some (.inr z) => some z
  | _ => none

/-- The symbol label at position `p`, if `p` is a symbol position. -/
@[expose]
def symAt (t : RankedTree rk Z) (p : Pos) : Option Γ :=
  match t.label p with
  | some (.inl σ) => some σ
  | _ => none

@[simp]
theorem label_var_nil (z : Z) : (RankedTree.var (rk := rk) z).label [] = some (.inr z) := rfl

@[simp]
theorem label_var_cons (z : Z) (a : ℕ) (p : Pos) :
    (RankedTree.var (rk := rk) z).label (a :: p) = none := rfl

@[simp]
theorem label_node_nil (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).label [] = some (.inl σ) := rfl

@[simp]
theorem label_node_cons (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    (RankedTree.node σ ch).label (a :: p) =
      if h : a < rk σ then (ch ⟨a, h⟩).label p else none := rfl

@[simp]
theorem varAt_var_nil (z : Z) : (RankedTree.var (rk := rk) z).varAt [] = some z := rfl

@[simp]
theorem varAt_node_nil (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).varAt [] = none := rfl

@[simp]
theorem varAt_node_cons (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    (RankedTree.node σ ch).varAt (a :: p) =
      if h : a < rk σ then (ch ⟨a, h⟩).varAt p else none := by
  dsimp only [varAt]
  rw [label_node_cons]
  split_ifs <;> rfl

@[simp]
theorem symAt_node_nil (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).symAt [] = some σ := rfl

@[simp]
theorem symAt_node_cons (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    (RankedTree.node σ ch).symAt (a :: p) =
      if h : a < rk σ then (ch ⟨a, h⟩).symAt p else none := by
  dsimp only [symAt]
  rw [label_node_cons]
  split_ifs <;> rfl

theorem mem_posVar_iff_isSome_varAt :
    ∀ (t : RankedTree rk Z) (p : Pos), p ∈ t.posVar ↔ (t.varAt p).isSome
  | .var _, [] => by simp
  | .var _, _ :: _ => by simp [varAt, label]
  | .node _ _, [] => by simp
  | .node σ ch, a :: p => by
    rw [cons_mem_posVar_node_iff, varAt_node_cons]
    split_ifs with h
    · exact ⟨fun ⟨_, hp⟩ ↦ (mem_posVar_iff_isSome_varAt (ch ⟨a, h⟩) p).mp hp,
        fun hs ↦ ⟨h, (mem_posVar_iff_isSome_varAt (ch ⟨a, h⟩) p).mpr hs⟩⟩
    · simp [h]

theorem mem_pos_iff_isSome_symAt_of_ground :
    ∀ (t : GroundTree rk) (p : Pos), p ∈ t.pos ↔ (t.symAt p).isSome
  | .var z, _ => Empty.elim z
  | .node _ _, [] => by simp
  | .node σ ch, a :: p => by
    rw [cons_mem_pos_node_iff, symAt_node_cons]
    split_ifs with h
    · exact ⟨fun ⟨_, hp⟩ ↦ (mem_pos_iff_isSome_symAt_of_ground (ch ⟨a, h⟩) p).mp hp,
        fun hs ↦ ⟨h, (mem_pos_iff_isSome_symAt_of_ground (ch ⟨a, h⟩) p).mpr hs⟩⟩
    · simp [h]

/-- The subtree `t|_p` at position `p`, returning `none` if `p ∉ pos(t)`. -/
@[expose]
def subtree (t : RankedTree rk Z) : Pos → Option (RankedTree rk Z)
  | [] => some t
  | a :: p =>
    match t with
    | .var _ => none
    | .node σ ch => if h : a < rk σ then (ch ⟨a, h⟩).subtree p else none

@[simp]
theorem subtree_nil (t : RankedTree rk Z) : t.subtree [] = some t := by
  cases t <;> rfl

@[simp]
theorem subtree_var_cons (z : Z) (a : ℕ) (p : Pos) :
    (RankedTree.var (rk := rk) z).subtree (a :: p) = none := rfl

@[simp]
theorem subtree_node_cons (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos) :
    (RankedTree.node σ ch).subtree (a :: p) =
      if h : a < rk σ then (ch ⟨a, h⟩).subtree p else none := rfl

theorem mem_pos_iff_isSome_subtree :
    ∀ (t : RankedTree rk Z) (p : Pos), p ∈ t.pos ↔ (t.subtree p).isSome
  | .var _, [] => by simp
  | .var _, _ :: _ => by simp
  | .node _ _, [] => by simp
  | .node σ ch, a :: p => by
    rw [cons_mem_pos_node_iff, subtree_node_cons]
    split_ifs with h
    · exact ⟨fun ⟨_, hp⟩ ↦ (mem_pos_iff_isSome_subtree (ch ⟨a, h⟩) p).mp hp,
        fun hs ↦ ⟨h, (mem_pos_iff_isSome_subtree (ch ⟨a, h⟩) p).mpr hs⟩⟩
    · simp [h]

theorem subtree_append :
    ∀ (t : RankedTree rk Z) (p q : Pos),
      t.subtree (p ++ q) = (t.subtree p).bind fun u ↦ u.subtree q
  | _, [], _ => by simp
  | .var _, _ :: _, _ => by simp
  | .node σ ch, a :: p, q => by
    simp only [List.cons_append, subtree_node_cons]
    split_ifs with h
    · exact subtree_append (ch ⟨a, h⟩) p q
    · rfl

theorem size_le_of_subtree_eq_some :
    ∀ {t u : RankedTree rk Z} {p : Pos}, t.subtree p = some u → u.size ≤ t.size
  | _, _, [], h => by rw [subtree_nil] at h; cases h; exact le_rfl
  | .var _, _, _ :: _, h => by simp at h
  | .node σ ch, _, a :: p, h => by
    rw [subtree_node_cons] at h
    split_ifs at h with ha
    exact (size_le_of_subtree_eq_some h).trans (size_child_lt σ ch ⟨a, ha⟩).le

theorem size_lt_of_subtree_eq_some_of_ne_nil :
    ∀ {t u : RankedTree rk Z} {p : Pos}, p ≠ [] → t.subtree p = some u → u.size < t.size
  | _, _, [], hne, _ => (hne rfl).elim
  | .var _, _, _ :: _, _, h => by simp at h
  | .node σ ch, _, a :: p, _, h => by
    rw [subtree_node_cons] at h
    split_ifs at h with ha
    exact Nat.lt_of_le_of_lt (size_le_of_subtree_eq_some h) (size_child_lt σ ch ⟨a, ha⟩)

theorem height_le_of_subtree_eq_some :
    ∀ {t u : RankedTree rk Z} {p : Pos}, t.subtree p = some u → u.height ≤ t.height
  | _, _, [], h => by rw [subtree_nil] at h; cases h; exact le_rfl
  | .var _, _, _ :: _, h => by simp at h
  | .node σ ch, _, a :: p, h => by
    rw [subtree_node_cons] at h
    split_ifs at h with ha
    exact (height_le_of_subtree_eq_some h).trans (height_child_lt σ ch ⟨a, ha⟩).le

/-- Single-position substitution `t[t']_p`. If `p ∉ pos(t)`, `t` is returned unchanged. -/
@[expose]
def substPos (t : RankedTree rk Z) : Pos → RankedTree rk Z → RankedTree rk Z
  | [], t' => t'
  | a :: p, t' =>
    match t with
    | .var z => .var z
    | .node σ ch =>
      .node σ fun i ↦ if i.val = a then (ch i).substPos p t' else ch i

@[simp]
theorem substPos_nil (t t' : RankedTree rk Z) : t.substPos [] t' = t' := by
  cases t <;> rfl

@[simp]
theorem substPos_node_cons (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (a : ℕ) (p : Pos)
    (t' : RankedTree rk Z) :
    (RankedTree.node σ ch).substPos (a :: p) t' =
      .node σ fun i ↦ if i.val = a then (ch i).substPos p t' else ch i := rfl

theorem subtree_substPos_self :
    ∀ {t t' : RankedTree rk Z} {p : Pos}, p ∈ t.pos → (t.substPos p t').subtree p = some t'
  | _, _, [], _ => by simp
  | .var _, _, _ :: _, hp => by simp at hp
  | .node σ ch, t', a :: p, hp => by
    obtain ⟨ha, hp'⟩ := (cons_mem_pos_node_iff σ ch a p).mp hp
    simp [ha, subtree_substPos_self hp']

theorem subtree_substPos_of_not_prefix :
    ∀ {t t' : RankedTree rk Z} {p q : Pos},
      ¬(p <+: q) → ¬(q <+: p) → (t.substPos p t').subtree q = t.subtree q
  | _, _, [], _, h1, _ => (h1 List.nil_prefix).elim
  | _, _, _, [], _, h2 => (h2 List.nil_prefix).elim
  | .var _, _, _ :: _, _ :: _, _, _ => rfl
  | .node σ ch, t', a :: p, b :: q, h1, h2 => by
    simp only [substPos_node_cons, subtree_node_cons]
    split_ifs with hb hba
    · subst hba
      have h1' : ¬(p <+: q) := fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      have h2' : ¬(q <+: p) := fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      exact subtree_substPos_of_not_prefix h1' h2'
    · rfl
    · rfl

theorem subtree_substPos_append :
    ∀ {t t' : RankedTree rk Z} {p q : Pos},
      p ∈ t.pos → (t.substPos p t').subtree (p ++ q) = t'.subtree q
  | _, _, [], _, _ => by simp
  | .var _, _, _ :: _, _, hp => by simp at hp
  | .node σ ch, t', a :: p, q, hp => by
    obtain ⟨ha, hp'⟩ := (cons_mem_pos_node_iff σ ch a p).mp hp
    simp [ha, subtree_substPos_append hp']

theorem substPos_subtree_self :
    ∀ {t u : RankedTree rk Z} {p : Pos}, t.subtree p = some u → t.substPos p u = t
  | _, _, [], h => by rw [subtree_nil] at h; cases h; simp
  | .var _, _, _ :: _, h => by simp at h
  | .node σ ch, u, a :: p, h => by
    rw [subtree_node_cons] at h
    split_ifs at h with ha
    rw [substPos_node_cons]
    congr 1
    funext i
    split_ifs with hi
    · have hieq : i = ⟨a, ha⟩ := Fin.ext hi
      subst hieq
      exact substPos_subtree_self h
    · rfl

/-- Simultaneous variable substitution `tθ`, replacing every `var z` by `θ z`. -/
@[expose]
def subst : RankedTree rk Z → (Z → RankedTree rk Z') → RankedTree rk Z'
  | .var z, θ => θ z
  | .node σ ch, θ => .node σ fun i ↦ (ch i).subst θ

@[simp]
theorem subst_var (z : Z) (θ : Z → RankedTree rk Z') :
    (RankedTree.var (rk := rk) z).subst θ = θ z := rfl

@[simp]
theorem subst_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) (θ : Z → RankedTree rk Z') :
    (RankedTree.node σ ch).subst θ = .node σ fun i ↦ (ch i).subst θ := rfl

/-- Simultaneous position-indexed substitution at all variable positions of `t`. -/
@[expose]
def substAtVars : RankedTree rk Z → (Pos → RankedTree rk Z') → RankedTree rk Z'
  | .var _, f => f []
  | .node σ ch, f => .node σ fun i ↦ (ch i).substAtVars fun p ↦ f (i.val :: p)

@[simp]
theorem substAtVars_var (z : Z) (f : Pos → RankedTree rk Z') :
    (RankedTree.var (rk := rk) z).substAtVars f = f [] := rfl

@[simp]
theorem substAtVars_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z)
    (f : Pos → RankedTree rk Z') :
    (RankedTree.node σ ch).substAtVars f =
      .node σ fun i ↦ (ch i).substAtVars fun p ↦ f (i.val :: p) := rfl

theorem substAtVars_congr :
    ∀ {t : RankedTree rk Z} {f g : Pos → RankedTree rk Z'},
      (∀ p ∈ t.posVar, f p = g p) → t.substAtVars f = t.substAtVars g
  | .var _, _, _, h => h [] (by simp)
  | .node σ ch, _, _, h => by
    simp only [substAtVars_node]
    congr 1
    funext i
    exact substAtVars_congr fun p hp ↦ h (i.val :: p)
      ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)

theorem subtree_substAtVars_of_mem_posVar :
    ∀ {t : RankedTree rk Z} {f : Pos → RankedTree rk Z'} {p : Pos},
      p ∈ t.posVar → (t.substAtVars f).subtree p = some (f p)
  | .var _, _, [], _ => by simp
  | .var _, _, _ :: _, hp => by simp at hp
  | .node _ _, _, [], hp => by simp at hp
  | .node σ ch, f, a :: p, hp => by
    obtain ⟨ha, hp'⟩ := (cons_mem_posVar_node_iff σ ch a p).mp hp
    simp [ha, subtree_substAtVars_of_mem_posVar hp']

/-- Map variables along `f : Z → Z'`. -/
@[expose]
def mapVar (f : Z → Z') (t : RankedTree rk Z) : RankedTree rk Z' :=
  t.subst fun z ↦ .var (f z)

@[simp]
theorem mapVar_var (f : Z → Z') (z : Z) :
    (RankedTree.var (rk := rk) z).mapVar f = .var (f z) := rfl

@[simp]
theorem mapVar_node (f : Z → Z') (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).mapVar f = .node σ fun i ↦ (ch i).mapVar f := rfl

@[simp]
theorem mapVar_id : ∀ t : RankedTree rk Z, t.mapVar id = t
  | .var _ => rfl
  | .node σ ch => by
    simp only [mapVar_node]
    congr 1
    funext i
    exact mapVar_id (ch i)

theorem mapVar_comp {W : Type*} (f : Z → Z') (g : Z' → W) :
    ∀ t : RankedTree rk Z, (t.mapVar f).mapVar g = t.mapVar (g ∘ f)
  | .var _ => rfl
  | .node σ ch => by
    simp only [mapVar_node]
    congr 1
    funext i
    exact mapVar_comp f g (ch i)

@[simp]
theorem posVar_mapVar (f : Z → Z') : ∀ t : RankedTree rk Z, (t.mapVar f).posVar = t.posVar
  | .var _ => rfl
  | .node σ ch => by
    simp only [mapVar_node, posVar_node]
    congr 1
    funext i
    rw [posVar_mapVar f (ch i)]

@[simp]
theorem varAt_mapVar (f : Z → Z') :
    ∀ (t : RankedTree rk Z) (p : Pos), (t.mapVar f).varAt p = (t.varAt p).map f
  | .var _, [] => rfl
  | .var _, _ :: _ => rfl
  | .node _ _, [] => rfl
  | .node σ ch, a :: p => by
    simp only [mapVar_node, varAt_node_cons]
    split_ifs with h
    · exact varAt_mapVar f (ch ⟨a, h⟩) p
    · rfl

@[simp]
theorem isVar_mapVar (f : Z → Z') : ∀ t : RankedTree rk Z, (t.mapVar f).isVar = t.isVar
  | .var _ => rfl
  | .node _ _ => rfl

/-- Embed a ground tree `T_Σ` into `T_Σ(Z)` via `Empty.elim`. -/
@[expose]
def ofGround (t : GroundTree rk) : RankedTree rk Z :=
  t.mapVar Empty.elim

@[simp]
theorem posVar_ofGround (t : GroundTree rk) : (t.ofGround (Z := Z)).posVar = ∅ := by
  rw [ofGround, posVar_mapVar, posVar_eq_empty_of_ground]

theorem ofGround_node (σ : Γ) (ch : Fin (rk σ) → GroundTree rk) :
    (RankedTree.node σ ch).ofGround (Z := Z) = RankedTree.node σ fun i ↦ (ch i).ofGround :=
  mapVar_node Empty.elim σ ch

/-- The finite set of variables occurring in a tree `var(t)`. -/
@[expose]
def varSet [DecidableEq Z] : RankedTree rk Z → Finset Z
  | .var z => {z}
  | .node _ ch => Finset.univ.biUnion fun i ↦ (ch i).varSet

@[simp]
theorem varSet_var [DecidableEq Z] (z : Z) :
    (RankedTree.var (rk := rk) z).varSet = {z} := rfl

@[simp]
theorem varSet_node [DecidableEq Z] (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z) :
    (RankedTree.node σ ch).varSet = Finset.univ.biUnion fun i ↦ (ch i).varSet := rfl

/-- The finite set of positions labeled by a specific variable `z`, `pos_z(t)`. -/
@[expose]
def posOfVar [DecidableEq Z] (t : RankedTree rk Z) (z : Z) : Finset Pos :=
  t.posVar.filter fun p ↦ t.varAt p = some z

theorem mem_varSet_iff_exists_varAt [DecidableEq Z] :
    ∀ (t : RankedTree rk Z) (z : Z), z ∈ t.varSet ↔ ∃ p ∈ t.posVar, t.varAt p = some z
  | .var _, _ => by
    simp [eq_comm]
  | .node σ ch, z => by
    simp only [varSet_node, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨p, hp, hvp⟩ := (mem_varSet_iff_exists_varAt (ch i) z).mp hi
      exact ⟨i.val :: p, (cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩, by
        simp [i.isLt, hvp]⟩
    · rintro ⟨p, hp, hvp⟩
      cases p with
      | nil => simp at hp
      | cons a q =>
        obtain ⟨ha, hq⟩ := (cons_mem_posVar_node_iff σ ch a q).mp hp
        simp only [varAt_node_cons, ha, ↓reduceDIte] at hvp
        exact ⟨⟨a, ha⟩, (mem_varSet_iff_exists_varAt (ch ⟨a, ha⟩) z).mpr ⟨q, hq, hvp⟩⟩

theorem posOfVar_nonempty_iff [DecidableEq Z] (t : RankedTree rk Z) (z : Z) :
    (t.posOfVar z).Nonempty ↔ z ∈ t.varSet := by
  rw [mem_varSet_iff_exists_varAt]
  simp [posOfVar, Finset.Nonempty]

theorem subtree_subst_of_varAt :
    ∀ {t : RankedTree rk Z} {θ : Z → RankedTree rk Z'} {p : Pos} {z : Z},
      t.varAt p = some z → (t.subst θ).subtree p = some (θ z)
  | .var _, _, [], _, h => by
    simp only [varAt_var_nil, Option.some.injEq] at h
    subst h
    simp
  | .var _, _, _ :: _, _, h => by simp [varAt, label] at h
  | .node _ _, _, [], _, h => by simp at h
  | .node σ ch, θ, a :: p, z, h => by
    rw [varAt_node_cons] at h
    split_ifs at h with ha
    simp [ha, subtree_subst_of_varAt h]

theorem subst_eq_substAtVars :
    ∀ (t : RankedTree rk Z) (θ : Z → RankedTree rk Z') (f : Pos → RankedTree rk Z'),
      (∀ p ∈ t.posVar, ∀ z, t.varAt p = some z → f p = θ z) →
      t.subst θ = t.substAtVars f
  | .var z, _, _, h => (h [] (by simp) z rfl).symm
  | .node σ ch, θ, f, h => by
    simp only [subst_node, substAtVars_node]
    congr 1
    funext i
    exact subst_eq_substAtVars (ch i) θ (fun p ↦ f (i.val :: p)) fun p hp z hvp ↦
      h (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩) z (by
        simp [i.isLt, hvp])

private theorem sum_biUnion_le_nat {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℕ) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤
        ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      omega
    exact hunion.trans (Nat.add_le_add_left ih _)

theorem size_subst_ge_of_mem_varSet [DecidableEq Z] :
    ∀ (t : RankedTree rk Z) (θ : Z → RankedTree rk Z'),
      (∀ z ∈ t.varSet, 1 ≤ (θ z).size) →
      (t.isVar = false → 1 + ∑ z ∈ t.varSet, (θ z).size ≤ (t.subst θ).size) ∧
      (∑ z ∈ t.varSet, (θ z).size ≤ (t.subst θ).size)
  | .var _, _, _ => by
    simp
  | .node σ ch, θ, hθ => by
    have hsum : ∑ z ∈ (RankedTree.node σ ch).varSet, (θ z).size ≤
        ∑ i : Fin (rk σ), ((ch i).subst θ).size := by
      calc ∑ z ∈ Finset.univ.biUnion (fun i : Fin (rk σ) ↦ (ch i).varSet), (θ z).size
          ≤ ∑ i : Fin (rk σ), ∑ z ∈ (ch i).varSet, (θ z).size :=
            sum_biUnion_le_nat Finset.univ (fun i ↦ (ch i).varSet) (fun z ↦ (θ z).size)
        _ ≤ ∑ i : Fin (rk σ), ((ch i).subst θ).size := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (size_subst_ge_of_mem_varSet (ch i) θ fun z hz ↦
              hθ z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩)).2
    rw [subst_node, size_node]
    exact ⟨fun _ ↦ Nat.add_le_add_left hsum 1, hsum.trans (Nat.le_add_left _ 1)⟩

/-- Pattern matching predicate: `pat.Matches t` holds when the ground tree `t` agrees with
`pat` at every symbol position. -/
@[expose]
def Matches : RankedTree rk Z → GroundTree rk → Prop
  | .var _, _ => True
  | .node _ _, .var e => Empty.elim e
  | .node σ ch, .node τ ch' =>
    ∃ h : σ = τ, ∀ i : Fin (rk σ), (ch i).Matches (ch' (h ▸ i))

@[simp]
theorem matches_var (z : Z) (t : GroundTree rk) : (RankedTree.var (rk := rk) z).Matches t :=
  trivial

instance instDecidableMatches [DecidableEq Γ] :
    ∀ (pat : RankedTree rk Z) (t : GroundTree rk), Decidable (pat.Matches t)
  | .var _, _ => isTrue trivial
  | .node _ _, .var e => Empty.elim e
  | .node σ ch, .node τ ch' =>
    if hσ : σ = τ then by
      subst hσ
      have : ∀ i : Fin (rk σ), Decidable ((ch i).Matches (ch' i)) :=
        fun i ↦ instDecidableMatches (ch i) (ch' i)
      exact decidable_of_iff (∀ i, (ch i).Matches (ch' i))
        ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
    else isFalse fun ⟨h, _⟩ ↦ hσ h

theorem matches_substAtVars :
    ∀ (pat : RankedTree rk Z) (f : Pos → GroundTree rk), pat.Matches (pat.substAtVars f)
  | .var _, _ => trivial
  | .node _ ch, f => ⟨rfl, fun i ↦ matches_substAtVars (ch i) (fun p ↦ f (i.val :: p))⟩

theorem mem_pos_of_matches_of_mem_posVar :
    ∀ {pat : RankedTree rk Z} {t : GroundTree rk} {p : Pos},
      pat.Matches t → p ∈ pat.posVar → p ∈ t.pos
  | .var _, t, [], _, _ => nil_mem_pos t
  | .var _, _, _ :: _, _, hp => by simp at hp
  | .node _ _, .var e, _, _, _ => Empty.elim e
  | .node _ _, .node _ _, [], _, hp => by simp at hp
  | .node σ ch, .node τ ch', a :: p, ⟨hσ, hch⟩, hp => by
    subst hσ
    obtain ⟨ha, hp'⟩ := (cons_mem_posVar_node_iff σ ch a p).mp hp
    exact (cons_mem_pos_node_iff σ ch' a p).mpr
      ⟨ha, mem_pos_of_matches_of_mem_posVar (hch ⟨a, ha⟩) hp'⟩

theorem substAtVars_eq_iff_matches :
    ∀ (pat : RankedTree rk Z) (f : Pos → GroundTree rk) (t : GroundTree rk),
      pat.substAtVars f = t ↔
        pat.Matches t ∧ ∀ p ∈ pat.posVar, t.subtree p = some (f p)
  | .var _, f, t => by
    simp only [substAtVars_var, Matches, true_and, posVar_var, Finset.mem_singleton,
      forall_eq, subtree_nil, Option.some.injEq, eq_comm]
  | .node _ _, _, .var e => Empty.elim e
  | .node σ ch, f, .node τ ch' => by
    constructor
    · intro h
      have hσ : σ = τ := by cases h; rfl
      subst hσ
      have hch : ∀ i, (ch i).substAtVars (fun p ↦ f (i.val :: p)) = ch' i := fun i ↦ by
        cases h; rfl
      refine ⟨⟨rfl, fun i ↦ ((substAtVars_eq_iff_matches (ch i) _ (ch' i)).mp (hch i)).1⟩, ?_⟩
      intro p hp
      cases p with
      | nil => simp at hp
      | cons a q =>
        obtain ⟨ha, hq⟩ := (cons_mem_posVar_node_iff σ ch a q).mp hp
        simp only [subtree_node_cons, ha, ↓reduceDIte]
        exact ((substAtVars_eq_iff_matches (ch ⟨a, ha⟩) _ (ch' ⟨a, ha⟩)).mp (hch ⟨a, ha⟩)).2 q hq
    · rintro ⟨⟨hσ, hm⟩, hsub⟩
      subst hσ
      simp only [substAtVars_node]
      congr 1
      funext i
      refine (substAtVars_eq_iff_matches (ch i) _ (ch' i)).mpr ⟨hm i, fun q hq ↦ ?_⟩
      have hmem := (cons_mem_posVar_node_iff σ ch i.val q).mpr ⟨i.isLt, hq⟩
      simpa [i.isLt] using hsub (i.val :: q) hmem

/-- Simultaneous position-indexed substitution at variable positions, requiring values only on
`p ∈ t.posVar` (avoiding any default inhabitant of `RankedTree rk Z'`). -/
@[expose]
def substAtVarsDep :
    (t : RankedTree rk Z) → ((p : Pos) → p ∈ t.posVar → RankedTree rk Z') → RankedTree rk Z'
  | .var _, f => f [] (Finset.mem_singleton_self [])
  | .node σ ch, f =>
    .node σ fun i ↦ (ch i).substAtVarsDep fun p hp ↦
      f (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)

@[simp]
theorem substAtVarsDep_var (z : Z)
    (f : (p : Pos) → p ∈ (RankedTree.var (rk := rk) z).posVar → RankedTree rk Z') :
    (RankedTree.var (rk := rk) z).substAtVarsDep f = f [] (Finset.mem_singleton_self []) := rfl

@[simp]
theorem substAtVarsDep_node (σ : Γ) (ch : Fin (rk σ) → RankedTree rk Z)
    (f : (p : Pos) → p ∈ (RankedTree.node σ ch).posVar → RankedTree rk Z') :
    (RankedTree.node σ ch).substAtVarsDep f =
      .node σ fun i ↦ (ch i).substAtVarsDep fun p hp ↦
        f (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩) := rfl

theorem substAtVarsDep_congr :
    ∀ {t : RankedTree rk Z} {f g : (p : Pos) → p ∈ t.posVar → RankedTree rk Z'},
      (∀ p (hp : p ∈ t.posVar), f p hp = g p hp) →
      t.substAtVarsDep f = t.substAtVarsDep g
  | .var _, _, _, h => h [] (Finset.mem_singleton_self [])
  | .node σ ch, _, _, h => by
    simp only [substAtVarsDep_node]
    congr 1
    funext i
    exact substAtVarsDep_congr fun p hp ↦
      h (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)

theorem substAtVarsDep_eq_substAtVars :
    ∀ (t : RankedTree rk Z) (f : Pos → RankedTree rk Z'),
      t.substAtVarsDep (fun p _ ↦ f p) = t.substAtVars f
  | .var _, _ => rfl
  | .node σ ch, f => by
    simp only [substAtVarsDep_node, substAtVars_node]
    congr 1
    funext i
    exact substAtVarsDep_eq_substAtVars (ch i) (fun p ↦ f (i.val :: p))

theorem subtree_substAtVarsDep_of_mem_posVar :
    ∀ {t : RankedTree rk Z} {f : (p : Pos) → p ∈ t.posVar → RankedTree rk Z'}
      {p : Pos} (hp : p ∈ t.posVar),
      (t.substAtVarsDep f).subtree p = some (f p hp)
  | .var _, _, [], _ => by simp
  | .var _, _, _ :: _, hp => by simp at hp
  | .node _ _, _, [], hp => by simp at hp
  | .node σ ch, f, a :: p, hp => by
    obtain ⟨ha, hp'⟩ := (cons_mem_posVar_node_iff σ ch a p).mp hp
    simp [ha, subtree_substAtVarsDep_of_mem_posVar hp']

theorem matches_substAtVarsDep :
    ∀ (pat : RankedTree rk Z) (f : (p : Pos) → p ∈ pat.posVar → GroundTree rk),
      pat.Matches (pat.substAtVarsDep f)
  | .var _, _ => trivial
  | .node _ ch, _ =>
    ⟨rfl, fun i ↦ matches_substAtVarsDep (ch i) _⟩

theorem substAtVarsDep_eq_iff_matches :
    ∀ (pat : RankedTree rk Z) (f : (p : Pos) → p ∈ pat.posVar → GroundTree rk)
      (t : GroundTree rk),
      pat.substAtVarsDep f = t ↔
        pat.Matches t ∧ ∀ p (hp : p ∈ pat.posVar), t.subtree p = some (f p hp)
  | .var _, f, t => by
    simp only [substAtVarsDep_var, Matches, true_and, posVar_var, Finset.mem_singleton]
    constructor
    · intro h p hp
      subst hp
      simp [h]
    · intro h
      have h0 := h [] rfl
      simp only [subtree_nil, Option.some.injEq] at h0
      exact h0.symm
  | .node _ _, _, .var e => Empty.elim e
  | .node σ ch, f, .node τ ch' => by
    constructor
    · intro h
      have hσ : σ = τ := by cases h; rfl
      subst hσ
      have hch : ∀ i,
          (ch i).substAtVarsDep
            (fun p hp ↦ f (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩))
          = ch' i := fun i ↦ by cases h; rfl
      refine ⟨⟨rfl, fun i ↦ ((substAtVarsDep_eq_iff_matches (ch i) _ (ch' i)).mp (hch i)).1⟩, ?_⟩
      intro p hp
      cases p with
      | nil => simp at hp
      | cons a q =>
        obtain ⟨ha, hq⟩ := (cons_mem_posVar_node_iff σ ch a q).mp hp
        simp only [subtree_node_cons, ha, ↓reduceDIte]
        exact ((substAtVarsDep_eq_iff_matches (ch ⟨a, ha⟩) _ (ch' ⟨a, ha⟩)).mp
          (hch ⟨a, ha⟩)).2 q hq
    · rintro ⟨⟨hσ, hm⟩, hsub⟩
      subst hσ
      simp only [substAtVarsDep_node]
      congr 1
      funext i
      refine (substAtVarsDep_eq_iff_matches (ch i) _ (ch' i)).mpr ⟨hm i, fun q hq ↦ ?_⟩
      have hmem := (cons_mem_posVar_node_iff σ ch i.val q).mpr ⟨i.isLt, hq⟩
      simpa [i.isLt] using hsub (i.val :: q) hmem

theorem height_substAtVarsDep_le :
    ∀ (pat : RankedTree rk Z) (f : (p : Pos) → p ∈ pat.posVar → RankedTree rk Z') (B : ℕ),
      (∀ p (hp : p ∈ pat.posVar), (f p hp).height ≤ B) →
      (pat.substAtVarsDep f).height ≤ pat.height + B
  | .var _, _, _, hf => by
    simpa using hf [] (Finset.mem_singleton_self [])
  | .node σ ch, f, B, hf => by
    rw [substAtVarsDep_node, height_node]
    refine Finset.sup_le fun i _ ↦ ?_
    have ih := height_substAtVarsDep_le (ch i)
      (fun p hp ↦ f (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩)) B
      (fun p hp ↦ hf (i.val :: p) ((cons_mem_posVar_node_iff σ ch i.val p).mpr ⟨i.isLt, hp⟩))
    have hlt := height_child_lt σ ch i
    omega

/-- Strict subtrees of a tree `t` (all subtrees `t|_p` for `p ∈ pos(t)`). -/
@[expose]
def subtrees [DecidableEq Γ] [DecidableEq Z] : RankedTree rk Z → Finset (RankedTree rk Z)
  | .var z => {.var z}
  | .node σ ch => insert (.node σ ch) (Finset.univ.biUnion fun i ↦ (ch i).subtrees)

theorem self_mem_subtrees [DecidableEq Γ] [DecidableEq Z] :
    ∀ t : RankedTree rk Z, t ∈ t.subtrees
  | .var _ => Finset.mem_singleton_self _
  | .node _ _ => Finset.mem_insert_self _ _

theorem child_mem_subtrees [DecidableEq Γ] [DecidableEq Z] (σ : Γ)
    (ch : Fin (rk σ) → RankedTree rk Z) (i : Fin (rk σ)) :
    ch i ∈ (RankedTree.node σ ch).subtrees :=
  Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, self_mem_subtrees _⟩)

theorem subtrees_subset_of_mem [DecidableEq Γ] [DecidableEq Z] :
    ∀ {t u : RankedTree rk Z}, u ∈ t.subtrees → u.subtrees ⊆ t.subtrees
  | .var _, u, hu => by
    simp only [subtrees, Finset.mem_singleton] at hu
    subst hu
    exact Finset.Subset.rfl
  | .node σ ch, u, hu => by
    simp only [subtrees, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu
    rcases hu with rfl | ⟨i, hi⟩
    · exact Finset.Subset.rfl
    · exact (subtrees_subset_of_mem hi).trans fun x hx ↦
        Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)

/-- Computable finite enumeration of all ground trees of height at most `h`. -/
@[expose]
def treesOfHeightLe [Fintype Γ] [DecidableEq Γ] (rk : Γ → ℕ) : ℕ → Finset (GroundTree rk)
  | 0 =>
    Finset.univ.biUnion fun σ : Γ ↦
      if h : rk σ = 0 then
        {.node σ fun i ↦ Fin.elim0 (h ▸ i)}
      else ∅
  | h + 1 =>
    treesOfHeightLe rk h ∪
      Finset.univ.biUnion fun σ : Γ ↦
        (Fintype.piFinset fun _ : Fin (rk σ) ↦ treesOfHeightLe rk h).image (.node σ)

theorem mem_treesOfHeightLe [Fintype Γ] [DecidableEq Γ] :
    ∀ (h : ℕ) (t : GroundTree rk), t ∈ treesOfHeightLe rk h ↔ t.height ≤ h
  | 0, .var e => Empty.elim e
  | 0, .node σ ch => by
    simp only [treesOfHeightLe, Finset.mem_biUnion, Finset.mem_univ, true_and, height_node,
      Nat.le_zero]
    constructor
    · rintro ⟨τ, hτ⟩
      split_ifs at hτ with h0
      · simp only [Finset.mem_singleton] at hτ
        have hστ : σ = τ := by cases hτ; rfl
        subst hστ
        exact Nat.le_zero.mp (Finset.sup_le fun i _ ↦ Fin.elim0 (h0 ▸ i))
      · simp at hτ
    · intro hsup
      have h0 : rk σ = 0 := by
        by_contra hne
        have hlt := height_child_lt σ ch ⟨0, Nat.pos_of_ne_zero hne⟩
        rw [height_node, hsup] at hlt
        omega
      refine ⟨σ, ?_⟩
      simp only [h0, ↓reduceDIte, Finset.mem_singleton]
      congr 1
      funext i
      exact Fin.elim0 (h0 ▸ i)
  | h + 1, .var e => Empty.elim e
  | h + 1, .node σ ch => by
    simp only [treesOfHeightLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_image, Fintype.mem_piFinset]
    constructor
    · rintro (hmem | ⟨τ, ch', hch', heq⟩)
      · exact ((mem_treesOfHeightLe h _).mp hmem).trans (Nat.le_succ h)
      · have hστ : τ = σ := by cases heq; rfl
        subst hστ
        have hcheq : ch' = ch := by cases heq; rfl
        subst hcheq
        rw [height_node]
        refine Finset.sup_le fun i _ ↦ ?_
        have hi := (mem_treesOfHeightLe h (ch' i)).mp (hch' i)
        omega
    · intro hle
      right
      refine ⟨σ, ch, fun i ↦ (mem_treesOfHeightLe h (ch i)).mpr ?_, rfl⟩
      have hi := height_child_lt σ ch i
      omega

/-- Computable finite enumeration of all ground trees of size at most `n`. -/
@[expose]
def treesOfSizeLe [Fintype Γ] [DecidableEq Γ] (rk : Γ → ℕ) (n : ℕ) : Finset (GroundTree rk) :=
  (treesOfHeightLe rk n).filter fun t ↦ t.size ≤ n

theorem mem_treesOfSizeLe [Fintype Γ] [DecidableEq Γ] (n : ℕ) (t : GroundTree rk) :
    t ∈ treesOfSizeLe rk n ↔ t.size ≤ n := by
  simp only [treesOfSizeLe, Finset.mem_filter, mem_treesOfHeightLe, and_iff_right_iff_imp]
  intro hle
  exact (height_lt_size t).le.trans hle

end RankedTree

/-- A tree homomorphism from `(Γ, rk₁)` to `(Δ, rk₂)` is given by assigning to each symbol
`σ ∈ Γ` of rank `k` a tree `mapSym σ ∈ T_Δ(X_k)` over formal variables `Fin (rk₁ σ)`. -/
@[ext]
structure TreeHom {Γ : Type u} {Δ : Type v} (rk₁ : Γ → ℕ) (rk₂ : Δ → ℕ) where
  /-- Image of each symbol `σ ∈ Γ` as a tree over `Fin (rk₁ σ)`. -/
  mapSym : (σ : Γ) → RankedTree rk₂ (Fin (rk₁ σ))

namespace TreeHom

variable {Γ : Type u} {Δ : Type v} {rk₁ : Γ → ℕ} {rk₂ : Δ → ℕ}

/-- The induced mapping `h : T_Γ → T_Δ` on ground trees. -/
@[expose]
def eval (h : TreeHom rk₁ rk₂) : GroundTree rk₁ → GroundTree rk₂
  | .var e => Empty.elim e
  | .node σ ch => (h.mapSym σ).subst fun i ↦ h.eval (ch i)

@[simp]
theorem eval_node (h : TreeHom rk₁ rk₂) (σ : Γ) (ch : Fin (rk₁ σ) → GroundTree rk₁) :
    h.eval (.node σ ch) = (h.mapSym σ).subst fun i ↦ h.eval (ch i) := rfl

/-- `h` is *nonerasing* if `h'(σ) ∉ X` for all `σ ∈ Γ`. -/
def IsNonerasing (h : TreeHom rk₁ rk₂) : Prop :=
  ∀ σ : Γ, (h.mapSym σ).isVar = false

theorem isNonerasing_iff (h : TreeHom rk₁ rk₂) :
    h.IsNonerasing ↔ ∀ σ : Γ, (h.mapSym σ).isVar = false := Iff.rfl

/-- `h` is *nondeleting* if `var(h'(σ)) = X_k` for all `σ ∈ Γ_k`. -/
def IsNondeleting (h : TreeHom rk₁ rk₂) : Prop :=
  ∀ (σ : Γ) (i : Fin (rk₁ σ)), i ∈ (h.mapSym σ).varSet

theorem isNondeleting_iff (h : TreeHom rk₁ rk₂) :
    h.IsNondeleting ↔ ∀ (σ : Γ) (i : Fin (rk₁ σ)), i ∈ (h.mapSym σ).varSet := Iff.rfl

/-- `h` is *input-finitary* if the preimage `h⁻¹(t)` is finite for every `t ∈ T_Δ`. -/
def IsInputFinitary (h : TreeHom rk₁ rk₂) : Prop :=
  ∀ t : GroundTree rk₂, (h.eval ⁻¹' {t}).Finite

theorem isInputFinitary_iff (h : TreeHom rk₁ rk₂) :
    h.IsInputFinitary ↔ ∀ t : GroundTree rk₂, (h.eval ⁻¹' {t}).Finite := Iff.rfl

/-- For a nonerasing and nondeleting tree homomorphism `h`, every tree satisfies
`|s| ≤ |h(s)|` (Section 2, Tree Homomorphisms). -/
theorem size_le_eval {h : TreeHom rk₁ rk₂} (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    ∀ s : GroundTree rk₁, s.size ≤ (h.eval s).size
  | .var e => Empty.elim e
  | .node σ ch => by
    rw [RankedTree.size_node, eval_node]
    have hvar : (h.mapSym σ).varSet = Finset.univ := by
      ext i
      simp [hnd σ i]
    have hge := (RankedTree.size_subst_ge_of_mem_varSet (h.mapSym σ) (fun i ↦ h.eval (ch i))
      (fun i _ ↦ RankedTree.one_le_size _)).1 (hne σ)
    rw [hvar] at hge
    have hsum : ∑ i : Fin (rk₁ σ), (ch i).size ≤ ∑ i : Fin (rk₁ σ), (h.eval (ch i)).size :=
      Finset.sum_le_sum fun i _ ↦ size_le_eval hne hnd (ch i)
    omega

/-- Computable preimage finset `{s ∈ T_Γ | |s| ≤ |t| ∧ h(s) = t}`, which coincides with
`h⁻¹(t)` whenever `h` is nonerasing and nondeleting. -/
@[expose]
def preimageFinset [Fintype Γ] [DecidableEq Γ] [DecidableEq Δ]
    (h : TreeHom rk₁ rk₂) (t : GroundTree rk₂) : Finset (GroundTree rk₁) :=
  (RankedTree.treesOfSizeLe rk₁ t.size).filter fun s ↦ h.eval s = t

theorem mem_preimageFinset [Fintype Γ] [DecidableEq Γ] [DecidableEq Δ]
    {h : TreeHom rk₁ rk₂} (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    {t : GroundTree rk₂} {s : GroundTree rk₁} :
    s ∈ h.preimageFinset t ↔ h.eval s = t := by
  simp only [preimageFinset, Finset.mem_filter, RankedTree.mem_treesOfSizeLe,
    and_iff_right_iff_imp]
  intro heq
  rw [← heq]
  exact size_le_eval hne hnd s

/-- Every nonerasing and nondeleting tree homomorphism over a finite ranked alphabet is
input-finitary (Section 2, Tree Homomorphisms). -/
theorem isInputFinitary_of_nonerasing_nondeleting [Finite Γ]
    {h : TreeHom rk₁ rk₂} (hne : h.IsNonerasing) (hnd : h.IsNondeleting) :
    h.IsInputFinitary := by
  classical
  have : Fintype Γ := Fintype.ofFinite Γ
  intro t
  refine (h.preimageFinset t).finite_toSet.subset ?_
  intro s hs
  exact (mem_preimageFinset hne hnd).mpr hs

/-- The homomorphic image `h_A(t) = ∑_{s ∈ h⁻¹(t)} A(s)` of a tree series `A : T_Γ → S`
under a tree homomorphism `h : T_Γ → T_Δ`. -/
noncomputable def homImage {S : Type w} [CommSemiring S]
    (h : TreeHom rk₁ rk₂) (A : GroundTree rk₁ → S) (t : GroundTree rk₂) : S :=
  ∑ᶠ s ∈ h.eval ⁻¹' {t}, A s

theorem homImage_eq_sum_preimageFinset {S : Type w} [CommSemiring S]
    [Fintype Γ] [DecidableEq Γ] [DecidableEq Δ]
    {h : TreeHom rk₁ rk₂} (hne : h.IsNonerasing) (hnd : h.IsNondeleting)
    (A : GroundTree rk₁ → S) (t : GroundTree rk₂) :
    homImage h A t = ∑ s ∈ h.preimageFinset t, A s := by
  unfold homImage
  have hset : (h.eval ⁻¹' {t}) = (h.preimageFinset t : Set (GroundTree rk₁)) := by
    ext s
    simp [mem_preimageFinset hne hnd]
  rw [hset, finsum_mem_coe_finset]

/-- View `h'(σ) ∈ T_Δ(X_k)` inside the common variable alphabet `T_Δ(ℕ)` via `Fin.val`. -/
@[expose]
def mapSymNat (h : TreeHom rk₁ rk₂) (σ : Γ) : RankedTree rk₂ ℕ :=
  (h.mapSym σ).mapVar Fin.val

/-- Definition (Section 4, `main.tex:817-822`): a tree homomorphism `h : T_Γ → T_Δ` is
*tetris-free* if whenever `h(s) = h(s')`, we have `pos(s) = pos(s')` and for all
`p ∈ pos(s)`, `h(s(p)) = h(s'(p))` in `T_Δ(X)`. -/
def IsTetrisFree (h : TreeHom rk₁ rk₂) : Prop :=
  ∀ s₁ s₂ : GroundTree rk₁, h.eval s₁ = h.eval s₂ →
    s₁.pos = s₂.pos ∧
      ∀ p ∈ s₁.pos, (s₁.symAt p).map h.mapSymNat = (s₂.symAt p).map h.mapSymNat

theorem isTetrisFree_iff (h : TreeHom rk₁ rk₂) :
    h.IsTetrisFree ↔
      ∀ s₁ s₂ : GroundTree rk₁, h.eval s₁ = h.eval s₂ →
        s₁.pos = s₂.pos ∧
          ∀ p ∈ s₁.pos, (s₁.symAt p).map h.mapSymNat = (s₂.symAt p).map h.mapSymNat := Iff.rfl

theorem mapSymNat_eq_imp_rk_eq {h : TreeHom rk₁ rk₂} (hnd : h.IsNondeleting)
    {σ₁ σ₂ : Γ} (heq : h.mapSymNat σ₁ = h.mapSymNat σ₂) :
    rk₁ σ₁ = rk₁ σ₂ := by
  have hvar : (h.mapSymNat σ₁).varSet = (h.mapSymNat σ₂).varSet :=
    congrArg RankedTree.varSet heq
  have hmem : ∀ (σ : Γ) (n : ℕ), n ∈ (h.mapSymNat σ).varSet ↔ n < rk₁ σ := by
    intro σ n
    rw [RankedTree.mem_varSet_iff_exists_varAt]
    simp only [mapSymNat, RankedTree.posVar_mapVar, RankedTree.varAt_mapVar]
    constructor
    · rintro ⟨p, _, hp⟩
      cases hv : (h.mapSym σ).varAt p with
      | none => simp [hv] at hp
      | some i =>
        simp only [hv, Option.map_some, Option.some.injEq] at hp
        rw [← hp]
        exact i.isLt
    · intro hlt
      obtain ⟨p, hp, hvp⟩ := (RankedTree.mem_varSet_iff_exists_varAt _ _).mp (hnd σ ⟨n, hlt⟩)
      exact ⟨p, hp, by simp [hvp]⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm : rk₁ σ₁ ∈ (h.mapSymNat σ₂).varSet := (hmem σ₂ (rk₁ σ₁)).mpr hlt
    rw [← hvar] at hm
    exact Nat.lt_irrefl _ ((hmem σ₁ (rk₁ σ₁)).mp hm)
  · have hm : rk₁ σ₂ ∈ (h.mapSymNat σ₁).varSet := (hmem σ₁ (rk₁ σ₂)).mpr hgt
    rw [hvar] at hm
    exact Nat.lt_irrefl _ ((hmem σ₂ (rk₁ σ₂)).mp hm)

theorem mapSym_eq_of_mapSymNat_eq {h : TreeHom rk₁ rk₂} {σ₁ σ₂ : Γ}
    (hrk : rk₁ σ₁ = rk₁ σ₂) (heq : h.mapSymNat σ₁ = h.mapSymNat σ₂) :
    h.mapSym σ₁ = (h.mapSym σ₂).mapVar (Fin.cast hrk.symm) := by
  have aux : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂)
      (t₁ : RankedTree rk₂ (Fin k₁)) (t₂ : RankedTree rk₂ (Fin k₂)),
      t₁.mapVar Fin.val = t₂.mapVar Fin.val → t₁ = t₂.mapVar (Fin.cast hk.symm) := by
    intro k₁ k₂ hk t₁
    induction t₁ with
    | var i₁ =>
      intro t₂ h
      cases t₂ with
      | var i₂ =>
        simp only [RankedTree.mapVar_var, RankedTree.var.injEq] at h ⊢
        exact Fin.ext h
      | node _ _ => simp at h
    | node δ ch₁ ih =>
      intro t₂ h
      cases t₂ with
      | var _ => simp at h
      | node δ' ch₂ =>
        simp only [RankedTree.mapVar_node] at h ⊢
        have hδ : δ = δ' := by injection h
        subst hδ
        have hfun : (fun i ↦ (ch₁ i).mapVar Fin.val) = fun i ↦ (ch₂ i).mapVar Fin.val := by
          injection h
        congr 1
        funext j
        exact ih j (ch₂ j) (congrFun hfun j)
  exact aux hrk (h.mapSym σ₁) (h.mapSym σ₂) heq

theorem eval_child_eq_of_tetrisFree {h : TreeHom rk₁ rk₂}
    (hnd : h.IsNondeleting) (htf : h.IsTetrisFree)
    {σ₁ σ₂ : Γ} {ch₁ : Fin (rk₁ σ₁) → GroundTree rk₁} {ch₂ : Fin (rk₁ σ₂) → GroundTree rk₁}
    (heq : h.eval (.node σ₁ ch₁) = h.eval (.node σ₂ ch₂)) :
    ∃ hrk : rk₁ σ₁ = rk₁ σ₂,
      h.mapSymNat σ₁ = h.mapSymNat σ₂ ∧
      ∀ i : Fin (rk₁ σ₁), h.eval (ch₁ i) = h.eval (ch₂ (Fin.cast hrk i)) := by
  obtain ⟨_, hlab⟩ := htf (.node σ₁ ch₁) (.node σ₂ ch₂) heq
  have hroot := hlab [] (RankedTree.nil_mem_pos _)
  simp only [RankedTree.symAt_node_nil, Option.map_some, Option.some.injEq] at hroot
  have hrk : rk₁ σ₁ = rk₁ σ₂ := mapSymNat_eq_imp_rk_eq hnd hroot
  refine ⟨hrk, hroot, fun i ↦ ?_⟩
  obtain ⟨p, _, hvp⟩ := (RankedTree.mem_varSet_iff_exists_varAt _ _).mp (hnd σ₁ i)
  have hsub₁ := RankedTree.subtree_subst_of_varAt (θ := fun j ↦ h.eval (ch₁ j)) hvp
  have hm := mapSym_eq_of_mapSymNat_eq hrk hroot
  have hvp₂ : (h.mapSym σ₂).varAt p = some (Fin.cast hrk i) := by
    have hv := congrArg (fun t : RankedTree rk₂ (Fin (rk₁ σ₁)) ↦ t.varAt p) hm
    rw [hvp, RankedTree.varAt_mapVar] at hv
    cases h2 : (h.mapSym σ₂).varAt p with
    | none => simp [h2] at hv
    | some j =>
      simp only [h2, Option.map_some, Option.some.injEq] at hv
      congr 1
      ext
      simpa using congrArg Fin.val hv.symm
  have hsub₂ := RankedTree.subtree_subst_of_varAt (θ := fun j ↦ h.eval (ch₂ j)) hvp₂
  rw [eval_node, eval_node] at heq
  rw [heq] at hsub₁
  rw [hsub₁] at hsub₂
  exact Option.some.inj hsub₂

end TreeHom

end Papers.arxiv_2309_02761
