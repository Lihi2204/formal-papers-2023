module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K., Gustavo A. Melendez Rios,
   "ST-Distributive and ST-Modular Lattices", arXiv:2312.03098 (v1),
   https://arxiv.org/abs/2312.03098. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Antichain
public import Mathlib.Order.Cover
public import Papers.arxiv_2312_03098.STDistributive

/-!
# The Lattice Family $\mathbf{M}_{n,n}$, Levels, Links, and MCCD

This module constructs the $(2n + 2)$-element bounded modular lattice family $\mathbf{M}_{n,n}$,
establishes its order/lattice structure, isomorphic copies of $\mathbf{M}_n$, small-$n$
distributivity classification, Modular Comparability Criteria for Distributivity (MCCD), and
$ST$-breaking antichain characterization for Subsection 2.4 and the first half of Subsection 2.5 of
M. R. Emamy-K. and Gustavo A. Meléndez Ríos, *"ST-distributive and ST-modular Lattices"*
(`arXiv:2312.03098v1`), under standard Lean axioms.

## Main declarations

- `Mnn`: the $(2n + 2)$-element bounded modular lattice $\mathbf{M}_{n,n}$ (`Mnn.card`,
  `Mnn.instDecidableEq`, `Mnn.instFintype`, `Mnn.instLattice`, `Mnn.instBoundedOrder`,
  `Mnn.instDecidableLE`, `Mnn.instDecidableLT`, `Mnn.instIsModularLattice`, `Mnn.covBy_iff`).
- `levelA`, `levelB`, `IsLevel`, `linkA`, `linkB`, `IsLink`, `lowerCopyMn`, `upperCopyMn`,
  `lowerCopyMnOrderIso`, `upperCopyMnOrderIso`, `lowerCopyMn_inter_upperCopyMn`,
  `mnn_not_isDistribLattice`, `mnnOneOrderIso`, `mnnTwoOrderIso`, `mnn_isDistribLattice_iff`.
- `mccd`, `mccd_of_not_isAntichain`, `antichains_not_distrib_mnn`, `IsSTBreakingAntichain`,
  `isSTBreakingAntichain_comm`, `isSTDistrib_mnn_iff_not_breaking`.

## Source correspondence

In `ST-distr_and_ST-mod_paper_v3.tex` (`arXiv:2312.03098v1`):
- Subsection 2.4: Definition 3, Example 6
  (`\label{M_n,n-ex}`, Figs. `\label{m33}`), Definition 4,
  Definition 5, and line 512.
- Subsection 2.5: Proposition 2 (`\label{mccd}`, Eqs. `\label{meet-distr}`), Proposition 3, and
  Definition ($ST$-breaking
  Antichain, line 887).
-/

@[expose] public section

namespace Papers.arxiv_2312_03098

open PaperLib

/-! ### 1. The Lattice Family $\mathbf{M}_{n,n}$ (Subsection 2.4) -/

/-- The bounded modular lattice $\mathbf{M}_{n,n}$ of $2n + 2$ elements obtained by gluing two
height-two copies of $\mathbf{M}_n$ along a shared edge. Using `0`-indexed `Fin n`, `Mnn.a i`
represents $a_{i+1}$ (`1 ≤ i + 1 ≤ n`) and `Mnn.b j` represents $b_{j+1}$ (`1 ≤ j + 1 ≤ n`), so the
lower link $a_n$ satisfies `i.val + 1 = n` and the upper link $b_1$ satisfies `j.val = 0`. -/
inductive Mnn (n : ℕ) : Type
  /-- Least element $0$ of $\mathbf{M}_{n,n}$. -/
  | bot : Mnn n
  /-- Lower-level element $a_{i+1}$ (`i : Fin n`). -/
  | a (i : Fin n) : Mnn n
  /-- Upper-level element $b_{j+1}$ (`j : Fin n`). -/
  | b (j : Fin n) : Mnn n
  /-- Greatest element $1$ of $\mathbf{M}_{n,n}$. -/
  | top : Mnn n

namespace Mnn

/-- Explicit kernel-reducible `DecidableEq` instance on `Mnn n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (Mnn n)
  | .bot, .bot => isTrue rfl
  | .bot, .a _ => isFalse (fun h ↦ nomatch h)
  | .bot, .b _ => isFalse (fun h ↦ nomatch h)
  | .bot, .top => isFalse (fun h ↦ nomatch h)
  | .a _, .bot => isFalse (fun h ↦ nomatch h)
  | .a i₁, .a i₂ =>
    match decEq i₁ i₂ with
    | isTrue h => isTrue (congr_arg Mnn.a h)
    | isFalse h => isFalse (fun heq ↦ h (Mnn.a.inj heq))
  | .a _, .b _ => isFalse (fun h ↦ nomatch h)
  | .a _, .top => isFalse (fun h ↦ nomatch h)
  | .b _, .bot => isFalse (fun h ↦ nomatch h)
  | .b _, .a _ => isFalse (fun h ↦ nomatch h)
  | .b j₁, .b j₂ =>
    match decEq j₁ j₂ with
    | isTrue h => isTrue (congr_arg Mnn.b h)
    | isFalse h => isFalse (fun heq ↦ h (Mnn.b.inj heq))
  | .b _, .top => isFalse (fun h ↦ nomatch h)
  | .top, .bot => isFalse (fun h ↦ nomatch h)
  | .top, .a _ => isFalse (fun h ↦ nomatch h)
  | .top, .b _ => isFalse (fun h ↦ nomatch h)
  | .top, .top => isTrue rfl

/-- `Mnn n` is nontrivial (`bot ≠ top`). -/
instance instNontrivial (n : ℕ) : Nontrivial (Mnn n) :=
  ⟨⟨.bot, .top, by intro h; cases h⟩⟩

/-- Canonical bijection between `Mnn n` and `(Fin n ⊕ Fin n) ⊕ Bool`. -/
def equivSum (n : ℕ) : Mnn n ≃ (Fin n ⊕ Fin n) ⊕ Bool where
  toFun
    | .bot => .inr false
    | .a i => .inl (.inl i)
    | .b j => .inl (.inr j)
    | .top => .inr true
  invFun
    | .inr false => .bot
    | .inl (.inl i) => .a i
    | .inl (.inr j) => .b j
    | .inr true => .top
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (i | j) | (_ | _) <;> rfl

/-- Computable `Fintype` instance on `Mnn n` of cardinality `2 * n + 2`. -/
instance instFintype (n : ℕ) : Fintype (Mnn n) :=
  Fintype.ofEquiv ((Fin n ⊕ Fin n) ⊕ Bool) (equivSum n).symm

/-- `Mnn n` has cardinality `2 * n + 2`. -/
@[simp, grind =] theorem card (n : ℕ) : Fintype.card (Mnn n) = 2 * n + 2 := by
  rw [Fintype.card_congr (equivSum n)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
  omega

/-- Partial-order relation on `Mnn n`, valid for all `n : ℕ`. -/
def leRel {n : ℕ} : Mnn n → Mnn n → Prop
  | .bot, _ => True
  | .a _, .bot => False
  | .a i₁, .a i₂ => i₁ = i₂
  | .a i, .b j => i.val + 1 = n ∨ j.val = 0
  | .a _, .top => True
  | .b _, .bot => False
  | .b _, .a _ => False
  | .b j₁, .b j₂ => j₁ = j₂
  | .b _, .top => True
  | .top, .bot => False
  | .top, .a _ => False
  | .top, .b _ => False
  | .top, .top => True

/-- Binary join operation on `Mnn n`, valid for all `n : ℕ`. -/
def supFun {n : ℕ} : Mnn n → Mnn n → Mnn n
  | .bot, y => y
  | .a i, .bot => .a i
  | .a i₁, .a i₂ => if i₁ = i₂ then .a i₁ else .b ⟨0, i₁.pos⟩
  | .a i, .b j => if i.val + 1 = n ∨ j.val = 0 then .b j else .top
  | .a _, .top => .top
  | .b j, .bot => .b j
  | .b j, .a i => if i.val + 1 = n ∨ j.val = 0 then .b j else .top
  | .b j₁, .b j₂ => if j₁ = j₂ then .b j₁ else .top
  | .b _, .top => .top
  | .top, _ => .top

/-- Binary meet operation on `Mnn n`, valid for all `n : ℕ`. -/
def infFun {n : ℕ} : Mnn n → Mnn n → Mnn n
  | .bot, _ => .bot
  | .a _, .bot => .bot
  | .a i₁, .a i₂ => if i₁ = i₂ then .a i₁ else .bot
  | .a i, .b j => if i.val + 1 = n ∨ j.val = 0 then .a i else .bot
  | .a i, .top => .a i
  | .b _, .bot => .bot
  | .b j, .a i => if i.val + 1 = n ∨ j.val = 0 then .a i else .bot
  | .b j₁, .b j₂ => if j₁ = j₂ then .b j₁ else .a ⟨n - 1, Nat.sub_lt j₁.pos Nat.one_pos⟩
  | .b j, .top => .b j
  | .top, y => y

@[simp] theorem supFun_le_iff {n : ℕ} (x y z : Mnn n) :
    leRel (supFun x y) z ↔ leRel x z ∧ leRel y z := by
  rcases x with _ | i₁ | j₁ | _ <;> rcases y with _ | i₂ | j₂ | _ <;>
    rcases z with _ | i₃ | j₃ | _ <;> dsimp only [supFun, leRel] <;>
    try (split_ifs with h <;> dsimp only [leRel])
  all_goals try exact ⟨fun h' ↦ ⟨trivial, h'⟩, fun h' ↦ h'.2⟩
  all_goals try exact ⟨fun h' ↦ ⟨h', trivial⟩, fun h' ↦ h'.1⟩
  all_goals try exact ⟨fun h' ↦ ⟨h', h'⟩, fun h' ↦ h'.1⟩
  all_goals try exact ⟨False.elim, fun h' ↦ h'.1⟩
  all_goals try exact ⟨False.elim, fun h' ↦ h'.2⟩
  all_goals simp only [Fin.ext_iff] at *; constructor <;> intro h'
  all_goals first | omega | exact False.elim h'

@[simp] theorem le_infFun_iff {n : ℕ} (x y z : Mnn n) :
    leRel z (infFun x y) ↔ leRel z x ∧ leRel z y := by
  rcases x with _ | i₁ | j₁ | _ <;> rcases y with _ | i₂ | j₂ | _ <;>
    rcases z with _ | i₃ | j₃ | _ <;> dsimp only [infFun, leRel] <;>
    try (split_ifs with h <;> dsimp only [leRel])
  all_goals try exact ⟨fun h' ↦ ⟨trivial, h'⟩, fun h' ↦ h'.2⟩
  all_goals try exact ⟨fun h' ↦ ⟨h', trivial⟩, fun h' ↦ h'.1⟩
  all_goals try exact ⟨fun h' ↦ ⟨h', h'⟩, fun h' ↦ h'.1⟩
  all_goals try exact ⟨False.elim, fun h' ↦ h'.1⟩
  all_goals try exact ⟨False.elim, fun h' ↦ h'.2⟩
  all_goals simp only [Fin.ext_iff] at *; constructor <;> intro h'
  all_goals first | omega | exact False.elim h'

/-- Computable `Lattice` structure on `Mnn n`. -/
instance instLattice (n : ℕ) : Lattice (Mnn n) where
  le := leRel
  sup := supFun
  inf := infFun
  le_refl x := by cases x <;> simp [leRel]
  le_trans x y z h₁ h₂ := by
    rcases x with _ | i₁ | j₁ | _ <;> rcases y with _ | i₂ | j₂ | _ <;>
      rcases z with _ | i₃ | j₃ | _ <;> simp_all [leRel]
  le_antisymm x y h₁ h₂ := by
    rcases x with _ | i₁ | j₁ | _ <;> rcases y with _ | i₂ | j₂ | _ <;> simp_all [leRel]
  le_sup_left x y := ((supFun_le_iff x y (supFun x y)).mp (by cases supFun x y <;> trivial)).1
  le_sup_right x y := ((supFun_le_iff x y (supFun x y)).mp (by cases supFun x y <;> trivial)).2
  sup_le x y z h₁ h₂ := (supFun_le_iff x y z).mpr ⟨h₁, h₂⟩
  inf_le_left x y := ((le_infFun_iff x y (infFun x y)).mp (by cases infFun x y <;> trivial)).1
  inf_le_right x y := ((le_infFun_iff x y (infFun x y)).mp (by cases infFun x y <;> trivial)).2
  le_inf x y z h₁ h₂ := (le_infFun_iff y z x).mpr ⟨h₁, h₂⟩

/-- Computable `BoundedOrder` structure on `Mnn n` with `⊥ = .bot` and `⊤ = .top`. -/
instance instBoundedOrder (n : ℕ) : BoundedOrder (Mnn n) where
  bot := .bot
  bot_le _ := by trivial
  top := .top
  le_top x := by cases x <;> trivial

/-- Computable decidability of `≤` on `Mnn n`. -/
instance instDecidableLE (n : ℕ) : DecidableRel (· ≤ · : Mnn n → Mnn n → Prop)
  | .bot, _ => isTrue trivial
  | .a _, .bot => isFalse id
  | .a i₁, .a i₂ => decEq i₁ i₂
  | .a i, .b j => inferInstanceAs (Decidable (i.val + 1 = n ∨ j.val = 0))
  | .a _, .top => isTrue trivial
  | .b _, .bot => isFalse id
  | .b _, .a _ => isFalse id
  | .b j₁, .b j₂ => decEq j₁ j₂
  | .b _, .top => isTrue trivial
  | .top, .bot => isFalse id
  | .top, .a _ => isFalse id
  | .top, .b _ => isFalse id
  | .top, .top => isTrue trivial

/-- Computable decidability of `<` on `Mnn n`. -/
instance instDecidableLT (n : ℕ) : DecidableRel (· < · : Mnn n → Mnn n → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

@[grind =] theorem bot_eq {n : ℕ} : (.bot : Mnn n) = ⊥ := rfl
@[grind =] theorem top_eq {n : ℕ} : (.top : Mnn n) = ⊤ := rfl
@[simp] theorem a_ne_bot {n : ℕ} (i : Fin n) : (.a i : Mnn n) ≠ ⊥ := fun h ↦ nomatch h
@[simp] theorem a_ne_top {n : ℕ} (i : Fin n) : (.a i : Mnn n) ≠ ⊤ := fun h ↦ nomatch h
@[simp] theorem b_ne_bot {n : ℕ} (j : Fin n) : (.b j : Mnn n) ≠ ⊥ := fun h ↦ nomatch h
@[simp] theorem b_ne_top {n : ℕ} (j : Fin n) : (.b j : Mnn n) ≠ ⊤ := fun h ↦ nomatch h
theorem a_ne_b {n : ℕ} (i j : Fin n) : (.a i : Mnn n) ≠ .b j := fun h ↦ nomatch h
theorem b_ne_a {n : ℕ} (j i : Fin n) : (.b j : Mnn n) ≠ .a i := fun h ↦ nomatch h

@[simp, grind =] theorem a_le_a {n : ℕ} {i₁ i₂ : Fin n} : (.a i₁ : Mnn n) ≤ .a i₂ ↔ i₁ = i₂ :=
  Iff.rfl

@[simp, grind =] theorem b_le_b {n : ℕ} {j₁ j₂ : Fin n} : (.b j₁ : Mnn n) ≤ .b j₂ ↔ j₁ = j₂ :=
  Iff.rfl

@[simp, grind =] theorem a_le_b {n : ℕ} {i j : Fin n} :
    (.a i : Mnn n) ≤ .b j ↔ i.val + 1 = n ∨ j.val = 0 := Iff.rfl

theorem not_b_le_a {n : ℕ} (j i : Fin n) : ¬ ((.b j : Mnn n) ≤ .a i) := id

/-- Join of two lower-level elements `.a i₁` and `.a i₂` in `Mnn n`. -/
@[grind =] theorem a_sup_a {n : ℕ} (i₁ i₂ : Fin n) :
    (.a i₁ : Mnn n) ⊔ .a i₂ = if i₁ = i₂ then .a i₁ else .b ⟨0, i₁.pos⟩ := rfl

/-- Distinct lower-level elements join to the upper link `.b ⟨0, i₁.pos⟩`. -/
@[simp, grind =] theorem a_sup_a_of_ne {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    (.a i₁ : Mnn n) ⊔ .a i₂ = .b ⟨0, i₁.pos⟩ := by simp [a_sup_a, h]

/-- Join of two upper-level elements `.b j₁` and `.b j₂` in `Mnn n`. -/
@[grind =] theorem b_sup_b {n : ℕ} (j₁ j₂ : Fin n) :
    (.b j₁ : Mnn n) ⊔ .b j₂ = if j₁ = j₂ then .b j₁ else ⊤ := rfl

/-- Distinct upper-level elements join to `⊤`. -/
@[simp, grind =] theorem b_sup_b_of_ne {n : ℕ} {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    (.b j₁ : Mnn n) ⊔ .b j₂ = ⊤ := by simp [b_sup_b, h]

/-- Join of `.a i` and `.b j` in `Mnn n`. -/
@[simp, grind =] theorem a_sup_b {n : ℕ} (i j : Fin n) :
    (.a i : Mnn n) ⊔ .b j = if i.val + 1 = n ∨ j.val = 0 then .b j else ⊤ := rfl

/-- Join of `.b j` and `.a i` in `Mnn n`. -/
@[simp, grind =] theorem b_sup_a {n : ℕ} (j i : Fin n) :
    (.b j : Mnn n) ⊔ .a i = if i.val + 1 = n ∨ j.val = 0 then .b j else ⊤ := rfl

/-- Meet of two lower-level elements `.a i₁` and `.a i₂` in `Mnn n`. -/
@[grind =] theorem a_inf_a {n : ℕ} (i₁ i₂ : Fin n) :
    (.a i₁ : Mnn n) ⊓ .a i₂ = if i₁ = i₂ then .a i₁ else ⊥ := rfl

/-- Distinct lower-level elements meet to `⊥`. -/
@[simp, grind =] theorem a_inf_a_of_ne {n : ℕ} {i₁ i₂ : Fin n} (h : i₁ ≠ i₂) :
    (.a i₁ : Mnn n) ⊓ .a i₂ = ⊥ := by simp [a_inf_a, h]

/-- Meet of two upper-level elements `.b j₁` and `.b j₂` in `Mnn n`. -/
@[grind =] theorem b_inf_b {n : ℕ} (j₁ j₂ : Fin n) :
    (.b j₁ : Mnn n) ⊓ .b j₂ =
      if j₁ = j₂ then .b j₁ else .a ⟨n - 1, Nat.sub_lt j₁.pos Nat.one_pos⟩ := rfl

/-- Distinct upper-level elements meet to the lower link `.a ⟨n - 1, _⟩`. -/
@[simp, grind =] theorem b_inf_b_of_ne {n : ℕ} {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) :
    (.b j₁ : Mnn n) ⊓ .b j₂ = .a ⟨n - 1, Nat.sub_lt j₁.pos Nat.one_pos⟩ := by
  simp [b_inf_b, h]

/-- Meet of `.a i` and `.b j` in `Mnn n`. -/
@[simp, grind =] theorem a_inf_b {n : ℕ} (i j : Fin n) :
    (.a i : Mnn n) ⊓ .b j = if i.val + 1 = n ∨ j.val = 0 then .a i else ⊥ := rfl

/-- Meet of `.b j` and `.a i` in `Mnn n`. -/
@[simp, grind =] theorem b_inf_a {n : ℕ} (j i : Fin n) :
    (.b j : Mnn n) ⊓ .a i = if i.val + 1 = n ∨ j.val = 0 then .a i else ⊥ := rfl

/-- Exact covering-relation characterization in `Mnn n` for `1 ≤ n`. -/
theorem covBy_iff {n : ℕ} (hn : 1 ≤ n) {x y : Mnn n} :
    x ⋖ y ↔
      (∃ i : Fin n, x = ⊥ ∧ y = .a i) ∨
        (∃ j : Fin n, x = .b j ∧ y = ⊤) ∨
        (∃ i j : Fin n, x = .a i ∧ y = .b j ∧ (i.val + 1 = n ∨ j.val = 0)) := by
  constructor
  · rintro ⟨hlt, hcov⟩
    rcases x with _ | i₁ | j₁ | _ <;> rcases y with _ | i₂ | j₂ | _
    · exact absurd hlt (lt_irrefl _)
    · exact Or.inl ⟨i₂, rfl, rfl⟩
    · exfalso
      let i₀ : Fin n := ⟨n - 1, by omega⟩
      exact hcov (lt_of_le_of_ne bot_le (a_ne_bot i₀).symm)
        (lt_of_le_of_ne (a_le_b.mpr (Or.inl (by simp [i₀]; omega))) (a_ne_b i₀ j₂))
    · exfalso
      let i₀ : Fin n := ⟨0, hn⟩
      exact hcov (lt_of_le_of_ne bot_le (a_ne_bot i₀).symm)
        (lt_of_le_of_ne le_top (a_ne_top i₀))
    · exact absurd hlt.le (by simp [bot_eq])
    · exact absurd (congr_arg Mnn.a (a_le_a.mp hlt.le)) hlt.ne
    · exact Or.inr (Or.inr ⟨i₁, j₂, rfl, rfl, a_le_b.mp hlt.le⟩)
    · exfalso
      let j₀ : Fin n := ⟨0, hn⟩
      exact hcov (lt_of_le_of_ne (a_le_b.mpr (Or.inr rfl)) (a_ne_b i₁ j₀))
        (lt_of_le_of_ne le_top (b_ne_top j₀))
    · exact absurd hlt.le (by simp [bot_eq])
    · exact absurd hlt.le (not_b_le_a j₁ i₂)
    · exact absurd (congr_arg Mnn.b (b_le_b.mp hlt.le)) hlt.ne
    · exact Or.inr (Or.inl ⟨j₁, rfl, rfl⟩)
    · exact absurd hlt.le (by simp [bot_eq, top_eq])
    · exact absurd hlt.le (by simp [top_eq])
    · exact absurd hlt.le (by simp [top_eq])
    · exact absurd hlt (lt_irrefl _)
  · rintro (⟨i, rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨i, j, rfl, rfl, hij⟩)
    · refine ⟨lt_of_le_of_ne bot_le (a_ne_bot i).symm, fun z hz₁ hz₂ ↦ ?_⟩
      rcases z with _ | k | k | _
      · exact hz₁.ne rfl
      · exact hz₂.ne (congr_arg Mnn.a (a_le_a.mp hz₂.le))
      · exact not_b_le_a k i hz₂.le
      · exact a_ne_top i (top_le_iff.mp hz₂.le)
    · refine ⟨lt_of_le_of_ne le_top (b_ne_top j), fun z hz₁ hz₂ ↦ ?_⟩
      rcases z with _ | k | k | _
      · exact b_ne_bot j (le_bot_iff.mp hz₁.le)
      · exact not_b_le_a j k hz₁.le
      · exact hz₁.ne (congr_arg Mnn.b (b_le_b.mp hz₁.le))
      · exact hz₂.ne rfl
    · refine ⟨lt_of_le_of_ne (a_le_b.mpr hij) (a_ne_b i j), fun z hz₁ hz₂ ↦ ?_⟩
      rcases z with _ | k | k | _
      · exact a_ne_bot i (le_bot_iff.mp hz₁.le)
      · exact hz₁.ne (congr_arg Mnn.a (a_le_a.mp hz₁.le))
      · exact hz₂.ne (congr_arg Mnn.b (b_le_b.mp hz₂.le))
      · exact b_ne_top j (top_le_iff.mp hz₂.le)

/-- Every lattice `Mnn n` is modular (`IsModularLattice (Mnn n)`). -/
instance instIsModularLattice (n : ℕ) : IsModularLattice (Mnn n) where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    change leRel (infFun (supFun x y) z) (supFun x (infFun y z))
    change leRel x z at hxz
    rcases x with _ | i | j | _ <;> rcases y with _ | k | l | _ <;>
      rcases z with _ | p | q | _ <;>
      dsimp only [supFun, infFun] <;>
      try (split_ifs <;> dsimp only [supFun, infFun])
    all_goals try split_ifs
    all_goals simp only [leRel, Fin.ext_iff] at hxz ⊢
    all_goals first
      | trivial
      | omega
      | (exfalso; simp_all [Fin.ext_iff]; omega)
      | (rcases hxz with hxz | hxz <;> simp_all [Fin.ext_iff])

end Mnn

/-! ### 2. Levels, Links, Isomorphic Copies of $\mathbf{M}_n$, and Small-$n$ Structure -/

/-- The lower level $\{a_1, \dots, a_n\}$ of `Mnn n`. -/
def levelA (n : ℕ) : Set (Mnn n) := Set.range Mnn.a

/-- Definitional equality for `levelA`. -/
theorem levelA_def (n : ℕ) : levelA n = Set.range Mnn.a := rfl

/-- Membership characterization for `levelA n`. -/
@[simp, grind =] theorem mem_levelA_iff {n : ℕ} {x : Mnn n} :
    x ∈ levelA n ↔ ∃ i : Fin n, .a i = x := Iff.rfl

/-- The upper level $\{b_1, \dots, b_n\}$ of `Mnn n`. -/
def levelB (n : ℕ) : Set (Mnn n) := Set.range Mnn.b

/-- Definitional equality for `levelB`. -/
theorem levelB_def (n : ℕ) : levelB n = Set.range Mnn.b := rfl

/-- Membership characterization for `levelB n`. -/
@[simp, grind =] theorem mem_levelB_iff {n : ℕ} {x : Mnn n} :
    x ∈ levelB n ↔ ∃ j : Fin n, .b j = x := Iff.rfl

/-- A subset `L` of `Mnn n` is a level if it equals `levelA n` or `levelB n`. -/
def IsLevel {n : ℕ} (L : Set (Mnn n)) : Prop := L = levelA n ∨ L = levelB n

/-- Definitional equality for `IsLevel`. -/
theorem isLevel_def {n : ℕ} (L : Set (Mnn n)) : IsLevel L = (L = levelA n ∨ L = levelB n) := rfl

/-- Disjunctive characterization of `IsLevel`. -/
@[simp, grind =] theorem isLevel_iff {n : ℕ} {L : Set (Mnn n)} :
    IsLevel L ↔ L = levelA n ∨ L = levelB n := Iff.rfl

/-- The lower level `levelA n` is an antichain of `Mnn n`. -/
theorem isAntichain_levelA (n : ℕ) : IsAntichain (· ≤ ·) (levelA n) := by
  rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ hne hle
  exact hne (congr_arg Mnn.a (Mnn.a_le_a.mp hle))

/-- The upper level `levelB n` is an antichain of `Mnn n`. -/
theorem isAntichain_levelB (n : ℕ) : IsAntichain (· ≤ ·) (levelB n) := by
  rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩ hne hle
  exact hne (congr_arg Mnn.b (Mnn.b_le_b.mp hle))

/-- The lower link element $a_n$ (`Mnn.a ⟨n - 1, _⟩`) of `Mnn n` for `1 ≤ n`. -/
def linkA {n : ℕ} (hn : 1 ≤ n) : Mnn n := .a ⟨n - 1, by omega⟩

/-- The upper link element $b_1$ (`Mnn.b ⟨0, hn⟩`) of `Mnn n` for `1 ≤ n`. -/
def linkB {n : ℕ} (hn : 1 ≤ n) : Mnn n := .b ⟨0, hn⟩

/-- Predicate identifying the link elements $a_n$ (`i.val + 1 = n`) and $b_1$ (`j.val = 0`) of
`Mnn n`. -/
def IsLink {n : ℕ} (x : Mnn n) : Prop :=
  (∃ i : Fin n, x = .a i ∧ i.val + 1 = n) ∨ (∃ j : Fin n, x = .b j ∧ j.val = 0)

/-- Definitional equality for `IsLink`. -/
theorem isLink_def {n : ℕ} (x : Mnn n) :
    IsLink x =
      ((∃ i : Fin n, x = .a i ∧ i.val + 1 = n) ∨ (∃ j : Fin n, x = .b j ∧ j.val = 0)) := rfl

/-- Disjunctive characterization of `IsLink`. -/
@[simp, grind =] theorem isLink_iff {n : ℕ} {x : Mnn n} :
    IsLink x ↔
      (∃ i : Fin n, x = .a i ∧ i.val + 1 = n) ∨ (∃ j : Fin n, x = .b j ∧ j.val = 0) := Iff.rfl

/-- For `1 ≤ n`, the link elements of `Mnn n` are precisely `linkA hn` and `linkB hn`. -/
theorem isLink_iff_eq_linkA_or_linkB {n : ℕ} (hn : 1 ≤ n) {x : Mnn n} :
    IsLink x ↔ x = linkA hn ∨ x = linkB hn := by
  rw [isLink_iff, linkA, linkB]
  constructor
  · rintro (⟨i, rfl, hi⟩ | ⟨j, rfl, hj⟩)
    · exact Or.inl (congr_arg Mnn.a (Fin.ext (by dsimp; omega)))
    · exact Or.inr (congr_arg Mnn.b (Fin.ext hj))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨⟨n - 1, by omega⟩, rfl, by dsimp; omega⟩
    · exact Or.inr ⟨⟨0, hn⟩, rfl, rfl⟩

/-- The non-identity elements `(Mnn n)*` partition into `levelA n` and `levelB n`. -/
theorem nonIdentityElems_mnn_eq (n : ℕ) :
    (nonIdentityElems : Set (Mnn n)) = levelA n ∪ levelB n := by
  ext x; cases x <;> simp [Mnn.bot_eq, Mnn.top_eq]

/-- `levelA n` and `levelB n` are disjoint subsets of `Mnn n`. -/
theorem disjoint_levelA_levelB (n : ℕ) : Disjoint (levelA n) (levelB n) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; cases hj

private def lowerFromModularM {n : ℕ} (hn : 1 ≤ n) : ModularM (Fin n) → Mnn n
  | .bot => ⊥
  | .atom i => .a i
  | .top => linkB hn

private theorem lowerFromModularM_le_iff {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    lowerFromModularM hn x ≤ lowerFromModularM hn y ↔ x ≤ y := by
  rcases x with _ | i | _ <;> rcases y with _ | k | _ <;>
    simp [lowerFromModularM, linkB, ModularM.le_def, Mnn.not_b_le_a]

private theorem lowerFromModularM_sup {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    lowerFromModularM hn (x ⊔ y) = lowerFromModularM hn x ⊔ lowerFromModularM hn y := by
  by_cases hxy : x ≤ y
  · rw [sup_of_le_right hxy, sup_of_le_right ((lowerFromModularM_le_iff hn x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, sup_of_le_left ((lowerFromModularM_le_iff hn y x).mpr hyx)]
    · rcases x with _ | i | _ <;> rcases y with _ | k | _
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · have hik : i ≠ k := fun h ↦ hxy (h ▸ le_rfl)
        rw [ModularM.atom_sup_atom_of_ne hik, lowerFromModularM, lowerFromModularM,
          lowerFromModularM, Mnn.a_sup_a_of_ne hik, linkB]
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy

private theorem lowerFromModularM_inf {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    lowerFromModularM hn (x ⊓ y) = lowerFromModularM hn x ⊓ lowerFromModularM hn y := by
  by_cases hxy : x ≤ y
  · rw [inf_of_le_left hxy, inf_of_le_left ((lowerFromModularM_le_iff hn x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [inf_of_le_right hyx, inf_of_le_right ((lowerFromModularM_le_iff hn y x).mpr hyx)]
    · rcases x with _ | i | _ <;> rcases y with _ | k | _
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · have hik : i ≠ k := fun h ↦ hxy (h ▸ le_rfl)
        rw [ModularM.atom_inf_atom_of_ne hik, lowerFromModularM, lowerFromModularM,
          lowerFromModularM, Mnn.a_inf_a_of_ne hik]
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy

private theorem range_lowerFromModularM {n : ℕ} (hn : 1 ≤ n) :
    Set.range (lowerFromModularM hn) = {⊥} ∪ levelA n ∪ {linkB hn} := by
  ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, mem_levelA_iff]
  constructor
  · rintro ⟨x, rfl⟩; rcases x with _ | i | _
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨i, rfl⟩), Or.inr rfl]
  · rintro ((rfl | ⟨i, rfl⟩) | rfl)
    exacts [⟨.bot, rfl⟩, ⟨.atom i, rfl⟩, ⟨.top, rfl⟩]

/-- The lower sublattice $\{0, a_1, \dots, a_n, b_1\}$ of `Mnn n` isomorphic to $\mathbf{M}_n$. -/
def lowerCopyMn {n : ℕ} (hn : 1 ≤ n) : Sublattice (Mnn n) where
  carrier := {⊥} ∪ levelA n ∪ {linkB hn}
  supClosed' := by
    rw [← range_lowerFromModularM hn]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, lowerFromModularM_sup hn x y⟩
  infClosed' := by
    rw [← range_lowerFromModularM hn]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, lowerFromModularM_inf hn x y⟩

@[simp, norm_cast] theorem coe_lowerCopyMn {n : ℕ} (hn : 1 ≤ n) :
    (lowerCopyMn hn : Set (Mnn n)) = {⊥} ∪ levelA n ∪ {linkB hn} := rfl

/-- Canonical order isomorphism identifying `lowerCopyMn hn` with `ModularM (Fin n)`. -/
def lowerCopyMnOrderIso {n : ℕ} (hn : 1 ≤ n) : lowerCopyMn hn ≃o ModularM (Fin n) :=
  OrderIso.symm
    { toFun := fun x ↦
        ⟨match x with | .bot => ⊥ | .atom i => .a i | .top => linkB hn, by
          rcases x with _ | i | _ <;> simp [lowerCopyMn, linkB]⟩
      invFun := fun y ↦
        match y.1, y.2 with
        | .bot, _ => .bot
        | .a i, _ => .atom i
        | .b _, _ => .top
        | .top, hy => by exfalso; simp [lowerCopyMn, linkB] at hy
      left_inv := fun x ↦ by rcases x with _ | i | _ <;> rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with _ | i | j | _
        · rfl
        · rfl
        · have hj : Mnn.b j = linkB hn := by
            simpa [lowerCopyMn] using hy
          exact Subtype.ext hj.symm
        · exfalso
          have hmem : (Mnn.top : Mnn n) = Mnn.bot ∨
              (∃ i : Fin n, Mnn.a i = Mnn.top) ∨ (Mnn.top : Mnn n) = linkB hn := by
            simpa [lowerCopyMn] using hy
          rcases hmem with h | ⟨i, hi⟩ | h
          · exact nomatch h
          · exact nomatch hi
          · exact nomatch h
      map_rel_iff' := fun {x y} ↦ by
        rcases x with _ | i | _ <;> rcases y with _ | k | _ <;>
          simp [linkB, ModularM.le_def, Mnn.not_b_le_a] }

private def upperFromModularM {n : ℕ} (hn : 1 ≤ n) : ModularM (Fin n) → Mnn n
  | .bot => linkA hn
  | .atom j => .b j
  | .top => ⊤

private theorem upperFromModularM_le_iff {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    upperFromModularM hn x ≤ upperFromModularM hn y ↔ x ≤ y := by
  rcases x with _ | j | _ <;> rcases y with _ | k | _ <;>
    simp [upperFromModularM, linkA, ModularM.le_def, Mnn.not_b_le_a]
  omega

private theorem upperFromModularM_sup {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    upperFromModularM hn (x ⊔ y) = upperFromModularM hn x ⊔ upperFromModularM hn y := by
  by_cases hxy : x ≤ y
  · rw [sup_of_le_right hxy, sup_of_le_right ((upperFromModularM_le_iff hn x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [sup_of_le_left hyx, sup_of_le_left ((upperFromModularM_le_iff hn y x).mpr hyx)]
    · rcases x with _ | j | _ <;> rcases y with _ | k | _
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · have hjk : j ≠ k := fun h ↦ hxy (h ▸ le_rfl)
        rw [ModularM.atom_sup_atom_of_ne hjk, upperFromModularM, upperFromModularM,
          upperFromModularM, Mnn.b_sup_b_of_ne hjk]
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy

private theorem upperFromModularM_inf {n : ℕ} (hn : 1 ≤ n) (x y : ModularM (Fin n)) :
    upperFromModularM hn (x ⊓ y) = upperFromModularM hn x ⊓ upperFromModularM hn y := by
  by_cases hxy : x ≤ y
  · rw [inf_of_le_left hxy, inf_of_le_left ((upperFromModularM_le_iff hn x y).mpr hxy)]
  · by_cases hyx : y ≤ x
    · rw [inf_of_le_right hyx, inf_of_le_right ((upperFromModularM_le_iff hn y x).mpr hyx)]
    · rcases x with _ | j | _ <;> rcases y with _ | k | _
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · have hjk : j ≠ k := fun h ↦ hxy (h ▸ le_rfl)
        rw [ModularM.atom_inf_atom_of_ne hjk, upperFromModularM, upperFromModularM,
          upperFromModularM, Mnn.b_inf_b_of_ne hjk, linkA]
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy
      · exact absurd (ModularM.le_def.mpr (Or.inl rfl)) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hyx
      · exact absurd (ModularM.le_def.mpr (Or.inr (Or.inl rfl))) hxy

private theorem range_upperFromModularM {n : ℕ} (hn : 1 ≤ n) :
    Set.range (upperFromModularM hn) = {linkA hn} ∪ levelB n ∪ {⊤} := by
  ext z; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, mem_levelB_iff]
  constructor
  · rintro ⟨x, rfl⟩; rcases x with _ | j | _
    exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨j, rfl⟩), Or.inr rfl]
  · rintro ((rfl | ⟨j, rfl⟩) | rfl)
    exacts [⟨.bot, rfl⟩, ⟨.atom j, rfl⟩, ⟨.top, rfl⟩]

/-- The upper sublattice $\{a_n, b_1, \dots, b_n, 1\}$ of `Mnn n` isomorphic to $\mathbf{M}_n$. -/
def upperCopyMn {n : ℕ} (hn : 1 ≤ n) : Sublattice (Mnn n) where
  carrier := {linkA hn} ∪ levelB n ∪ {⊤}
  supClosed' := by
    rw [← range_upperFromModularM hn]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊔ y, upperFromModularM_sup hn x y⟩
  infClosed' := by
    rw [← range_upperFromModularM hn]; rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x ⊓ y, upperFromModularM_inf hn x y⟩

@[simp, norm_cast] theorem coe_upperCopyMn {n : ℕ} (hn : 1 ≤ n) :
    (upperCopyMn hn : Set (Mnn n)) = {linkA hn} ∪ levelB n ∪ {⊤} := rfl

/-- Canonical order isomorphism identifying `upperCopyMn hn` with `ModularM (Fin n)`. -/
def upperCopyMnOrderIso {n : ℕ} (hn : 1 ≤ n) : upperCopyMn hn ≃o ModularM (Fin n) :=
  OrderIso.symm
    { toFun := fun x ↦
        ⟨match x with | .bot => linkA hn | .atom j => .b j | .top => ⊤, by
          rcases x with _ | j | _ <;> simp [upperCopyMn, linkA]⟩
      invFun := fun y ↦
        match y.1, y.2 with
        | .bot, hy => by exfalso; simp [upperCopyMn, linkA] at hy
        | .a _, _ => .bot
        | .b j, _ => .atom j
        | .top, _ => .top
      left_inv := fun x ↦ by rcases x with _ | j | _ <;> rfl
      right_inv := fun ⟨y, hy⟩ ↦ by
        rcases y with _ | i | j | _
        · exfalso
          have hmem : (Mnn.bot : Mnn n) = linkA hn ∨
              (∃ j : Fin n, Mnn.b j = Mnn.bot) ∨ (Mnn.bot : Mnn n) = Mnn.top := by
            simpa [upperCopyMn] using hy
          rcases hmem with h | ⟨j, hj⟩ | h
          · exact nomatch h
          · exact nomatch hj
          · exact nomatch h
        · have hi : Mnn.a i = linkA hn := by
            simpa [upperCopyMn] using hy
          exact Subtype.ext hi.symm
        · rfl
        · rfl
      map_rel_iff' := fun {x y} ↦ by
        rcases x with _ | j | _ <;> rcases y with _ | k | _ <;>
          simp [linkA, ModularM.le_def, Mnn.not_b_le_a]
        omega }

/-- The two copies `lowerCopyMn hn` and `upperCopyMn hn` of $\mathbf{M}_n$ in `Mnn n` intersect in
precisely the two link elements `{linkA hn, linkB hn}`. -/
theorem lowerCopyMn_inter_upperCopyMn {n : ℕ} (hn : 1 ≤ n) :
    (lowerCopyMn hn : Set (Mnn n)) ∩ (upperCopyMn hn : Set (Mnn n)) = {linkA hn, linkB hn} := by
  ext x; cases x <;> simp [linkA, linkB]

/-- Specialization of the two $\mathbf{M}_n$ copies in $\mathbf{M}_{3,3}$ (`Mnn 3`): both
`lowerCopyMn` and `upperCopyMn` are order-isomorphic to $\mathbf{M}_3$ (`ModularM (Fin 3)`). -/
def mnn3CopiesOrderIso :
    (lowerCopyMn (n := 3) (by decide) ≃o ModularM (Fin 3)) ×
      (upperCopyMn (n := 3) (by decide) ≃o ModularM (Fin 3)) :=
  (lowerCopyMnOrderIso (by decide), upperCopyMnOrderIso (by decide))

/-- Specialization of the two $\mathbf{M}_n$ copies in $\mathbf{M}_{4,4}$ (`Mnn 4`): both
`lowerCopyMn` and `upperCopyMn` are order-isomorphic to $\mathbf{M}_4$ (`ModularM (Fin 4)`). -/
def mnn4CopiesOrderIso :
    (lowerCopyMn (n := 4) (by decide) ≃o ModularM (Fin 4)) ×
      (upperCopyMn (n := 4) (by decide) ≃o ModularM (Fin 4)) :=
  (lowerCopyMnOrderIso (by decide), upperCopyMnOrderIso (by decide))

/-- For `3 ≤ n`, `Mnn n` is not distributive (`¬ IsDistribLattice (Mnn n)`). -/
theorem mnn_not_isDistribLattice {n : ℕ} (hn : 3 ≤ n) : ¬ IsDistribLattice (Mnn n) := by
  intro hdist
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have heq := hdist.inf_sup_left (.a i₀) (.a i₁) (.a i₂)
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  rw [Mnn.a_sup_a_of_ne h12, Mnn.a_inf_b, Mnn.a_inf_a_of_ne h01, Mnn.a_inf_a_of_ne h02,
    bot_sup_eq] at heq
  simp only [or_true, ↓reduceIte] at heq
  exact Mnn.a_ne_bot i₀ heq

/-- Canonical order isomorphism $\mathbf{M}_{1,1} \cong \mathbf{4}$ (`Mnn 1 ≃o Fin 4`). -/
def mnnOneOrderIso : Mnn 1 ≃o Fin 4 where
  toFun
    | .bot => 0
    | .a _ => 1
    | .b _ => 2
    | .top => 3
  invFun
    | ⟨0, _⟩ => .bot
    | ⟨1, _⟩ => .a 0
    | ⟨2, _⟩ => .b 0
    | ⟨3, _⟩ => .top
  left_inv x := by
    rcases x with _ | ⟨i, hi⟩ | ⟨j, hj⟩ | _ <;>
      first | rfl | exact congr_arg _ (Fin.ext (by omega))
  right_inv y := by rcases y with ⟨_ | _ | _ | _ | k, hk⟩ <;> first | rfl | omega
  map_rel_iff' {x y} := by
    rcases x with _ | ⟨i, hi⟩ | ⟨j, hj⟩ | _ <;> rcases y with _ | ⟨k, hk⟩ | ⟨l, hl⟩ | _
    all_goals dsimp only [Equiv.coe_fn_mk]
    all_goals simp only [Mnn.bot_eq, Mnn.top_eq, bot_le, le_top, top_le_iff, le_bot_iff,
      Mnn.a_ne_bot, Mnn.b_ne_bot, Mnn.a_ne_top, Mnn.b_ne_top,
      Mnn.a_le_a, Mnn.b_le_b, Mnn.a_le_b, Mnn.not_b_le_a, Fin.ext_iff]
    all_goals first
      | decide
      | (constructor <;> intro _ <;> omega)

/-- Canonical order isomorphism $\mathbf{M}_{2,2} \cong \mathbf{2} \times \mathbf{3}$
(`Mnn 2 ≃o Fin 2 × Fin 3`). -/
def mnnTwoOrderIso : Mnn 2 ≃o Fin 2 × Fin 3 where
  toFun
    | .bot => (0, 0)
    | .a ⟨0, _⟩ => (1, 0)
    | .a ⟨_ + 1, _⟩ => (0, 1)
    | .b ⟨0, _⟩ => (1, 1)
    | .b ⟨_ + 1, _⟩ => (0, 2)
    | .top => (1, 2)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => .bot
    | (⟨_ + 1, _⟩, ⟨0, _⟩) => .a 0
    | (⟨0, _⟩, ⟨1, _⟩) => .a 1
    | (⟨_ + 1, _⟩, ⟨1, _⟩) => .b 0
    | (⟨0, _⟩, ⟨_ + 2, _⟩) => .b 1
    | (⟨_ + 1, _⟩, ⟨_ + 2, _⟩) => .top
  left_inv x := by
    rcases x with _ | ⟨_ | _ | i, hi⟩ | ⟨_ | _ | j, hj⟩ | _ <;> first | rfl | omega
  right_inv y := by
    rcases y with ⟨⟨_ | _ | u, hu⟩, ⟨_ | _ | _ | v, hv⟩⟩ <;>
      first | rfl | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  map_rel_iff' {x y} := by
    rcases x with _ | ⟨_ | _ | i, hi⟩ | ⟨_ | _ | j, hj⟩ | _ <;>
      rcases y with _ | ⟨_ | _ | k, hk⟩ | ⟨_ | _ | l, hl⟩ | _
    all_goals try omega
    all_goals simp only [Mnn.bot_eq, Mnn.top_eq]
    all_goals change (_ ≤ _ ∧ _ ≤ _) ↔ _
    all_goals simp only [Fin.le_iff_val_le_val, Mnn.a_le_a, Mnn.b_le_b, Mnn.a_le_b,
      Mnn.not_b_le_a, Fin.ext_iff]
    all_goals simp

/-- `Mnn n` is distributive if and only if `n ≤ 2`. -/
theorem mnn_isDistribLattice_iff {n : ℕ} : IsDistribLattice (Mnn n) ↔ n ≤ 2 := by
  constructor
  · intro h; by_contra! hgt; exact mnn_not_isDistribLattice hgt h
  · intro hn
    rcases n with _ | _ | _ | n
    · refine isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ ?_
      rcases x with _ | ⟨_, hi⟩ | ⟨_, hj⟩ | _ <;> rcases y with _ | ⟨_, hk⟩ | ⟨_, hl⟩ | _ <;>
        rcases z with _ | ⟨_, hp⟩ | ⟨_, hq⟩ | _ <;> first | decide | omega
    · refine isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ mnnOneOrderIso.injective ?_
      simp only [map_inf, map_sup]; exact inf_sup_left _ _ _
    · refine isDistribLattice_iff_inf_sup_left.mpr fun x y z ↦ mnnTwoOrderIso.injective ?_
      simp only [map_inf, map_sup]; exact inf_sup_left _ _ _
    · omega

/-! ### 3. MCCD, Non-Distributive Antichains, and $ST$-Breaking Antichains (Subsection 2.5) -/

private theorem mccd_inf_sup {L : Type*} [Lattice L] [IsModularLattice L] {a b c : L}
    (h : (a ≤ b ∨ b ≤ a) ∨ (a ≤ c ∨ c ≤ a) ∨ (b ≤ c ∨ c ≤ b)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  rcases h with (hab | hba) | (hac | hca) | hbc
  · rw [inf_eq_left.mpr (hab.trans le_sup_left), inf_eq_left.mpr hab,
      sup_eq_left.mpr inf_le_left]
  · rw [inf_comm a (b ⊔ c), sup_inf_assoc_of_le c hba, inf_eq_right.mpr hba, inf_comm c a]
  · rw [inf_eq_left.mpr (hac.trans le_sup_right), inf_eq_left.mpr hac,
      sup_eq_right.mpr inf_le_left]
  · rw [sup_comm b c, inf_comm a (c ⊔ b), sup_inf_assoc_of_le b hca, inf_eq_right.mpr hca,
      inf_comm b a, sup_comm]
  · exact (inf_sup_and_sup_inf_of_le_or_ge hbc).1

/-- Modular Comparability Criteria for Distributivity (MCCD): in any modular lattice `L`, if any
two of `a, b, c : L` are comparable, then both meet-over-join and join-over-meet hold for
`(a, b, c)`. -/
theorem mccd {L : Type*} [Lattice L] [IsModularLattice L] {a b c : L}
    (h : (a ≤ b ∨ b ≤ a) ∨ (a ≤ c ∨ c ≤ a) ∨ (b ≤ c ∨ c ≤ b)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  refine ⟨mccd_inf_sup h, ?_⟩
  have hdual : ((OrderDual.toDual a ≤ OrderDual.toDual b ∨
      OrderDual.toDual b ≤ OrderDual.toDual a) ∨
      (OrderDual.toDual a ≤ OrderDual.toDual c ∨ OrderDual.toDual c ≤ OrderDual.toDual a) ∨
      (OrderDual.toDual b ≤ OrderDual.toDual c ∨ OrderDual.toDual c ≤ OrderDual.toDual b)) := by
    rcases h with (h1 | h1) | (h2 | h2) | (h3 | h3)
    exacts [Or.inl (Or.inr h1), Or.inl (Or.inl h1), Or.inr (Or.inl (Or.inr h2)),
      Or.inr (Or.inl (Or.inl h2)), Or.inr (Or.inr (Or.inr h3)), Or.inr (Or.inr (Or.inl h3))]
  exact congr_arg OrderDual.ofDual (mccd_inf_sup (L := Lᵒᵈ) hdual)

/-- Antithetic form of MCCD: if `{a, b, c}` is not an antichain in a modular lattice `L`, then
both distributive equations hold for `(a, b, c)`. -/
theorem mccd_of_not_isAntichain {L : Type*} [Lattice L] [IsModularLattice L] {a b c : L}
    (h : ¬ IsAntichain (· ≤ ·) ({a, b, c} : Set L)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) ∧ a ⊔ (b ⊓ c) = (a ⊔ b) ⊓ (a ⊔ c) := by
  refine mccd ?_
  by_contra! hinc
  refine h fun u hu v hv huv hle ↦ ?_
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first | exact huv rfl | exact hinc.1.1 hle | exact hinc.1.2 hle |
    exact hinc.2.1.1 hle | exact hinc.2.1.2 hle | exact hinc.2.2.1 hle | exact hinc.2.2.2 hle

/-- In `Mnn n`, if `{x, y, z}` is a three-element antichain, then
`x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem antichain_triple_inf_sup_ne {n : ℕ} {x y z : Mnn n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hanti : IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n))) :
    x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  have hx : x ∈ ({x, y, z} : Set (Mnn n)) := Or.inl rfl
  have hy : y ∈ ({x, y, z} : Set (Mnn n)) := Or.inr (Or.inl rfl)
  have hz : z ∈ ({x, y, z} : Set (Mnn n)) := Or.inr (Or.inr rfl)
  have hnxy : ¬ x ≤ y := hanti hx hy hxy
  have hnyx : ¬ y ≤ x := hanti hy hx hxy.symm
  have hnxz : ¬ x ≤ z := hanti hx hz hxz
  have hnzx : ¬ z ≤ x := hanti hz hx hxz.symm
  have hnyz : ¬ y ≤ z := hanti hy hz hyz
  have hnzy : ¬ z ≤ y := hanti hz hy hyz.symm
  rcases x with _ | i | j | _
  · exact absurd bot_le hnxy
  · rcases y with _ | i₁ | j₁ | _
    · exact absurd bot_le hnyx
    · have hii₁ : i ≠ i₁ := fun h ↦ hxy (congr_arg Mnn.a h)
      rcases z with _ | i₂ | j₂ | _
      · exact absurd bot_le hnzx
      · have hii₂ : i ≠ i₂ := fun h ↦ hxz (congr_arg Mnn.a h)
        have hi₁i₂ : i₁ ≠ i₂ := fun h ↦ hyz (congr_arg Mnn.a h)
        rw [Mnn.a_sup_a_of_ne hi₁i₂, Mnn.a_inf_b,
          Mnn.a_inf_a_of_ne hii₁, Mnn.a_inf_a_of_ne hii₂, bot_sup_eq]
        simp only [or_true, ↓reduceIte]
        exact Mnn.a_ne_bot i
      · rw [Mnn.a_sup_b, Mnn.a_inf_a_of_ne hii₁, Mnn.a_inf_b]
        simp only [Mnn.a_le_b.not.mp hnyz, Mnn.a_le_b.not.mp hnxz, ↓reduceIte, inf_top_eq,
          bot_sup_eq]
        exact Mnn.a_ne_bot i
      · exact absurd le_top hnxz
    · rcases z with _ | i₂ | j₂ | _
      · exact absurd bot_le hnzx
      · have hii₂ : i ≠ i₂ := fun h ↦ hxz (congr_arg Mnn.a h)
        rw [Mnn.b_sup_a, Mnn.a_inf_b, Mnn.a_inf_a_of_ne hii₂]
        simp only [Mnn.a_le_b.not.mp hnzy, Mnn.a_le_b.not.mp hnxy, ↓reduceIte, inf_top_eq,
          bot_sup_eq]
        exact Mnn.a_ne_bot i
      · have hj₁j₂ : j₁ ≠ j₂ := fun h ↦ hyz (congr_arg Mnn.b h)
        rw [Mnn.b_sup_b_of_ne hj₁j₂, inf_top_eq, Mnn.a_inf_b, Mnn.a_inf_b]
        simp only [Mnn.a_le_b.not.mp hnxy, Mnn.a_le_b.not.mp hnxz, ↓reduceIte, bot_sup_eq]
        exact Mnn.a_ne_bot i
      · exact absurd le_top hnxz
    · exact absurd le_top hnxy
  · rcases y with _ | i₁ | j₁ | _
    · exact absurd bot_le hnyx
    · rcases z with _ | i₂ | j₂ | _
      · exact absurd bot_le hnzx
      · have hi₁i₂ : i₁ ≠ i₂ := fun h ↦ hyz (congr_arg Mnn.a h)
        have hj0 : j ≠ ⟨0, i₁.pos⟩ := fun h ↦ hnyx (Mnn.a_le_b.mpr (Or.inr (by simp [h])))
        rw [Mnn.a_sup_a_of_ne hi₁i₂, Mnn.b_inf_b_of_ne hj0, Mnn.b_inf_a, Mnn.b_inf_a]
        simp only [Mnn.a_le_b.not.mp hnyx, Mnn.a_le_b.not.mp hnzx, ↓reduceIte, bot_sup_eq]
        exact Mnn.a_ne_bot _
      · have hjj₂ : j ≠ j₂ := fun h ↦ hxz (congr_arg Mnn.b h)
        rw [Mnn.a_sup_b, Mnn.b_inf_a, Mnn.b_inf_b_of_ne hjj₂]
        simp only [Mnn.a_le_b.not.mp hnyz, Mnn.a_le_b.not.mp hnyx, ↓reduceIte, inf_top_eq,
          bot_sup_eq]
        exact Mnn.b_ne_a j _
      · exact absurd le_top hnxz
    · have hjj₁ : j ≠ j₁ := fun h ↦ hxy (congr_arg Mnn.b h)
      rcases z with _ | i₂ | j₂ | _
      · exact absurd bot_le hnzx
      · rw [Mnn.b_sup_a, Mnn.b_inf_b_of_ne hjj₁, Mnn.b_inf_a]
        simp only [Mnn.a_le_b.not.mp hnzy, Mnn.a_le_b.not.mp hnzx, ↓reduceIte, inf_top_eq,
          sup_bot_eq]
        exact Mnn.b_ne_a j _
      · have hjj₂ : j ≠ j₂ := fun h ↦ hxz (congr_arg Mnn.b h)
        have hj₁j₂ : j₁ ≠ j₂ := fun h ↦ hyz (congr_arg Mnn.b h)
        rw [Mnn.b_sup_b_of_ne hj₁j₂, inf_top_eq, Mnn.b_inf_b_of_ne hjj₁,
          Mnn.b_inf_b_of_ne hjj₂, sup_idem]
        exact Mnn.b_ne_a j _
      · exact absurd le_top hnxz
    · exact absurd le_top hnxy
  · exact absurd le_top hnyx

/-- In `Mnn n`, no three-element antichain `{x, y, z}` distributes in any permutation:
all three meet-over-join equations fail simultaneously. -/
theorem antichains_not_distrib_mnn {n : ℕ} {x y z : Mnn n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hanti : IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n))) :
    x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) ∧
      y ⊓ (x ⊔ z) ≠ (y ⊓ x) ⊔ (y ⊓ z) ∧
      z ⊓ (x ⊔ y) ≠ (z ⊓ x) ⊔ (z ⊓ y) := by
  have hyxz : ({y, x, z} : Set (Mnn n)) = {x, y, z} := by ext; simp [or_left_comm]
  have hzxy : ({z, x, y} : Set (Mnn n)) = {x, y, z} := by ext; simp [or_comm, or_left_comm]
  exact ⟨antichain_triple_inf_sup_ne hxy hxz hyz hanti,
    antichain_triple_inf_sup_ne hxy.symm hyz hxz (hyxz ▸ hanti),
    antichain_triple_inf_sup_ne hxz.symm hyz.symm hxy (hzxy ▸ hanti)⟩

/-- An $ST$-breaking antichain for `S, T ⊆ (Mnn n)*` is an ordered triple `(x, y, z)` of
pairwise distinct elements of `nonIdentityElems` forming an antichain with `x ∈ S` and
`y, z ∈ T`. -/
def IsSTBreakingAntichain {n : ℕ} (S T : Set (Mnn n)) (x y z : Mnn n) : Prop :=
  x ∈ nonIdentityElems ∧ y ∈ nonIdentityElems ∧ z ∈ nonIdentityElems ∧
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n)) ∧
    x ∈ S ∧ y ∈ T ∧ z ∈ T

/-- Definitional equality for `IsSTBreakingAntichain`. -/
theorem isSTBreakingAntichain_def {n : ℕ} (S T : Set (Mnn n)) (x y z : Mnn n) :
    IsSTBreakingAntichain S T x y z =
      (x ∈ nonIdentityElems ∧ y ∈ nonIdentityElems ∧ z ∈ nonIdentityElems ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n)) ∧
        x ∈ S ∧ y ∈ T ∧ z ∈ T) := rfl

/-- Conjunctive characterization of `IsSTBreakingAntichain`. -/
@[simp, grind =] theorem isSTBreakingAntichain_iff {n : ℕ} {S T : Set (Mnn n)}
    {x y z : Mnn n} :
    IsSTBreakingAntichain S T x y z ↔
      x ∈ nonIdentityElems ∧ y ∈ nonIdentityElems ∧ z ∈ nonIdentityElems ∧
        x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsAntichain (· ≤ ·) ({x, y, z} : Set (Mnn n)) ∧
        x ∈ S ∧ y ∈ T ∧ z ∈ T := Iff.rfl

/-- Symmetry of an $ST$-breaking antichain in its second and third coordinates. -/
theorem isSTBreakingAntichain_comm {n : ℕ} {S T : Set (Mnn n)} {x y z : Mnn n} :
    IsSTBreakingAntichain S T x y z ↔ IsSTBreakingAntichain S T x z y := by
  have hset : ({x, y, z} : Set (Mnn n)) = {x, z, y} := by ext; simp [or_comm]
  simp only [isSTBreakingAntichain_iff, hset]
  exact ⟨fun ⟨hx, hy, hz, hxy, hxz, hyz, ha, hxs, hyt, hzt⟩ ↦
      ⟨hx, hz, hy, hxz, hxy, hyz.symm, ha, hxs, hzt, hyt⟩,
    fun ⟨hx, hz, hy, hxz, hxy, hzy, ha, hxs, hzt, hyt⟩ ↦
      ⟨hx, hy, hz, hxy, hxz, hzy.symm, ha, hxs, hyt, hzt⟩⟩

/-- For `S, T ⊆ nonIdentityElems` on `Mnn n`, `Mnn n` is $ST$-distributive if and only if there is
no $ST$-breaking antichain `(x, y, z)`. -/
theorem isSTDistrib_mnn_iff_not_breaking {n : ℕ} {S T : Set (Mnn n)}
    (hS : S ⊆ nonIdentityElems) (hT : T ⊆ nonIdentityElems) :
    IsSTDistrib S T ↔ ¬ ∃ x y z : Mnn n, IsSTBreakingAntichain S T x y z := by
  constructor
  · rintro hdist ⟨x, y, z, _, _, _, hxy, hxz, hyz, hanti, hxS, hyT, hzT⟩
    exact antichain_triple_inf_sup_ne hxy hxz hyz hanti (hdist.1 x hxS y hyT z hzT)
  · intro hno
    suffices hpair : ∀ s ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
        s ⊓ (t₁ ⊔ t₂) = (s ⊓ t₁) ⊔ (s ⊓ t₂) ∧ s ⊔ (t₁ ⊓ t₂) = (s ⊔ t₁) ⊓ (s ⊔ t₂) by
      exact ⟨fun s hs t₁ ht₁ t₂ ht₂ ↦ (hpair s hs t₁ ht₁ t₂ ht₂).1,
        fun s hs t₁ ht₁ t₂ ht₂ ↦ (hpair s hs t₁ ht₁ t₂ ht₂).2⟩
    intro s hs t₁ ht₁ t₂ ht₂
    by_cases h1 : s = t₁
    · exact mccd (Or.inl (Or.inl h1.le))
    · by_cases h2 : s = t₂
      · exact mccd (Or.inr (Or.inl (Or.inl h2.le)))
      · by_cases h12 : t₁ = t₂
        · exact mccd (Or.inr (Or.inr (Or.inl h12.le)))
        · by_cases hanti : IsAntichain (· ≤ ·) ({s, t₁, t₂} : Set (Mnn n))
          · exact False.elim (hno ⟨s, t₁, t₂, hS hs, hT ht₁, hT ht₂, h1, h2, h12, hanti,
              hs, ht₁, ht₂⟩)
          · exact mccd_of_not_isAntichain hanti

end Papers.arxiv_2312_03098
