module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic with
   unsharp implication and negation", arXiv:2301.02205, https://arxiv.org/abs/2301.02205.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.ModularLattice
public import Papers.arxiv_2301_02205.Defs

/-!
# Finite Hasse-Diagram Carriers for Examples (Figures 1–4)

This module defines the four finite meet-semilattice and lattice models (`Fig1`, `Fig2`, `Fig3`,
and `Fig4`) depicted in Figures 1–4 of Ivan Chajda and Helmut Länger, *The logic with unsharp
implication and negation* (`arXiv:2301.02205v1`), together with their order-isomorphism witnesses
to canonical `PaperLib` modular height-2 lattices and a computable `Finset`-based evaluation
bridge for `setInf`, `unsharpNeg`, `setUnsharpNeg`, `unsharpImp`, and `setUnsharpImp`.

## Main declarations

- Computable `Finset` evaluation bridge:
  - `Papers.arxiv_2301_02205.finSetInf`,
  - `Papers.arxiv_2301_02205.finUnsharpNeg`,
  - `Papers.arxiv_2301_02205.finSetUnsharpNeg`,
  - `Papers.arxiv_2301_02205.finUnsharpImp`,
  - `Papers.arxiv_2301_02205.finSetUnsharpImp`,
  - `Papers.arxiv_2301_02205.isCofinalFor_coe_iff`,
  - `Papers.arxiv_2301_02205.cofinalEquiv_coe_iff`,
  - `Papers.arxiv_2301_02205.setStrongLe_coe_iff`.
- Figure 1 (`main.tex:151-176`): `Papers.arxiv_2301_02205.Fig1` (4-element meet-semilattice) and
  `Papers.arxiv_2301_02205.maxElements_fig1`.
- Figure 2 (`main.tex:187-235`): `Papers.arxiv_2301_02205.Fig2` and
  `Papers.arxiv_2301_02205.fig2OrderIso` (`Fig2 ≃o Bool × ModularM (Fin 3)`).
- Figure 3 (`main.tex:264-303`): `Papers.arxiv_2301_02205.Fig3` and
  `Papers.arxiv_2301_02205.fig3_hasse_relations`.
- Figure 4 (`main.tex:441-478`): `Papers.arxiv_2301_02205.Fig4`,
  `Papers.arxiv_2301_02205.fig4LowerOrderIso`, and
  `Papers.arxiv_2301_02205.fig4UpperOrderIso`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 151–176 (Figure 1),
  187–235 (Figure 2), 264–303 (Figure 3), and 441–478 (Figure 4).

## Formalization Notes

None in the carrier definitions; see `README.md#formalization-notes` for discrepancies in
the paper's downstream examples and tables.
-/

@[expose] public section

namespace Papers.arxiv_2301_02205

open PaperLib

/-! ### Internal Finite-Carrier Evaluation Bridge -/

section FiniteHelpers

/-- Computable `Finset` image realization of `setInf` on types with `[DecidableEq S]`. -/
def finSetInf {S : Type*} [SemilatticeInf S] [DecidableEq S]
    (A B : Finset S) : Finset S :=
  (A ×ˢ B).image fun p ↦ p.1 ⊓ p.2

/-- Coercion of `finSetInf A B` to `Set S` equals `setInf A B`. -/
lemma coe_finSetInf {S : Type*} [SemilatticeInf S] [DecidableEq S] (A B : Finset S) :
    (finSetInf A B : Set S) = setInf (A : Set S) (B : Set S) := by
  ext z
  simp only [finSetInf, Finset.mem_coe, Finset.mem_image, Finset.mem_product, Prod.exists,
    mem_setInf_iff]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Computable `Finset` realization of `unsharpNeg a` on finite meet-semilattices. -/
def finUnsharpNeg {S : Type*} [SemilatticeInf S] [OrderBot S] [Fintype S]
    [DecidableEq S] [DecidableLE S] (a : S) : Finset S :=
  Finset.univ.filter fun x ↦ a ⊓ x = ⊥ ∧ ∀ y : S, a ⊓ y = ⊥ → x ≤ y → y = x

/-- Coercion of `finUnsharpNeg a` to `Set S` equals `unsharpNeg a`. -/
lemma coe_finUnsharpNeg {S : Type*} [SemilatticeInf S] [OrderBot S] [Fintype S]
    [DecidableEq S] [DecidableLE S] (a : S) :
    (finUnsharpNeg a : Set S) = unsharpNeg a := by
  ext x
  simp only [finUnsharpNeg, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_unsharpNeg_iff]

/-- Computable `Finset` realization of `setUnsharpNeg A` on finite meet-semilattices. -/
def finSetUnsharpNeg {S : Type*} [SemilatticeInf S] [OrderBot S] [Fintype S]
    [DecidableEq S] [DecidableLE S] (A : Finset S) : Finset S :=
  Finset.univ.filter fun x ↦
    finSetInf A {x} = {⊥} ∧ ∀ y : S, finSetInf A {y} = {⊥} → x ≤ y → y = x

/-- Coercion of `finSetUnsharpNeg A` to `Set S` equals `setUnsharpNeg A`. -/
lemma coe_finSetUnsharpNeg {S : Type*} [SemilatticeInf S] [OrderBot S] [Fintype S]
    [DecidableEq S] [DecidableLE S] (A : Finset S) :
    (finSetUnsharpNeg A : Set S) = setUnsharpNeg (A : Set S) := by
  ext x
  simp only [finSetUnsharpNeg, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_setUnsharpNeg_iff, ← Finset.coe_inj (s₁ := finSetInf _ _), coe_finSetInf,
    Finset.coe_singleton]

/-- Computable `Finset` realization of `unsharpImp a b` on finite meet-semilattices. -/
def finUnsharpImp {S : Type*} [SemilatticeInf S] [Fintype S] [DecidableEq S]
    [DecidableLE S] (a b : S) : Finset S :=
  Finset.univ.filter fun x ↦ a ⊓ x ≤ b ∧ ∀ y : S, a ⊓ y ≤ b → x ≤ y → y = x

/-- Coercion of `finUnsharpImp a b` to `Set S` equals `unsharpImp a b`. -/
lemma coe_finUnsharpImp {S : Type*} [SemilatticeInf S] [Fintype S] [DecidableEq S]
    [DecidableLE S] (a b : S) :
    (finUnsharpImp a b : Set S) = unsharpImp a b := by
  ext x
  simp only [finUnsharpImp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_unsharpImp_iff]

/-- Computable `Finset` realization of `setUnsharpImp A B` on finite meet-semilattices. -/
def finSetUnsharpImp {S : Type*} [SemilatticeInf S] [Fintype S] [DecidableEq S]
    [DecidableLE S] (A B : Finset S) : Finset S :=
  Finset.univ.filter fun x ↦
    (∀ a ∈ A, ∀ b ∈ B, a ⊓ x ≤ b) ∧
      ∀ y : S, (∀ a ∈ A, ∀ b ∈ B, a ⊓ y ≤ b) → x ≤ y → y = x

private lemma setStrongLe_setInf_coe_iff {S : Type*} [SemilatticeInf S]
    (A B : Finset S) (x : S) :
    Order.SetStrongLe (setInf (A : Set S) {x}) (B : Set S) ↔
      ∀ a ∈ A, ∀ b ∈ B, a ⊓ x ≤ b := by
  rw [Order.setStrongLe_def]
  constructor
  · intro h a ha b hb
    exact h (mem_setInf_singleton_right.mpr ⟨a, ha, rfl⟩) hb
  · intro h w hw b hb
    rcases mem_setInf_singleton_right.mp hw with ⟨a, ha, rfl⟩
    exact h a ha b hb

/-- Coercion of `finSetUnsharpImp A B` to `Set S` equals `setUnsharpImp A B`. -/
lemma coe_finSetUnsharpImp {S : Type*} [SemilatticeInf S] [Fintype S] [DecidableEq S]
    [DecidableLE S] (A B : Finset S) :
    (finSetUnsharpImp A B : Set S) = setUnsharpImp (A : Set S) (B : Set S) := by
  ext x
  simp only [finSetUnsharpImp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_setUnsharpImp_iff, setStrongLe_setInf_coe_iff]

/-- Equivalence between `IsCofinalFor` on coerced `Finset`s and bounded quantification. -/
lemma isCofinalFor_coe_iff {P : Type*} [Preorder P] (A B : Finset P) :
    IsCofinalFor (A : Set P) (B : Set P) ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := by
  simp only [IsCofinalFor, Finset.mem_coe]

/-- Equivalence between `Order.CofinalEquiv` on coerced `Finset`s and bounded quantification. -/
lemma cofinalEquiv_coe_iff {P : Type*} [Preorder P] (A B : Finset P) :
    Order.CofinalEquiv (A : Set P) (B : Set P) ↔
      (∀ a ∈ A, ∃ b ∈ B, a ≤ b) ∧ (∀ b ∈ B, ∃ a ∈ A, b ≤ a) := by
  rw [Order.cofinalEquiv_def, isCofinalFor_coe_iff, isCofinalFor_coe_iff]

/-- Equivalence between `Order.SetStrongLe` on coerced `Finset`s and bounded quantification. -/
lemma setStrongLe_coe_iff {P : Type*} [Preorder P] (A B : Finset P) :
    Order.SetStrongLe (A : Set P) (B : Set P) ↔ ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
  simp only [Order.setStrongLe_def, Finset.mem_coe]

end FiniteHelpers

/-! ### Figure 1: Four-Element Meet-Semilattice -/

section Fig1

/-- Four-element meet-semilattice with bottom element `zero` and three pairwise incomparable
maximal elements `a`, `b`, `c`. -/
inductive Fig1 : Type
  | zero
  | a
  | b
  | c

/-- Computable decidable equality on `Fig1`. -/
instance instDecidableEqFig1 : DecidableEq Fig1
  | .zero, .zero => isTrue rfl
  | .zero, .a => isFalse (fun h ↦ nomatch h)
  | .zero, .b => isFalse (fun h ↦ nomatch h)
  | .zero, .c => isFalse (fun h ↦ nomatch h)
  | .a, .zero => isFalse (fun h ↦ nomatch h)
  | .a, .a => isTrue rfl
  | .a, .b => isFalse (fun h ↦ nomatch h)
  | .a, .c => isFalse (fun h ↦ nomatch h)
  | .b, .zero => isFalse (fun h ↦ nomatch h)
  | .b, .a => isFalse (fun h ↦ nomatch h)
  | .b, .b => isTrue rfl
  | .b, .c => isFalse (fun h ↦ nomatch h)
  | .c, .zero => isFalse (fun h ↦ nomatch h)
  | .c, .a => isFalse (fun h ↦ nomatch h)
  | .c, .b => isFalse (fun h ↦ nomatch h)
  | .c, .c => isTrue rfl

/-- Enumeration of all four elements of `Fig1`. -/
instance instFintypeFig1 : Fintype Fig1 where
  elems := {.zero, .a, .b, .c}
  complete x := by cases x <;> decide

/-- `Fig1` has cardinality `4`. -/
theorem card_fig1 : Fintype.card Fig1 = 4 := rfl

/-- Boolean order test on `Fig1`. -/
def fig1LeBool : Fig1 → Fig1 → Bool
  | .zero, _ => true
  | .a, .a | .b, .b | .c, .c => true
  | _, _ => false

/-- Meet operation on `Fig1`. -/
def fig1Inf : Fig1 → Fig1 → Fig1
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | _, _ => .zero

/-- Meet-semilattice structure on `Fig1` with `zero` below `a`, `b`, `c` and pairwise disjoint
maximal elements. -/
instance instSemilatticeInfFig1 : SemilatticeInf Fig1 where
  le x y := fig1LeBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  inf := fig1Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation on `Fig1`. -/
instance instDecidableLEFig1 : DecidableLE Fig1 :=
  fun x y ↦ inferInstanceAs (Decidable (fig1LeBool x y = true))

/-- Bottom element `⊥ = Fig1.zero` on `Fig1`. -/
instance instOrderBotFig1 : OrderBot Fig1 where
  bot := .zero
  bot_le x := by cases x <;> decide

@[simp]
lemma fig1_bot_eq : (⊥ : Fig1) = .zero := rfl

/-- `Fig1` satisfies the Ascending Chain Condition. -/
instance instWellFoundedGTFig1 : WellFoundedGT Fig1 :=
  wellFoundedGT_of_finite Fig1

lemma finset_coe_singleton_fig1 (x : Fig1) : (({x} : Finset Fig1) : Set Fig1) = {x} := by
  simp

lemma finset_coe_pair_fig1 (x y : Fig1) : (({x, y} : Finset Fig1) : Set Fig1) = {x, y} := by
  simp

lemma finset_coe_triple_fig1 (x y z : Fig1) :
    (({x, y, z} : Finset Fig1) : Set Fig1) = {x, y, z} := by
  simp

/-- The maximal elements of `Fig1` are `{a, b, c}`. -/
theorem maxElements_fig1 : Order.maxElements Fig1 = {.a, .b, .c} := by
  have h : ((Finset.univ.filter fun x : Fig1 ↦ ∀ y : Fig1, x ≤ y → y = x : Finset Fig1) :
      Set Fig1) = ({.a, .b, .c} : Finset Fig1) := by
    rw [Finset.coe_inj]
    decide
  ext x
  have hx := Set.ext_iff.mp h x
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] at hx
  simp only [Order.mem_maxElements_iff, IsMax, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun hm ↦ hx.mp fun y hxy ↦ le_antisymm (hm hxy) hxy,
    fun hm y hxy ↦ (hx.mpr hm y hxy).le⟩

end Fig1

/-! ### Figure 2: Ten-Element Modular Lattice `Bool × M₃` -/

section Fig2

/-- Ten-element bounded modular lattice isomorphic to `Bool × ModularM (Fin 3)`. -/
inductive Fig2 : Type
  | zero
  | a
  | b
  | c
  | d
  | e
  | f
  | g
  | h
  | one

/-- Computable decidable equality on `Fig2`. -/
instance instDecidableEqFig2 : DecidableEq Fig2 := fun x y ↦ by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (fun h ↦ nomatch h)

/-- Enumeration of all ten elements of `Fig2`. -/
instance instFintypeFig2 : Fintype Fig2 where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .h, .one}
  complete x := by cases x <;> decide

/-- `Fig2` has cardinality `10`. -/
theorem card_fig2 : Fintype.card Fig2 = 10 := rfl

/-- Explicit forward map from `Fig2` to the canonical product `Bool × ModularM (Fin 3)`. -/
def fig2ToProd : Fig2 → Bool × ModularM (Fin 3)
  | .zero => (false, .bot)
  | .a => (false, .atom 0)
  | .b => (false, .atom 1)
  | .c => (false, .atom 2)
  | .d => (true, .bot)
  | .e => (false, .top)
  | .f => (true, .atom 0)
  | .g => (true, .atom 1)
  | .h => (true, .atom 2)
  | .one => (true, .top)

/-- Explicit inverse map from `Bool × ModularM (Fin 3)` to `Fig2`. -/
def fig2OfProd : Bool × ModularM (Fin 3) → Fig2
  | (false, .bot) => .zero
  | (false, .atom ⟨0, _⟩) => .a
  | (false, .atom ⟨1, _⟩) => .b
  | (false, .atom ⟨2, _⟩) => .c
  | (true, .bot) => .d
  | (false, .top) => .e
  | (true, .atom ⟨0, _⟩) => .f
  | (true, .atom ⟨1, _⟩) => .g
  | (true, .atom ⟨2, _⟩) => .h
  | (true, .top) => .one

@[simp]
lemma fig2OfProd_fig2ToProd (x : Fig2) : fig2OfProd (fig2ToProd x) = x := by
  cases x <;> rfl

@[simp]
lemma fig2ToProd_fig2OfProd (p : Bool × ModularM (Fin 3)) : fig2ToProd (fig2OfProd p) = p := by
  rcases p with ⟨_ | _, _ | ⟨i, hi⟩ | _⟩
  all_goals try rfl
  all_goals
    interval_cases i <;> rfl

/-- Boolean order test on `Fig2`. -/
def fig2LeBool (x y : Fig2) : Bool :=
  let px := fig2ToProd x
  let py := fig2ToProd y
  decide (px.1 ≤ py.1) &&
    (decide (px.2 = .bot) || decide (py.2 = .top) || decide (px.2 = py.2))

/-- Order-test characterization relating `fig2LeBool` and `fig2ToProd`. -/
lemma fig2LeBool_eq_true_iff (x y : Fig2) :
    fig2LeBool x y = true ↔ fig2ToProd x ≤ fig2ToProd y := by
  simp only [fig2LeBool, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  rw [Prod.le_def, ModularM.le_def]

/-- Join operation on `Fig2`. -/
def fig2Sup (x y : Fig2) : Fig2 :=
  match x, y with
  | .zero, w | w, .zero => w
  | .one, _ | _, .one => .one
  | .a, .a => .a | .b, .b => .b | .c, .c => .c | .e, .e => .e
  | .a, .e | .e, .a | .b, .e | .e, .b | .c, .e | .e, .c => .e
  | .a, .b | .b, .a | .a, .c | .c, .a | .b, .c | .c, .b => .e
  | .d, .d => .d | .d, .a | .a, .d => .f | .d, .f | .f, .d => .f
  | .d, .b | .b, .d => .g | .d, .g | .g, .d => .g
  | .d, .c | .c, .d => .h | .d, .h | .h, .d => .h
  | .f, .f => .f | .f, .a | .a, .f => .f
  | .g, .g => .g | .g, .b | .b, .g => .g
  | .h, .h => .h | .h, .c | .c, .h => .h
  | _, _ => .one

/-- Meet operation on `Fig2`. -/
def fig2Inf (x y : Fig2) : Fig2 :=
  match x, y with
  | .one, w | w, .one => w
  | .zero, _ | _, .zero => .zero
  | .a, .a | .a, .e | .e, .a | .a, .f | .f, .a => .a
  | .b, .b | .b, .e | .e, .b | .b, .g | .g, .b => .b
  | .c, .c | .c, .e | .e, .c | .c, .h | .h, .c => .c
  | .e, .e => .e
  | .e, .f | .f, .e => .a
  | .e, .g | .g, .e => .b
  | .e, .h | .h, .e => .c
  | .d, .d | .d, .f | .f, .d | .d, .g | .g, .d | .d, .h | .h, .d => .d
  | .f, .f => .f | .g, .g => .g | .h, .h => .h
  | .f, .g | .g, .f | .f, .h | .h, .f | .g, .h | .h, .g => .d
  | _, _ => .zero

/-- Lattice structure on `Fig2` induced by its isomorphism with `Bool × ModularM (Fin 3)`. -/
instance instLatticeFig2 : Lattice Fig2 where
  le x y := fig2LeBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := fig2Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := fig2Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation on `Fig2`. -/
instance instDecidableLEFig2 : DecidableLE Fig2 :=
  fun x y ↦ inferInstanceAs (Decidable (fig2LeBool x y = true))

/-- Explicit order isomorphism between `Fig2` and `Bool × ModularM (Fin 3)`. -/
def fig2OrderIso : Fig2 ≃o Bool × ModularM (Fin 3) where
  toFun := fig2ToProd
  invFun := fig2OfProd
  left_inv := fig2OfProd_fig2ToProd
  right_inv := fig2ToProd_fig2OfProd
  map_rel_iff' {x y} := (fig2LeBool_eq_true_iff x y).symm

@[simp]
lemma fig2OrderIso_apply (x : Fig2) : fig2OrderIso x = fig2ToProd x := rfl

@[simp]
lemma fig2OrderIso_symm_apply (p : Bool × ModularM (Fin 3)) :
    fig2OrderIso.symm p = fig2OfProd p := rfl

/-- Bounded order structure on `Fig2` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrderFig2 : BoundedOrder Fig2 where
  bot := .zero
  bot_le x := by cases x <;> decide
  top := .one
  le_top x := by cases x <;> decide

@[simp]
lemma fig2_bot_eq : (⊥ : Fig2) = .zero := rfl

@[simp]
lemma fig2_top_eq : (⊤ : Fig2) = .one := rfl

/-- `Fig2` is a modular lattice, transported from `Bool × ModularM (Fin 3)` via `fig2OrderIso`. -/
instance instIsModularLatticeFig2 : IsModularLattice Fig2 where
  sup_inf_le_assoc_of_le {x} y {z} := by cases x <;> cases y <;> cases z <;> decide

lemma finset_coe_singleton_fig2 (x : Fig2) : (({x} : Finset Fig2) : Set Fig2) = {x} := by
  simp

lemma finset_coe_pair_fig2 (x y : Fig2) : (({x, y} : Finset Fig2) : Set Fig2) = {x, y} := by
  simp

end Fig2

/-! ### Figure 3: Nine-Element Bounded Lattice -/

section Fig3

/-- Nine-element bounded lattice with atoms `a`, `b`, `c`, chains `a < d < f < one` and
`a, b, c < e < g < one`, and incomparable pairs between `{d, f}` and `{e, g}`. -/
inductive Fig3 : Type
  | zero
  | a
  | b
  | c
  | d
  | e
  | f
  | g
  | one

/-- Computable decidable equality on `Fig3`. -/
instance instDecidableEqFig3 : DecidableEq Fig3 := fun x y ↦ by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (fun h ↦ nomatch h)

/-- Enumeration of all nine elements of `Fig3`. -/
instance instFintypeFig3 : Fintype Fig3 where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .g, .one}
  complete x := by cases x <;> decide

/-- `Fig3` has cardinality `9`. -/
theorem card_fig3 : Fintype.card Fig3 = 9 := rfl

/-- Boolean order test on `Fig3`. -/
def fig3LeBool : Fig3 → Fig3 → Bool
  | .zero, _ => true
  | .a, .a | .a, .d | .a, .e | .a, .f | .a, .g | .a, .one => true
  | .b, .b | .b, .e | .b, .g | .b, .one => true
  | .c, .c | .c, .e | .c, .g | .c, .one => true
  | .d, .d | .d, .f | .d, .one => true
  | .e, .e | .e, .g | .e, .one => true
  | .f, .f | .f, .one => true
  | .g, .g | .g, .one => true
  | .one, .one => true
  | _, _ => false

/-- Indicator for the chain `{d, f}` in `Fig3`. -/
def fig3InDF : Fig3 → Bool
  | .d | .f => true
  | _ => false

/-- Indicator for the chain `{e, g}` in `Fig3`. -/
def fig3InEG : Fig3 → Bool
  | .e | .g => true
  | _ => false

/-- Meet operation on `Fig3`. -/
def fig3Inf (x y : Fig3) : Fig3 :=
  if fig3LeBool x y then x
  else if fig3LeBool y x then y
  else if (fig3InDF x && fig3InEG y) || (fig3InEG x && fig3InDF y) then .a
  else .zero

/-- Join operation on `Fig3`. -/
def fig3Sup (x y : Fig3) : Fig3 :=
  if fig3LeBool x y then y
  else if fig3LeBool y x then x
  else if fig3InDF x || fig3InDF y then .one
  else .e

/-- Verified lattice structure on `Fig3`. -/
instance instLatticeFig3 : Lattice Fig3 where
  le x y := fig3LeBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := fig3Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := fig3Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation on `Fig3`. -/
instance instDecidableLEFig3 : DecidableLE Fig3 :=
  fun x y ↦ inferInstanceAs (Decidable (fig3LeBool x y = true))

/-- Bounded order structure on `Fig3` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrderFig3 : BoundedOrder Fig3 where
  bot := .zero
  bot_le x := by cases x <;> decide
  top := .one
  le_top x := by cases x <;> decide

@[simp]
lemma fig3_bot_eq : (⊥ : Fig3) = .zero := rfl

@[simp]
lemma fig3_top_eq : (⊤ : Fig3) = .one := rfl

/-- Structural order relations of `Fig3` matching its Hasse diagram. -/
theorem fig3_hasse_relations :
    Fig3.zero < .a ∧ Fig3.zero < .b ∧ Fig3.zero < .c ∧
      Fig3.a < .d ∧ Fig3.d < .f ∧ Fig3.f < .one ∧
      Fig3.a < .e ∧ Fig3.b < .e ∧ Fig3.c < .e ∧ Fig3.e < .g ∧ Fig3.g < .one ∧
      (¬ Fig3.d ≤ .g ∧ ¬ Fig3.g ≤ .d) ∧
      Fig3.d ⊓ .g = .a ∧ Fig3.f ⊓ .g = .a ∧ Fig3.d ⊔ .e = .one := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, rfl⟩

lemma finset_coe_singleton_fig3 (x : Fig3) : (({x} : Finset Fig3) : Set Fig3) = {x} := by
  simp

lemma finset_coe_pair_fig3 (x y : Fig3) : (({x, y} : Finset Fig3) : Set Fig3) = {x, y} := by
  simp

end Fig3

/-! ### Figure 4: Eight-Element Glued Modular Lattice -/

section Fig4

/-- Eight-element bounded modular lattice obtained by gluing two copies of `M₃` (`{zero, a, b, c,
d}` and `{c, d, e, f, one}`) along the covering edge `c < d`. -/
inductive Fig4 : Type
  | zero
  | a
  | b
  | c
  | d
  | e
  | f
  | one

/-- Computable decidable equality on `Fig4`. -/
instance instDecidableEqFig4 : DecidableEq Fig4 := fun x y ↦ by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (fun h ↦ nomatch h)

/-- Enumeration of all eight elements of `Fig4`. -/
instance instFintypeFig4 : Fintype Fig4 where
  elems := {.zero, .a, .b, .c, .d, .e, .f, .one}
  complete x := by cases x <;> decide

/-- `Fig4` has cardinality `8`. -/
theorem card_fig4 : Fintype.card Fig4 = 8 := rfl

/-- Boolean order test on `Fig4`. -/
def fig4LeBool : Fig4 → Fig4 → Bool
  | .zero, _ => true
  | .a, .a | .a, .d | .a, .one => true
  | .b, .b | .b, .d | .b, .one => true
  | .c, .c | .c, .d | .c, .e | .c, .f | .c, .one => true
  | .d, .d | .d, .one => true
  | .e, .e | .e, .one => true
  | .f, .f | .f, .one => true
  | .one, .one => true
  | _, _ => false

/-- Meet operation on `Fig4`. -/
def fig4Inf (x y : Fig4) : Fig4 :=
  if fig4LeBool x y then x
  else if fig4LeBool y x then y
  else if fig4LeBool .c x && fig4LeBool .c y then .c
  else .zero

/-- Join operation on `Fig4`. -/
def fig4Sup (x y : Fig4) : Fig4 :=
  if fig4LeBool x y then y
  else if fig4LeBool y x then x
  else if fig4LeBool x .d && fig4LeBool y .d then .d
  else .one

/-- Verified lattice structure on `Fig4`. -/
instance instLatticeFig4 : Lattice Fig4 where
  le x y := fig4LeBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := fig4Sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := fig4Inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Decidable order relation on `Fig4`. -/
instance instDecidableLEFig4 : DecidableLE Fig4 :=
  fun x y ↦ inferInstanceAs (Decidable (fig4LeBool x y = true))

/-- Bounded order structure on `Fig4` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrderFig4 : BoundedOrder Fig4 where
  bot := .zero
  bot_le x := by cases x <;> decide
  top := .one
  le_top x := by cases x <;> decide

@[simp]
lemma fig4_bot_eq : (⊥ : Fig4) = .zero := rfl

@[simp]
lemma fig4_top_eq : (⊤ : Fig4) = .one := rfl

/-- `Fig4` is a modular lattice. -/
instance instIsModularLatticeFig4 : IsModularLattice Fig4 where
  sup_inf_le_assoc_of_le {x} y {z} := by cases x <;> cases y <;> cases z <;> decide

lemma finset_coe_singleton_fig4 (x : Fig4) : (({x} : Finset Fig4) : Set Fig4) = {x} := by
  simp

lemma finset_coe_pair_fig4 (x y : Fig4) : (({x, y} : Finset Fig4) : Set Fig4) = {x, y} := by
  simp

lemma finset_coe_triple_fig4 (x y z : Fig4) :
    (({x, y, z} : Finset Fig4) : Set Fig4) = {x, y, z} := by
  simp

/-- Order isomorphism between the lower interval `[zero, d]` of `Fig4` and `ModularM (Fin 3)`. -/
def fig4LowerOrderIso : Set.Icc Fig4.zero Fig4.d ≃o ModularM (Fin 3) where
  toFun x :=
    match x.1 with
    | .zero => .bot
    | .a => .atom 0
    | .b => .atom 1
    | .c => .atom 2
    | _ => .top
  invFun m :=
    match m with
    | .bot => ⟨.zero, ⟨by decide, by decide⟩⟩
    | .atom ⟨0, _⟩ => ⟨.a, ⟨by decide, by decide⟩⟩
    | .atom ⟨1, _⟩ => ⟨.b, ⟨by decide, by decide⟩⟩
    | .atom ⟨2, _⟩ => ⟨.c, ⟨by decide, by decide⟩⟩
    | .top => ⟨.d, ⟨by decide, by decide⟩⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hx' : x = .zero ∨ x = .a ∨ x = .b ∨ x = .c ∨ x = .d := by
      rcases hx with ⟨_, hxd⟩
      cases x <;> first | exact absurd hxd (by decide) | decide
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv := by
    rintro (_ | ⟨i, hi⟩ | _)
    · rfl
    · interval_cases i <;> rfl
    · rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x = .zero ∨ x = .a ∨ x = .b ∨ x = .c ∨ x = .d := by
      rcases hx with ⟨_, hxd⟩
      cases x <;> first | exact absurd hxd (by decide) | decide
    have hy' : y = .zero ∨ y = .a ∨ y = .b ∨ y = .c ∨ y = .d := by
      rcases hy with ⟨_, hyd⟩
      cases y <;> first | exact absurd hyd (by decide) | decide
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, ModularM.le_def] <;> decide

/-- Order isomorphism between the upper interval `[c, one]` of `Fig4` and `ModularM (Fin 3)`. -/
def fig4UpperOrderIso : Set.Icc Fig4.c Fig4.one ≃o ModularM (Fin 3) where
  toFun x :=
    match x.1 with
    | .c => .bot
    | .d => .atom 0
    | .e => .atom 1
    | .f => .atom 2
    | _ => .top
  invFun m :=
    match m with
    | .bot => ⟨.c, ⟨by decide, by decide⟩⟩
    | .atom ⟨0, _⟩ => ⟨.d, ⟨by decide, by decide⟩⟩
    | .atom ⟨1, _⟩ => ⟨.e, ⟨by decide, by decide⟩⟩
    | .atom ⟨2, _⟩ => ⟨.f, ⟨by decide, by decide⟩⟩
    | .top => ⟨.one, ⟨by decide, by decide⟩⟩
  left_inv := by
    rintro ⟨x, hx⟩
    have hx' : x = .c ∨ x = .d ∨ x = .e ∨ x = .f ∨ x = .one := by
      rcases hx with ⟨hcx, _⟩
      cases x <;> first | exact absurd hcx (by decide) | decide
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;> rfl
  right_inv := by
    rintro (_ | ⟨i, hi⟩ | _)
    · rfl
    · interval_cases i <;> rfl
    · rfl
  map_rel_iff' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hx' : x = .c ∨ x = .d ∨ x = .e ∨ x = .f ∨ x = .one := by
      rcases hx with ⟨hcx, _⟩
      cases x <;> first | exact absurd hcx (by decide) | decide
    have hy' : y = .c ∨ y = .d ∨ y = .e ∨ y = .f ∨ y = .one := by
      rcases hy with ⟨hcy, _⟩
      cases y <;> first | exact absurd hcy (by decide) | decide
    rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
      simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk, ModularM.le_def] <;> decide

end Fig4

end Papers.arxiv_2301_02205
