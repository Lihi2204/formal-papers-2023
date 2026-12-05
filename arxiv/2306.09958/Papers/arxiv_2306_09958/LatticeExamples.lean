module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Special filters in bounded lattices", arXiv:2306.09958,
   https://arxiv.org/abs/2306.09958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import Mathlib.Data.Fintype.Card

/-!
# Finite Non-Distributive Bounded Lattice Examples

This module constructs the six concrete finite non-distributive bounded lattices `Fig1`, `Fig2`,
`Fig3`, `Fig4`, `Fig5`, and `Fig6` from Chajda–Kolařík–Länger (`arXiv:2306.09958`,
`main.tex`), equips each with canonical `Lattice`, `BoundedOrder`,
`Fintype`, `DecidableEq`, `DecidableLE`, `DecidableLT`, `Inhabited`, `Nontrivial`, and
`WellFoundedGT` instances, provides `@[simp, grind =]` characterization lemmas for `⊥`, `⊤`,
`≤`, `⊔`, `⊓`, and `Fintype.card`, and proves non-distributivity (`¬ IsDistribLattice`) for all
six lattices with explicit counterexample triples.

## Main declarations

- `Fig1`, `Fig1.instLattice`, `Fig1.instBoundedOrder`, `Fig1.instFintype`, `Fig1.card`,
  `Fig1.instDecidableLE`, `Fig1.instDecidableLT`, `Fig1.instWellFoundedGT`,
  `not_isDistribLattice_fig1`: 9-element bounded lattice with `⊥ = zero`, `⊤ = one`, atoms
  `a, b, d`, and coatoms `c, e, f, g`.
- `Fig2`, `Fig2.instLattice`, `Fig2.instBoundedOrder`, `Fig2.instFintype`, `Fig2.card`,
  `Fig2.instDecidableLE`, `Fig2.instDecidableLT`, `Fig2.instWellFoundedGT`,
  `not_isDistribLattice_fig2`: 9-element bounded lattice $M_4 \oplus_e B_2$.
- `Fig3`, `Fig3.instLattice`, `Fig3.instBoundedOrder`, `Fig3.instFintype`, `Fig3.card`,
  `Fig3.instDecidableLE`, `Fig3.instDecidableLT`, `Fig3.instWellFoundedGT`,
  `not_isDistribLattice_fig3`: 9-element bounded lattice with atoms `a, b, c, d` and coatoms
  `e, f, g`.
- `Fig4`, `Fig4.instLattice`, `Fig4.instBoundedOrder`, `Fig4.instFintype`, `Fig4.card`,
  `Fig4.instDecidableLE`, `Fig4.instDecidableLT`, `Fig4.instWellFoundedGT`,
  `not_isDistribLattice_fig4`: 12-element bounded lattice with levels `a, b, c`, `d, e, f, g`,
  `h, i, j`.
- `Fig5`, `Fig5.instLattice`, `Fig5.instBoundedOrder`, `Fig5.instFintype`, `Fig5.card`,
  `Fig5.instDecidableLE`, `Fig5.instDecidableLT`, `Fig5.instWellFoundedGT`,
  `not_isDistribLattice_fig5`: 6-element bounded lattice extending the pentagon with a parallel
  atom `c`.
- `Fig6`, `Fig6.instLattice`, `Fig6.instBoundedOrder`, `Fig6.instFintype`, `Fig6.card`,
  `Fig6.instDecidableLE`, `Fig6.instDecidableLT`, `Fig6.instWellFoundedGT`,
  `not_isDistribLattice_fig6`: 6-element bounded lattice $1 \oplus M_3$.

## Source correspondence

All six carriers correspond directly to the Hasse diagrams in
`main.tex`:

- `Fig1`: Figure 1 (`main.tex` lines 153–188).
- `Fig2`: Figure 2 (`main.tex` lines 328–361).
- `Fig3`: Figure 3 (`main.tex` lines 437–471).
- `Fig4`: Figure 4 (`main.tex` lines 500–539).
- `Fig5`: Figure 5 (`main.tex` lines 602–623).
- `Fig6`: Figure 6 (`main.tex` lines 804–824).

## Formalization Notes

None for the Hasse diagrams themselves: each diagram in Figures 1–6 defines a valid finite
non-distributive bounded lattice.
-/

@[expose] public section

namespace Papers.arxiv_2306_09958

open PaperLib

/-! ### Private Finite Lattice Verification Helpers -/

private def checkPair {α : Type} (elems : List α) (leFun : α → α → Bool)
    (supFun infFun : α → α → α) (bot top x y : α) : Bool :=
  let s := supFun x y
  let i := infFun x y
  leFun x x && leFun bot x && leFun x top &&
  (!leFun x y || elems.all fun z ↦ !leFun z x || leFun z y) &&
  elems.all (fun z ↦ leFun s z == (leFun x z && leFun y z)) &&
  elems.all (fun z ↦ leFun z i == (leFun z x && leFun z y))

private structure FiniteLatticeSpec (α : Type) (elems : List α)
    (leFun : α → α → Bool) (supFun infFun : α → α → α) (bot top : α) : Prop where
  nodup : elems.Nodup
  complete : ∀ x, x ∈ elems
  le_refl : ∀ x, leFun x x = true
  le_antisymm : ∀ x y, leFun x y = true → leFun y x = true → x = y
  le_trans_char : ∀ x y, leFun x y = true → elems.all (fun z ↦ !leFun z x || leFun z y) = true
  sup_char : ∀ x y, elems.all (fun z ↦ leFun (supFun x y) z == (leFun x z && leFun y z)) = true
  inf_char : ∀ x y, elems.all (fun z ↦ leFun z (infFun x y) == (leFun z x && leFun z y)) = true
  bot_le : ∀ x, leFun bot x = true
  le_top : ∀ x, leFun x top = true

namespace FiniteLatticeSpec

private lemma ofChecks {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (hnodup : elems.Nodup) (hcomplete : ∀ x, x ∈ elems)
    (hanti : ∀ x y, leFun x y = true → leFun y x = true → x = y)
    (hpair : ∀ x y, checkPair elems leFun supFun infFun bot top x y = true) :
    FiniteLatticeSpec α elems leFun supFun infFun bot top where
  nodup := hnodup
  complete := hcomplete
  le_refl x := by
    have h := hpair x x; simp only [checkPair, Bool.and_eq_true] at h; exact h.1.1.1.1.1
  le_antisymm := hanti
  le_trans_char x y hxy := by
    have h := hpair x y
    simp only [checkPair, Bool.and_eq_true, hxy, Bool.not_true, Bool.false_or] at h
    exact h.1.1.2
  sup_char x y := by
    have h := hpair x y; simp only [checkPair, Bool.and_eq_true] at h; exact h.1.2
  inf_char x y := by
    have h := hpair x y; simp only [checkPair, Bool.and_eq_true] at h; exact h.2
  bot_le x := by
    have h := hpair x x; simp only [checkPair, Bool.and_eq_true] at h; exact h.1.1.1.1.2
  le_top x := by
    have h := hpair x x; simp only [checkPair, Bool.and_eq_true] at h; exact h.1.1.1.2

private lemma le_trans {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y z : α) (hxy : leFun x y = true) (hyz : leFun y z = true) : leFun x z = true := by
  have hall := List.all_eq_true.mp (s.le_trans_char y z hyz) x (s.complete x)
  simp only [hxy, Bool.not_true, Bool.false_or] at hall; exact hall

private lemma le_sup_left {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y : α) : leFun x (supFun x y) = true := by
  have hall := List.all_eq_true.mp (s.sup_char x y) (supFun x y) (s.complete _)
  simp only [s.le_refl, Bool.true_beq, Bool.and_eq_true] at hall; exact hall.1

private lemma le_sup_right {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y : α) : leFun y (supFun x y) = true := by
  have hall := List.all_eq_true.mp (s.sup_char x y) (supFun x y) (s.complete _)
  simp only [s.le_refl, Bool.true_beq, Bool.and_eq_true] at hall; exact hall.2

private lemma sup_le {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y z : α) (hxz : leFun x z = true) (hyz : leFun y z = true) :
    leFun (supFun x y) z = true := by
  have hall := List.all_eq_true.mp (s.sup_char x y) z (s.complete z)
  simp only [hxz, hyz, Bool.and_self, beq_true] at hall; exact hall

private lemma inf_le_left {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y : α) : leFun (infFun x y) x = true := by
  have hall := List.all_eq_true.mp (s.inf_char x y) (infFun x y) (s.complete _)
  simp only [s.le_refl, Bool.true_beq, Bool.and_eq_true] at hall; exact hall.1

private lemma inf_le_right {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (x y : α) : leFun (infFun x y) y = true := by
  have hall := List.all_eq_true.mp (s.inf_char x y) (infFun x y) (s.complete _)
  simp only [s.le_refl, Bool.true_beq, Bool.and_eq_true] at hall; exact hall.2

private lemma le_inf {α : Type} {elems : List α} {leFun : α → α → Bool}
    {supFun infFun : α → α → α} {bot top : α}
    (s : FiniteLatticeSpec α elems leFun supFun infFun bot top)
    (z x y : α) (hzx : leFun z x = true) (hzy : leFun z y = true) :
    leFun z (infFun x y) = true := by
  have hall := List.all_eq_true.mp (s.inf_char x y) z (s.complete z)
  simp only [hzx, hzy, Bool.and_self, beq_true] at hall; exact hall

end FiniteLatticeSpec

private theorem not_isDistribLattice_of_witness {L : Type} [Lattice L]
    (x y z : L) (hne : x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) : ¬ IsDistribLattice L :=
  fun h ↦ hne (@IsDistribLattice.inf_sup_left L _ h x y z)

/-! ### 1. Nine-Element Non-Distributive Lattice `Fig1` -/

/-- Nine-element finite non-distributive bounded lattice with bottom `zero`, atoms `a`, `b`, `d`,
coatoms `c`, `e`, `f`, `g`, and top `one`, where `c` covers `a, b`, `e` covers `a, d`, `f` covers
`b, d`, and `g` covers `d`. -/
inductive Fig1 : Type
  /-- Least element. -/
  | zero
  /-- Atom below `c` and `e`. -/
  | a
  /-- Atom below `c` and `f`. -/
  | b
  /-- Coatom covering `a` and `b`. -/
  | c
  /-- Atom below `e`, `f`, and `g`. -/
  | d
  /-- Coatom covering `a` and `d`. -/
  | e
  /-- Coatom covering `b` and `d`. -/
  | f
  /-- Coatom covering `d`. -/
  | g
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig1

/-- Topological listing of all nine elements of `Fig1`. -/
def elems : List Fig1 := [.zero, .a, .b, .d, .c, .e, .f, .g, .one]

/-- Boolean order test `x ≤ y` on `Fig1`. -/
def leFun : Fig1 → Fig1 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, y => y == .a || y == .c || y == .e
  | .b, y => y == .b || y == .c || y == .f
  | .d, y => y == .d || y == .e || y == .f || y == .g
  | x, y => x == y

/-- Binary join operation on `Fig1`. -/
def supFun (x y : Fig1) : Fig1 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig1`. -/
def infFun (x y : Fig1) : Fig1 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig1 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit nine-element `Fintype` instance on `Fig1`. -/
instance instFintype : Fintype Fig1 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig1` has cardinality `9`. -/
@[simp, grind =] theorem card : Fintype.card Fig1 = 9 := rfl

/-- Bounded lattice structure on `Fig1`. -/
instance instLattice : Lattice Fig1 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig1` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig1 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig1`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1 → Fig1 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig1`. -/
instance instDecidableLT : DecidableRel (· < · : Fig1 → Fig1 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig1` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig1 := ⟨.zero⟩

/-- `Fig1` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig1 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig1` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig1 := inferInstance

/-- The bottom element `⊥` of `Fig1` is `Fig1.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig1) = .zero := rfl

/-- The top element `⊤` of `Fig1` is `Fig1.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig1) = .one := rfl

/-- Definitional equality for `≤` on `Fig1`. -/
lemma le_def (x y : Fig1) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig1`. -/
@[simp, grind =] lemma le_iff (x y : Fig1) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig1`. -/
@[simp, grind =] lemma sup_eq (x y : Fig1) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig1`. -/
@[simp, grind =] lemma inf_eq (x y : Fig1) : x ⊓ y = infFun x y := rfl

end Fig1

/-- The nine-element bounded lattice `Fig1` is not distributive, witnessed by
`g ⊓ (e ⊔ f) = g ≠ d = (g ⊓ e) ⊔ (g ⊓ f)`. -/
theorem not_isDistribLattice_fig1 : ¬ IsDistribLattice Fig1 :=
  not_isDistribLattice_of_witness .g .e .f fun h ↦ nomatch h

/-! ### 2. Nine-Element Non-Distributive Lattice `Fig2` -/

/-- Nine-element finite non-distributive bounded lattice obtained by gluing a four-atom diamond
below `e` and a four-element Boolean square above `e`. -/
inductive Fig2 : Type
  /-- Least element. -/
  | zero
  /-- First atom below `e`. -/
  | a
  /-- Second atom below `e`. -/
  | b
  /-- Third atom below `e`. -/
  | c
  /-- Fourth atom below `e`. -/
  | d
  /-- Gluing bottleneck covering `a`, `b`, `c`, and `d`. -/
  | e
  /-- First coatom covering `e`. -/
  | f
  /-- Second coatom covering `e`. -/
  | g
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig2

/-- Topological listing of all nine elements of `Fig2`. -/
def elems : List Fig2 := [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

/-- Boolean order test `x ≤ y` on `Fig2`. -/
def leFun : Fig2 → Fig2 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .b, .b | .c, .c | .d, .d => true
  | .a, y | .b, y | .c, y | .d, y | .e, y => y == .e || y == .f || y == .g
  | x, y => x == y

/-- Binary join operation on `Fig2`. -/
def supFun (x y : Fig2) : Fig2 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig2`. -/
def infFun (x y : Fig2) : Fig2 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig2 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit nine-element `Fintype` instance on `Fig2`. -/
instance instFintype : Fintype Fig2 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig2` has cardinality `9`. -/
@[simp, grind =] theorem card : Fintype.card Fig2 = 9 := rfl

/-- Bounded lattice structure on `Fig2`. -/
instance instLattice : Lattice Fig2 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig2` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig2 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig2`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig2 → Fig2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig2`. -/
instance instDecidableLT : DecidableRel (· < · : Fig2 → Fig2 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig2` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig2 := ⟨.zero⟩

/-- `Fig2` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig2 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig2` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig2 := inferInstance

/-- The bottom element `⊥` of `Fig2` is `Fig2.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig2) = .zero := rfl

/-- The top element `⊤` of `Fig2` is `Fig2.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig2) = .one := rfl

/-- Definitional equality for `≤` on `Fig2`. -/
lemma le_def (x y : Fig2) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig2`. -/
@[simp, grind =] lemma le_iff (x y : Fig2) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig2`. -/
@[simp, grind =] lemma sup_eq (x y : Fig2) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig2`. -/
@[simp, grind =] lemma inf_eq (x y : Fig2) : x ⊓ y = infFun x y := rfl

end Fig2

/-- The nine-element bounded lattice `Fig2` is not distributive, witnessed by
`a ⊓ (b ⊔ c) = a ≠ zero = (a ⊓ b) ⊔ (a ⊓ c)`. -/
theorem not_isDistribLattice_fig2 : ¬ IsDistribLattice Fig2 :=
  not_isDistribLattice_of_witness .a .b .c fun h ↦ nomatch h

/-! ### 3. Nine-Element Non-Distributive Lattice `Fig3` -/

/-- Nine-element finite non-distributive bounded lattice with bottom `zero`, atoms `a`, `b`, `c`,
`d`, coatoms `e` (covering `a`), `f` (covering `a, b, c, d`), `g` (covering `d`), and top
`one`. -/
inductive Fig3 : Type
  /-- Least element. -/
  | zero
  /-- Atom below `e` and `f`. -/
  | a
  /-- Atom below `f` only. -/
  | b
  /-- Atom below `f` only. -/
  | c
  /-- Atom below `f` and `g`. -/
  | d
  /-- Coatom covering `a`. -/
  | e
  /-- Coatom covering `a`, `b`, `c`, and `d`. -/
  | f
  /-- Coatom covering `d`. -/
  | g
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig3

/-- Topological listing of all nine elements of `Fig3`. -/
def elems : List Fig3 := [.zero, .a, .b, .c, .d, .e, .f, .g, .one]

/-- Boolean order test `x ≤ y` on `Fig3`. -/
def leFun : Fig3 → Fig3 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, y => y == .a || y == .e || y == .f
  | .b, y => y == .b || y == .f
  | .c, y => y == .c || y == .f
  | .d, y => y == .d || y == .f || y == .g
  | x, y => x == y

/-- Binary join operation on `Fig3`. -/
def supFun (x y : Fig3) : Fig3 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig3`. -/
def infFun (x y : Fig3) : Fig3 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig3 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit nine-element `Fintype` instance on `Fig3`. -/
instance instFintype : Fintype Fig3 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig3` has cardinality `9`. -/
@[simp, grind =] theorem card : Fintype.card Fig3 = 9 := rfl

/-- Bounded lattice structure on `Fig3`. -/
instance instLattice : Lattice Fig3 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig3` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig3 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig3`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig3 → Fig3 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig3`. -/
instance instDecidableLT : DecidableRel (· < · : Fig3 → Fig3 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig3` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig3 := ⟨.zero⟩

/-- `Fig3` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig3 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig3` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig3 := inferInstance

/-- The bottom element `⊥` of `Fig3` is `Fig3.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig3) = .zero := rfl

/-- The top element `⊤` of `Fig3` is `Fig3.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig3) = .one := rfl

/-- Definitional equality for `≤` on `Fig3`. -/
lemma le_def (x y : Fig3) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig3`. -/
@[simp, grind =] lemma le_iff (x y : Fig3) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig3`. -/
@[simp, grind =] lemma sup_eq (x y : Fig3) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig3`. -/
@[simp, grind =] lemma inf_eq (x y : Fig3) : x ⊓ y = infFun x y := rfl

end Fig3

/-- The nine-element bounded lattice `Fig3` is not distributive, witnessed by
`b ⊓ (a ⊔ c) = b ≠ zero = (b ⊓ a) ⊔ (b ⊓ c)`. -/
theorem not_isDistribLattice_fig3 : ¬ IsDistribLattice Fig3 :=
  not_isDistribLattice_of_witness .b .a .c fun h ↦ nomatch h

/-! ### 4. Twelve-Element Non-Distributive Lattice `Fig4` -/

/-- Twelve-element finite non-distributive bounded lattice of height four with atoms `a, b, c`,
rank-two elements `d, e, f, g`, coatoms `h, i, j`, and bounds `zero`, `one`. -/
inductive Fig4 : Type
  /-- Least element. -/
  | zero
  /-- Left atom below `d` and `e`. -/
  | a
  /-- Middle atom below `e` and `f`. -/
  | b
  /-- Right atom below `f` and `g`. -/
  | c
  /-- Rank-two element covering `a`, covered by `h`. -/
  | d
  /-- Rank-two element covering `a` and `b`, covered by `h` and `i`. -/
  | e
  /-- Rank-two element covering `b` and `c`, covered by `i` and `j`. -/
  | f
  /-- Rank-two element covering `c`, covered by `j`. -/
  | g
  /-- Coatom covering `d` and `e`. -/
  | h
  /-- Coatom covering `e` and `f`. -/
  | i
  /-- Coatom covering `f` and `g`. -/
  | j
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig4

/-- Topological listing of all twelve elements of `Fig4`. -/
def elems : List Fig4 := [.zero, .a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .one]

/-- Boolean order test `x ≤ y` on `Fig4`. -/
def leFun : Fig4 → Fig4 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, y => y == .a || y == .d || y == .e || y == .h || y == .i
  | .b, y => y == .b || y == .e || y == .f || y == .h || y == .i || y == .j
  | .c, y => y == .c || y == .f || y == .g || y == .i || y == .j
  | .d, y => y == .d || y == .h
  | .e, y => y == .e || y == .h || y == .i
  | .f, y => y == .f || y == .i || y == .j
  | .g, y => y == .g || y == .j
  | x, y => x == y

/-- Binary join operation on `Fig4`. -/
def supFun (x y : Fig4) : Fig4 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig4`. -/
def infFun (x y : Fig4) : Fig4 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig4 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit twelve-element `Fintype` instance on `Fig4`. -/
instance instFintype : Fintype Fig4 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig4` has cardinality `12`. -/
@[simp, grind =] theorem card : Fintype.card Fig4 = 12 := rfl

/-- Bounded lattice structure on `Fig4`. -/
instance instLattice : Lattice Fig4 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig4` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig4 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig4`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig4 → Fig4 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig4`. -/
instance instDecidableLT : DecidableRel (· < · : Fig4 → Fig4 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig4` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig4 := ⟨.zero⟩

/-- `Fig4` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig4 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig4` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig4 := inferInstance

/-- The bottom element `⊥` of `Fig4` is `Fig4.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig4) = .zero := rfl

/-- The top element `⊤` of `Fig4` is `Fig4.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig4) = .one := rfl

/-- Definitional equality for `≤` on `Fig4`. -/
lemma le_def (x y : Fig4) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig4`. -/
@[simp, grind =] lemma le_iff (x y : Fig4) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig4`. -/
@[simp, grind =] lemma sup_eq (x y : Fig4) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig4`. -/
@[simp, grind =] lemma inf_eq (x y : Fig4) : x ⊓ y = infFun x y := rfl

end Fig4

/-- The twelve-element bounded lattice `Fig4` is not distributive, witnessed by
`b ⊓ (d ⊔ c) = b ≠ zero = (b ⊓ d) ⊔ (b ⊓ c)`. -/
theorem not_isDistribLattice_fig4 : ¬ IsDistribLattice Fig4 :=
  not_isDistribLattice_of_witness .b .d .c fun h ↦ nomatch h

/-! ### 5. Six-Element Non-Distributive Lattice `Fig5` -/

/-- Six-element finite non-distributive bounded lattice consisting of a two-element chain `a < d`
in parallel with two coatoms `b` and `c` between `zero` and `one`. -/
inductive Fig5 : Type
  /-- Least element. -/
  | zero
  /-- Lower element of the side chain `a < d`. -/
  | a
  /-- First parallel atom and coatom. -/
  | b
  /-- Second parallel atom and coatom. -/
  | c
  /-- Upper element of the side chain `a < d`. -/
  | d
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig5

/-- Topological listing of all six elements of `Fig5`. -/
def elems : List Fig5 := [.zero, .a, .b, .c, .d, .one]

/-- Boolean order test `x ≤ y` on `Fig5`. -/
def leFun : Fig5 → Fig5 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, y => y == .a || y == .d
  | x, y => x == y

/-- Binary join operation on `Fig5`. -/
def supFun (x y : Fig5) : Fig5 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig5`. -/
def infFun (x y : Fig5) : Fig5 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig5 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit six-element `Fintype` instance on `Fig5`. -/
instance instFintype : Fintype Fig5 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig5` has cardinality `6`. -/
@[simp, grind =] theorem card : Fintype.card Fig5 = 6 := rfl

/-- Bounded lattice structure on `Fig5`. -/
instance instLattice : Lattice Fig5 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig5` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig5 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig5`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig5 → Fig5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig5`. -/
instance instDecidableLT : DecidableRel (· < · : Fig5 → Fig5 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig5` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig5 := ⟨.zero⟩

/-- `Fig5` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig5 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig5` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig5 := inferInstance

/-- The bottom element `⊥` of `Fig5` is `Fig5.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig5) = .zero := rfl

/-- The top element `⊤` of `Fig5` is `Fig5.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig5) = .one := rfl

/-- Definitional equality for `≤` on `Fig5`. -/
lemma le_def (x y : Fig5) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig5`. -/
@[simp, grind =] lemma le_iff (x y : Fig5) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig5`. -/
@[simp, grind =] lemma sup_eq (x y : Fig5) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig5`. -/
@[simp, grind =] lemma inf_eq (x y : Fig5) : x ⊓ y = infFun x y := rfl

end Fig5

/-- The six-element bounded lattice `Fig5` is not distributive, witnessed by
`b ⊓ (a ⊔ c) = b ≠ zero = (b ⊓ a) ⊔ (b ⊓ c)`. -/
theorem not_isDistribLattice_fig5 : ¬ IsDistribLattice Fig5 :=
  not_isDistribLattice_of_witness .b .a .c fun h ↦ nomatch h

/-! ### 6. Six-Element Non-Distributive Lattice `Fig6` -/

/-- Six-element finite non-distributive bounded lattice obtained by adjoining a new bottom element
`zero` strictly below the five-element modular diamond `{a, b, c, d, one}`. -/
inductive Fig6 : Type
  /-- Least element, strictly below the unique atom `a`. -/
  | zero
  /-- Unique atom below `b`, `c`, and `d`. -/
  | a
  /-- First coatom covering `a`. -/
  | b
  /-- Second coatom covering `a`. -/
  | c
  /-- Third coatom covering `a`. -/
  | d
  /-- Greatest element. -/
  | one
  deriving DecidableEq, Repr

namespace Fig6

/-- Topological listing of all six elements of `Fig6`. -/
def elems : List Fig6 := [.zero, .a, .b, .c, .d, .one]

/-- Boolean order test `x ≤ y` on `Fig6`. -/
def leFun : Fig6 → Fig6 → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, y => y != .zero
  | x, y => x == y

/-- Binary join operation on `Fig6`. -/
def supFun (x y : Fig6) : Fig6 :=
  if leFun x y then y else if leFun y x then x else
    (elems.find? fun u ↦ leFun x u && leFun y u).getD .one

/-- Binary meet operation on `Fig6`. -/
def infFun (x y : Fig6) : Fig6 :=
  if leFun x y then x else if leFun y x then y else
    (elems.reverse.find? fun l ↦ leFun l x && leFun l y).getD .zero

private lemma spec : FiniteLatticeSpec Fig6 elems leFun supFun infFun .zero .one :=
  FiniteLatticeSpec.ofChecks (by decide) (fun x ↦ by cases x <;> decide)
    (fun x y h₁ h₂ ↦ by cases x <;> cases y <;> cases h₁ <;> cases h₂ <;> rfl)
    (fun x y ↦ by cases x <;> cases y <;> rfl)

/-- Explicit six-element `Fintype` instance on `Fig6`. -/
instance instFintype : Fintype Fig6 :=
  ⟨⟨Multiset.ofList elems, by exact spec.nodup⟩, by exact spec.complete⟩

/-- `Fig6` has cardinality `6`. -/
@[simp, grind =] theorem card : Fintype.card Fig6 = 6 := rfl

/-- Bounded lattice structure on `Fig6`. -/
instance instLattice : Lattice Fig6 where
  sup := supFun
  inf := infFun
  le x y := leFun x y = true
  le_refl := by exact spec.le_refl
  le_trans := by exact spec.le_trans
  le_antisymm := by exact spec.le_antisymm
  le_sup_left := by exact spec.le_sup_left
  le_sup_right := by exact spec.le_sup_right
  sup_le := by exact spec.sup_le
  inf_le_left := by exact spec.inf_le_left
  inf_le_right := by exact spec.inf_le_right
  le_inf := by exact spec.le_inf

/-- Bounded order on `Fig6` with `⊥ = zero` and `⊤ = one`. -/
instance instBoundedOrder : BoundedOrder Fig6 where
  bot := .zero
  bot_le := by exact spec.bot_le
  top := .one
  le_top := by exact spec.le_top

/-- Computable decidability of `≤` on `Fig6`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig6 → Fig6 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leFun x y = true))

/-- Computable decidability of `<` on `Fig6`. -/
instance instDecidableLT : DecidableRel (· < · : Fig6 → Fig6 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (x ≤ y ∧ ¬ y ≤ x))

/-- `Fig6` is inhabited by `zero`. -/
instance instInhabited : Inhabited Fig6 := ⟨.zero⟩

/-- `Fig6` is nontrivial since `zero ≠ one`. -/
instance instNontrivial : Nontrivial Fig6 := ⟨⟨.zero, .one, fun h ↦ nomatch h⟩⟩

/-- `Fig6` satisfies `WellFoundedGT` (the ascending chain condition). -/
instance instWellFoundedGT : WellFoundedGT Fig6 := inferInstance

/-- The bottom element `⊥` of `Fig6` is `Fig6.zero`. -/
@[simp, grind =] lemma bot_eq : (⊥ : Fig6) = .zero := rfl

/-- The top element `⊤` of `Fig6` is `Fig6.one`. -/
@[simp, grind =] lemma top_eq : (⊤ : Fig6) = .one := rfl

/-- Definitional equality for `≤` on `Fig6`. -/
lemma le_def (x y : Fig6) : (x ≤ y) = (leFun x y = true) := rfl

/-- Boolean characterization of `≤` on `Fig6`. -/
@[simp, grind =] lemma le_iff (x y : Fig6) : x ≤ y ↔ leFun x y = true := Iff.rfl

/-- Evaluation of `⊔` on `Fig6`. -/
@[simp, grind =] lemma sup_eq (x y : Fig6) : x ⊔ y = supFun x y := rfl

/-- Evaluation of `⊓` on `Fig6`. -/
@[simp, grind =] lemma inf_eq (x y : Fig6) : x ⊓ y = infFun x y := rfl

end Fig6

/-- The six-element bounded lattice `Fig6` is not distributive, witnessed by
`b ⊓ (c ⊔ d) = b ≠ a = (b ⊓ c) ⊔ (b ⊓ d)`. -/
theorem not_isDistribLattice_fig6 : ¬ IsDistribLattice Fig6 :=
  not_isDistribLattice_of_witness .b .c .d fun h ↦ nomatch h

end Papers.arxiv_2306_09958
