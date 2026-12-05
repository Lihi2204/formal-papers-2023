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

public import Mathlib.Order.Disjoint
public import Mathlib.Order.Sublattice
public import Papers.arxiv_2301_02205.FiniteModels

/-!
# Finite Examples for Unsharp Negation (Figures 1–3)

This module formalizes Examples 3.2, 3.3, and 3.5 on the finite Hasse-diagram models `Fig1`,
`Fig2`, and `Fig3` from Section 3 of Ivan Chajda and Helmut Länger, *The logic with unsharp
implication and negation* (`arXiv:2301.02205v1`), under standard Lean axioms. Carrier definitions
live in `Papers/arxiv_2301_02205/FiniteModels.lean`, and Section 4 implication examples live in
`Papers/arxiv_2301_02205/ExamplesImplication.lean`.

## Main declarations

- Example 3.2 (`Fig1`, `main.tex:151-185`):
  - `Papers.arxiv_2301_02205.setUnsharpNeg_fig1_bc`,
  - `Papers.arxiv_2301_02205.setUnsharpNeg_unsharpNeg_fig1_a`,
  - `Papers.arxiv_2301_02205.isSharp_fig1_a`,
  - `Papers.arxiv_2301_02205.unsharpNeg_fig1_bot`,
  - `Papers.arxiv_2301_02205.setInf_fig1_a_unsharpNeg_inf`,
  - `Papers.arxiv_2301_02205.setInf_fig1_a_unsharpNeg_b`,
  - `Papers.arxiv_2301_02205.not_setStrongLe_fig1_a_b`.
- Example 3.3 (`Fig2`, `main.tex:187-248`):
  - `Papers.arxiv_2301_02205.isSharp_fig2_a`,
  - `Papers.arxiv_2301_02205.isSharp_fig2_f`,
  - `Papers.arxiv_2301_02205.unsharpNeg_fig2_e`,
  - `Papers.arxiv_2301_02205.unsharpNeg_fig2_d`,
  - `Papers.arxiv_2301_02205.setInf_unsharpNeg_fig2_a_e_ne`,
  - `Papers.arxiv_2301_02205.exists_fig2_setInf_unsharpNeg_ne`,
  - `Papers.arxiv_2301_02205.isCompl_fig2_e_d`,
  - `Papers.arxiv_2301_02205.fig2ComplementedSublattice`,
  - `Papers.arxiv_2301_02205.not_setStrongLe_fig2_a_a`.
- Example 3.5 (`Fig3`, `main.tex:264-313`):
  - `Papers.arxiv_2301_02205.not_isSharp_fig3_a`,
  - `Papers.arxiv_2301_02205.setUnsharpNeg_twice_unsharpNeg_fig3_a`,
  - `Papers.arxiv_2301_02205.isSharp_fig3_b`,
  - `Papers.arxiv_2301_02205.setUnsharpNeg_twice_setInf_fig3_a_b`,
  - `Papers.arxiv_2301_02205.setUnsharpNeg_twice_setInf_fig3_c_f`,
  - `Papers.arxiv_2301_02205.fig3_zero_b_ne_setInf_unsharpNeg_e_f`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 149–248 (Remark after
  Theorem 3.1, Examples 3.2–3.3, Figures 1–2) and lines 264–313 (Example 3.5, Figure 3).

## Formalization Notes

- Line 149 asserts $x^0 \wedge y^0 \le (x \wedge y)^0$ under strong subset inequality
  (`Order.SetStrongLe`); refuted on `Fig1` (`not_setStrongLe_fig1_a_b`) and `Fig2`
  (`not_setStrongLe_fig2_a_a`).
- Line 310 prints `= e^0 \wedge f^0` at the end of the display for $\{0, b\}$ in `Fig3`; actually
  $e^0 \wedge f^0 = \{0\} \ne \{0, b\}$, while $c^0 \wedge f^0 = \{0, b\}$
  (`fig3_zero_b_ne_setInf_unsharpNeg_e_f`).
-/

public section

namespace Papers.arxiv_2301_02205

open PaperLib

/-! ### Example 3.2: Unsharp Negation on `Fig1` -/

section Fig1Examples

/-- In `Fig1`, `a^0 = {b, c}`. -/
@[simp]
theorem unsharpNeg_fig1_a : unsharpNeg Fig1.a = {.b, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig1, Finset.coe_inj]
  decide

/-- In `Fig1`, `b^0 = {a, c}`. -/
@[simp]
theorem unsharpNeg_fig1_b : unsharpNeg Fig1.b = {.a, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig1, Finset.coe_inj]
  decide

/-- In `Fig1`, `c^0 = {a, b}`. -/
@[simp]
theorem unsharpNeg_fig1_c : unsharpNeg Fig1.c = {.a, .b} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig1, Finset.coe_inj]
  decide

/-- In `Fig1`, `{b, c}^0 = {a}`. -/
theorem setUnsharpNeg_fig1_bc : setUnsharpNeg ({Fig1.b, Fig1.c} : Set Fig1) = {.a} := by
  rw [← finset_coe_pair_fig1, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig1, Finset.coe_inj]
  decide

/-- In `Fig1`, `a^{00} = {a}`. -/
theorem setUnsharpNeg_unsharpNeg_fig1_a : setUnsharpNeg (unsharpNeg Fig1.a) = {.a} := by
  rw [unsharpNeg_fig1_a, setUnsharpNeg_fig1_bc]

/-- The element `Fig1.a` is sharp. -/
theorem isSharp_fig1_a : IsSharp Fig1.a :=
  isSharp_iff.mpr setUnsharpNeg_unsharpNeg_fig1_a

/-- In `Fig1`, `⊥^0 = {a, b, c}`. -/
theorem unsharpNeg_fig1_bot : unsharpNeg (⊥ : Fig1) = {.a, .b, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_triple_fig1, Finset.coe_inj]
  decide

/-- In `Fig1`, `{a} ∧ (a ⊓ b)^0 = {zero, a}`. -/
theorem setInf_fig1_a_unsharpNeg_inf :
    setInf ({Fig1.a} : Set Fig1) (unsharpNeg (Fig1.a ⊓ Fig1.b)) = {.zero, .a} := by
  have hab : Fig1.a ⊓ Fig1.b = ⊥ := rfl
  rw [hab, unsharpNeg_fig1_bot, ← finset_coe_pair_fig1 .zero .a,
    ← finset_coe_singleton_fig1 .a, ← finset_coe_triple_fig1 .a .b .c,
    ← coe_finSetInf, Finset.coe_inj]
  decide

/-- In `Fig1`, `{a} ∧ ⊥^0 = {zero, a}`. -/
theorem setInf_fig1_a_unsharpNeg_bot :
    setInf ({Fig1.a} : Set Fig1) (unsharpNeg (⊥ : Fig1)) = {.zero, .a} := by
  rw [unsharpNeg_fig1_bot, ← finset_coe_pair_fig1 .zero .a, ← finset_coe_singleton_fig1 .a,
    ← finset_coe_triple_fig1 .a .b .c, ← coe_finSetInf, Finset.coe_inj]
  decide

/-- In `Fig1`, `{a} ∧ b^0 = {zero, a}`. -/
theorem setInf_fig1_a_unsharpNeg_b :
    setInf ({Fig1.a} : Set Fig1) (unsharpNeg Fig1.b) = {.zero, .a} := by
  rw [unsharpNeg_fig1_b, ← finset_coe_pair_fig1 .zero .a, ← finset_coe_singleton_fig1 .a,
    ← finset_coe_pair_fig1 .a .c, ← coe_finSetInf, Finset.coe_inj]
  decide

/-- In `Fig1`, `a^0 ∧ b^0 = {zero, c}`. -/
theorem setInf_unsharpNeg_fig1_a_b :
    setInf (unsharpNeg Fig1.a) (unsharpNeg Fig1.b) = {.zero, .c} := by
  rw [unsharpNeg_fig1_a, unsharpNeg_fig1_b, ← finset_coe_pair_fig1 .b .c,
    ← finset_coe_pair_fig1 .a .c, ← coe_finSetInf, ← finset_coe_pair_fig1 .zero .c,
    Finset.coe_inj]
  decide

/-- Counterexample in `Fig1` to the strong subset inequality `a^0 ∧ b^0 ≤ (a ⊓ b)^0`:
`c ∈ a^0 ∧ b^0` and `a ∈ (a ⊓ b)^0`, whereas `¬ c ≤ a`. -/
theorem not_setStrongLe_fig1_a_b :
    ¬ Order.SetStrongLe (setInf (unsharpNeg Fig1.a) (unsharpNeg Fig1.b))
        (unsharpNeg (Fig1.a ⊓ Fig1.b)) := by
  have hab : Fig1.a ⊓ Fig1.b = ⊥ := rfl
  rw [setInf_unsharpNeg_fig1_a_b, hab, unsharpNeg_fig1_bot, ← finset_coe_pair_fig1 .zero .c,
    ← finset_coe_triple_fig1 .a .b .c, setStrongLe_coe_iff]
  decide

/-- On `Fig1`, the cofinality relation `a^0 ∧ b^0 ≤₁ (a ⊓ b)^0` holds. -/
theorem isCofinalFor_fig1_a_b :
    IsCofinalFor (setInf (unsharpNeg Fig1.a) (unsharpNeg Fig1.b))
      (unsharpNeg (Fig1.a ⊓ Fig1.b)) := by
  have hab : Fig1.a ⊓ Fig1.b = ⊥ := rfl
  rw [setInf_unsharpNeg_fig1_a_b, hab, unsharpNeg_fig1_bot, ← finset_coe_pair_fig1 .zero .c,
    ← finset_coe_triple_fig1 .a .b .c, isCofinalFor_coe_iff]
  decide

end Fig1Examples

/-! ### Example 3.3: Unsharp Negation on `Fig2` -/

section Fig2Examples

/-- In `Fig2`, `a^0 = {g, h}`. -/
@[simp]
theorem unsharpNeg_fig2_a : unsharpNeg Fig2.a = {.g, .h} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig2, Finset.coe_inj]
  decide

/-- In `Fig2`, `{g, h}^0 = {a}`. -/
theorem setUnsharpNeg_fig2_gh : setUnsharpNeg ({Fig2.g, Fig2.h} : Set Fig2) = {.a} := by
  rw [← finset_coe_pair_fig2, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig2, Finset.coe_inj]
  decide

/-- The element `Fig2.a` is sharp (`a^{00} = {a}`). -/
theorem isSharp_fig2_a : IsSharp Fig2.a := by
  rw [isSharp_iff, unsharpNeg_fig2_a, setUnsharpNeg_fig2_gh]

/-- In `Fig2`, `f^0 = {b, c}`. -/
@[simp]
theorem unsharpNeg_fig2_f : unsharpNeg Fig2.f = {.b, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig2, Finset.coe_inj]
  decide

/-- In `Fig2`, `{b, c}^0 = {f}`. -/
theorem setUnsharpNeg_fig2_bc : setUnsharpNeg ({Fig2.b, Fig2.c} : Set Fig2) = {.f} := by
  rw [← finset_coe_pair_fig2, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig2, Finset.coe_inj]
  decide

/-- The element `Fig2.f` is sharp (`f^{00} = {f}`). -/
theorem isSharp_fig2_f : IsSharp Fig2.f := by
  rw [isSharp_iff, unsharpNeg_fig2_f, setUnsharpNeg_fig2_bc]

/-- In `Fig2`, `e^0 = {d}`. -/
@[simp]
theorem unsharpNeg_fig2_e : unsharpNeg Fig2.e = {.d} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_singleton_fig2, Finset.coe_inj]
  decide

/-- In `Fig2`, `d^0 = {e}`. -/
@[simp]
theorem unsharpNeg_fig2_d : unsharpNeg Fig2.d = {.e} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_singleton_fig2, Finset.coe_inj]
  decide

/-- In `Fig2`, `a^0 ∧ e^0 = {d}`. -/
theorem setInf_unsharpNeg_fig2_a_e :
    setInf (unsharpNeg Fig2.a) (unsharpNeg Fig2.e) = {.d} := by
  rw [unsharpNeg_fig2_a, unsharpNeg_fig2_e, ← finset_coe_pair_fig2 .g .h,
    ← finset_coe_singleton_fig2 .d, ← coe_finSetInf, Finset.coe_inj]
  decide

/-- In `Fig2`, `(a ⊓ e)^0 = {g, h}`. -/
theorem unsharpNeg_fig2_a_inf_e : unsharpNeg (Fig2.a ⊓ Fig2.e) = {.g, .h} := by
  have hae : Fig2.a ⊓ Fig2.e = Fig2.a := rfl
  rw [hae, unsharpNeg_fig2_a]

/-- In `Fig2`, `a^0 ∧ e^0 = {d} ≠ {g, h} = (a ⊓ e)^0`. -/
theorem setInf_unsharpNeg_fig2_a_e_ne :
    ({Fig2.d} : Set Fig2) ≠ {.g, .h} ∧
      setInf (unsharpNeg Fig2.a) (unsharpNeg Fig2.e) ≠ unsharpNeg (Fig2.a ⊓ Fig2.e) := by
  have hne : ({Fig2.d} : Set Fig2) ≠ {.g, .h} := by
    rw [← finset_coe_singleton_fig2 .d, ← finset_coe_pair_fig2 .g .h, Ne, Finset.coe_inj]
    decide
  refine ⟨hne, ?_⟩
  rw [setInf_unsharpNeg_fig2_a_e, unsharpNeg_fig2_a_inf_e]
  exact hne

/-- The identity `x^0 ∧ y^0 = (x ⊓ y)^0` fails in the bounded modular lattice `Fig2`. -/
theorem exists_fig2_setInf_unsharpNeg_ne :
    ∃ x y : Fig2, setInf (unsharpNeg x) (unsharpNeg y) ≠ unsharpNeg (x ⊓ y) :=
  ⟨.a, .e, setInf_unsharpNeg_fig2_a_e_ne.2⟩

/-- In `Fig2`, `e ⊓ d = ⊥` and `e ⊔ d = ⊤`, so `e` and `d` are lattice complements. -/
theorem isCompl_fig2_e_d :
    Fig2.e ⊓ Fig2.d = ⊥ ∧ Fig2.e ⊔ Fig2.d = ⊤ ∧ IsCompl Fig2.e Fig2.d :=
  ⟨rfl, rfl, IsCompl.of_eq rfl rfl⟩

/-- The four-element sublattice `{zero, d, e, one}` of `Fig2`. -/
@[expose]
def fig2ComplementedSublattice : Sublattice Fig2 where
  carrier := {.zero, .d, .e, .one}
  supClosed' := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  infClosed' := by
    rintro x (rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

/-- Explicit carrier of `fig2ComplementedSublattice`. -/
@[simp]
theorem coe_fig2ComplementedSublattice :
    (fig2ComplementedSublattice : Set Fig2) = {.zero, .d, .e, .one} := rfl

/-- Bounded order structure on the sublattice `{zero, d, e, one}` of `Fig2`. -/
instance instBoundedOrderFig2ComplementedSublattice :
    BoundedOrder fig2ComplementedSublattice where
  bot := ⟨.zero, Set.mem_insert _ _⟩
  bot_le x := show Fig2.zero ≤ x.1 from bot_le
  top := ⟨.one, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  le_top x := show x.1 ≤ Fig2.one from le_top

/-- The sublattice `{zero, d, e, one}` of `Fig2` is a complemented lattice. -/
instance instComplementedLatticeFig2Sublattice :
    ComplementedLattice fig2ComplementedSublattice := by
  rw [complementedLattice_iff]
  rintro ⟨x, hx⟩
  change x ∈ ({Fig2.zero, .d, .e, .one} : Set Fig2) at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨⟨.one, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩,
      IsCompl.of_eq (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · exact ⟨⟨.e, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))⟩,
      IsCompl.of_eq (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · exact ⟨⟨.d, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩,
      IsCompl.of_eq (Subtype.ext rfl) (Subtype.ext rfl)⟩
  · exact ⟨⟨.zero, Set.mem_insert _ _⟩,
      IsCompl.of_eq (Subtype.ext rfl) (Subtype.ext rfl)⟩

/-- Even in the bounded modular lattice `Fig2` with `x = y = a`, the strong subset inequality
`a^0 ∧ a^0 ≤ (a ⊓ a)^0` fails. -/
theorem not_setStrongLe_fig2_a_a :
    ¬ Order.SetStrongLe (setInf (unsharpNeg Fig2.a) (unsharpNeg Fig2.a))
        (unsharpNeg (Fig2.a ⊓ Fig2.a)) := by
  have haa : Fig2.a ⊓ Fig2.a = Fig2.a := inf_idem _
  rw [haa, unsharpNeg_fig2_a, ← finset_coe_pair_fig2 .g .h, ← coe_finSetInf, setStrongLe_coe_iff]
  decide

end Fig2Examples

/-! ### Example 3.5: Unsharp Negation on `Fig3` -/

section Fig3Examples

/-- In `Fig3`, `a^0 = {b, c}`. -/
@[simp]
theorem unsharpNeg_fig3_a : unsharpNeg Fig3.a = {.b, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `{b, c}^0 = {f}`. -/
theorem setUnsharpNeg_fig3_bc : setUnsharpNeg ({Fig3.b, Fig3.c} : Set Fig3) = {.f} := by
  rw [← finset_coe_pair_fig3, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `a^{00} = {f}`. -/
theorem setUnsharpNeg_unsharpNeg_fig3_a : setUnsharpNeg (unsharpNeg Fig3.a) = {.f} := by
  rw [unsharpNeg_fig3_a, setUnsharpNeg_fig3_bc]

/-- The element `Fig3.a` is not sharp (`a^{00} = {f} ≠ {a}`). -/
theorem not_isSharp_fig3_a : ¬ IsSharp Fig3.a := by
  rw [isSharp_iff, setUnsharpNeg_unsharpNeg_fig3_a, Set.singleton_eq_singleton_iff]
  decide

/-- In `Fig3`, `f^0 = {b, c}`. -/
@[simp]
theorem unsharpNeg_fig3_f : unsharpNeg Fig3.f = {.b, .c} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `a^{000} = f^0 = {b, c} = a^0`. -/
theorem setUnsharpNeg_twice_unsharpNeg_fig3_a :
    setUnsharpNeg (setUnsharpNeg (unsharpNeg Fig3.a)) = unsharpNeg Fig3.f ∧
      unsharpNeg Fig3.f = {.b, .c} ∧
      setUnsharpNeg (setUnsharpNeg (unsharpNeg Fig3.a)) = unsharpNeg Fig3.a := by
  rw [setUnsharpNeg_unsharpNeg_fig3_a, setUnsharpNeg_singleton, unsharpNeg_fig3_f,
    unsharpNeg_fig3_a]
  exact ⟨rfl, rfl, rfl⟩

/-- In `Fig3`, `b^0 = {c, f}`. -/
@[simp]
theorem unsharpNeg_fig3_b : unsharpNeg Fig3.b = {.c, .f} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `{c, f}^0 = {b}`. -/
theorem setUnsharpNeg_fig3_cf : setUnsharpNeg ({Fig3.c, Fig3.f} : Set Fig3) = {.b} := by
  rw [← finset_coe_pair_fig3, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig3, Finset.coe_inj]
  decide

/-- The element `Fig3.b` is sharp (`b^{00} = {b}`). -/
theorem isSharp_fig3_b : IsSharp Fig3.b := by
  rw [isSharp_iff, unsharpNeg_fig3_b, setUnsharpNeg_fig3_cf]

/-- In `Fig3`, `c^0 = {b, f}`. -/
@[simp]
theorem unsharpNeg_fig3_c : unsharpNeg Fig3.c = {.b, .f} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `a^0 ∧ b^0 = {zero, c}`. -/
theorem setInf_unsharpNeg_fig3_a_b :
    setInf (unsharpNeg Fig3.a) (unsharpNeg Fig3.b) = {.zero, .c} := by
  rw [unsharpNeg_fig3_a, unsharpNeg_fig3_b, ← finset_coe_pair_fig3 .b .c,
    ← finset_coe_pair_fig3 .c .f, ← coe_finSetInf, ← finset_coe_pair_fig3 .zero .c,
    Finset.coe_inj]
  decide

/-- In `Fig3`, `{zero, c}^0 = {b, f}`. -/
theorem setUnsharpNeg_fig3_zero_c : setUnsharpNeg ({Fig3.zero, Fig3.c} : Set Fig3) = {.b, .f} := by
  rw [← finset_coe_pair_fig3, ← coe_finSetUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `(a^0 ∧ b^0)^{00} = {c} ≠ {zero, c} = a^0 ∧ b^0`. -/
theorem setUnsharpNeg_twice_setInf_fig3_a_b :
    setUnsharpNeg (setUnsharpNeg (setInf (unsharpNeg Fig3.a) (unsharpNeg Fig3.b))) = {.c} ∧
      setUnsharpNeg (setUnsharpNeg (setInf (unsharpNeg Fig3.a) (unsharpNeg Fig3.b))) ≠
        setInf (unsharpNeg Fig3.a) (unsharpNeg Fig3.b) := by
  have hbf : setUnsharpNeg ({Fig3.b, Fig3.f} : Set Fig3) = {.c} := by
    rw [← finset_coe_pair_fig3, ← coe_finSetUnsharpNeg, ← finset_coe_singleton_fig3,
      Finset.coe_inj]
    decide
  rw [setInf_unsharpNeg_fig3_a_b, setUnsharpNeg_fig3_zero_c, hbf]
  refine ⟨rfl, ?_⟩
  rw [← finset_coe_pair_fig3 .zero .c, ← finset_coe_singleton_fig3 .c, Ne, Finset.coe_inj]
  decide

/-- In `Fig3`, `c^0 ∧ f^0 = {zero, b}`. -/
theorem setInf_unsharpNeg_fig3_c_f :
    setInf (unsharpNeg Fig3.c) (unsharpNeg Fig3.f) = {.zero, .b} := by
  rw [unsharpNeg_fig3_c, unsharpNeg_fig3_f, ← finset_coe_pair_fig3 .b .f,
    ← finset_coe_pair_fig3 .b .c, ← coe_finSetInf, ← finset_coe_pair_fig3 .zero .b,
    Finset.coe_inj]
  decide

/-- In `Fig3`, `(c^0 ∧ f^0)^{00} = {b} ≠ {zero, b}`. -/
theorem setUnsharpNeg_twice_setInf_fig3_c_f :
    setUnsharpNeg (setUnsharpNeg (setInf (unsharpNeg Fig3.c) (unsharpNeg Fig3.f))) = {.b} ∧
      ({Fig3.b} : Set Fig3) ≠ {.zero, .b} := by
  have hzb : setUnsharpNeg ({Fig3.zero, Fig3.b} : Set Fig3) = {.c, .f} := by
    rw [← finset_coe_pair_fig3, ← coe_finSetUnsharpNeg, ← finset_coe_pair_fig3, Finset.coe_inj]
    decide
  rw [setInf_unsharpNeg_fig3_c_f, hzb, setUnsharpNeg_fig3_cf]
  refine ⟨rfl, ?_⟩
  rw [← finset_coe_pair_fig3 .zero .b, ← finset_coe_singleton_fig3 .b, Ne, Finset.coe_inj]
  decide

/-- In `Fig3`, `e^0 = {zero}`. -/
@[simp]
theorem unsharpNeg_fig3_e : unsharpNeg Fig3.e = {.zero} := by
  rw [← coe_finUnsharpNeg, ← finset_coe_singleton_fig3, Finset.coe_inj]
  decide

/-- In `Fig3`, `e^0 ∧ f^0 = {zero}`. -/
theorem setInf_unsharpNeg_fig3_e_f :
    setInf (unsharpNeg Fig3.e) (unsharpNeg Fig3.f) = {.zero} := by
  rw [unsharpNeg_fig3_e, unsharpNeg_fig3_f, ← finset_coe_singleton_fig3 .zero,
    ← finset_coe_pair_fig3 .b .c, ← coe_finSetInf, Finset.coe_inj]
  decide

/-- Refutation of `{zero, b} = e^0 ∧ f^0` on `Fig3`, contrasted with `{zero, b} = c^0 ∧ f^0`. -/
theorem fig3_zero_b_ne_setInf_unsharpNeg_e_f :
    ({Fig3.zero, Fig3.b} : Set Fig3) ≠ setInf (unsharpNeg Fig3.e) (unsharpNeg Fig3.f) ∧
      ({Fig3.zero, Fig3.b} : Set Fig3) = setInf (unsharpNeg Fig3.c) (unsharpNeg Fig3.f) := by
  refine ⟨?_, setInf_unsharpNeg_fig3_c_f.symm⟩
  rw [setInf_unsharpNeg_fig3_e_f, ← finset_coe_pair_fig3 .zero .b,
    ← finset_coe_singleton_fig3 .zero, Ne, Finset.coe_inj]
  decide

end Fig3Examples

end Papers.arxiv_2301_02205
