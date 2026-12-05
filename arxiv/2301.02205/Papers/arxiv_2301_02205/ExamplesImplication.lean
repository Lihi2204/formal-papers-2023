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

public import Papers.arxiv_2301_02205.FiniteModels

/-!
# Finite Models for Unsharp Implication (Figures 1, 3, and 4)

This module formalizes the unsharp implication operation tables and concrete evaluations from
Section 4 of Ivan Chajda and Helmut Länger, *The logic with unsharp implication and negation*
(`arXiv:2301.02205v1`), under standard Lean axioms, building on the finite carriers `Fig1`, `Fig3`,
and `Fig4` defined in `Papers/arxiv_2301_02205/FiniteModels.lean`.

## Main declarations

- Figure 1 (`Fig1`, `main.tex:366-378`, Example 4.1):
  - `Papers.arxiv_2301_02205.fig1ImpTable`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig1_eq_table`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig1_valid_entries`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig1_a_c`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig1_a_c_ne_ab`.
- Figure 3 (`Fig3`, `main.tex:380-397`, Example 4.2):
  - `Papers.arxiv_2301_02205.fig3ImpTable`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig3_eq_table`.
- Figure 4 (`Fig4`, `main.tex:441-486, 538-546`, Examples 4.4 and 4.7):
  - `Papers.arxiv_2301_02205.unsharpImp_fig4_d_e`,
  - `Papers.arxiv_2301_02205.setUnsharpImp_fig4_ef_e`,
  - `Papers.arxiv_2301_02205.setUnsharpImp_unsharpImp_fig4_d_e`,
  - `Papers.arxiv_2301_02205.setInf_fig4_d_unsharpImp_d_e`,
  - `Papers.arxiv_2301_02205.setInf_unsharpImp_fig4_d_e_e`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig4_d_e_ne_singleton`,
  - `Papers.arxiv_2301_02205.setInf_unsharpImp_fig4_d_e_ne_singleton`,
  - `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpImp_fig4_d_e`,
  - `Papers.arxiv_2301_02205.unsharpImp_fig4_d_inf_e_f`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 366–397 (Examples
  4.1–4.2), 441–486 (Example 4.4, Figure 4), and 538–546 (Example 4.7).
-/

public section

namespace Papers.arxiv_2301_02205

open PaperLib

/-! ### Figure 1 Operation Table (Example 4.1) -/

section Fig1Implication

/-- Operation table of unsharp implication `x → y` on `Fig1`. -/
def fig1ImpTable : Fig1 → Fig1 → Set Fig1
  | .zero, _ => {.a, .b, .c}
  | .a, .a => {.a, .b, .c}
  | .a, _ => {.b, .c}
  | .b, .b => {.a, .b, .c}
  | .b, _ => {.a, .c}
  | .c, .c => {.a, .b, .c}
  | .c, _ => {.a, .b}

/-- Explicit characterization of `fig1ImpTable`. -/
theorem fig1ImpTable_def (x y : Fig1) :
    fig1ImpTable x y =
      match x, y with
      | .zero, _ => {.a, .b, .c}
      | .a, .a => {.a, .b, .c}
      | .a, _ => {.b, .c}
      | .b, .b => {.a, .b, .c}
      | .b, _ => {.a, .c}
      | .c, .c => {.a, .b, .c}
      | .c, _ => {.a, .b} := by
  cases x <;> cases y <;> rfl

private lemma fig1_match_decide (x y : Fig1) :
    (finUnsharpImp x y : Set Fig1) = fig1ImpTable x y := by
  cases x <;> cases y
  all_goals
    first
    | (rw [fig1ImpTable_def, ← finset_coe_triple_fig1 .a .b .c, Finset.coe_inj]; decide)
    | (rw [fig1ImpTable_def, ← finset_coe_pair_fig1 .b .c, Finset.coe_inj]; decide)
    | (rw [fig1ImpTable_def, ← finset_coe_pair_fig1 .a .c, Finset.coe_inj]; decide)
    | (rw [fig1ImpTable_def, ← finset_coe_pair_fig1 .a .b, Finset.coe_inj]; decide)

/-- Complete $4 \times 4$ operation table for `unsharpImp` on `Fig1`. -/
theorem unsharpImp_fig1_eq_table (x y : Fig1) : unsharpImp x y = fig1ImpTable x y := by
  rw [← coe_finUnsharpImp]
  exact fig1_match_decide x y

/-- All 15 valid entries of the printed `unsharpImp` table on `Fig1`. -/
theorem unsharpImp_fig1_valid_entries :
    (∀ y : Fig1, unsharpImp .zero y = {.a, .b, .c}) ∧
      unsharpImp Fig1.a .zero = {.b, .c} ∧
      unsharpImp Fig1.a .a = {.a, .b, .c} ∧
      unsharpImp Fig1.a .b = {.b, .c} ∧
      unsharpImp Fig1.b .zero = {.a, .c} ∧
      unsharpImp Fig1.b .a = {.a, .c} ∧
      unsharpImp Fig1.b .b = {.a, .b, .c} ∧
      unsharpImp Fig1.b .c = {.a, .c} ∧
      unsharpImp Fig1.c .zero = {.a, .b} ∧
      unsharpImp Fig1.c .a = {.a, .b} ∧
      unsharpImp Fig1.c .b = {.a, .b} ∧
      unsharpImp Fig1.c .c = {.a, .b, .c} := by
  refine ⟨fun y ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases y <;> exact unsharpImp_fig1_eq_table .zero _
  all_goals exact unsharpImp_fig1_eq_table _ _

/-- Sharp value of the `(a, c)` implication entry on `Fig1`: `a → c = {b, c}`. -/
@[simp]
theorem unsharpImp_fig1_a_c : unsharpImp Fig1.a Fig1.c = {.b, .c} :=
  unsharpImp_fig1_eq_table .a .c

/-- Refutation of `a → c = {a, b}` on `Fig1`, witnessed by `a ⊓ a = a ≰ c`. -/
theorem unsharpImp_fig1_a_c_ne_ab :
    (Fig1.a ⊓ Fig1.a = Fig1.a ∧ ¬ Fig1.a ≤ Fig1.c) ∧
      unsharpImp Fig1.a Fig1.c ≠ {.a, .b} := by
  refine ⟨⟨rfl, by decide⟩, fun h ↦ ?_⟩
  have ha : Fig1.a ∈ unsharpImp Fig1.a Fig1.c := by
    rw [h]
    exact Set.mem_insert Fig1.a _
  exact absurd (inf_le_of_mem_unsharpImp ha) (by decide)

end Fig1Implication

/-! ### Figure 3 Operation Table (Example 4.2) -/

section Fig3Implication

/-- Complete $9 \times 9$ operation table of unsharp implication `x → y` on `Fig3`. -/
def fig3ImpTable : Fig3 → Fig3 → Set Fig3
  | .zero, _ => {.one}
  | .a, .zero | .a, .b | .a, .c => {.b, .c}
  | .a, _ => {.one}
  | .b, .b | .b, .e | .b, .g | .b, .one => {.one}
  | .b, _ => {.c, .f}
  | .c, .c | .c, .e | .c, .g | .c, .one => {.one}
  | .c, _ => {.b, .f}
  | .d, .zero | .d, .b | .d, .c => {.b, .c}
  | .d, .a | .d, .e | .d, .g => {.g}
  | .d, _ => {.one}
  | .e, .zero => {.zero}
  | .e, .a | .e, .d | .e, .f => {.f}
  | .e, .b => {.b}
  | .e, .c => {.c}
  | .e, _ => {.one}
  | .f, .zero | .f, .b | .f, .c => {.b, .c}
  | .f, .a | .f, .e | .f, .g => {.g}
  | .f, .d => {.d, .g}
  | .f, _ => {.one}
  | .g, .zero => {.zero}
  | .g, .a | .g, .d | .g, .f => {.f}
  | .g, .b => {.b}
  | .g, .c => {.c}
  | .g, .e => {.e, .f}
  | .g, _ => {.one}
  | .one, y => {y}

/-- Explicit characterization of `fig3ImpTable`. -/
theorem fig3ImpTable_def (x y : Fig3) :
    fig3ImpTable x y =
      match x, y with
      | .zero, _ => {.one}
      | .a, .zero | .a, .b | .a, .c => {.b, .c}
      | .a, _ => {.one}
      | .b, .b | .b, .e | .b, .g | .b, .one => {.one}
      | .b, _ => {.c, .f}
      | .c, .c | .c, .e | .c, .g | .c, .one => {.one}
      | .c, _ => {.b, .f}
      | .d, .zero | .d, .b | .d, .c => {.b, .c}
      | .d, .a | .d, .e | .d, .g => {.g}
      | .d, _ => {.one}
      | .e, .zero => {.zero}
      | .e, .a | .e, .d | .e, .f => {.f}
      | .e, .b => {.b}
      | .e, .c => {.c}
      | .e, _ => {.one}
      | .f, .zero | .f, .b | .f, .c => {.b, .c}
      | .f, .a | .f, .e | .f, .g => {.g}
      | .f, .d => {.d, .g}
      | .f, _ => {.one}
      | .g, .zero => {.zero}
      | .g, .a | .g, .d | .g, .f => {.f}
      | .g, .b => {.b}
      | .g, .c => {.c}
      | .g, .e => {.e, .f}
      | .g, _ => {.one}
      | .one, y => {y} := by
  cases x <;> cases y <;> rfl

private lemma fig3_match_decide (x y : Fig3) :
    (finUnsharpImp x y : Set Fig3) = fig3ImpTable x y := by
  rw [fig3ImpTable_def]
  cases x <;> cases y <;> dsimp only
  all_goals
    first
    | (rw [← finset_coe_singleton_fig3, Finset.coe_inj]; decide)
    | (rw [← finset_coe_pair_fig3, Finset.coe_inj]; decide)

/-- Verification of all 81 entries of the `unsharpImp` table on `Fig3`. -/
theorem unsharpImp_fig3_eq_table (x y : Fig3) : unsharpImp x y = fig3ImpTable x y := by
  rw [← coe_finUnsharpImp]
  exact fig3_match_decide x y

end Fig3Implication

/-! ### Figure 4 Implication Evaluations (Examples 4.4 and 4.7) -/

section Fig4Implication

/-- In `Fig4`, `d → e = {e, f}`. -/
@[simp]
theorem unsharpImp_fig4_d_e : unsharpImp Fig4.d Fig4.e = {.e, .f} := by
  rw [← coe_finUnsharpImp, ← finset_coe_pair_fig4, Finset.coe_inj]
  decide

/-- In `Fig4`, `{e, f} → {e} = {d, e}`. -/
theorem setUnsharpImp_fig4_ef_e :
    setUnsharpImp ({Fig4.e, Fig4.f} : Set Fig4) {.e} = {.d, .e} := by
  rw [← finset_coe_pair_fig4 .e .f, ← finset_coe_pair_fig4 .d .e,
    ← finset_coe_singleton_fig4 .e, ← coe_finSetUnsharpImp, Finset.coe_inj]
  decide

/-- In `Fig4`, `(d → e) → {e} = {d, e}` and `{e} ≤₁ {d, e}`. -/
theorem setUnsharpImp_unsharpImp_fig4_d_e :
    setUnsharpImp (unsharpImp Fig4.d Fig4.e) {.e} = {.d, .e} ∧
      IsCofinalFor ({Fig4.e} : Set Fig4) {.d, .e} := by
  rw [unsharpImp_fig4_d_e, setUnsharpImp_fig4_ef_e]
  refine ⟨rfl, ?_⟩
  rw [← finset_coe_pair_fig4 .d .e, ← finset_coe_singleton_fig4 .e, isCofinalFor_coe_iff]
  decide

/-- In `Fig4`, `{d} ∧ (d → e) = {c}` and `d ⊓ e = c`. -/
theorem setInf_fig4_d_unsharpImp_d_e :
    setInf ({Fig4.d} : Set Fig4) (unsharpImp Fig4.d Fig4.e) = {.c} ∧
      Fig4.d ⊓ Fig4.e = .c := by
  refine ⟨?_, rfl⟩
  rw [unsharpImp_fig4_d_e, ← finset_coe_singleton_fig4 .d, ← finset_coe_pair_fig4 .e .f,
    ← coe_finSetInf, ← finset_coe_singleton_fig4 .c, Finset.coe_inj]
  decide

/-- In `Fig4`, `(d → e) ∧ {e} = {c, e}` and `{c, e} ≈₁ {e}`. -/
theorem setInf_unsharpImp_fig4_d_e_e :
    setInf (unsharpImp Fig4.d Fig4.e) {.e} = {.c, .e} ∧
      Order.CofinalEquiv ({Fig4.c, Fig4.e} : Set Fig4) {.e} := by
  refine ⟨?_, ?_⟩
  · rw [unsharpImp_fig4_d_e, ← finset_coe_pair_fig4 .e .f, ← finset_coe_pair_fig4 .c .e,
      ← finset_coe_singleton_fig4 .e, ← coe_finSetInf, Finset.coe_inj]
    decide
  · rw [← finset_coe_pair_fig4 .c .e, ← finset_coe_singleton_fig4 .e, cofinalEquiv_coe_iff]
    decide

/-- Refutation of `d → e = {e}` on `Fig4`. -/
theorem unsharpImp_fig4_d_e_ne_singleton : unsharpImp Fig4.d Fig4.e ≠ {.e} := by
  rw [unsharpImp_fig4_d_e, ← finset_coe_pair_fig4 .e .f, ← finset_coe_singleton_fig4 .e,
    Ne, Finset.coe_inj]
  decide

/-- Refutation of `(d → e) ∧ {e} = {e}` on `Fig4`: `c ∈ (d → e) ∧ {e}` with `c ≠ e`, while the
cofinal equivalence `(d → e) ∧ {e} ≈₁ {e}` holds. -/
theorem setInf_unsharpImp_fig4_d_e_ne_singleton :
    Fig4.c ∈ setInf (unsharpImp Fig4.d Fig4.e) {.e} ∧
      Fig4.c ≠ Fig4.e ∧
      setInf (unsharpImp Fig4.d Fig4.e) {.e} ≠ {.e} ∧
      Order.CofinalEquiv (setInf (unsharpImp Fig4.d Fig4.e) {.e}) {.e} := by
  have hmem : Fig4.c ∈ setInf (unsharpImp Fig4.d Fig4.e) {.e} := by
    rw [setInf_unsharpImp_fig4_d_e_e.1]
    exact Set.mem_insert Fig4.c _
  have hne : Fig4.c ≠ Fig4.e := by decide
  refine ⟨hmem, hne, fun h ↦ hne (Set.mem_singleton_iff.mp (h ▸ hmem)), ?_⟩
  rw [setInf_unsharpImp_fig4_d_e_e.1]
  exact setInf_unsharpImp_fig4_d_e_e.2

/-- Cofinal equivalence `(d → e) ∧ {e} ≈₁ {e}` in `Fig4`. -/
theorem cofinalEquiv_setInf_unsharpImp_fig4_d_e :
    Order.CofinalEquiv (setInf (unsharpImp Fig4.d Fig4.e) {.e}) {.e} :=
  setInf_unsharpImp_fig4_d_e_ne_singleton.2.2.2

/-- In `Fig4`, `e ⊓ f = c`, `d → (e ⊓ f) = {e, f}`, `d → f = {e, f}`,
`(d → e) ∧ (d → f) = {c, e, f}`, and `{e, f} ≈₁ {c, e, f}`. -/
theorem unsharpImp_fig4_d_inf_e_f :
    Fig4.e ⊓ Fig4.f = .c ∧
      unsharpImp Fig4.d (Fig4.e ⊓ Fig4.f) = {.e, .f} ∧
      unsharpImp Fig4.d Fig4.f = {.e, .f} ∧
      setInf (unsharpImp Fig4.d Fig4.e) (unsharpImp Fig4.d Fig4.f) = {.c, .e, .f} ∧
      Order.CofinalEquiv ({Fig4.e, Fig4.f} : Set Fig4) {.c, .e, .f} := by
  have hef : Fig4.e ⊓ Fig4.f = .c := rfl
  have hdc : unsharpImp Fig4.d Fig4.c = {.e, .f} := by
    rw [← coe_finUnsharpImp, ← finset_coe_pair_fig4 .e .f, Finset.coe_inj]
    decide
  have hdf : unsharpImp Fig4.d Fig4.f = {.e, .f} := by
    rw [← coe_finUnsharpImp, ← finset_coe_pair_fig4 .e .f, Finset.coe_inj]
    decide
  refine ⟨hef, hef ▸ hdc, hdf, ?_, ?_⟩
  · rw [unsharpImp_fig4_d_e, hdf, ← finset_coe_triple_fig4 .c .e .f,
      ← finset_coe_pair_fig4 .e .f, ← coe_finSetInf, Finset.coe_inj]
    decide
  · rw [← finset_coe_triple_fig4 .c .e .f, ← finset_coe_pair_fig4 .e .f, cofinalEquiv_coe_iff]
    decide

end Fig4Implication

end Papers.arxiv_2301_02205
