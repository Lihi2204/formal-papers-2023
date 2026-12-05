module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ignacio García-García, Daniel
   Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio, "Some properties of affine
   $\mathcal C$-semigroups", arXiv:2305.05044, https://arxiv.org/abs/2305.05044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05044.Defs
public import Papers.arxiv_2305_05044.Orders
public import Papers.arxiv_2305_05044.Symmetry
public import Papers.arxiv_2305_05044.IrreducibleTree
public import Papers.arxiv_2305_05044.TreeEnumeration
public import Papers.arxiv_2305_05044.FundamentalGaps
public import Papers.arxiv_2305_05044.FixedFrobenius

import Mathlib.Tactic.FinCases

/-!
# Worked Examples and Counterexamples to Unrepaired Source Statements

This module provides:
1. Concrete worked examples from Sections 3, 5, and 6 of García-García, Marín-Aragón,
   Sánchez-Loureiro, and Vigneron-Tenorio (*Some properties of affine $\mathcal{C}$-semigroups*,
   `arXiv:2305.05044`):
   - **Example 3.1 (`\ref{e:S(f)}`)**: dependence of the root semigroup $S(\mathbf{f})$ on the
     matrix monomial order ($\prec_1$ vs. $\prec_2$).
   - **Section 5 Example**: radical closure $D(X)$ and $\mathcal{C} \setminus X$ for
     $X = \{(2,0), (2,1)\}$.
   - **Section 6 Example**: a $\mathcal{C}$-semigroup with Frobenius vector $\mathbf{f} = (2,1)$.
2. Formal Lean counterexamples on genuine carriers (`AddSubmonoid (Fin p → ℕ)` with
   `IsIntegerCone`, `IsCSemigroup`, and `MonomialOrder`) documenting the four discrepancies
   recorded in `README.md#formalization-notes`:
   - `erratum1_lemma10_missing_frobenius_hypothesis`: uniqueness in Lemma 10 requires
     $F(T) = \mathbf{f}$.
   - `erratum2_unrestricted_multiplicity_outside_idealCone`:
     tree edge definition on line 344 requires restricting the minimum generator to
     $\Lambda_A \cap I_{\mathcal{C}}(\mathbf{f})$ rather than all of $\Lambda_A$.
   - `erratum3_algorithm1_three_mul_ne_f_typo`: line 366 of Algorithm 1 prints
     $3\mathbf{x} \neq \mathbf{f}$ instead of $3\mathbf{x} \neq 2\mathbf{f}$.
   - `erratum4_lex_order_infinite_initial_segment`: finiteness of $\mathcal{N}(S)$ in Lemma 1 and
     $\{\mathbf{s} \in \mathcal{C} \mid \mathbf{s} \preceq \mathbf{f}\}$ in Section 6 requires
     bounded initial segments (`HasFiniteInitialSegments m`).
-/

namespace Papers.arxiv_2305_05044

private lemma addEquiv_symm_apply {p : ℕ} (v : Fin p → ℕ) (i : Fin p) :
    (Finsupp.addEquivFunOnFinite.symm v) i = v i :=
  Finsupp.equivFunOnFinite_symm_apply_apply v i

private lemma degLex_lt_iff_fin1 (a b : Fin 1 → ℕ) :
    ordSyn (MonomialOrder.degLex (σ := Fin 1)) a < ordSyn (MonomialOrder.degLex (σ := Fin 1)) b ↔
      a 0 < b 0 := by
  rw [ordSyn_def, ordSyn_def, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff,
    ofDegLex_toDegLex, ofDegLex_toDegLex]
  have hdeg : ∀ v : Fin 1 → ℕ, (Finsupp.addEquivFunOnFinite.symm v).degree = v 0 := by
    intro v
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [addEquiv_symm_apply, smul_eq_mul, mul_one]
  rw [hdeg a, hdeg b]
  constructor
  · rintro (hlt | ⟨heq, hlex⟩)
    · exact hlt
    · exfalso
      rw [Finsupp.Lex.lt_iff] at hlex
      obtain ⟨i, _, hlt'⟩ := hlex
      fin_cases i
      change (Finsupp.addEquivFunOnFinite.symm a) 0 <
        (Finsupp.addEquivFunOnFinite.symm b) 0 at hlt'
      rw [addEquiv_symm_apply, addEquiv_symm_apply] at hlt'
      omega
  · intro hlt
    exact Or.inl hlt

private lemma degLex_le_iff_fin1 (a b : Fin 1 → ℕ) :
    ordSyn (MonomialOrder.degLex (σ := Fin 1)) a ≤ ordSyn (MonomialOrder.degLex (σ := Fin 1)) b ↔
      a 0 ≤ b 0 := by
  rw [← not_lt, degLex_lt_iff_fin1, not_lt]

private lemma degLex_lt_iff_fin2 (a b : Fin 2 → ℕ) :
    ordSyn (MonomialOrder.degLex (σ := Fin 2)) a < ordSyn (MonomialOrder.degLex (σ := Fin 2)) b ↔
      a 0 + a 1 < b 0 + b 1 ∨ (a 0 + a 1 = b 0 + b 1 ∧ (a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1))) := by
  rw [ordSyn_def, ordSyn_def, MonomialOrder.degLex_lt_iff, Finsupp.DegLex.lt_iff,
    ofDegLex_toDegLex, ofDegLex_toDegLex]
  have hdeg : ∀ v : Fin 2 → ℕ, (Finsupp.addEquivFunOnFinite.symm v).degree = v 0 + v 1 := by
    intro v
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_eq_sum, Fin.sum_univ_two]
    rw [addEquiv_symm_apply, addEquiv_symm_apply, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  rw [hdeg a, hdeg b]
  have hlex : toLex (Finsupp.addEquivFunOnFinite.symm a) <
      toLex (Finsupp.addEquivFunOnFinite.symm b) ↔
      a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1) := by
    rw [Finsupp.Lex.lt_iff]
    constructor
    · rintro ⟨i, hprev, hlt⟩
      fin_cases i
      · left
        change (Finsupp.addEquivFunOnFinite.symm a) 0 <
          (Finsupp.addEquivFunOnFinite.symm b) 0 at hlt
        rwa [addEquiv_symm_apply, addEquiv_symm_apply] at hlt
      · right
        have h0 : (Finsupp.addEquivFunOnFinite.symm a) 0 =
            (Finsupp.addEquivFunOnFinite.symm b) 0 := hprev 0 (by decide)
        have h1 : (Finsupp.addEquivFunOnFinite.symm a) 1 <
            (Finsupp.addEquivFunOnFinite.symm b) 1 := hlt
        rw [addEquiv_symm_apply, addEquiv_symm_apply] at h0 h1
        exact ⟨h0, h1⟩
    · rintro (h0 | ⟨h0, h1⟩)
      · refine ⟨0, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
        change (Finsupp.addEquivFunOnFinite.symm a) 0 < (Finsupp.addEquivFunOnFinite.symm b) 0
        rwa [addEquiv_symm_apply, addEquiv_symm_apply]
      · refine ⟨1, fun j hj ↦ ?_, ?_⟩
        · fin_cases j
          · change (Finsupp.addEquivFunOnFinite.symm a) 0 = (Finsupp.addEquivFunOnFinite.symm b) 0
            rwa [addEquiv_symm_apply, addEquiv_symm_apply]
          · exfalso; simp at hj
        · change (Finsupp.addEquivFunOnFinite.symm a) 1 < (Finsupp.addEquivFunOnFinite.symm b) 1
          rwa [addEquiv_symm_apply, addEquiv_symm_apply]
  rw [hlex]

private lemma degLex_le_iff_fin2 (a b : Fin 2 → ℕ) :
    ordSyn (MonomialOrder.degLex (σ := Fin 2)) a ≤ ordSyn (MonomialOrder.degLex (σ := Fin 2)) b ↔
      a 0 + a 1 < b 0 + b 1 ∨ (a 0 + a 1 = b 0 + b 1 ∧ (a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 ≤ b 1))) := by
  rw [← not_lt, degLex_lt_iff_fin2]
  omega

@[expose] public section

/-! ### 1. Worked examples from Sections 3, 5, and 6 -/

/-- First matrix `M₁ = !![1, 1; 1, 0]` from Example `\ref{e:S(f)}` (Section 3, line 284). -/
def ex3Matrix1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Second matrix `M₂ = !![1, 1; 0, 1]` from Example `\ref{e:S(f)}` (Section 3, line 288). -/
def ex3Matrix2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

/-- `ex3Matrix1` is nonsingular (`det = -1 ≠ 0`). -/
lemma ex3Matrix1_det_ne_zero : ex3Matrix1.det ≠ 0 := by
  decide

/-- `ex3Matrix1` has lexicographically positive columns. -/
lemma ex3Matrix1_lex_pos : Matrix.IsLexPositiveCols ex3Matrix1 := by
  intro j
  fin_cases j
  · refine ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by decide⟩
  · refine ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by decide⟩

/-- `ex3Matrix1` defines a monomial order with finite initial segments. -/
theorem ex3Matrix1_hasFiniteInitialSegments :
    HasFiniteInitialSegments
      (matrixMonomialOrder ex3Matrix1 ex3Matrix1_det_ne_zero ex3Matrix1_lex_pos) :=
  hasFiniteInitialSegments_matrixMonomialOrder (by decide) ex3Matrix1
    ex3Matrix1_det_ne_zero ex3Matrix1_lex_pos (fun j ↦ by fin_cases j <;> decide)

/-- `ex3Matrix2` is nonsingular (`det = 1 ≠ 0`). -/
lemma ex3Matrix2_det_ne_zero : ex3Matrix2.det ≠ 0 := by
  decide

/-- `ex3Matrix2` has lexicographically positive columns. -/
lemma ex3Matrix2_lex_pos : Matrix.IsLexPositiveCols ex3Matrix2 := by
  intro j
  fin_cases j
  · refine ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by decide⟩
  · refine ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by decide⟩

/-- `ex3Matrix2` defines a monomial order with finite initial segments. -/
theorem ex3Matrix2_hasFiniteInitialSegments :
    HasFiniteInitialSegments
      (matrixMonomialOrder ex3Matrix2 ex3Matrix2_det_ne_zero ex3Matrix2_lex_pos) :=
  hasFiniteInitialSegments_matrixMonomialOrder (by decide) ex3Matrix2
    ex3Matrix2_det_ne_zero ex3Matrix2_lex_pos (fun j ↦ by fin_cases j <;> decide)

/-- In Example `\ref{e:S(f)}`, `(1, 2) ≺₁ (2, 1)` under `M₁` whereas `(3, 0) ≺₂ (2, 1)` under
`M₂`, explaining why $I_1((4,2))_{\prec_1} \neq I_1((4,2))_{\prec_2}$ and
$S((4,2))_{\prec_1} \neq S((4,2))_{\prec_2}$. -/
theorem ex3_order_comparison_witness :
    ordSyn (matrixMonomialOrder ex3Matrix1 ex3Matrix1_det_ne_zero ex3Matrix1_lex_pos) ![1, 2] <
      ordSyn (matrixMonomialOrder ex3Matrix1 ex3Matrix1_det_ne_zero ex3Matrix1_lex_pos)
        ![2, 1] ∧
    ordSyn (matrixMonomialOrder ex3Matrix2 ex3Matrix2_det_ne_zero ex3Matrix2_lex_pos) ![3, 0] <
      ordSyn (matrixMonomialOrder ex3Matrix2 ex3Matrix2_det_ne_zero ex3Matrix2_lex_pos)
        ![2, 1] := by
  rw [matrixMonomialOrder_lt_iff, matrixMonomialOrder_lt_iff]
  refine ⟨⟨1, fun i hi ↦ ?_, by decide⟩, ⟨1, fun i hi ↦ ?_, by decide⟩⟩
  · fin_cases i
    · decide
    · exfalso; simp at hi
  · fin_cases i
    · decide
    · exfalso; simp at hi

/-- Section 5 example (line 445): for `X = {(2,0), (2,1)}` in `ℕ^2`, `(1,0) ∈ D(X) \ X`, so
`X ≠ D(X)` and `ℕ^2 \ X` is not a `ℕ^2`-semigroup. -/
theorem ex5_non_radical_closed :
    ![1, 0] ∈ radicalClosure (⊤ : AddSubmonoid (Fin 2 → ℕ)) ({![2, 0], ![2, 1]} : Set (Fin 2 → ℕ)) ∧
    ![1, 0] ∉ ({![2, 0], ![2, 1]} : Set (Fin 2 → ℕ)) := by
  refine ⟨⟨trivial, 2, by decide, ?_⟩, ?_⟩
  · left
    ext i; fin_cases i <;> decide
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 0; simp at this

/-- Section 6 example (lines 638–670): `S = ℕ^2 \ {(1, 0), (2, 0), (2, 1)}` is a
`ℕ^2`-semigroup with Frobenius vector `(2, 1)` under `degLex`. -/
def ex6Semigroup : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x | x ≠ ![1, 0] ∧ x ≠ ![2, 0] ∧ x ≠ ![2, 1]}
  zero_mem' := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 0; simp at this
    · have := congr_fun h 0; simp at this
  add_mem' {a b} ha hb := by
    refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_, fun hsum ↦ ?_⟩
    · have h0 : a 0 + b 0 = 1 := by simpa using congr_fun hsum 0
      have h1 : a 1 + b 1 = 0 := by simpa using congr_fun hsum 1
      have ha1 : a 1 = 0 := by omega
      have hb1 : b 1 = 0 := by omega
      rcases (by omega : (a 0 = 1 ∧ b 0 = 0) ∨ (a 0 = 0 ∧ b 0 = 1)) with ⟨ha0, _⟩ | ⟨_, hb0⟩
      · exact ha.1 (by ext i; fin_cases i <;> simp [ha0, ha1])
      · exact hb.1 (by ext i; fin_cases i <;> simp [hb0, hb1])
    · have h0 : a 0 + b 0 = 2 := by simpa using congr_fun hsum 0
      have h1 : a 1 + b 1 = 0 := by simpa using congr_fun hsum 1
      have ha1 : a 1 = 0 := by omega
      have hb1 : b 1 = 0 := by omega
      rcases (by omega : (a 0 = 2 ∧ b 0 = 0) ∨ (a 0 = 1 ∧ b 0 = 1) ∨ (a 0 = 0 ∧ b 0 = 2)) with
        ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨_, hb0⟩
      · exact ha.2.1 (by ext i; fin_cases i <;> simp [ha0, ha1])
      · exact ha.1 (by ext i; fin_cases i <;> simp [ha0, ha1])
      · exact hb.2.1 (by ext i; fin_cases i <;> simp [hb0, hb1])
    · have h0 : a 0 + b 0 = 2 := by simpa using congr_fun hsum 0
      have h1 : a 1 + b 1 = 1 := by simpa using congr_fun hsum 1
      by_cases ha1 : a 1 = 0
      · have hb1 : b 1 = 1 := by omega
        rcases (by omega : (a 0 = 0 ∧ b 0 = 2) ∨ (a 0 = 1 ∧ b 0 = 1) ∨ (a 0 = 2 ∧ b 0 = 0)) with
          ⟨_, hb0⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩
        · exact hb.2.2 (by ext i; fin_cases i <;> simp [hb0, hb1])
        · exact ha.1 (by ext i; fin_cases i <;> simp [ha0, ha1])
        · exact ha.2.1 (by ext i; fin_cases i <;> simp [ha0, ha1])
      · have ha1' : a 1 = 1 := by omega
        have hb1 : b 1 = 0 := by omega
        rcases (by omega : (a 0 = 2 ∧ b 0 = 0) ∨ (a 0 = 1 ∧ b 0 = 1) ∨ (a 0 = 0 ∧ b 0 = 2)) with
          ⟨ha0, _⟩ | ⟨_, hb0⟩ | ⟨_, hb0⟩
        · exact ha.2.2 (by ext i; fin_cases i <;> simp [ha0, ha1'])
        · exact hb.1 (by ext i; fin_cases i <;> simp [hb0, hb1])
        · exact hb.2.1 (by ext i; fin_cases i <;> simp [hb0, hb1])

/-- `ex6Semigroup` is a `ℕ^2`-semigroup with Frobenius vector `(2, 1)` under `degLex`. -/
theorem ex6Semigroup_isCSemigroup_and_frobenius :
    IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) ex6Semigroup ∧
    IsFrobeniusVector (⊤ : AddSubmonoid (Fin 2 → ℕ)) ex6Semigroup
      (MonomialOrder.degLex (σ := Fin 2)) ![2, 1] := by
  have hS : IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) ex6Semigroup := by
    refine ⟨isIntegerCone_top 2, fun _ _ ↦ trivial, ?_⟩
    refine ({![1, 0], ![2, 0], ![2, 1]} : Finset (Fin 2 → ℕ)).finite_toSet.subset fun x hx ↦ ?_
    change True ∧ ¬(x ≠ ![1, 0] ∧ x ≠ ![2, 0] ∧ x ≠ ![2, 1]) at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  refine ⟨hS, ⟨⟨trivial, fun hmem ↦ hmem.2.2 rfl⟩, fun x hx ↦ ?_⟩⟩
  have hx_cases : x = ![1, 0] ∨ x = ![2, 0] ∨ x = ![2, 1] := by
    change True ∧ ¬(x ≠ ![1, 0] ∧ x ≠ ![2, 0] ∧ x ≠ ![2, 1]) at hx
    tauto
  rcases hx_cases with rfl | rfl | rfl
  · rw [degLex_le_iff_fin2]
    left
    decide
  · rw [degLex_le_iff_fin2]
    left
    decide
  · exact le_rfl

/-! ### 2. Counterexamples to the four unrepaired compiled-source claims
(`README.md#formalization-notes`) -/

/-- Numerical semigroup `T = ℕ \ {1, 2}` on `Fin 1 → ℕ` (counterexample to Lemma 10 without
`F(T) = f`). -/
def erratum1Semigroup : AddSubmonoid (Fin 1 → ℕ) where
  carrier := {x | x 0 ≠ 1 ∧ x 0 ≠ 2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a 0 ≠ 1 ∧ a 0 ≠ 2 at ha
    change b 0 ≠ 1 ∧ b 0 ≠ 2 at hb
    change a 0 + b 0 ≠ 1 ∧ a 0 + b 0 ≠ 2
    omega

/-- **Erratum 1 counterexample** (`fundamental_gaps.tex`, Section 3, Lemma 10, lines 305–307):
for `C = ℕ`, `f = 4`, and `T = ℕ \ {1, 2}`, `T` is a genuine `C`-semigroup with Frobenius vector
`2` (hence pseudo-symmetric and `C`-irreducible) and `H(T) = {1, 2} ⊆ I_1(4) ∪ {4}`, yet
`T ≠ S(4)`. -/
theorem erratum1_lemma10_missing_frobenius_hypothesis :
    IsCSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup ∧
    IsFrobeniusVector (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup
      (MonomialOrder.degLex (σ := Fin 1)) ![2] ∧
    IsIrreduciblePF (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup
      (MonomialOrder.degLex (σ := Fin 1)) ∧
    gapSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup ⊆
      iOneSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) (MonomialOrder.degLex (σ := Fin 1)) ![4] ∪ {![4]} ∧
    erratum1Semigroup ≠
      rootSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) (MonomialOrder.degLex (σ := Fin 1)) ![4]
        (by decide) := by
  have hT : IsCSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup := by
    refine ⟨isIntegerCone_top 1, fun _ _ ↦ trivial, ?_⟩
    refine ({![1], ![2]} : Finset (Fin 1 → ℕ)).finite_toSet.subset fun x hx ↦ ?_
    change True ∧ ¬(x 0 ≠ 1 ∧ x 0 ≠ 2) at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (by omega : x 0 = 1 ∨ x 0 = 2) with h1 | h2
    · left; ext i; fin_cases i; exact h1
    · right; ext i; fin_cases i; exact h2
  have hf2 : IsFrobeniusVector (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup
      (MonomialOrder.degLex (σ := Fin 1)) ![2] := by
    refine ⟨⟨trivial, fun hmem ↦ hmem.2 rfl⟩, fun x hx ↦ ?_⟩
    rw [degLex_le_iff_fin1]
    change True ∧ ¬(x 0 ≠ 1 ∧ x 0 ≠ 2) at hx
    change x 0 ≤ 2
    omega
  have hirr : IsIrreduciblePF (⊤ : AddSubmonoid (Fin 1 → ℕ)) erratum1Semigroup
      (MonomialOrder.degLex (σ := Fin 1)) := by
    refine ⟨![2], hf2, Or.inr ⟨![1], by ext i; fin_cases i; decide, ?_⟩⟩
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hxPF
      have hx_gap := hxPF.1
      change True ∧ ¬(x 0 ≠ 1 ∧ x 0 ≠ 2) at hx_gap
      rcases (by omega : x 0 = 1 ∨ x 0 = 2) with h1 | h2
      · right; ext i; fin_cases i; exact h1
      · left; ext i; fin_cases i; exact h2
    · rintro (rfl | rfl)
      · exact hf2.mem_pseudoFrobeniusSet hT
      · refine ⟨⟨trivial, fun hmem ↦ hmem.1 rfl⟩, fun s hs hs0 ↦ ?_⟩
        change s 0 ≠ 1 ∧ s 0 ≠ 2 at hs
        change 1 + s 0 ≠ 1 ∧ 1 + s 0 ≠ 2
        have hs0' : s 0 ≠ 0 := fun h ↦ hs0 (by ext i; fin_cases i; exact h)
        omega
  refine ⟨hT, hf2, hirr, ?_, ?_⟩
  · intro x hx
    change True ∧ ¬(x 0 ≠ 1 ∧ x 0 ≠ 2) at hx
    left
    refine ⟨⟨trivial, ⟨![4 - x 0], trivial, by ext i; fin_cases i; simp; omega⟩⟩,
      fun h0 ↦ by have := congr_fun h0 0; simp at this; omega, ?_⟩
    rw [← map_nsmul, degLex_le_iff_fin1]
    change 2 * x 0 ≤ 4
    omega
  · intro heq
    have h4_in : ![4] ∈ erratum1Semigroup := ⟨by decide, by decide⟩
    rw [heq] at h4_in
    exact (gapSet_rootSemigroup (C := ⊤) (MonomialOrder.degLex (σ := Fin 1))
      (f := ![4]) trivial (by decide) ▸ Set.mem_insert ![4] _).2 h4_in

/-- `ℕ^2`-semigroup `A = ℕ^2 \ {(0, 1), (0, 3), (0, 5)}` (counterexample to taking `m(A)` over all
of `Λ_A` instead of `Λ_A ∩ I_C(f)` in Theorem 12). -/
def erratum2bSemigroup : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x | 1 ≤ x 0 ∨ (x 1 ≠ 1 ∧ x 1 ≠ 3 ∧ x 1 ≠ 5)}
  zero_mem' := Or.inr ⟨by decide, by decide, by decide⟩
  add_mem' {a b} ha hb := by
    change 1 ≤ a 0 ∨ (a 1 ≠ 1 ∧ a 1 ≠ 3 ∧ a 1 ≠ 5) at ha
    change 1 ≤ b 0 ∨ (b 1 ≠ 1 ∧ b 1 ≠ 3 ∧ b 1 ≠ 5) at hb
    change 1 ≤ a 0 + b 0 ∨ (a 1 + b 1 ≠ 1 ∧ a 1 + b 1 ≠ 3 ∧ a 1 + b 1 ≠ 5)
    omega

/-- **Erratum 2b counterexample** (`fundamental_gaps.tex`, Section 3, Theorem 12, lines 342–352):
for `C = ℕ^2`, `f = (0, 5)`, and `A = ℕ^2 \ {(0, 1), (0, 3), (0, 5)}`, `A` is symmetric with
Frobenius vector `(0, 5)` under `degLex`, yet the unrestricted minimum generator of `Λ_A` is
`m(A) = (1, 0) ∉ I_C((0, 5))`, so `f - m(A)` is not even in `C`. -/
theorem erratum2_unrestricted_multiplicity_outside_idealCone :
    ∃ hA : IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup,
      IsFrobeniusVector (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup
        (MonomialOrder.degLex (σ := Fin 2)) ![0, 5] ∧
      IsIrreduciblePF (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup
        (MonomialOrder.degLex (σ := Fin 2)) ∧
      ![1, 0] ∈ minGens erratum2bSemigroup hA.fg ∧
      (∀ g ∈ minGens erratum2bSemigroup hA.fg,
        ordSyn (MonomialOrder.degLex (σ := Fin 2)) ![1, 0] ≤
          ordSyn (MonomialOrder.degLex (σ := Fin 2)) g) ∧
      ![1, 0] ∉ idealCone (⊤ : AddSubmonoid (Fin 2 → ℕ)) ![0, 5] := by
  have hA : IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup := by
    refine ⟨isIntegerCone_top 2, fun _ _ ↦ trivial, ?_⟩
    refine ({![0, 1], ![0, 3], ![0, 5]} : Finset (Fin 2 → ℕ)).finite_toSet.subset fun x hx ↦ ?_
    change True ∧ ¬(1 ≤ x 0 ∨ (x 1 ≠ 1 ∧ x 1 ≠ 3 ∧ x 1 ≠ 5)) at hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases (by omega : x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = 3 ∨ x 1 = 5)) with
      ⟨hx0, h1 | h3 | h5⟩
    · left; ext i; fin_cases i <;> simp [hx0, h1]
    · right; left; ext i; fin_cases i <;> simp [hx0, h3]
    · right; right; ext i; fin_cases i <;> simp [hx0, h5]
  have hf05 : IsFrobeniusVector (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup
      (MonomialOrder.degLex (σ := Fin 2)) ![0, 5] := by
    refine ⟨⟨trivial, fun hmem ↦ by
      change 1 ≤ (![0, 5] : Fin 2 → ℕ) 0 ∨
        ((![0, 5] : Fin 2 → ℕ) 1 ≠ 1 ∧ (![0, 5] : Fin 2 → ℕ) 1 ≠ 3 ∧
          (![0, 5] : Fin 2 → ℕ) 1 ≠ 5) at hmem
      simp at hmem⟩, fun x hx ↦ ?_⟩
    rw [degLex_le_iff_fin2]
    change True ∧ ¬(1 ≤ x 0 ∨ (x 1 ≠ 1 ∧ x 1 ≠ 3 ∧ x 1 ≠ 5)) at hx
    change x 0 + x 1 < 0 + 5 ∨
      (x 0 + x 1 = 0 + 5 ∧ (x 0 < 0 ∨ (x 0 = 0 ∧ x 1 ≤ 5)))
    omega
  have hirr : IsIrreduciblePF (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum2bSemigroup
      (MonomialOrder.degLex (σ := Fin 2)) := by
    refine ⟨![0, 5], hf05, Or.inl ?_⟩
    ext x
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hxPF
      have hx_gap := hxPF.1
      change True ∧ ¬(1 ≤ x 0 ∨ (x 1 ≠ 1 ∧ x 1 ≠ 3 ∧ x 1 ≠ 5)) at hx_gap
      have h02 : ![0, 2] ∈ erratum2bSemigroup := Or.inr ⟨by decide, by decide, by decide⟩
      rcases (by omega : x 0 = 0 ∧ (x 1 = 1 ∨ x 1 = 3 ∨ x 1 = 5)) with
        ⟨hx0, h1 | h3 | h5⟩
      · exfalso
        have hsum : x + ![0, 2] = ![0, 3] := by ext i; fin_cases i <;> simp [hx0, h1]
        have h03 : ![0, 3] ∈ erratum2bSemigroup := hsum ▸ hxPF.2 ![0, 2] h02 (by decide)
        change 1 ≤ (![0, 3] : Fin 2 → ℕ) 0 ∨
          ((![0, 3] : Fin 2 → ℕ) 1 ≠ 1 ∧ (![0, 3] : Fin 2 → ℕ) 1 ≠ 3 ∧
            (![0, 3] : Fin 2 → ℕ) 1 ≠ 5) at h03
        simp at h03
      · exfalso
        have hsum : x + ![0, 2] = ![0, 5] := by ext i; fin_cases i <;> simp [hx0, h3]
        have h05 : ![0, 5] ∈ erratum2bSemigroup := hsum ▸ hxPF.2 ![0, 2] h02 (by decide)
        change 1 ≤ (![0, 5] : Fin 2 → ℕ) 0 ∨
          ((![0, 5] : Fin 2 → ℕ) 1 ≠ 1 ∧ (![0, 5] : Fin 2 → ℕ) 1 ≠ 3 ∧
            (![0, 5] : Fin 2 → ℕ) 1 ≠ 5) at h05
        simp at h05
      · ext i; fin_cases i <;> simp [hx0, h5]
    · rintro rfl
      exact hf05.mem_pseudoFrobeniusSet hA
  refine ⟨hA, hf05, hirr, ?_, ?_, ?_⟩
  · rw [mem_minGens_iff]
    refine ⟨Or.inl (by decide), by decide, fun a _ b _ hab ↦ ?_⟩
    have h0 : a 0 + b 0 = 1 := by simpa using congr_fun hab 0
    have h1 : a 1 + b 1 = 0 := by simpa using congr_fun hab 1
    rcases (by omega : (a 0 = 0 ∧ b 0 = 1) ∨ (a 0 = 1 ∧ b 0 = 0)) with ⟨ha0, _⟩ | ⟨_, hb0⟩
    · left; ext i; fin_cases i <;> simp [ha0, show a 1 = 0 by omega]
    · right; ext i; fin_cases i <;> simp [hb0, show b 1 = 0 by omega]
  · intro g hg
    obtain ⟨hgA, hg0, _⟩ := (mem_minGens_iff hA.fg).mp hg
    rw [degLex_le_iff_fin2]
    change 1 ≤ g 0 ∨ (g 1 ≠ 1 ∧ g 1 ≠ 3 ∧ g 1 ≠ 5) at hgA
    have hpos : 1 ≤ g 0 + g 1 := by
      by_contra hlt
      apply hg0
      ext i
      fin_cases i
      · simp; omega
      · simp; omega
    change 1 + 0 < g 0 + g 1 ∨ (1 + 0 = g 0 + g 1 ∧ (1 < g 0 ∨ (1 = g 0 ∧ 0 ≤ g 1)))
    omega
  · intro hmem
    obtain ⟨c, _, hc⟩ := hmem.2
    have h0 : 1 + c 0 = 0 := by simpa using congr_fun hc 0
    omega

/-- **Erratum 3 counterexample** (`fundamental_gaps.tex`, Section 3, Algorithm 1, line 366):
for `C = ℕ`, `f = 3`, `S = S(3) = ℕ \ {1, 3}`, and `x = 2`, `x` satisfies all conditions of line
366 including the printed `3x ≠ f` (`6 ≠ 3`), yet `3x = 2f` (`6 = 6`) and `(S \ {2}) ∪ {1}` is
not closed under addition (`1 + 1 = 2`). -/
theorem erratum3_algorithm1_three_mul_ne_f_typo :
    (![2] : Fin 1 → ℕ) ∈
      iTwoSet (⊤ : AddSubmonoid (Fin 1 → ℕ)) (MonomialOrder.degLex (σ := Fin 1)) ![3] ∧
    (3 • (![2] : Fin 1 → ℕ)) ≠ ![3] ∧
    (4 • (![2] : Fin 1 → ℕ)) ≠ 3 • (![3] : Fin 1 → ℕ) ∧
    (3 • (![2] : Fin 1 → ℕ)) = 2 • (![3] : Fin 1 → ℕ) ∧
    (![1] : Fin 1 → ℕ) ∈ insert (natVecSub (![3] : Fin 1 → ℕ) ![2])
      ((rootSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) (MonomialOrder.degLex (σ := Fin 1))
        ![3] (by decide) : Set (Fin 1 → ℕ)) \ {![2]}) ∧
    (![1] + ![1] : Fin 1 → ℕ) ∉ insert (natVecSub (![3] : Fin 1 → ℕ) ![2])
      ((rootSemigroup (⊤ : AddSubmonoid (Fin 1 → ℕ)) (MonomialOrder.degLex (σ := Fin 1))
        ![3] (by decide) : Set (Fin 1 → ℕ)) \ {![2]}) := by
  have hx_i2 : (![2] : Fin 1 → ℕ) ∈ iTwoSet (⊤ : AddSubmonoid (Fin 1 → ℕ))
      (MonomialOrder.degLex (σ := Fin 1)) ![3] := by
    refine ⟨⟨trivial, ⟨![1], trivial, by ext i; fin_cases i; decide⟩⟩, ?_⟩
    rw [← map_nsmul, degLex_lt_iff_fin1]
    decide
  have hsub : natVecSub (![3] : Fin 1 → ℕ) ![2] = ![1] := by
    ext i; fin_cases i; decide
  refine ⟨hx_i2, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := congr_fun h 0; simp at this
  · intro h; have := congr_fun h 0; simp at this
  · ext i; fin_cases i; decide
  · rw [hsub]
    exact Set.mem_insert _ _
  · rw [hsub]
    simp only [Set.mem_insert_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, not_or,
      not_and, not_not]
    refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
    · have := congr_fun h 0; simp at this
    · ext i; fin_cases i; decide

/-- Identity matrix `!![1, 0; 0, 1]` defining pure lexicographic order on `Fin 2 → ℕ`. -/
def lexMatrix2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]

/-- `lexMatrix2` is nonsingular. -/
lemma lexMatrix2_det_ne_zero : lexMatrix2.det ≠ 0 := by
  decide

/-- `lexMatrix2` has lexicographically positive columns. -/
lemma lexMatrix2_lex_pos : Matrix.IsLexPositiveCols lexMatrix2 := by
  intro j
  fin_cases j
  · refine ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by decide⟩
  · refine ⟨1, fun i hi ↦ ?_, by decide⟩
    fin_cases i
    · decide
    · exfalso; simp at hi

/-- `ℕ^2`-semigroup `S = ℕ^2 \ {(1, 0)}` (counterexample to finiteness of `N(S)` under an
arbitrary monomial order without bounded initial segments). -/
def erratum4Semigroup : AddSubmonoid (Fin 2 → ℕ) where
  carrier := {x | x ≠ ![1, 0]}
  zero_mem' := by
    intro h; have := congr_fun h 0; simp at this
  add_mem' {a b} ha hb hsum := by
    have h0 : a 0 + b 0 = 1 := by simpa using congr_fun hsum 0
    have h1 : a 1 + b 1 = 0 := by simpa using congr_fun hsum 1
    rcases (by omega : (a 0 = 1 ∧ b 0 = 0) ∨ (a 0 = 0 ∧ b 0 = 1)) with ⟨ha0, _⟩ | ⟨_, hb0⟩
    · exact ha (by ext i; fin_cases i <;> simp [ha0, show a 1 = 0 by omega])
    · exact hb (by ext i; fin_cases i <;> simp [hb0, show b 1 = 0 by omega])

/-- **Erratum 4 counterexample** (`fundamental_gaps.tex`, Section 1 Lemma 1 lines 178–185 &
Section 6 line 600): under pure lexicographic order on `ℕ^2` (defined by `lexMatrix2`),
`S = ℕ^2 \ {(1, 0)}` is a genuine `ℕ^2`-semigroup with Frobenius vector `F(S) = (1, 0)`, yet
`N(S) = {x ∈ S | x ≼ (1, 0)}` contains `(0, k)` for every `k : ℕ` and is therefore infinite. -/
theorem erratum4_lex_order_infinite_initial_segment :
    IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum4Semigroup ∧
    IsFrobeniusVector (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum4Semigroup
      (matrixMonomialOrder lexMatrix2 lexMatrix2_det_ne_zero lexMatrix2_lex_pos) ![1, 0] ∧
    (belowFrobeniusSet erratum4Semigroup
      (matrixMonomialOrder lexMatrix2 lexMatrix2_det_ne_zero lexMatrix2_lex_pos)
      ![1, 0]).Infinite := by
  have hS : IsCSemigroup (⊤ : AddSubmonoid (Fin 2 → ℕ)) erratum4Semigroup := by
    refine ⟨isIntegerCone_top 2, fun _ _ ↦ trivial, ?_⟩
    refine ({![1, 0]} : Finset (Fin 2 → ℕ)).finite_toSet.subset fun x hx ↦ ?_
    change True ∧ ¬(x ≠ ![1, 0]) at hx
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    tauto
  refine ⟨hS, ⟨⟨trivial, fun hmem ↦ hmem rfl⟩, fun x hx ↦ ?_⟩, ?_⟩
  · have hxeq : x = ![1, 0] := by
      change True ∧ ¬(x ≠ ![1, 0]) at hx
      tauto
    subst hxeq
    exact le_rfl
  · refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (![0, k] : Fin 2 → ℕ)) (fun k₁ k₂ h ↦ ?_) (fun k ↦ ?_)
    · simpa using congr_fun h 1
    · refine ⟨fun h ↦ by have := congr_fun h 0; simp at this, ?_⟩
      rw [matrixMonomialOrder_le_iff]
      have h0 : toLex (lexMatrix2.mulVec fun j ↦ ((![0, k] : Fin 2 → ℕ) j : ℤ)) 0 <
          toLex (lexMatrix2.mulVec fun j ↦ ((![1, 0] : Fin 2 → ℕ) j : ℤ)) 0 := by
        simp [lexMatrix2, dotProduct]
      exact le_of_lt ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, h0⟩

end

end Papers.arxiv_2305_05044
