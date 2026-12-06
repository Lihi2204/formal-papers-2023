module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Mahdi Mollakazemiha,
   "Solving linear objective optimization problem subjected to novel max-min fuzzy relational
   equalities as a generalization of the vertex cover problem", arXiv:2309.12185,
   https://arxiv.org/abs/2309.12185v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2309_12185.FeasibleRegion

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linter.Style

/-!
# Simplification Rules and Matrix Reductions for Max-Min Fuzzy Relational Equalities

This module formalizes the extended-real bound matrices, the seven simplification rules, the
infeasibility criteria, and the domain/matrix reduction pipeline for max-min fuzzy relational
equalities $\max_j \min(a_{ij}, x_i, x_j) = b_i$ on $[0, 1]^n$, under standard Lean axioms.

## Main declarations

* `upperMatM1`, `upperMatM2`, `upperMatM`, `upperMatN1`, `upperMatN2`, `upperMatN`, `lowerMatN`:
  extended-real matrices $\overline{\mathbf{M}}^1, \overline{\mathbf{M}}^2,
  \overline{\mathbf{N}}^1, \overline{\mathbf{N}}^2, \underline{\mathbf{N}}$ and row correspondence.
* `not_isAdmissibleTriple_of_rule1`, `reducedMatM1Rule1`, `reducedMatM2Rule1`, `rule1Dom`,
  `feasibleSet_eq_empty_of_rule1_both_top`: Rule 1 elimination and infeasibility criterion.
* `not_isAdmissibleTriple_of_rule2`, `reducedMatN1Rule2`, `reducedMatN2Rule2`, `rule2Dom`,
  `feasibleSet_eq_empty_of_rule2_both_top`: Rule 2 elimination and infeasibility criterion.
* `not_isAdmissibleTriple_of_rule3`, `reducedMatNLowRule3`, `rule3Dom`,
  `feasibleSet_eq_empty_of_rule3_all_bot`: Rule 3 elimination and infeasibility criterion.
* `not_isAdmissibleTriple_of_rule4`, `not_isAdmissibleTriple_of_rule5`, `reducedDom2`,
  `reducedMatM2`, `reducedDom3`, `reducedMatN2`: Rules 4 and 5 eliminations and reduced upper
  domains and matrices.
* `not_isAdmissibleTriple_of_rule6`, `not_isAdmissibleTriple_of_rule7`, `reducedLowerDom3`,
  `reducedMatNLow`: Rules 6 and 7 eliminations and reduced lower domain and matrix.
* `reducedTripleSet`, `ncard_reducedTripleSet`, `admissibleTripleSet_subset_reducedTripleSet`,
  `feasibleSet_eq_biUnion_reducedTripleSet`: reduced selection space, product cardinality, and
  preservation of the feasible region through Steps 1–9 of the solution algorithm.

## Source correspondence

* Section 3, Definition 11 and Remark 2: `upperMatM1`, `upperMatM2`, `upperMatM`, `upperMatN1`,
  `upperMatN2`, `upperMatN`, `lowerMatN`, `upperMatM1_row`–`upperMatN_row`,
  `lowerMatN_eq_rowLowerVecPair_of_mem_colGeSet`.
* Section 3, Lemma 5 (Rule 1), Remark 3, and Corollary 4: `not_isAdmissibleTriple_of_rule1`,
  `not_isAdmissibleTriple_of_rule1_zero`, `not_isAdmissibleTriple_of_rule1_one`, `rule1Dom`,
  `reducedMatM1Rule1`, `reducedMatM2Rule1`, `feasibleSet_eq_empty_of_rule1_both_top`.
* Section 3, Lemma 6 (Rule 2), Remark 4, and Corollary 5: `not_isAdmissibleTriple_of_rule2`,
  `not_isAdmissibleTriple_of_rule2_zero`, `not_isAdmissibleTriple_of_rule2_one`, `rule2Dom`,
  `reducedMatN1Rule2`, `reducedMatN2Rule2`, `feasibleSet_eq_empty_of_rule2_both_top`.
* Section 3, Lemma 7 (Rule 3), Remark 5, and Corollary 6: `not_isAdmissibleTriple_of_rule3`,
  `rule3Dom`, `reducedMatNLowRule3`, `feasibleSet_eq_empty_of_rule3_all_bot`.
* Section 3, Lemma 8 (Rule 4), Lemma 9 (Rule 5), and Remark 6:
  `not_isAdmissibleTriple_of_rule4`, `not_isAdmissibleTriple_of_rule5`, `reducedDom2`,
  `reducedMatM2`, `reducedDom3`, `reducedMatN2`, `mem_reducedDom2_of_admissible`,
  `mem_reducedDom3_of_admissible`.
* Section 3, Lemma 10 (Rule 6), Lemma 11 (Rule 7), Remark 7, and Section 4, Algorithm 1 Steps 1–9:
  `not_isAdmissibleTriple_of_rule6_of_forall_eq_zero`, `not_isAdmissibleTriple_of_rule6`,
  `not_isAdmissibleTriple_of_rule7_of_forall_eq_zero`, `not_isAdmissibleTriple_of_rule7`,
  `reducedLowerDom3`, `reducedMatNLow`, `reducedTripleSet`, `ncard_reducedTripleSet`,
  `admissibleTripleSet_subset_reducedTripleSet`, `feasibleSet_eq_biUnion_reducedTripleSet`.

Typographical notes in `arXiv:2309.12185v1`: Lemma 8 prints `$a_{i_r' r_s''} > b_{i_r'}$` and
`$b_{i_r''} < b_{i_s''}$` for `$a_{i_r' i_s''} > b_{i_r'}$` and `$b_{i_r'} < b_{i_s''}$` (as used
in its proof, Remark 6, and Example 1); the last formula in the proof of Corollary 4 prints
`$\neq \varnothing$` for `$= \varnothing$`; and Algorithm 1 Step 3 prints `$\nless$` for
`$\not\le$`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12185

private theorem fin2_eq_zero_or_one (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> simp

private theorem ncard_setOf_forall_mem {ι : Type*} [Finite ι] {α : ι → Type*}
    (D : ∀ i, Set (α i)) :
    {f : ∀ i, α i | ∀ i, f i ∈ D i}.ncard = ∏ᶠ i, (D i).ncard := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : {f : ∀ i, α i | ∀ i, f i ∈ D i}.ncard = Nat.card (∀ i, D i) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ⟨fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩,
      fun g ↦ ⟨fun i ↦ (g i).1, fun i ↦ (g i).2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard, Nat.card_pi, ← finprod_eq_prod_of_fintype]
  exact finprod_congr fun i ↦ Nat.card_coe_set_eq (D i)

/-! ### Extended-real upper and lower matrices -/

section UpperAndLowerMatrices

variable {n : ℕ}

/-- First upper bound matrix $\overline{\mathbf{M}}^1$ indexed by $I_2 \times J$, whose $i$-th
row is the extended-real coercion of $\overline{X}(i, 1)$. -/
noncomputable def upperMatM1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperVec1 b i.1 j : EReal)

/-- Second upper bound matrix $\overline{\mathbf{M}}^2$ indexed by $I_2 \times J$, whose $i$-th
row is the extended-real coercion of $\overline{X}(i, 2)$. -/
noncomputable def upperMatM2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperVec2 A b i.1 j : EReal)

/-- Unified upper bound matrix over $I_2 \times J$: `t = 0` gives $\overline{\mathbf{M}}^1$ and
`t = 1` gives $\overline{\mathbf{M}}^2$. -/
noncomputable def upperMatM (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t : Fin 2) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperBranch A b i.1 t j : EReal)

/-- First upper bound matrix $\overline{\mathbf{N}}^1$ indexed by $I_3 \times J$, whose $i$-th
row is the extended-real coercion of $\overline{X}(i, 1)$. -/
noncomputable def upperMatN1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperVec1 b i.1 j : EReal)

/-- Second upper bound matrix $\overline{\mathbf{N}}^2$ indexed by $I_3 \times J$, whose $i$-th
row is the extended-real coercion of $\overline{X}(i, 2)$. -/
noncomputable def upperMatN2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperVec2 A b i.1 j : EReal)

/-- Unified upper bound matrix over $I_3 \times J$: `t = 0` gives $\overline{\mathbf{N}}^1$ and
`t = 1` gives $\overline{\mathbf{N}}^2$. -/
noncomputable def upperMatN (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (t : Fin 2) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦ (rowUpperBranch A b i.1 t j : EReal)

/-- Lower bound matrix $\underline{\mathbf{N}}$ indexed by $I_3 \times J$, with entry $b_i$ when
$j \in J_i \cup \{i\}$ and $-\infty$ otherwise. -/
noncomputable def lowerMatN (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal (j ∈ colGeSet A b i.1 ∪ {i.1}) (Classical.propDecidable _) (b i.1 : EReal) ⊥

section MatrixDefsAndApply
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)

theorem upperMatM1_def :
    upperMatM1 A b = Matrix.of fun i j ↦ (rowUpperVec1 b i.1 j : EReal) := by rfl
@[simp, grind =] theorem upperMatM1_apply (i : rowEqSet A b) (j : Fin n) :
    upperMatM1 A b i j = (rowUpperVec1 b i.1 j : EReal) := by rfl
theorem upperMatM2_def :
    upperMatM2 A b = Matrix.of fun i j ↦ (rowUpperVec2 A b i.1 j : EReal) := by rfl
@[simp, grind =] theorem upperMatM2_apply (i : rowEqSet A b) (j : Fin n) :
    upperMatM2 A b i j = (rowUpperVec2 A b i.1 j : EReal) := by rfl
theorem upperMatM_def (t : Fin 2) :
    upperMatM A b t = Matrix.of fun i j ↦ (rowUpperBranch A b i.1 t j : EReal) := by rfl
@[simp, grind =] theorem upperMatM_apply (t : Fin 2) (i : rowEqSet A b) (j : Fin n) :
    upperMatM A b t i j = (rowUpperBranch A b i.1 t j : EReal) := by rfl
@[simp, grind =] theorem upperMatM_zero : upperMatM A b 0 = upperMatM1 A b := by
  ext i j; simp [rowUpperBranch_zero]
@[simp, grind =] theorem upperMatM_one : upperMatM A b 1 = upperMatM2 A b := by
  ext i j; simp [rowUpperBranch_one]

theorem upperMatN1_def :
    upperMatN1 A b = Matrix.of fun i j ↦ (rowUpperVec1 b i.1 j : EReal) := by rfl
@[simp, grind =] theorem upperMatN1_apply (i : rowLtSet A b) (j : Fin n) :
    upperMatN1 A b i j = (rowUpperVec1 b i.1 j : EReal) := by rfl
theorem upperMatN2_def :
    upperMatN2 A b = Matrix.of fun i j ↦ (rowUpperVec2 A b i.1 j : EReal) := by rfl
@[simp, grind =] theorem upperMatN2_apply (i : rowLtSet A b) (j : Fin n) :
    upperMatN2 A b i j = (rowUpperVec2 A b i.1 j : EReal) := by rfl
theorem upperMatN_def (t : Fin 2) :
    upperMatN A b t = Matrix.of fun i j ↦ (rowUpperBranch A b i.1 t j : EReal) := by rfl
@[simp, grind =] theorem upperMatN_apply (t : Fin 2) (i : rowLtSet A b) (j : Fin n) :
    upperMatN A b t i j = (rowUpperBranch A b i.1 t j : EReal) := by rfl
@[simp, grind =] theorem upperMatN_zero : upperMatN A b 0 = upperMatN1 A b := by
  ext i j; simp [rowUpperBranch_zero]
@[simp, grind =] theorem upperMatN_one : upperMatN A b 1 = upperMatN2 A b := by
  ext i j; simp [rowUpperBranch_one]

theorem lowerMatN_def :
    lowerMatN A b = Matrix.of fun i j ↦
      @ite EReal (j ∈ colGeSet A b i.1 ∪ {i.1}) (Classical.propDecidable _) (b i.1 : EReal) ⊥ :=
  by rfl
@[simp, grind =] theorem lowerMatN_apply (i : rowLtSet A b) (j : Fin n) :
    lowerMatN A b i j =
      @ite EReal (j ∈ colGeSet A b i.1 ∪ {i.1}) (Classical.propDecidable _) (b i.1 : EReal) ⊥ :=
  by rfl
end MatrixDefsAndApply

section RowCorrespondence
variable {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}

theorem upperMatM1_row (i : rowEqSet A b) :
    upperMatM1 A b i = fun j ↦ (rowUpperVec1 b i.1 j : EReal) := by ext j; rw [upperMatM1_apply]
theorem upperMatM2_row (i : rowEqSet A b) :
    upperMatM2 A b i = fun j ↦ (rowUpperVec2 A b i.1 j : EReal) := by ext j; rw [upperMatM2_apply]
theorem upperMatM_row (t : Fin 2) (i : rowEqSet A b) :
    upperMatM A b t i = fun j ↦ (rowUpperBranch A b i.1 t j : EReal) := by
  ext j; rw [upperMatM_apply]
theorem upperMatN1_row (i : rowLtSet A b) :
    upperMatN1 A b i = fun j ↦ (rowUpperVec1 b i.1 j : EReal) := by ext j; rw [upperMatN1_apply]
theorem upperMatN2_row (i : rowLtSet A b) :
    upperMatN2 A b i = fun j ↦ (rowUpperVec2 A b i.1 j : EReal) := by ext j; rw [upperMatN2_apply]
theorem upperMatN_row (t : Fin 2) (i : rowLtSet A b) :
    upperMatN A b t i = fun j ↦ (rowUpperBranch A b i.1 t j : EReal) := by
  ext j; rw [upperMatN_apply]

theorem upperMatM_ne_top (t : Fin 2) (i : rowEqSet A b) (j : Fin n) :
    upperMatM A b t i j ≠ ⊤ := by rw [upperMatM_apply]; exact EReal.coe_ne_top _
theorem upperMatN_ne_top (t : Fin 2) (i : rowLtSet A b) (j : Fin n) :
    upperMatN A b t i j ≠ ⊤ := by rw [upperMatN_apply]; exact EReal.coe_ne_top _

theorem lowerMatN_eq_coe_of_mem {i : rowLtSet A b} {j : Fin n}
    (hj : j ∈ colGeSet A b i.1 ∪ {i.1}) : lowerMatN A b i j = (b i.1 : EReal) := by
  rw [lowerMatN_apply, ite_eq_left hj]
theorem lowerMatN_eq_coe_of_mem_colGeSet {i : rowLtSet A b} {j : Fin n}
    (hj : j ∈ colGeSet A b i.1) : lowerMatN A b i j = (b i.1 : EReal) :=
  lowerMatN_eq_coe_of_mem (Set.mem_union_left _ hj)
theorem lowerMatN_self (i : rowLtSet A b) : lowerMatN A b i i.1 = (b i.1 : EReal) :=
  lowerMatN_eq_coe_of_mem (Set.mem_union_right _ (Set.mem_singleton _))
theorem lowerMatN_eq_bot_of_notMem {i : rowLtSet A b} {j : Fin n}
    (hj : j ∉ colGeSet A b i.1 ∪ {i.1}) : lowerMatN A b i j = ⊥ := by
  rw [lowerMatN_apply, ite_eq_right hj]

theorem lowerMatN_eq_rowLowerVecPair_of_mem_colGeSet {i : rowLtSet A b} {j : Fin n}
    (hj : j ∈ colGeSet A b i.1) :
    lowerMatN A b i j = (rowLowerVecPair b i.1 j j : EReal) := by
  rw [lowerMatN_eq_coe_of_mem_colGeSet hj, rowLowerVecPair_right]

theorem lowerMatN_eq_rowLowerVecPair_apply {i : rowLtSet A b} {j k : Fin n}
    (hk : k = i.1 ∨ k = j) (hmem : j ∈ colGeSet A b i.1) :
    lowerMatN A b i k = (rowLowerVecPair b i.1 j k : EReal) := by
  have hk_union : k ∈ colGeSet A b i.1 ∪ {i.1} :=
    hk.elim (fun h ↦ Set.mem_union_right _ (h ▸ Set.mem_singleton _))
      (fun h ↦ Set.mem_union_left _ (h ▸ hmem))
  rw [lowerMatN_eq_coe_of_mem hk_union, rowLowerVecPair_apply, ite_eq_left hk]
end RowCorrespondence

end UpperAndLowerMatrices

/-! ### Rule 1: elimination over `I₂` against `max(X̲₁, X̲₂)` -/

section Rule1

variable {n : ℕ}

/-- Coordinate trigger equivalence for the first simplification rule over $I_2$. -/
theorem rule1_trigger_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2} :
    (∃ j : Fin n, upperMatM A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal)) ↔
      ∃ j : Fin n, rowUpperBranch A b i.1 t j < max (xLower1 A b j) (xLower2 A b j) := by
  simp only [upperMatM_apply, EReal.coe_lt_coe_iff, Pi.sup_apply]

/-- First simplification rule: if an entry in row $i \in I_2$, branch $t$, falls strictly below
$\max(\underline{X}_1, \underline{X}_2)$, then every selection triple choosing $e'(i) = t$ is
inadmissible. -/
theorem not_isAdmissibleTriple_of_rule1 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatM A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.1 i = t) : ¬ IsAdmissibleTriple A b e := by
  obtain ⟨j, hj⟩ := rule1_trigger_iff.mp h
  intro hadm
  have hlow : max (xLower1 A b j) (xLower2 A b j) ≤ tripleLowerVec A b e j :=
    sup_xLower1_xLower2_le_tripleLowerVec A b e j
  have hupp : tripleUpperVec A b e j ≤ rowUpperBranch A b i.1 t j := by
    calc tripleUpperVec A b e j ≤ xUpper2 A b e.2.1 j := tripleUpperVec_le_xUpper2 A b e j
      _ ≤ rowUpperBranch A b i.1 (e.2.1 i) j := xUpper2_le_rowUpperBranch A b e.2.1 i j
      _ = rowUpperBranch A b i.1 t j := by rw [he]
  exact hj.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm j)).trans hupp)

theorem not_mem_admissibleTripleSet_of_rule1 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatM A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.1 i = t) : e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule1 h he

theorem Icc_triple_eq_empty_of_rule1 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatM A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.1 i = t) :
    Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) = ∅ := by
  rw [Set.Icc_eq_empty_iff, ← isAdmissibleTriple_iff]; exact not_isAdmissibleTriple_of_rule1 h he

/-- Specialization of the first simplification rule to branch `0` ($\overline{\mathbf{M}}^1$).
-/
theorem not_isAdmissibleTriple_of_rule1_zero {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b}
    (h : ∃ j : Fin n, upperMatM1 A b i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.1 i = 0) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule1 (t := 0) (by simpa using h) he

/-- Specialization of the first simplification rule to branch `1` ($\overline{\mathbf{M}}^2$).
-/
theorem not_isAdmissibleTriple_of_rule1_one {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b}
    (h : ∃ j : Fin n, upperMatM2 A b i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.1 i = 1) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule1 (t := 1) (by simpa using h) he

/-- Surviving branch domain at row $i \in I_2$ after applying the first simplification rule. -/
noncomputable def rule1Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowEqSet A b) : Set (Fin 2) :=
  {t | ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j}

theorem rule1Dom_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : rowEqSet A b) :
    rule1Dom A b i =
      {t | ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j} := by rfl
@[simp, grind =] theorem mem_rule1Dom_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2} :
    t ∈ rule1Dom A b i ↔
      ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j := by rfl

theorem mem_rule1Dom_iff_forall_le_upperMatM {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} {t : Fin 2} :
    t ∈ rule1Dom A b i ↔
      ∀ j, (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal) ≤ upperMatM A b t i j := by
  simp only [mem_rule1Dom_iff, upperMatM_apply, EReal.coe_le_coe_iff, Pi.sup_apply]

theorem mem_rule1Dom_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i : rowEqSet A b) :
    e.2.1 i ∈ rule1Dom A b i := by
  by_contra hnot; rw [mem_rule1Dom_iff, not_forall] at hnot; obtain ⟨j, hj⟩ := hnot
  exact not_mem_admissibleTripleSet_of_rule1 (rule1_trigger_iff.mpr ⟨j, lt_of_not_ge hj⟩) rfl he

/-- Reduced matrix $\overline{\mathbf{M}}^1$ after applying the first simplification rule. -/
noncomputable def reducedMatM1Rule1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal
      (∃ j', upperMatM1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
      (Classical.propDecidable _) ⊤ (upperMatM1 A b i j)

/-- Reduced matrix $\overline{\mathbf{M}}^2$ after applying the first simplification rule. -/
noncomputable def reducedMatM2Rule1 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal
      (∃ j', upperMatM2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
      (Classical.propDecidable _) ⊤ (upperMatM2 A b i j)

theorem reducedMatM1Rule1_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatM1Rule1 A b = Matrix.of fun i j ↦
      @ite EReal
        (∃ j', upperMatM1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatM1 A b i j) := by rfl
@[simp, grind =] theorem reducedMatM1Rule1_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowEqSet A b) (j : Fin n) :
    reducedMatM1Rule1 A b i j =
      @ite EReal
        (∃ j', upperMatM1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatM1 A b i j) := by rfl
theorem reducedMatM2Rule1_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatM2Rule1 A b = Matrix.of fun i j ↦
      @ite EReal
        (∃ j', upperMatM2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatM2 A b i j) := by rfl
@[simp, grind =] theorem reducedMatM2Rule1_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowEqSet A b) (j : Fin n) :
    reducedMatM2Rule1 A b i j =
      @ite EReal
        (∃ j', upperMatM2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatM2 A b i j) := by rfl

theorem reducedMatM1Rule1_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i : rowEqSet A b} :
    reducedMatM1Rule1 A b i = (fun _ ↦ ⊤) ↔ (0 : Fin 2) ∉ rule1Dom A b i := by
  rw [mem_rule1Dom_iff_forall_le_upperMatM, not_forall]
  simp only [upperMatM_zero, not_le, funext_iff, reducedMatM1Rule1_apply]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ite_eq_left h⟩
  by_cases hcond : ∃ j', upperMatM1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal)
  · exact hcond
  · have h0 := h 0; rw [ite_eq_right hcond, upperMatM1_apply] at h0
    exact absurd h0 (EReal.coe_ne_top _)

theorem reducedMatM2Rule1_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i : rowEqSet A b} :
    reducedMatM2Rule1 A b i = (fun _ ↦ ⊤) ↔ (1 : Fin 2) ∉ rule1Dom A b i := by
  rw [mem_rule1Dom_iff_forall_le_upperMatM, not_forall]
  simp only [upperMatM_one, not_le, funext_iff, reducedMatM2Rule1_apply]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ite_eq_left h⟩
  by_cases hcond : ∃ j', upperMatM2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal)
  · exact hcond
  · have h0 := h 0; rw [ite_eq_right hcond, upperMatM2_apply] at h0
    exact absurd h0 (EReal.coe_ne_top _)

theorem reducedMatM1Rule1_row_eq_upperMatM1 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} (h : (0 : Fin 2) ∈ rule1Dom A b i) :
    reducedMatM1Rule1 A b i = upperMatM1 A b i := by
  have hnot : ¬ ∃ j', upperMatM1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal) := by
    rintro ⟨j', hj'⟩
    have hle := mem_rule1Dom_iff_forall_le_upperMatM.mp h j'
    rw [upperMatM_zero] at hle; exact hj'.not_ge hle
  ext j; rw [reducedMatM1Rule1_apply, ite_eq_right hnot]

theorem reducedMatM2Rule1_row_eq_upperMatM2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} (h : (1 : Fin 2) ∈ rule1Dom A b i) :
    reducedMatM2Rule1 A b i = upperMatM2 A b i := by
  have hnot : ¬ ∃ j', upperMatM2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal) := by
    rintro ⟨j', hj'⟩
    have hle := mem_rule1Dom_iff_forall_le_upperMatM.mp h j'
    rw [upperMatM_one] at hle; exact hj'.not_ge hle
  ext j; rw [reducedMatM2Rule1_apply, ite_eq_right hnot]

theorem rule1Dom_eq_empty_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowEqSet A b} :
    rule1Dom A b i = ∅ ↔
      reducedMatM1Rule1 A b i = (fun _ ↦ ⊤) ∧ reducedMatM2Rule1 A b i = (fun _ ↦ ⊤) := by
  rw [reducedMatM1Rule1_row_eq_top_iff, reducedMatM2Rule1_row_eq_top_iff,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ ?_⟩
  rcases fin2_eq_zero_or_one t with rfl | rfl <;> assumption

/-- If the first simplification rule empties the branch domain at some $i \in I_2$, the problem
is infeasible. -/
theorem feasibleSet_eq_empty_of_rule1Dom_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1) (h : ∃ i : rowEqSet A b, rule1Dom A b i = ∅) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  rw [feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty hb, Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := mem_rule1Dom_of_admissible he i; rw [hi] at hmem; exact hmem

/-- If both rows $\overline{\mathbf{M}}_i^1$ and $\overline{\mathbf{M}}_i^2$ become all-$\infty$
under the first simplification rule for some $i \in I_2$, the problem is infeasible. -/
theorem feasibleSet_eq_empty_of_rule1_both_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1)
    (h : ∃ i : rowEqSet A b,
      reducedMatM1Rule1 A b i = (fun _ ↦ ⊤) ∧ reducedMatM2Rule1 A b i = (fun _ ↦ ⊤)) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  exact feasibleSet_eq_empty_of_rule1Dom_eq_empty hb ⟨i, rule1Dom_eq_empty_iff.mpr hi⟩

end Rule1

/-! ### Rule 2: elimination over `I₃` against `max(X̲₁, X̲₂)` -/

section Rule2

variable {n : ℕ}

/-- Coordinate trigger equivalence for the second simplification rule over $I_3$. -/
theorem rule2_trigger_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2} :
    (∃ j : Fin n, upperMatN A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal)) ↔
      ∃ j : Fin n, rowUpperBranch A b i.1 t j < max (xLower1 A b j) (xLower2 A b j) := by
  simp only [upperMatN_apply, EReal.coe_lt_coe_iff, Pi.sup_apply]

/-- Second simplification rule: if an entry in row $i \in I_3$, branch $t$, falls strictly below
$\max(\underline{X}_1, \underline{X}_2)$, then every selection triple choosing $e''(i) = t$ is
inadmissible. -/
theorem not_isAdmissibleTriple_of_rule2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatN A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.2 i = t) : ¬ IsAdmissibleTriple A b e := by
  obtain ⟨j, hj⟩ := rule2_trigger_iff.mp h
  intro hadm
  have hlow : max (xLower1 A b j) (xLower2 A b j) ≤ tripleLowerVec A b e j :=
    sup_xLower1_xLower2_le_tripleLowerVec A b e j
  have hupp : tripleUpperVec A b e j ≤ rowUpperBranch A b i.1 t j := by
    calc tripleUpperVec A b e j ≤ xUpper3 A b e.2.2 j := tripleUpperVec_le_xUpper3 A b e j
      _ ≤ rowUpperBranch A b i.1 (e.2.2 i) j := xUpper3_le_rowUpperBranch A b e.2.2 i j
      _ = rowUpperBranch A b i.1 t j := by rw [he]
  exact hj.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm j)).trans hupp)

theorem not_mem_admissibleTripleSet_of_rule2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatN A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.2 i = t) : e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule2 h he

theorem Icc_triple_eq_empty_of_rule2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2}
    (h : ∃ j : Fin n, upperMatN A b t i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.2 i = t) :
    Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) = ∅ := by
  rw [Set.Icc_eq_empty_iff, ← isAdmissibleTriple_iff]; exact not_isAdmissibleTriple_of_rule2 h he

/-- Specialization of the second simplification rule to branch `0` ($\overline{\mathbf{N}}^1$).
-/
theorem not_isAdmissibleTriple_of_rule2_zero {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b}
    (h : ∃ j : Fin n, upperMatN1 A b i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.2 i = 0) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule2 (t := 0) (by simpa using h) he

/-- Specialization of the second simplification rule to branch `1` ($\overline{\mathbf{N}}^2$).
-/
theorem not_isAdmissibleTriple_of_rule2_one {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b}
    (h : ∃ j : Fin n, upperMatN2 A b i j < (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal))
    {e : SelectionTriple A b} (he : e.2.2 i = 1) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule2 (t := 1) (by simpa using h) he

/-- Surviving branch domain at row $i \in I_3$ after applying the second simplification rule. -/
noncomputable def rule2Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) : Set (Fin 2) :=
  {t | ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j}

theorem rule2Dom_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : rowLtSet A b) :
    rule2Dom A b i =
      {t | ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j} := by rfl
@[simp, grind =] theorem mem_rule2Dom_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2} :
    t ∈ rule2Dom A b i ↔
      ∀ j, max (xLower1 A b j) (xLower2 A b j) ≤ rowUpperBranch A b i.1 t j := by rfl

theorem mem_rule2Dom_iff_forall_le_upperMatN {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {t : Fin 2} :
    t ∈ rule2Dom A b i ↔
      ∀ j, (((xLower1 A b ⊔ xLower2 A b) j : ℝ) : EReal) ≤ upperMatN A b t i j := by
  simp only [mem_rule2Dom_iff, upperMatN_apply, EReal.coe_le_coe_iff, Pi.sup_apply]

theorem mem_rule2Dom_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i : rowLtSet A b) :
    e.2.2 i ∈ rule2Dom A b i := by
  by_contra hnot; rw [mem_rule2Dom_iff, not_forall] at hnot; obtain ⟨j, hj⟩ := hnot
  exact not_mem_admissibleTripleSet_of_rule2 (rule2_trigger_iff.mpr ⟨j, lt_of_not_ge hj⟩) rfl he

/-- Reduced matrix $\overline{\mathbf{N}}^1$ after applying the second simplification rule. -/
noncomputable def reducedMatN1Rule2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal
      (∃ j', upperMatN1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
      (Classical.propDecidable _) ⊤ (upperMatN1 A b i j)

/-- Reduced matrix $\overline{\mathbf{N}}^2$ after applying the second simplification rule. -/
noncomputable def reducedMatN2Rule2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal
      (∃ j', upperMatN2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
      (Classical.propDecidable _) ⊤ (upperMatN2 A b i j)

theorem reducedMatN1Rule2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatN1Rule2 A b = Matrix.of fun i j ↦
      @ite EReal
        (∃ j', upperMatN1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatN1 A b i j) := by rfl
@[simp, grind =] theorem reducedMatN1Rule2_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) (j : Fin n) :
    reducedMatN1Rule2 A b i j =
      @ite EReal
        (∃ j', upperMatN1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatN1 A b i j) := by rfl
theorem reducedMatN2Rule2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatN2Rule2 A b = Matrix.of fun i j ↦
      @ite EReal
        (∃ j', upperMatN2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatN2 A b i j) := by rfl
@[simp, grind =] theorem reducedMatN2Rule2_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) (j : Fin n) :
    reducedMatN2Rule2 A b i j =
      @ite EReal
        (∃ j', upperMatN2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal))
        (Classical.propDecidable _) ⊤ (upperMatN2 A b i j) := by rfl

theorem reducedMatN1Rule2_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i : rowLtSet A b} :
    reducedMatN1Rule2 A b i = (fun _ ↦ ⊤) ↔ (0 : Fin 2) ∉ rule2Dom A b i := by
  rw [mem_rule2Dom_iff_forall_le_upperMatN, not_forall]
  simp only [upperMatN_zero, not_le, funext_iff, reducedMatN1Rule2_apply]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ite_eq_left h⟩
  by_cases hcond : ∃ j', upperMatN1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal)
  · exact hcond
  · have h0 := h 0; rw [ite_eq_right hcond, upperMatN1_apply] at h0
    exact absurd h0 (EReal.coe_ne_top _)

theorem reducedMatN2Rule2_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i : rowLtSet A b} :
    reducedMatN2Rule2 A b i = (fun _ ↦ ⊤) ↔ (1 : Fin 2) ∉ rule2Dom A b i := by
  rw [mem_rule2Dom_iff_forall_le_upperMatN, not_forall]
  simp only [upperMatN_one, not_le, funext_iff, reducedMatN2Rule2_apply]
  refine ⟨fun h ↦ ?_, fun h _ ↦ ite_eq_left h⟩
  by_cases hcond : ∃ j', upperMatN2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal)
  · exact hcond
  · have h0 := h 0; rw [ite_eq_right hcond, upperMatN2_apply] at h0
    exact absurd h0 (EReal.coe_ne_top _)

theorem reducedMatN1Rule2_row_eq_upperMatN1 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} (h : (0 : Fin 2) ∈ rule2Dom A b i) :
    reducedMatN1Rule2 A b i = upperMatN1 A b i := by
  have hnot : ¬ ∃ j', upperMatN1 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal) := by
    rintro ⟨j', hj'⟩
    have hle := mem_rule2Dom_iff_forall_le_upperMatN.mp h j'
    rw [upperMatN_zero] at hle; exact hj'.not_ge hle
  ext j; rw [reducedMatN1Rule2_apply, ite_eq_right hnot]

theorem reducedMatN2Rule2_row_eq_upperMatN2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} (h : (1 : Fin 2) ∈ rule2Dom A b i) :
    reducedMatN2Rule2 A b i = upperMatN2 A b i := by
  have hnot : ¬ ∃ j', upperMatN2 A b i j' < (((xLower1 A b ⊔ xLower2 A b) j' : ℝ) : EReal) := by
    rintro ⟨j', hj'⟩
    have hle := mem_rule2Dom_iff_forall_le_upperMatN.mp h j'
    rw [upperMatN_one] at hle; exact hj'.not_ge hle
  ext j; rw [reducedMatN2Rule2_apply, ite_eq_right hnot]

theorem rule2Dom_eq_empty_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} :
    rule2Dom A b i = ∅ ↔
      reducedMatN1Rule2 A b i = (fun _ ↦ ⊤) ∧ reducedMatN2Rule2 A b i = (fun _ ↦ ⊤) := by
  rw [reducedMatN1Rule2_row_eq_top_iff, reducedMatN2Rule2_row_eq_top_iff,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ ?_⟩
  rcases fin2_eq_zero_or_one t with rfl | rfl <;> assumption

/-- If the second simplification rule empties the branch domain at some $i \in I_3$, the problem
is infeasible. -/
theorem feasibleSet_eq_empty_of_rule2Dom_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1) (h : ∃ i : rowLtSet A b, rule2Dom A b i = ∅) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  rw [feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty hb, Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := mem_rule2Dom_of_admissible he i; rw [hi] at hmem; exact hmem

/-- If both rows $\overline{\mathbf{N}}_i^1$ and $\overline{\mathbf{N}}_i^2$ become all-$\infty$
under the second simplification rule for some $i \in I_3$, the problem is infeasible. -/
theorem feasibleSet_eq_empty_of_rule2_both_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1)
    (h : ∃ i : rowLtSet A b,
      reducedMatN1Rule2 A b i = (fun _ ↦ ⊤) ∧ reducedMatN2Rule2 A b i = (fun _ ↦ ⊤)) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  exact feasibleSet_eq_empty_of_rule2Dom_eq_empty hb ⟨i, rule2Dom_eq_empty_iff.mpr hi⟩

end Rule2

/-! ### Rule 3: elimination of lower selections in `I₃` against `X̅₁` -/

section Rule3

variable {n : ℕ}

/-- Trigger equivalence for the third simplification rule at $(i, j)$ with $i \in I_3$ and
$j \in J_i$. -/
theorem rule3_trigger_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} (j : colGeSet A b i.1) :
    (xUpper1 A b j.1 : EReal) < lowerMatN A b i j.1 ↔ xUpper1 A b j.1 < b i.1 := by
  rw [lowerMatN_eq_coe_of_mem_colGeSet j.2, EReal.coe_lt_coe_iff]

/-- Third simplification rule: if $\underline{n}_{ij} > (\overline{X}_1)_j$ for $i \in I_3$ and
$j \in J_i$, then every selection triple choosing $\underline{e}(i) = j$ is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule3 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : colGeSet A b i.1}
    (h : (xUpper1 A b j.1 : EReal) < lowerMatN A b i j.1)
    {e : SelectionTriple A b} (he : e.1 i = j) : ¬ IsAdmissibleTriple A b e := by
  have hj : xUpper1 A b j.1 < b i.1 := (rule3_trigger_iff j).mp h
  intro hadm
  have hlow : b i.1 ≤ tripleLowerVec A b e j.1 := by
    calc b i.1 = rowLowerVecPair b i.1 j.1 j.1 := (rowLowerVecPair_right b i.1 j.1).symm
      _ = rowLowerVecPair b i.1 (e.1 i).1 j.1 := by rw [he]
      _ ≤ xLower3 A b e.1 j.1 := rowLowerVecPair_le_xLower3 A b e.1 i j.1
      _ ≤ tripleLowerVec A b e j.1 := xLower3_le_tripleLowerVec A b e j.1
  exact hj.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm j.1)).trans
    (tripleUpperVec_le_xUpper1 A b e j.1))

theorem not_mem_admissibleTripleSet_of_rule3 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : colGeSet A b i.1}
    (h : (xUpper1 A b j.1 : EReal) < lowerMatN A b i j.1)
    {e : SelectionTriple A b} (he : e.1 i = j) : e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule3 h he

theorem Icc_triple_eq_empty_of_rule3 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : colGeSet A b i.1}
    (h : (xUpper1 A b j.1 : EReal) < lowerMatN A b i j.1)
    {e : SelectionTriple A b} (he : e.1 i = j) :
    Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) = ∅ := by
  rw [Set.Icc_eq_empty_iff, ← isAdmissibleTriple_iff]; exact not_isAdmissibleTriple_of_rule3 h he

/-- Surviving column selection domain at row $i \in I_3$ after applying the third simplification
rule. -/
noncomputable def rule3Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) : Set (colGeSet A b i.1) :=
  {j | b i.1 ≤ xUpper1 A b j.1}

theorem rule3Dom_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i : rowLtSet A b) :
    rule3Dom A b i = {j | b i.1 ≤ xUpper1 A b j.1} := by rfl
@[simp, grind =] theorem mem_rule3Dom_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : colGeSet A b i.1} :
    j ∈ rule3Dom A b i ↔ b i.1 ≤ xUpper1 A b j.1 := by rfl

theorem mem_rule3Dom_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i : rowLtSet A b) :
    e.1 i ∈ rule3Dom A b i := by
  by_contra hnot; rw [mem_rule3Dom_iff, not_le] at hnot
  exact not_mem_admissibleTripleSet_of_rule3 ((rule3_trigger_iff (e.1 i)).mpr hnot) rfl he

/-- Reduced lower matrix $\underline{\mathbf{N}}$ after applying the third simplification rule. -/
noncomputable def reducedMatNLowRule3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i j ↦
    @ite EReal (j ∈ colGeSet A b i.1 ∧ xUpper1 A b j < b i.1) (Classical.propDecidable _)
      ⊥ (lowerMatN A b i j)

theorem reducedMatNLowRule3_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatNLowRule3 A b = Matrix.of fun i j ↦
      @ite EReal (j ∈ colGeSet A b i.1 ∧ xUpper1 A b j < b i.1) (Classical.propDecidable _)
        ⊥ (lowerMatN A b i j) := by rfl
@[simp, grind =] theorem reducedMatNLowRule3_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) (j : Fin n) :
    reducedMatNLowRule3 A b i j =
      @ite EReal (j ∈ colGeSet A b i.1 ∧ xUpper1 A b j < b i.1) (Classical.propDecidable _)
        ⊥ (lowerMatN A b i j) := by rfl

theorem reducedMatNLowRule3_eq_bot_iff_notMem_rule3Dom {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i : rowLtSet A b} (j : colGeSet A b i.1) :
    reducedMatNLowRule3 A b i j.1 = ⊥ ↔ j ∉ rule3Dom A b i := by
  rw [reducedMatNLowRule3_apply, mem_rule3Dom_iff, not_le]
  by_cases hlt : xUpper1 A b j.1 < b i.1
  · simp [j.2, hlt]
  · simp [j.2, hlt, EReal.coe_ne_bot]

theorem reducedMatNLowRule3_eq_bot_iff_of_mem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : Fin n} (hj : j ∈ colGeSet A b i.1) :
    reducedMatNLowRule3 A b i j = ⊥ ↔ xUpper1 A b j < b i.1 := by
  have h := reducedMatNLowRule3_eq_bot_iff_notMem_rule3Dom (A := A) (b := b) (i := i) ⟨j, hj⟩
  rwa [mem_rule3Dom_iff, not_le] at h

theorem reducedMatNLowRule3_self (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i : rowLtSet A b) : reducedMatNLowRule3 A b i i.1 = (b i.1 : EReal) := by
  rw [reducedMatNLowRule3_apply]; split_ifs with hcond
  · exact absurd hcond.1 (fun hm ↦ ne_of_mem_rowLtSet_of_mem_colGeSet i.2 hm rfl)
  · exact lowerMatN_self i

theorem reducedMatNLowRule3_eq_bot_of_notMem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i : rowLtSet A b} {j : Fin n} (hj : j ∉ colGeSet A b i.1 ∪ {i.1}) :
    reducedMatNLowRule3 A b i j = ⊥ := by
  rw [reducedMatNLowRule3_apply]; split_ifs with hcond
  · rfl
  · exact lowerMatN_eq_bot_of_notMem hj

/-- If the third simplification rule empties the column selection domain at some $i \in I_3$, the
problem is infeasible. -/
theorem feasibleSet_eq_empty_of_rule3Dom_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1) (h : ∃ i : rowLtSet A b, rule3Dom A b i = ∅) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  rw [feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty hb, Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := mem_rule3Dom_of_admissible he i; rw [hi] at hmem; exact hmem

/-- If every entry $\underline{n}_{ij}$ with $j \in J_i$ becomes $-\infty$ under the third
simplification rule for some $i \in I_3$, the problem is infeasible. -/
theorem feasibleSet_eq_empty_of_rule3_all_bot [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ k, b k ∈ Set.Icc 0 1)
    (h : ∃ i : rowLtSet A b, ∀ j ∈ colGeSet A b i.1, reducedMatNLowRule3 A b i j = ⊥) :
    feasibleSet A b = ∅ := by
  obtain ⟨i, hi⟩ := h
  refine feasibleSet_eq_empty_of_rule3Dom_eq_empty hb ⟨i, ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun j ↦ (reducedMatNLowRule3_eq_bot_iff_notMem_rule3Dom j).mp (hi j.1 j.2)

end Rule3

/-! ### Rules 4 and 5: elimination of branch `1` (`2` in 1-based indexing) in `I₂` and `I₃` -/

section Rules4And5

variable {n : ℕ}

/-- Fourth simplification rule: if $i' \in I_2$ and $i'' \in I_3$ satisfy
$a_{i' i''} > b_{i'}$ and $b_{i'} < b_{i''}$, then every selection triple with $e'(i') = 1$
(type 2) is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule4 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} {i'' : rowLtSet A b} (hA : b i'.1 < A i'.1 i''.1)
    (hb_lt : b i'.1 < b i''.1) {e : SelectionTriple A b} (he' : e.2.1 i' = 1) :
    ¬ IsAdmissibleTriple A b e := by
  intro hadm
  have hlow : b i''.1 ≤ tripleLowerVec A b e i''.1 := by
    calc b i''.1 = rowLowerVecPair b i''.1 (e.1 i'').1 i''.1 :=
          (rowLowerVecPair_left b i''.1 (e.1 i'').1).symm
      _ ≤ xLower3 A b e.1 i''.1 := rowLowerVecPair_le_xLower3 A b e.1 i'' i''.1
      _ ≤ tripleLowerVec A b e i''.1 := xLower3_le_tripleLowerVec A b e i''.1
  have hupp : tripleUpperVec A b e i''.1 ≤ b i'.1 := by
    calc tripleUpperVec A b e i''.1 ≤ xUpper2 A b e.2.1 i''.1 :=
          tripleUpperVec_le_xUpper2 A b e i''.1
      _ ≤ rowUpperBranch A b i'.1 (e.2.1 i') i''.1 := xUpper2_le_rowUpperBranch A b e.2.1 i' i''.1
      _ = b i'.1 := by rw [he', rowUpperBranch_one, rowUpperVec2_eq_of_gt hA]
  exact hb_lt.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm i''.1)).trans hupp)

theorem not_mem_admissibleTripleSet_of_rule4 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} {i'' : rowLtSet A b} (hA : b i'.1 < A i'.1 i''.1)
    (hb_lt : b i'.1 < b i''.1) {e : SelectionTriple A b} (he' : e.2.1 i' = 1) :
    e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule4 hA hb_lt he'

theorem upperMatM2_lt_lowerMatN_of_rule4 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} {i'' : rowLtSet A b} (hA : b i'.1 < A i'.1 i''.1)
    (hb_lt : b i'.1 < b i''.1) : upperMatM2 A b i' i''.1 < lowerMatN A b i'' i''.1 := by
  rw [upperMatM2_apply, rowUpperVec2_eq_of_gt hA, lowerMatN_self, EReal.coe_lt_coe_iff]
  exact hb_lt

/-- Fifth simplification rule: if $i_r'', i_s'' \in I_3$ satisfy
$a_{i_r'' i_s''} > b_{i_r''}$ and $b_{i_r''} < b_{i_s''}$ (which automatically entails
$i_r'' \neq i_s''$), then every selection triple with $e''(i_r'') = 1$ (type 2) is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule5 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i_r'' i_s'' : rowLtSet A b} (hA : b i_r''.1 < A i_r''.1 i_s''.1)
    (hb_lt : b i_r''.1 < b i_s''.1) {e : SelectionTriple A b} (he'' : e.2.2 i_r'' = 1) :
    ¬ IsAdmissibleTriple A b e := by
  intro hadm
  have hlow : b i_s''.1 ≤ tripleLowerVec A b e i_s''.1 := by
    calc b i_s''.1 = rowLowerVecPair b i_s''.1 (e.1 i_s'').1 i_s''.1 :=
          (rowLowerVecPair_left b i_s''.1 (e.1 i_s'').1).symm
      _ ≤ xLower3 A b e.1 i_s''.1 := rowLowerVecPair_le_xLower3 A b e.1 i_s'' i_s''.1
      _ ≤ tripleLowerVec A b e i_s''.1 := xLower3_le_tripleLowerVec A b e i_s''.1
  have hupp : tripleUpperVec A b e i_s''.1 ≤ b i_r''.1 := by
    calc tripleUpperVec A b e i_s''.1 ≤ xUpper3 A b e.2.2 i_s''.1 :=
          tripleUpperVec_le_xUpper3 A b e i_s''.1
      _ ≤ rowUpperBranch A b i_r''.1 (e.2.2 i_r'') i_s''.1 :=
          xUpper3_le_rowUpperBranch A b e.2.2 i_r'' i_s''.1
      _ = b i_r''.1 := by rw [he'', rowUpperBranch_one, rowUpperVec2_eq_of_gt hA]
  exact hb_lt.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm i_s''.1)).trans hupp)

theorem not_mem_admissibleTripleSet_of_rule5 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i_r'' i_s'' : rowLtSet A b} (hA : b i_r''.1 < A i_r''.1 i_s''.1)
    (hb_lt : b i_r''.1 < b i_s''.1) {e : SelectionTriple A b} (he'' : e.2.2 i_r'' = 1) :
    e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule5 hA hb_lt he''

/-- Reduced upper-branch domain for $e'(i')$ ($i' \in I_2$) after eliminating branches that fall
below $\max(\underline{X}_1, \underline{X}_2)$ or conflict with a row in $I_3$. -/
noncomputable def reducedDom2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i' : rowEqSet A b) : Set (Fin 2) :=
  {t ∈ rule1Dom A b i' |
    ¬ (t = 1 ∧ ∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1)}

theorem reducedDom2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i' : rowEqSet A b) :
    reducedDom2 A b i' =
      {t ∈ rule1Dom A b i' |
        ¬ (t = 1 ∧ ∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1)} := by rfl
@[simp, grind =] theorem mem_reducedDom2_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} {t : Fin 2} :
    t ∈ reducedDom2 A b i' ↔ t ∈ rule1Dom A b i' ∧
      ¬ (t = 1 ∧ ∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1) := by rfl

theorem reducedDom2_subset_rule1Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i' : rowEqSet A b) : reducedDom2 A b i' ⊆ rule1Dom A b i' := fun _ ht ↦ ht.1

theorem zero_mem_reducedDom2_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} : (0 : Fin 2) ∈ reducedDom2 A b i' ↔ (0 : Fin 2) ∈ rule1Dom A b i' := by
  simp [mem_reducedDom2_iff]

theorem one_mem_reducedDom2_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} :
    (1 : Fin 2) ∈ reducedDom2 A b i' ↔ (1 : Fin 2) ∈ rule1Dom A b i' ∧
      ¬ ∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1 := by
  simp [mem_reducedDom2_iff]

theorem mem_reducedDom2_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i' : rowEqSet A b) :
    e.2.1 i' ∈ reducedDom2 A b i' := by
  refine ⟨mem_rule1Dom_of_admissible he i', ?_⟩
  rintro ⟨ht, i'', hA, hb_lt⟩
  exact not_mem_admissibleTripleSet_of_rule4 hA hb_lt ht he

/-- Final reduced matrix $\overline{\mathbf{M}}^2$ over $I_2 \times J$ after upper-branch
elimination. -/
noncomputable def reducedMatM2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowEqSet A b) (Fin n) EReal :=
  Matrix.of fun i' j ↦
    @ite EReal (∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1)
      (Classical.propDecidable _) ⊤ (reducedMatM2Rule1 A b i' j)

theorem reducedMatM2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatM2 A b = Matrix.of fun i' j ↦
      @ite EReal (∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1)
        (Classical.propDecidable _) ⊤ (reducedMatM2Rule1 A b i' j) := by rfl
@[simp, grind =] theorem reducedMatM2_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i' : rowEqSet A b) (j : Fin n) :
    reducedMatM2 A b i' j =
      @ite EReal (∃ i'' : rowLtSet A b, b i'.1 < A i'.1 i''.1 ∧ b i'.1 < b i''.1)
        (Classical.propDecidable _) ⊤ (reducedMatM2Rule1 A b i' j) := by rfl

theorem reducedMatM2_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} :
    reducedMatM2 A b i' = (fun _ ↦ ⊤) ↔ (1 : Fin 2) ∉ reducedDom2 A b i' := by
  rw [one_mem_reducedDom2_iff, not_and_or, not_not, ← reducedMatM2Rule1_row_eq_top_iff, funext_iff]
  simp only [reducedMatM2_apply]
  split_ifs with hcond
  · exact ⟨fun _ ↦ Or.inr hcond, fun _ _ ↦ rfl⟩
  · exact ⟨fun h ↦ Or.inl (funext h), fun hor j ↦ congr_fun (hor.resolve_right hcond) j⟩

theorem reducedMatM2_row_eq_upperMatM2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} (h : (1 : Fin 2) ∈ reducedDom2 A b i') :
    reducedMatM2 A b i' = upperMatM2 A b i' := by
  obtain ⟨h1, hnot⟩ := one_mem_reducedDom2_iff.mp h
  ext j; rw [reducedMatM2_apply, ite_eq_right hnot]
  exact congr_fun (reducedMatM2Rule1_row_eq_upperMatM2 h1) j

theorem reducedDom2_eq_singleton_zero_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i' : rowEqSet A b} :
    reducedDom2 A b i' = {0} ↔
      reducedMatM1Rule1 A b i' ≠ (fun _ ↦ ⊤) ∧ reducedMatM2 A b i' = (fun _ ↦ ⊤) := by
  rw [ne_eq, reducedMatM1Rule1_row_eq_top_iff, reducedMatM2_row_eq_top_iff,
    ← zero_mem_reducedDom2_iff, not_not]
  refine ⟨fun h ↦ by rw [h]; exact ⟨Set.mem_singleton 0, by simp⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext t; rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [h0, h1]

theorem reducedDom2_eq_empty_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} :
    reducedDom2 A b i' = ∅ ↔
      reducedMatM1Rule1 A b i' = (fun _ ↦ ⊤) ∧ reducedMatM2 A b i' = (fun _ ↦ ⊤) := by
  rw [reducedMatM1Rule1_row_eq_top_iff, reducedMatM2_row_eq_top_iff,
    ← zero_mem_reducedDom2_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ ?_⟩
  rcases fin2_eq_zero_or_one t with rfl | rfl <;> assumption

/-- Reduced upper-branch domain for $e''(i'')$ ($i'' \in I_3$) after eliminating branches that fall
below $\max(\underline{X}_1, \underline{X}_2)$ or conflict with another row in $I_3$. -/
noncomputable def reducedDom3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) : Set (Fin 2) :=
  {t ∈ rule2Dom A b i'' |
    ¬ (t = 1 ∧ ∃ i_s'' : rowLtSet A b,
      i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1)}

theorem reducedDom3_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i'' : rowLtSet A b) :
    reducedDom3 A b i'' =
      {t ∈ rule2Dom A b i'' |
        ¬ (t = 1 ∧ ∃ i_s'' : rowLtSet A b,
          i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1)} := by rfl
@[simp, grind =] theorem mem_reducedDom3_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} {t : Fin 2} :
    t ∈ reducedDom3 A b i'' ↔ t ∈ rule2Dom A b i'' ∧
      ¬ (t = 1 ∧ ∃ i_s'' : rowLtSet A b,
        i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1) := by rfl

theorem reducedDom3_subset_rule2Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) : reducedDom3 A b i'' ⊆ rule2Dom A b i'' := fun _ ht ↦ ht.1

theorem zero_mem_reducedDom3_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} :
    (0 : Fin 2) ∈ reducedDom3 A b i'' ↔ (0 : Fin 2) ∈ rule2Dom A b i'' := by
  simp [mem_reducedDom3_iff]

theorem one_mem_reducedDom3_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} :
    (1 : Fin 2) ∈ reducedDom3 A b i'' ↔ (1 : Fin 2) ∈ rule2Dom A b i'' ∧
      ¬ ∃ i_s'' : rowLtSet A b,
        i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1 := by
  simp [mem_reducedDom3_iff]

theorem mem_reducedDom3_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i'' : rowLtSet A b) :
    e.2.2 i'' ∈ reducedDom3 A b i'' := by
  refine ⟨mem_rule2Dom_of_admissible he i'', ?_⟩
  rintro ⟨ht, i_s'', -, hA, hb_lt⟩
  exact not_mem_admissibleTripleSet_of_rule5 hA hb_lt ht he

/-- Final reduced matrix $\overline{\mathbf{N}}^2$ over $I_3 \times J$ after upper-branch
elimination. -/
noncomputable def reducedMatN2 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i'' j ↦
    @ite EReal
      (∃ i_s'' : rowLtSet A b, i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1)
      (Classical.propDecidable _) ⊤ (reducedMatN2Rule2 A b i'' j)

theorem reducedMatN2_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatN2 A b = Matrix.of fun i'' j ↦
      @ite EReal
        (∃ i_s'' : rowLtSet A b,
          i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1)
        (Classical.propDecidable _) ⊤ (reducedMatN2Rule2 A b i'' j) := by rfl
@[simp, grind =] theorem reducedMatN2_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) (j : Fin n) :
    reducedMatN2 A b i'' j =
      @ite EReal
        (∃ i_s'' : rowLtSet A b,
          i_s'' ≠ i'' ∧ b i''.1 < A i''.1 i_s''.1 ∧ b i''.1 < b i_s''.1)
        (Classical.propDecidable _) ⊤ (reducedMatN2Rule2 A b i'' j) := by rfl

theorem reducedMatN2_row_eq_top_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} :
    reducedMatN2 A b i'' = (fun _ ↦ ⊤) ↔ (1 : Fin 2) ∉ reducedDom3 A b i'' := by
  rw [one_mem_reducedDom3_iff, not_and_or, not_not, ← reducedMatN2Rule2_row_eq_top_iff, funext_iff]
  simp only [reducedMatN2_apply]
  split_ifs with hcond
  · exact ⟨fun _ ↦ Or.inr hcond, fun _ _ ↦ rfl⟩
  · exact ⟨fun h ↦ Or.inl (funext h), fun hor j ↦ congr_fun (hor.resolve_right hcond) j⟩

theorem reducedMatN2_row_eq_upperMatN2 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} (h : (1 : Fin 2) ∈ reducedDom3 A b i'') :
    reducedMatN2 A b i'' = upperMatN2 A b i'' := by
  obtain ⟨h1, hnot⟩ := one_mem_reducedDom3_iff.mp h
  ext j; rw [reducedMatN2_apply, ite_eq_right hnot]
  exact congr_fun (reducedMatN2Rule2_row_eq_upperMatN2 h1) j

theorem reducedDom3_eq_singleton_zero_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i'' : rowLtSet A b} :
    reducedDom3 A b i'' = {0} ↔
      reducedMatN1Rule2 A b i'' ≠ (fun _ ↦ ⊤) ∧ reducedMatN2 A b i'' = (fun _ ↦ ⊤) := by
  rw [ne_eq, reducedMatN1Rule2_row_eq_top_iff, reducedMatN2_row_eq_top_iff,
    ← zero_mem_reducedDom3_iff, not_not]
  refine ⟨fun h ↦ by rw [h]; exact ⟨Set.mem_singleton 0, by simp⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext t; rcases fin2_eq_zero_or_one t with rfl | rfl <;> simp [h0, h1]

theorem reducedDom3_eq_empty_iff [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} :
    reducedDom3 A b i'' = ∅ ↔
      reducedMatN1Rule2 A b i'' = (fun _ ↦ ⊤) ∧ reducedMatN2 A b i'' = (fun _ ↦ ⊤) := by
  rw [reducedMatN1Rule2_row_eq_top_iff, reducedMatN2_row_eq_top_iff,
    ← zero_mem_reducedDom3_iff, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ t ↦ ?_⟩
  rcases fin2_eq_zero_or_one t with rfl | rfl <;> assumption

end Rules4And5

/-! ### Rules 6 and 7, full reduced search space, and algorithm completeness -/

section Rules6And7AndReduction

variable {n : ℕ}

/-- Sixth simplification rule, general-domain form: if every admissible triple satisfies
$e'(i') = 0$ for some $i' \in I_2$, and $i'' \in I_3$ satisfies $b_{i'} < b_{i''}$, then every
selection triple with $\underline{e}(i'') = i'$ (which entails $i' \in J_{i''}$) is inadmissible.
-/
theorem not_isAdmissibleTriple_of_rule6_of_forall_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i' : rowEqSet A b}
    (hzero : ∀ e ∈ admissibleTripleSet A b, e.2.1 i' = 0)
    {i'' : rowLtSet A b} (hb_lt : b i'.1 < b i''.1)
    {e : SelectionTriple A b} (he : (e.1 i'').1 = i'.1) : ¬ IsAdmissibleTriple A b e := by
  intro hadm
  have he'0 : e.2.1 i' = 0 := hzero e (mem_admissibleTripleSet_iff.mpr hadm)
  have hlow : b i''.1 ≤ tripleLowerVec A b e i'.1 := by
    calc b i''.1 = rowLowerVecPair b i''.1 i'.1 i'.1 := (rowLowerVecPair_right b i''.1 i'.1).symm
      _ = rowLowerVecPair b i''.1 (e.1 i'').1 i'.1 := by rw [he]
      _ ≤ xLower3 A b e.1 i'.1 := rowLowerVecPair_le_xLower3 A b e.1 i'' i'.1
      _ ≤ tripleLowerVec A b e i'.1 := xLower3_le_tripleLowerVec A b e i'.1
  have hupp : tripleUpperVec A b e i'.1 ≤ b i'.1 := by
    calc tripleUpperVec A b e i'.1 ≤ xUpper2 A b e.2.1 i'.1 := tripleUpperVec_le_xUpper2 A b e i'.1
      _ ≤ rowUpperBranch A b i'.1 (e.2.1 i') i'.1 := xUpper2_le_rowUpperBranch A b e.2.1 i' i'.1
      _ = b i'.1 := by rw [he'0, rowUpperBranch_zero, rowUpperVec1_self]
  exact hb_lt.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm i'.1)).trans hupp)

/-- Sixth simplification rule, reduced-domain form: if branch `1` is eliminated from the reduced
domain at $i' \in I_2$, and $i'' \in I_3$ satisfies $b_{i'} < b_{i''}$, then every selection triple
with $\underline{e}(i'') = i'$ is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule6 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} (hnot1 : (1 : Fin 2) ∉ reducedDom2 A b i')
    {i'' : rowLtSet A b} (hb_lt : b i'.1 < b i''.1)
    {e : SelectionTriple A b} (he : (e.1 i'').1 = i'.1) : ¬ IsAdmissibleTriple A b e := by
  refine not_isAdmissibleTriple_of_rule6_of_forall_eq_zero (fun e0 he0 ↦ ?_) hb_lt he
  rcases fin2_eq_zero_or_one (e0.2.1 i') with h0 | h1
  · exact h0
  · exact absurd (h1 ▸ mem_reducedDom2_of_admissible he0 i') hnot1

theorem not_isAdmissibleTriple_of_rule6_of_eq_singleton {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i' : rowEqSet A b} (hdom : reducedDom2 A b i' = {0})
    {i'' : rowLtSet A b} (hb_lt : b i'.1 < b i''.1)
    {e : SelectionTriple A b} (he : (e.1 i'').1 = i'.1) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule6 (by rw [hdom]; simp) hb_lt he

theorem not_isAdmissibleTriple_of_rule6_of_mat_eq_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i' : rowEqSet A b} (htop : reducedMatM2 A b i' = (fun _ ↦ ⊤))
    {i'' : rowLtSet A b} (hb_lt : b i'.1 < b i''.1)
    {e : SelectionTriple A b} (he : (e.1 i'').1 = i'.1) : ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule6 (reducedMatM2_row_eq_top_iff.mp htop) hb_lt he

theorem not_mem_admissibleTripleSet_of_rule6 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i' : rowEqSet A b} (hnot1 : (1 : Fin 2) ∉ reducedDom2 A b i')
    {i'' : rowLtSet A b} (hb_lt : b i'.1 < b i''.1)
    {e : SelectionTriple A b} (he : (e.1 i'').1 = i'.1) : e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule6 hnot1 hb_lt he

/-- Seventh simplification rule, general-domain form: if every admissible triple satisfies
$e''(i_r'') = 0$ for some $i_r'' \in I_3$, and $i_s'' \in I_3$ satisfies $b_{i_r''} < b_{i_s''}$
(entailing $i_r'' \neq i_s''$), then every selection triple with $\underline{e}(i_s'') = i_r''$
(entailing $i_r'' \in J_{i_s''}$) is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule7_of_forall_eq_zero {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i_r'' : rowLtSet A b}
    (hzero : ∀ e ∈ admissibleTripleSet A b, e.2.2 i_r'' = 0)
    {i_s'' : rowLtSet A b} (hb_lt : b i_r''.1 < b i_s''.1)
    {e : SelectionTriple A b} (he : (e.1 i_s'').1 = i_r''.1) :
    ¬ IsAdmissibleTriple A b e := by
  intro hadm
  have he''0 : e.2.2 i_r'' = 0 := hzero e (mem_admissibleTripleSet_iff.mpr hadm)
  have hlow : b i_s''.1 ≤ tripleLowerVec A b e i_r''.1 := by
    calc b i_s''.1 = rowLowerVecPair b i_s''.1 i_r''.1 i_r''.1 :=
          (rowLowerVecPair_right b i_s''.1 i_r''.1).symm
      _ = rowLowerVecPair b i_s''.1 (e.1 i_s'').1 i_r''.1 := by rw [he]
      _ ≤ xLower3 A b e.1 i_r''.1 := rowLowerVecPair_le_xLower3 A b e.1 i_s'' i_r''.1
      _ ≤ tripleLowerVec A b e i_r''.1 := xLower3_le_tripleLowerVec A b e i_r''.1
  have hupp : tripleUpperVec A b e i_r''.1 ≤ b i_r''.1 := by
    calc tripleUpperVec A b e i_r''.1 ≤ xUpper3 A b e.2.2 i_r''.1 :=
          tripleUpperVec_le_xUpper3 A b e i_r''.1
      _ ≤ rowUpperBranch A b i_r''.1 (e.2.2 i_r'') i_r''.1 :=
          xUpper3_le_rowUpperBranch A b e.2.2 i_r'' i_r''.1
      _ = b i_r''.1 := by rw [he''0, rowUpperBranch_zero, rowUpperVec1_self]
  exact hb_lt.not_ge ((hlow.trans (isAdmissibleTriple_iff.mp hadm i_r''.1)).trans hupp)

/-- Seventh simplification rule, reduced-domain form: if branch `1` is eliminated from the reduced
domain at $i_r'' \in I_3$, and $i_s'' \in I_3$ satisfies $b_{i_r''} < b_{i_s''}$, then every
selection triple with $\underline{e}(i_s'') = i_r''$ is inadmissible. -/
theorem not_isAdmissibleTriple_of_rule7 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i_r'' : rowLtSet A b} (hnot1 : (1 : Fin 2) ∉ reducedDom3 A b i_r'')
    {i_s'' : rowLtSet A b} (hb_lt : b i_r''.1 < b i_s''.1)
    {e : SelectionTriple A b} (he : (e.1 i_s'').1 = i_r''.1) :
    ¬ IsAdmissibleTriple A b e := by
  refine not_isAdmissibleTriple_of_rule7_of_forall_eq_zero (fun e0 he0 ↦ ?_) hb_lt he
  rcases fin2_eq_zero_or_one (e0.2.2 i_r'') with h0 | h1
  · exact h0
  · exact absurd (h1 ▸ mem_reducedDom3_of_admissible he0 i_r'') hnot1

theorem not_isAdmissibleTriple_of_rule7_of_eq_singleton {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i_r'' : rowLtSet A b} (hdom : reducedDom3 A b i_r'' = {0})
    {i_s'' : rowLtSet A b} (hb_lt : b i_r''.1 < b i_s''.1)
    {e : SelectionTriple A b} (he : (e.1 i_s'').1 = i_r''.1) :
    ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule7 (by rw [hdom]; simp) hb_lt he

theorem not_isAdmissibleTriple_of_rule7_of_mat_eq_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {i_r'' : rowLtSet A b} (htop : reducedMatN2 A b i_r'' = (fun _ ↦ ⊤))
    {i_s'' : rowLtSet A b} (hb_lt : b i_r''.1 < b i_s''.1)
    {e : SelectionTriple A b} (he : (e.1 i_s'').1 = i_r''.1) :
    ¬ IsAdmissibleTriple A b e :=
  not_isAdmissibleTriple_of_rule7 (reducedMatN2_row_eq_top_iff.mp htop) hb_lt he

theorem not_mem_admissibleTripleSet_of_rule7 {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i_r'' : rowLtSet A b} (hnot1 : (1 : Fin 2) ∉ reducedDom3 A b i_r'')
    {i_s'' : rowLtSet A b} (hb_lt : b i_r''.1 < b i_s''.1)
    {e : SelectionTriple A b} (he : (e.1 i_s'').1 = i_r''.1) :
    e ∉ admissibleTripleSet A b := by
  rw [mem_admissibleTripleSet_iff]; exact not_isAdmissibleTriple_of_rule7 hnot1 hb_lt he

/-- Final reduced column selection domain for $\underline{e}(i'')$ ($i'' \in I_3$) after pruning
against $\overline{X}_1$ and forced type-1 upper rows in $I_2$ and $I_3$. -/
noncomputable def reducedLowerDom3 (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) : Set (colGeSet A b i''.1) :=
  {j ∈ rule3Dom A b i'' |
    (¬ ∃ i' : rowEqSet A b,
      i'.1 = j.1 ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∧
    (¬ ∃ i_r'' : rowLtSet A b,
      i_r'' ≠ i'' ∧ i_r''.1 = j.1 ∧ (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1)}

theorem reducedLowerDom3_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) :
    reducedLowerDom3 A b i'' =
      {j ∈ rule3Dom A b i'' |
        (¬ ∃ i' : rowEqSet A b,
          i'.1 = j.1 ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∧
        (¬ ∃ i_r'' : rowLtSet A b,
          i_r'' ≠ i'' ∧ i_r''.1 = j.1 ∧
            (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1)} := by rfl
@[simp, grind =] theorem mem_reducedLowerDom3_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} {j : colGeSet A b i''.1} :
    j ∈ reducedLowerDom3 A b i'' ↔ j ∈ rule3Dom A b i'' ∧
      (¬ ∃ i' : rowEqSet A b,
        i'.1 = j.1 ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∧
      (¬ ∃ i_r'' : rowLtSet A b,
        i_r'' ≠ i'' ∧ i_r''.1 = j.1 ∧
          (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1) := by rfl

theorem reducedLowerDom3_subset_rule3Dom (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) : reducedLowerDom3 A b i'' ⊆ rule3Dom A b i'' := fun _ hj ↦ hj.1

theorem mem_reducedLowerDom3_of_admissible {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} (he : e ∈ admissibleTripleSet A b) (i'' : rowLtSet A b) :
    e.1 i'' ∈ reducedLowerDom3 A b i'' := by
  refine ⟨mem_rule3Dom_of_admissible he i'', ?_, ?_⟩
  · rintro ⟨i', hi', hnot1, hb_lt⟩
    exact not_mem_admissibleTripleSet_of_rule6 hnot1 hb_lt hi'.symm he
  · rintro ⟨i_r'', -, hi_r, hnot1, hb_lt⟩
    exact not_mem_admissibleTripleSet_of_rule7 hnot1 hb_lt hi_r.symm he

/-- Final reduced lower matrix $\underline{\mathbf{N}}$ over $I_3 \times J$ after column-domain
pruning. -/
noncomputable def reducedMatNLow (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Matrix (rowLtSet A b) (Fin n) EReal :=
  Matrix.of fun i'' j ↦
    @ite EReal
      (j ∈ colGeSet A b i''.1 ∧
        ((∃ i' : rowEqSet A b,
          i'.1 = j ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∨
        (∃ i_r'' : rowLtSet A b,
          i_r'' ≠ i'' ∧ i_r''.1 = j ∧
            (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1)))
      (Classical.propDecidable _) ⊥ (reducedMatNLowRule3 A b i'' j)

theorem reducedMatNLow_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedMatNLow A b = Matrix.of fun i'' j ↦
      @ite EReal
        (j ∈ colGeSet A b i''.1 ∧
          ((∃ i' : rowEqSet A b,
            i'.1 = j ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∨
          (∃ i_r'' : rowLtSet A b,
            i_r'' ≠ i'' ∧ i_r''.1 = j ∧
              (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1)))
        (Classical.propDecidable _) ⊥ (reducedMatNLowRule3 A b i'' j) := by rfl
@[simp, grind =] theorem reducedMatNLow_apply (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    (i'' : rowLtSet A b) (j : Fin n) :
    reducedMatNLow A b i'' j =
      @ite EReal
        (j ∈ colGeSet A b i''.1 ∧
          ((∃ i' : rowEqSet A b,
            i'.1 = j ∧ (1 : Fin 2) ∉ reducedDom2 A b i' ∧ b i'.1 < b i''.1) ∨
          (∃ i_r'' : rowLtSet A b,
            i_r'' ≠ i'' ∧ i_r''.1 = j ∧
              (1 : Fin 2) ∉ reducedDom3 A b i_r'' ∧ b i_r''.1 < b i''.1)))
        (Classical.propDecidable _) ⊥ (reducedMatNLowRule3 A b i'' j) := by rfl

theorem reducedMatNLow_eq_bot_iff_notMem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} (j : colGeSet A b i''.1) :
    reducedMatNLow A b i'' j.1 = ⊥ ↔ j ∉ reducedLowerDom3 A b i'' := by
  rw [reducedMatNLow_apply, mem_reducedLowerDom3_iff]
  split_ifs with hcond
  · exact ⟨fun _ ⟨_, h6, h7⟩ ↦ hcond.2.elim h6 h7, fun _ ↦ rfl⟩
  · rw [reducedMatNLowRule3_eq_bot_iff_notMem_rule3Dom j]
    exact ⟨fun hn ⟨h3, _⟩ ↦ hn h3, fun hn h3 ↦
      hn ⟨h3, fun h6 ↦ hcond ⟨j.2, Or.inl h6⟩, fun h7 ↦ hcond ⟨j.2, Or.inr h7⟩⟩⟩

theorem reducedMatNLow_ne_bot_iff_mem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} (j : colGeSet A b i''.1) :
    reducedMatNLow A b i'' j.1 ≠ ⊥ ↔ j ∈ reducedLowerDom3 A b i'' := by
  rw [ne_eq, reducedMatNLow_eq_bot_iff_notMem, not_not]

theorem reducedMatNLow_eq_coe_of_mem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} {j : colGeSet A b i''.1} (hj : j ∈ reducedLowerDom3 A b i'') :
    reducedMatNLow A b i'' j.1 = (b i''.1 : EReal) := by
  have hmem := mem_reducedLowerDom3_iff.mp hj
  rw [reducedMatNLow_apply]; split_ifs with hcond
  · exact absurd hcond.2 (fun hor ↦ hor.elim hmem.2.1 hmem.2.2)
  · rw [reducedMatNLowRule3_apply]; split_ifs with h3
    · exact absurd h3.2 (not_lt.mpr (mem_rule3Dom_iff.mp hmem.1))
    · exact lowerMatN_eq_coe_of_mem_colGeSet j.2

theorem reducedMatNLow_self (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) (i'' : rowLtSet A b) :
    reducedMatNLow A b i'' i''.1 = (b i''.1 : EReal) := by
  rw [reducedMatNLow_apply]; split_ifs with hcond
  · exact absurd hcond.1 (fun hm ↦ ne_of_mem_rowLtSet_of_mem_colGeSet i''.2 hm rfl)
  · exact reducedMatNLowRule3_self A b i''

theorem reducedMatNLow_eq_bot_of_notMem {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {i'' : rowLtSet A b} {j : Fin n} (hj : j ∉ colGeSet A b i''.1 ∪ {i''.1}) :
    reducedMatNLow A b i'' j = ⊥ := by
  rw [reducedMatNLow_apply]; split_ifs with hcond
  · rfl
  · exact reducedMatNLowRule3_eq_bot_of_notMem hj

/-- Reduced search space of selection triples surviving all seven simplification rules. -/
noncomputable def reducedTripleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    Set (SelectionTriple A b) :=
  {e | (∀ i'', e.1 i'' ∈ reducedLowerDom3 A b i'') ∧
    (∀ i', e.2.1 i' ∈ reducedDom2 A b i') ∧
    (∀ i'', e.2.2 i'' ∈ reducedDom3 A b i'')}

theorem reducedTripleSet_def (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    reducedTripleSet A b =
      {e | (∀ i'', e.1 i'' ∈ reducedLowerDom3 A b i'') ∧
        (∀ i', e.2.1 i' ∈ reducedDom2 A b i') ∧
        (∀ i'', e.2.2 i'' ∈ reducedDom3 A b i'')} := by rfl
@[simp, grind =] theorem mem_reducedTripleSet_iff {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ}
    {e : SelectionTriple A b} :
    e ∈ reducedTripleSet A b ↔
      (∀ i'', e.1 i'' ∈ reducedLowerDom3 A b i'') ∧
      (∀ i', e.2.1 i' ∈ reducedDom2 A b i') ∧
      (∀ i'', e.2.2 i'' ∈ reducedDom3 A b i'') := by rfl
theorem reducedTripleSet_finite (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (reducedTripleSet A b).Finite := Set.toFinite _

/-- Matrix-entry characterization of the reduced selection triple set via non-bottom entries of
`reducedMatNLow` and non-top rows of the reduced upper bound matrices. -/
theorem mem_reducedTripleSet_iff_reducedMats [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} {e : SelectionTriple A b} :
    e ∈ reducedTripleSet A b ↔
      (∀ i'', reducedMatNLow A b i'' (e.1 i'').1 ≠ ⊥) ∧
      (∀ i', (e.2.1 i' = 0 → reducedMatM1Rule1 A b i' ≠ (fun _ ↦ ⊤)) ∧
        (e.2.1 i' = 1 → reducedMatM2 A b i' ≠ (fun _ ↦ ⊤))) ∧
      (∀ i'', (e.2.2 i'' = 0 → reducedMatN1Rule2 A b i'' ≠ (fun _ ↦ ⊤)) ∧
        (e.2.2 i'' = 1 → reducedMatN2 A b i'' ≠ (fun _ ↦ ⊤))) := by
  rw [mem_reducedTripleSet_iff]
  refine and_congr (forall_congr' fun i'' ↦ (reducedMatNLow_ne_bot_iff_mem (e.1 i'')).symm)
    (and_congr (forall_congr' fun i' ↦ ?_) (forall_congr' fun i'' ↦ ?_))
  · rw [ne_eq, ne_eq, reducedMatM1Rule1_row_eq_top_iff, reducedMatM2_row_eq_top_iff,
      ← zero_mem_reducedDom2_iff, not_not, not_not]
    rcases fin2_eq_zero_or_one (e.2.1 i') with h | h <;> simp [h]
  · rw [ne_eq, ne_eq, reducedMatN1Rule2_row_eq_top_iff, reducedMatN2_row_eq_top_iff,
      ← zero_mem_reducedDom3_iff, not_not, not_not]
    rcases fin2_eq_zero_or_one (e.2.2 i'') with h | h <;> simp [h]

/-- Every admissible selection triple belongs to the reduced selection triple set. -/
theorem admissibleTripleSet_subset_reducedTripleSet (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) : admissibleTripleSet A b ⊆ reducedTripleSet A b :=
  fun _ he ↦ ⟨mem_reducedLowerDom3_of_admissible he, mem_reducedDom2_of_admissible he,
    mem_reducedDom3_of_admissible he⟩

/-- Restricting admissibility to the reduced triple set recovers the full admissible triple set
$T$. -/
theorem reducedTripleSet_inter_isAdmissibleTriple_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) :
    {e ∈ reducedTripleSet A b | IsAdmissibleTriple A b e} = admissibleTripleSet A b := by
  ext e; rw [Set.mem_ofPred_eq, mem_admissibleTripleSet_iff]
  exact ⟨fun ⟨_, hadm⟩ ↦ hadm,
    fun hadm ↦ ⟨admissibleTripleSet_subset_reducedTripleSet A b
      (mem_admissibleTripleSet_iff.mpr hadm), hadm⟩⟩

/-- Product cardinality of the reduced selection triple set across the surviving domains of
$\underline{e}$, $e'$, and $e''$. -/
theorem ncard_reducedTripleSet (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) :
    (reducedTripleSet A b).ncard =
      (∏ᶠ i'' : rowLtSet A b, (reducedLowerDom3 A b i'').ncard) *
        (∏ᶠ i' : rowEqSet A b, (reducedDom2 A b i').ncard) *
        (∏ᶠ i'' : rowLtSet A b, (reducedDom3 A b i'').ncard) := by
  let S1 : Set (LowerChoice3 A b) := {eLow | ∀ i'', eLow i'' ∈ reducedLowerDom3 A b i''}
  let S2 : Set (UpperChoice2 A b) := {e' | ∀ i', e' i' ∈ reducedDom2 A b i'}
  let S3 : Set (UpperChoice3 A b) := {e'' | ∀ i'', e'' i'' ∈ reducedDom3 A b i''}
  have hprod : reducedTripleSet A b = S1 ×ˢ (S2 ×ˢ S3) := by ext ⟨_, _, _⟩; rfl
  rw [hprod, Set.ncard_prod, Set.ncard_prod, ncard_setOf_forall_mem (reducedLowerDom3 A b),
    ncard_setOf_forall_mem (reducedDom2 A b), ncard_setOf_forall_mem (reducedDom3 A b), mul_assoc]

/-- Fintype-product form of the cardinality of the reduced selection triple set. -/
theorem ncard_reducedTripleSet_eq_prod (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ)
    [Fintype (rowLtSet A b)] [Fintype (rowEqSet A b)] :
    (reducedTripleSet A b).ncard =
      (∏ i'' : rowLtSet A b, (reducedLowerDom3 A b i'').ncard) *
        (∏ i' : rowEqSet A b, (reducedDom2 A b i').ncard) *
        (∏ i'' : rowLtSet A b, (reducedDom3 A b i'').ncard) := by
  rw [ncard_reducedTripleSet, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]

/-- Soundness and completeness of the domain-reduction pipeline: the feasible set equals the union
of cells over admissible triples in the reduced search space. -/
theorem feasibleSet_eq_biUnion_reducedTripleSet [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b =
      ⋃ e ∈ {e ∈ reducedTripleSet A b | IsAdmissibleTriple A b e},
        Set.Icc (tripleLowerVec A b e) (tripleUpperVec A b e) := by
  rw [reducedTripleSet_inter_isAdmissibleTriple_eq, feasibleSet_eq_biUnion_admissibleTripleSet hb]

theorem feasibleSet_nonempty_iff_exists_mem_reducedTripleSet [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    (feasibleSet A b).Nonempty ↔ ∃ e ∈ reducedTripleSet A b, IsAdmissibleTriple A b e := by
  rw [feasibleSet_eq_biUnion_reducedTripleSet hb]; simp

theorem feasibleSet_eq_empty_iff_forall_not_isAdmissible_reducedTripleSet [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1) :
    feasibleSet A b = ∅ ↔ ∀ e ∈ reducedTripleSet A b, ¬ IsAdmissibleTriple A b e := by
  rw [← Set.not_nonempty_iff_eq_empty, feasibleSet_nonempty_iff_exists_mem_reducedTripleSet hb,
    not_exists]
  exact forall_congr' fun _ ↦ not_and

/-- Column-set infeasibility certificate: if $J_i = \varnothing$ for some row $i$, then
$S(\mathbf{A}, \mathbf{b}) = \varnothing$. -/
theorem feasibleSet_eq_empty_of_colGeSet_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (h : ∃ i, colGeSet A b i = ∅) : feasibleSet A b = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]
  intro hne; obtain ⟨i, hi⟩ := h
  have hge := colGeSet_nonempty_of_feasibleSet_nonempty hne i
  rw [hi] at hge; exact Set.not_nonempty_empty hge

/-- Group-bound infeasibility certificate: if
$\max(\underline{X}_1, \underline{X}_2) \not\le \overline{X}_1$, then
$S(\mathbf{A}, \mathbf{b}) = \varnothing$. -/
theorem feasibleSet_eq_empty_of_not_sup_le_xUpper1 [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (h : ¬ xLower1 A b ⊔ xLower2 A b ≤ xUpper1 A b) : feasibleSet A b = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty]; intro hne; exact h (sup_xLower1_xLower2_le_xUpper1 hne)

theorem feasibleSet_eq_empty_of_reducedTripleSet_eq_empty [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : reducedTripleSet A b = ∅) : feasibleSet A b = ∅ := by
  rw [feasibleSet_eq_empty_iff_admissibleTripleSet_eq_empty hb]
  exact Set.eq_empty_of_subset (admissibleTripleSet_subset_reducedTripleSet A b) h

theorem feasibleSet_eq_empty_of_reducedDom2_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i' : rowEqSet A b, reducedDom2 A b i' = ∅) : feasibleSet A b = ∅ := by
  refine feasibleSet_eq_empty_of_reducedTripleSet_eq_empty hb ?_
  obtain ⟨i', hi'⟩ := h; rw [Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := (mem_reducedTripleSet_iff.mp he).2.1 i'; rw [hi'] at hmem; exact hmem

theorem feasibleSet_eq_empty_of_reducedMatM_both_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i' : rowEqSet A b,
      reducedMatM1Rule1 A b i' = (fun _ ↦ ⊤) ∧ reducedMatM2 A b i' = (fun _ ↦ ⊤)) :
    feasibleSet A b = ∅ := by
  obtain ⟨i', hi'⟩ := h
  exact feasibleSet_eq_empty_of_reducedDom2_eq_empty hb ⟨i', reducedDom2_eq_empty_iff.mpr hi'⟩

theorem feasibleSet_eq_empty_of_reducedDom3_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i'' : rowLtSet A b, reducedDom3 A b i'' = ∅) : feasibleSet A b = ∅ := by
  refine feasibleSet_eq_empty_of_reducedTripleSet_eq_empty hb ?_
  obtain ⟨i'', hi''⟩ := h; rw [Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := (mem_reducedTripleSet_iff.mp he).2.2 i''
  rw [hi''] at hmem; exact hmem

theorem feasibleSet_eq_empty_of_reducedMatN_both_top [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i'' : rowLtSet A b,
      reducedMatN1Rule2 A b i'' = (fun _ ↦ ⊤) ∧ reducedMatN2 A b i'' = (fun _ ↦ ⊤)) :
    feasibleSet A b = ∅ := by
  obtain ⟨i'', hi''⟩ := h
  exact feasibleSet_eq_empty_of_reducedDom3_eq_empty hb ⟨i'', reducedDom3_eq_empty_iff.mpr hi''⟩

theorem feasibleSet_eq_empty_of_reducedLowerDom3_eq_empty [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i'' : rowLtSet A b, reducedLowerDom3 A b i'' = ∅) : feasibleSet A b = ∅ := by
  refine feasibleSet_eq_empty_of_reducedTripleSet_eq_empty hb ?_
  obtain ⟨i'', hi''⟩ := h; rw [Set.eq_empty_iff_forall_notMem]
  intro e he; have hmem := (mem_reducedTripleSet_iff.mp he).1 i''
  rw [hi''] at hmem; exact hmem

theorem feasibleSet_eq_empty_of_reducedMatNLow_all_bot [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    {b : Fin n → ℝ} (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (h : ∃ i'' : rowLtSet A b, ∀ j ∈ colGeSet A b i''.1, reducedMatNLow A b i'' j = ⊥) :
    feasibleSet A b = ∅ := by
  obtain ⟨i'', hi''⟩ := h
  refine feasibleSet_eq_empty_of_reducedLowerDom3_eq_empty hb ⟨i'', ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  exact fun j ↦ (reducedMatNLow_eq_bot_iff_notMem j).mp (hi'' j.1 j.2)

end Rules6And7AndReduction

attribute [nolint defsWithUnderscore]
  upperMatM1
  upperMatM2
  upperMatM
  upperMatN1
  upperMatN2
  upperMatN
  lowerMatN
  rule1Dom
  reducedMatM1Rule1
  reducedMatM2Rule1
  rule2Dom
  reducedMatN1Rule2
  reducedMatN2Rule2
  rule3Dom
  reducedMatNLowRule3
  reducedDom2
  reducedMatM2
  reducedDom3
  reducedMatN2
  reducedLowerDom3
  reducedMatNLow
  reducedTripleSet

end Papers.arxiv_2309_12185
