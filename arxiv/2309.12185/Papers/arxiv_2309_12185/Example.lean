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

public import Papers.arxiv_2309_12185.FeasibleRegion
public import Papers.arxiv_2309_12185.Optimization
public import Papers.arxiv_2309_12185.Simplification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worked $10 \times 10$ Linear Optimization Example over Max-Min Fuzzy Relational Equalities

This module formalizes the complete $10 \times 10$ numerical optimization benchmark for minimizing
$\mathbf{c}^T \mathbf{x}$ subject to the max-min fuzzy relational equality
$\mathbf{A} \otimes \mathbf{x} = \mathbf{b}$ on $[0, 1]^{10}$, verifying every index set, group
bound vector, search-space cardinality, simplification domain reduction, feasible region interval,
extreme solution, and global optimal solution under standard Lean axioms.

Zero-based indices `0..9` in `Fin 10` correspond to one-based indices `1..10` in the source text,
and branch indices `0, 1 : Fin 2` correspond to upper-branch labels `1, 2`.

## Main declarations

* `exampleA`, `exampleB`, `exampleC`, `exampleA_mem_Icc`, `exampleB_mem_Icc`: the $10 \times 10$
  fuzzy matrix $\mathbf{A}$, right-hand side $\mathbf{b}$, linear objective vector $\mathbf{c}$,
  and unit-interval membership certificates.
* `colGeSet_example_0`–`colGeSet_example_9`, `rowGtSet_example`, `rowEqSet_example`,
  `rowLtSet_example`: exact column index sets $J_1, \dots, J_{10}$ and row partition
  $I_1 = \{0, 2, 8\}$, $I_2 = \{1, 3, 4, 5\}$, $I_3 = \{6, 7, 9\}$.
* `exampleXUpper1`, `exampleXLower1`, `exampleXLower2`, `xUpper1_example`, `xLower1_example`,
  `xLower2_example`, `sup_xLower1_xLower2_example`: group bound vectors $\overline{\mathbf{X}}_1$,
  $\underline{\mathbf{X}}_1$, $\underline{\mathbf{X}}_2$, and
  $\max\{\underline{\mathbf{X}}_1, \underline{\mathbf{X}}_2\}$.
* `card_upperChoice2_example`, `card_upperChoice3_example`, `card_lowerChoice3_example`,
  `card_selectionTriple_example`: initial unreduced selection cardinalities
  $|\overline{E}_2| = 16$, $|\overline{E}_3| = 8$, $|\underline{E}| = 144$, and
  $|\underline{E} \times \overline{E}_2 \times \overline{E}_3| = 18432$.
* `rule1Dom_example_1`–`rule1Dom_example_5`, `rule2Dom_example`,
  `image_val_rule3Dom_example_6`–`image_val_rule3Dom_example_9`,
  `reducedDom2_example_1`–`reducedDom2_example_5`, `reducedDom3_example`,
  `image_val_reducedLowerDom3_example_6`–`image_val_reducedLowerDom3_example_9`,
  `ncard_reducedTripleSet_example`: step-by-step and final reduced domains under the seven
  simplification rules, reducing the triple search space from $18432$ to $4 \times 2 \times 1 = 8$.
* `exampleMinSol`, `exampleMaxSol`, `feasibleSet_example`, `isLeast_feasibleSet_example`,
  `isGreatest_feasibleSet_example`: exact feasible interval
  $S(\mathbf{A}, \mathbf{b}) = [\underline{\mathbf{x}}, \overline{\mathbf{x}}]$ and its unique
  minimum and maximum solutions.
* `posObjSet_example`, `negObjSet_example`, `exampleOptTriple`,
  `exampleOptTriple_mem_admissibleTripleSet`, `minCandidateVec_exampleOptTriple`,
  `isGlobalMin_exampleMaxSol`, `isGlobalMin_example_iff`, `dotProduct_exampleC_exampleMaxSol`:
  sign partition $J^+, J^-$, optimal admissible triple $e^*$, unique global minimum
  $\mathbf{x}_{e^*} = \overline{\mathbf{x}}$, and exact optimal value
  $\mathbf{c}^T \mathbf{x}_{e^*} = -130727 / 10000 = -13.0727$ (reported to two decimal places as
  $-13.07$).

## Source correspondence

* Section 6, Example 1 (`arXiv:2309.12185v1`), problem specification: `exampleA`, `exampleB`,
  `exampleC`, `exampleA_mem_Icc`, `exampleB_mem_Icc`.
* Section 6, Example 1, Definitions 2–6 and 9 (index sets, row maximal/minimal solutions, group
  bound vectors, and unreduced selection spaces): `colGeSet_example_0`–`colGeSet_example_9`,
  `rowGtSet_example`, `rowEqSet_example`, `rowLtSet_example`,
  `maximal_rowUpperVec1_and_ne_example_of_mem_rowEqSet`,
  `maximal_rowUpperVec1_and_ne_example_of_mem_rowLtSet`, `xUpper1_example`, `xLower1_example`,
  `xLower2_example`, `sup_xLower1_xLower2_example`, `card_upperChoice2_example`,
  `card_upperChoice3_example`, `card_lowerChoice3_example`, `card_selectionTriple_example`,
  `xUpper2_sample_example`, `xUpper3_sample_example`, `xLower3_sample_example`.
* Section 6, Example 1, Rules 1–7 domain reductions and reduced search-space cardinality:
  `rule1Dom_example_1`–`rule1Dom_example_5`, `rule2Dom_example`,
  `image_val_rule3Dom_example_6`–`image_val_rule3Dom_example_9`,
  `reducedDom2_example_1`–`reducedDom2_example_5`, `reducedDom2_example_eq`,
  `reducedDom3_example`, `image_val_reducedLowerDom3_example_6`,
  `image_val_reducedLowerDom3_example_7`, `image_val_reducedLowerDom3_example_9`,
  `ncard_reducedTripleSet_example`.
* Section 6, Example 1, Theorem 2 feasible interval and Theorem 4 optimal solution:
  `exampleUpper2Choice1`, `exampleUpper2Choice2`, `exampleUpper3Choice`, `exampleLower3Choice1`,
  `xUpper2_exampleUpper2Choice1`, `xUpper2_exampleUpper2Choice2`, `xUpper3_exampleUpper3Choice`,
  `xLower3_exampleLower3Choice1`, `exampleMinSol`, `exampleMaxSol`, `feasibleSet_example`,
  `isLeast_feasibleSet_example`, `isGreatest_feasibleSet_example`, `posObjSet_example`,
  `negObjSet_example`, `exampleOptTriple`, `exampleOptTriple_mem_admissibleTripleSet`,
  `minCandidateVec_exampleOptTriple`, `isGlobalMin_exampleMaxSol`, `isGlobalMin_example_iff`,
  `dotProduct_exampleC_exampleMaxSol`.

Typographical and rounding notes in Section 6 (`arXiv:2309.12185v1`): the sample choice in
`$\underline{E}$` prints `$\underline{e}(8) = 3$` before evaluating `$\underline{\mathbf{X}}(8, 2)$`
with `$\underline{e}(8) = 2 \in J_8$` (`xLower3_sample_example`); the prose preceding the reduced
`$\underline{\mathbf{N}}$` displays prints `$\overline{\mathbf{N}}^2$` for
`$\underline{\mathbf{N}}$`; and the reported objective value `$-13.07$` rounds the exact rational
product `$-130727 / 10000 = -13.0727$` to two decimal places (`dotProduct_exampleC_exampleMaxSol`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_12185

/-! ### Private percentage tables and decidable bridge helpers -/

section PrivateHelpers

private def exampleAPct : Fin 10 → Fin 10 → ℕ :=
  ![![81, 15, 65, 70, 43, 27, 75, 84, 35, 7],
    ![90, 57, 3, 98, 38, 67, 25, 25, 83, 5],
    ![12, 95, 84, 27, 76, 14, 50, 81, 58, 53],
    ![19, 40, 93, 40, 29, 16, 99, 94, 54, 87],
    ![63, 80, 67, 9, 45, 11, 89, 92, 91, 93],
    ![9, 14, 75, 82, 48, 79, 95, 85, 28, 12],
    ![87, 42, 74, 69, 44, 95, 54, 19, 75, 56],
    ![74, 91, 39, 71, 64, 34, 73, 25, 75, 46],
    ![95, 79, 65, 95, 70, 58, 14, 61, 38, 1],
    ![96, 95, 17, 3, 75, 22, 25, 47, 56, 3]]

private def exampleBPct : Fin 10 → ℕ := ![66, 57, 14, 40, 45, 79, 55, 62, 4, 53]
private def exampleCPct : Fin 10 → ℤ := ![-836, 92, 411, 236, -966, -887, 575, -478, 810, 584]
private def exampleXUpper1Pct : Fin 10 → ℕ := ![66, 100, 14, 100, 100, 100, 100, 100, 4, 100]
private def exampleXLower1Pct : Fin 10 → ℕ := ![66, 0, 14, 0, 0, 0, 0, 0, 4, 0]
private def exampleXLower2Pct : Fin 10 → ℕ := ![0, 57, 0, 40, 45, 79, 0, 0, 0, 0]
private def exampleSupLow12Pct : Fin 10 → ℕ := ![66, 57, 14, 40, 45, 79, 0, 0, 4, 0]
private def exampleMinSolPct : Fin 10 → ℕ := ![66, 57, 14, 40, 45, 79, 55, 62, 4, 53]
private def exampleMaxSolPct : Fin 10 → ℕ := ![66, 57, 14, 40, 45, 100, 55, 62, 4, 53]

private def exampleRowUpperBranchPct (i : Fin 10) (t : Fin 2) (j : Fin 10) : ℕ :=
  if t = 0 then (if j = i then exampleBPct i else 100)
  else (if exampleBPct i < exampleAPct i j then exampleBPct i else 100)

private def exampleRowLowerPairPct (i j k : Fin 10) : ℕ :=
  if k = i ∨ k = j then exampleBPct i else 0

private theorem nat_div_100_le_iff {a b : ℕ} : (a : ℝ) / 100 ≤ (b : ℝ) / 100 ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 100), Nat.cast_le]

private theorem nat_div_100_lt_iff {a b : ℕ} : (a : ℝ) / 100 < (b : ℝ) / 100 ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 100), Nat.cast_lt]

private theorem nat_div_100_eq_iff {a b : ℕ} : (a : ℝ) / 100 = (b : ℝ) / 100 ↔ a = b := by
  rw [div_left_inj₀ (by norm_num : (100 : ℝ) ≠ 0), Nat.cast_inj]

private theorem nat_div_100_mem_Icc_iff {a : ℕ} :
    (a : ℝ) / 100 ∈ Set.Icc (0 : ℝ) 1 ↔ a ≤ 100 := by
  rw [Set.mem_Icc, and_iff_right (by positivity : 0 ≤ (a : ℝ) / 100), ← nat_div_100_le_iff]
  norm_num

private theorem zero_le_int_div_100_iff {z : ℤ} : 0 ≤ (z : ℝ) / 100 ↔ 0 ≤ z := by
  refine ⟨fun h ↦ ?_, fun hz ↦ ?_⟩
  · have hz : (0 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast hz
  · have hz' : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    exact div_nonneg hz' (by norm_num)

private theorem int_div_100_lt_zero_iff {z : ℤ} : (z : ℝ) / 100 < 0 ↔ z < 0 := by
  rw [← not_le, zero_le_int_div_100_iff, not_le]

private theorem ext_fin_set {m : ℕ} {S T : Set (Fin m)} {P : Fin m → Prop}
    (hS : ∀ x, x ∈ S ↔ P x) (hdec : ∀ x : Fin m, P x ↔ x ∈ T) : S = T := by
  ext x; exact (hS x).trans (hdec x)

private theorem ncard_fin10_set {S : Set (Fin 10)} (s : Finset (Fin 10)) {k : ℕ}
    (hS : S = (s : Set (Fin 10))) (hk : s.card = k) : S.ncard = k := by
  rw [hS, Set.ncard_coe_finset, hk]

private theorem finprod_subtype_three {S : Set (Fin 10)} {a b c : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hS : S = {a, b, c}) (f : S → ℕ) :
    (∏ᶠ i : S, f i) =
      f ⟨a, hS ▸ by simp⟩ * f ⟨b, hS ▸ by simp⟩ * f ⟨c, hS ▸ by simp⟩ := by
  let a' : S := ⟨a, hS ▸ by simp⟩
  let b' : S := ⟨b, hS ▸ by simp⟩
  let c' : S := ⟨c, hS ▸ by simp⟩
  let s : Finset S := {a', b', c'}
  have huniv : ∀ x : S, x ∈ s := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ ({a, b, c} : Set (Fin 10)) := hS ▸ hx
    rcases hx' with rfl | rfl | rfl <;> simp [s, a', b', c']
  let _ : Fintype S := ⟨s, huniv⟩
  rw [finprod_eq_prod_of_fintype]
  change ∏ i ∈ s, f i = f a' * f b' * f c'
  have hab' : a' ≠ b' := fun h ↦ hab (congr_arg Subtype.val h)
  have hac' : a' ≠ c' := fun h ↦ hac (congr_arg Subtype.val h)
  have hbc' : b' ≠ c' := fun h ↦ hbc (congr_arg Subtype.val h)
  simp [s, hab', hac', hbc', Nat.mul_assoc]

private theorem finprod_subtype_four {S : Set (Fin 10)} {a b c d : Fin 10}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hS : S = {a, b, c, d}) (f : S → ℕ) :
    (∏ᶠ i : S, f i) =
      f ⟨a, hS ▸ by simp⟩ * f ⟨b, hS ▸ by simp⟩ *
        f ⟨c, hS ▸ by simp⟩ * f ⟨d, hS ▸ by simp⟩ := by
  let a' : S := ⟨a, hS ▸ by simp⟩
  let b' : S := ⟨b, hS ▸ by simp⟩
  let c' : S := ⟨c, hS ▸ by simp⟩
  let d' : S := ⟨d, hS ▸ by simp⟩
  let s : Finset S := {a', b', c', d'}
  have huniv : ∀ x : S, x ∈ s := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ ({a, b, c, d} : Set (Fin 10)) := hS ▸ hx
    rcases hx' with rfl | rfl | rfl | rfl <;> simp [s, a', b', c', d']
  let _ : Fintype S := ⟨s, huniv⟩
  rw [finprod_eq_prod_of_fintype]
  change ∏ i ∈ s, f i = f a' * f b' * f c' * f d'
  have hab' : a' ≠ b' := fun h ↦ hab (congr_arg Subtype.val h)
  have hac' : a' ≠ c' := fun h ↦ hac (congr_arg Subtype.val h)
  have had' : a' ≠ d' := fun h ↦ had (congr_arg Subtype.val h)
  have hbc' : b' ≠ c' := fun h ↦ hbc (congr_arg Subtype.val h)
  have hbd' : b' ≠ d' := fun h ↦ hbd (congr_arg Subtype.val h)
  have hcd' : c' ≠ d' := fun h ↦ hcd (congr_arg Subtype.val h)
  simp [s, hab', hac', had', hbc', hbd', hcd', Nat.mul_assoc]

end PrivateHelpers

/-! ### Problem data and unit-interval bounds -/

section ProblemData

/-- The $10 \times 10$ fuzzy relational matrix $\mathbf{A}$ of the numerical benchmark, whose
entries are exact hundredths in $[0, 1]$. -/
noncomputable def exampleA : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦ (exampleAPct i j : ℝ) / 100

/-- The right-hand side vector $\mathbf{b} \in [0, 1]^{10}$ of the numerical benchmark:
$[0.66, 0.57, 0.14, 0.40, 0.45, 0.79, 0.55, 0.62, 0.04, 0.53]$. -/
noncomputable def exampleB : Fin 10 → ℝ := fun i ↦ (exampleBPct i : ℝ) / 100

/-- The linear objective coefficient vector $\mathbf{c} \in \mathbb{R}^{10}$ of the numerical
benchmark: $[-8.36, 0.92, 4.11, 2.36, -9.66, -8.87, 5.75, -4.78, 8.10, 5.84]$. -/
noncomputable def exampleC : Fin 10 → ℝ := fun j ↦ (exampleCPct j : ℝ) / 100

private theorem exampleA_pct (i j : Fin 10) : exampleA i j = (exampleAPct i j : ℝ) / 100 := rfl
private theorem exampleB_pct (i : Fin 10) : exampleB i = (exampleBPct i : ℝ) / 100 := rfl
private theorem exampleC_pct (j : Fin 10) : exampleC j = (exampleCPct j : ℝ) / 100 := rfl

private theorem exampleB_le_exampleA_iff {i j : Fin 10} :
    exampleB i ≤ exampleA i j ↔ exampleBPct i ≤ exampleAPct i j := nat_div_100_le_iff
private theorem exampleB_lt_exampleA_iff {i j : Fin 10} :
    exampleB i < exampleA i j ↔ exampleBPct i < exampleAPct i j := nat_div_100_lt_iff
private theorem exampleA_lt_exampleB_iff {i j : Fin 10} :
    exampleA i j < exampleB i ↔ exampleAPct i j < exampleBPct i := nat_div_100_lt_iff
private theorem exampleA_eq_exampleB_iff {i j : Fin 10} :
    exampleA i j = exampleB i ↔ exampleAPct i j = exampleBPct i := nat_div_100_eq_iff
private theorem exampleB_lt_exampleB_iff {i j : Fin 10} :
    exampleB i < exampleB j ↔ exampleBPct i < exampleBPct j := nat_div_100_lt_iff
private theorem zero_le_exampleC_iff {j : Fin 10} :
    0 ≤ exampleC j ↔ 0 ≤ exampleCPct j := zero_le_int_div_100_iff
private theorem exampleC_lt_zero_iff {j : Fin 10} :
    exampleC j < 0 ↔ exampleCPct j < 0 := int_div_100_lt_zero_iff

/-- Explicit rational entry matrix representation of `exampleA`. -/
theorem exampleA_def :
    exampleA = Matrix.of
      ![![81 / 100, 15 / 100, 65 / 100, 70 / 100, 43 / 100,
          27 / 100, 75 / 100, 84 / 100, 35 / 100, 7 / 100],
        ![90 / 100, 57 / 100, 3 / 100, 98 / 100, 38 / 100,
          67 / 100, 25 / 100, 25 / 100, 83 / 100, 5 / 100],
        ![12 / 100, 95 / 100, 84 / 100, 27 / 100, 76 / 100,
          14 / 100, 50 / 100, 81 / 100, 58 / 100, 53 / 100],
        ![19 / 100, 40 / 100, 93 / 100, 40 / 100, 29 / 100,
          16 / 100, 99 / 100, 94 / 100, 54 / 100, 87 / 100],
        ![63 / 100, 80 / 100, 67 / 100, 9 / 100, 45 / 100,
          11 / 100, 89 / 100, 92 / 100, 91 / 100, 93 / 100],
        ![9 / 100, 14 / 100, 75 / 100, 82 / 100, 48 / 100,
          79 / 100, 95 / 100, 85 / 100, 28 / 100, 12 / 100],
        ![87 / 100, 42 / 100, 74 / 100, 69 / 100, 44 / 100,
          95 / 100, 54 / 100, 19 / 100, 75 / 100, 56 / 100],
        ![74 / 100, 91 / 100, 39 / 100, 71 / 100, 64 / 100,
          34 / 100, 73 / 100, 25 / 100, 75 / 100, 46 / 100],
        ![95 / 100, 79 / 100, 65 / 100, 95 / 100, 70 / 100,
          58 / 100, 14 / 100, 61 / 100, 38 / 100, 1 / 100],
        ![96 / 100, 95 / 100, 17 / 100, 3 / 100, 75 / 100,
          22 / 100, 25 / 100, 47 / 100, 56 / 100, 3 / 100]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [exampleA, exampleAPct]

@[simp, grind =]
theorem exampleA_apply (i j : Fin 10) :
    exampleA i j =
      (![![81 / 100, 15 / 100, 65 / 100, 70 / 100, 43 / 100,
          27 / 100, 75 / 100, 84 / 100, 35 / 100, 7 / 100],
        ![90 / 100, 57 / 100, 3 / 100, 98 / 100, 38 / 100,
          67 / 100, 25 / 100, 25 / 100, 83 / 100, 5 / 100],
        ![12 / 100, 95 / 100, 84 / 100, 27 / 100, 76 / 100,
          14 / 100, 50 / 100, 81 / 100, 58 / 100, 53 / 100],
        ![19 / 100, 40 / 100, 93 / 100, 40 / 100, 29 / 100,
          16 / 100, 99 / 100, 94 / 100, 54 / 100, 87 / 100],
        ![63 / 100, 80 / 100, 67 / 100, 9 / 100, 45 / 100,
          11 / 100, 89 / 100, 92 / 100, 91 / 100, 93 / 100],
        ![9 / 100, 14 / 100, 75 / 100, 82 / 100, 48 / 100,
          79 / 100, 95 / 100, 85 / 100, 28 / 100, 12 / 100],
        ![87 / 100, 42 / 100, 74 / 100, 69 / 100, 44 / 100,
          95 / 100, 54 / 100, 19 / 100, 75 / 100, 56 / 100],
        ![74 / 100, 91 / 100, 39 / 100, 71 / 100, 64 / 100,
          34 / 100, 73 / 100, 25 / 100, 75 / 100, 46 / 100],
        ![95 / 100, 79 / 100, 65 / 100, 95 / 100, 70 / 100,
          58 / 100, 14 / 100, 61 / 100, 38 / 100, 1 / 100],
        ![96 / 100, 95 / 100, 17 / 100, 3 / 100, 75 / 100,
          22 / 100, 25 / 100, 47 / 100, 56 / 100, 3 / 100]] : Fin 10 → Fin 10 → ℝ) i j := by
  simpa only [Matrix.of_apply] using
    congr_arg (fun M : Matrix (Fin 10) (Fin 10) ℝ ↦ M i j) exampleA_def

/-- Explicit rational vector representation of `exampleB`. -/
theorem exampleB_def :
    exampleB = ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      79 / 100, 55 / 100, 62 / 100, 4 / 100, 53 / 100] := by
  ext i; fin_cases i <;> simp [exampleB, exampleBPct]

@[simp, grind =]
theorem exampleB_apply (i : Fin 10) :
    exampleB i = (![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      79 / 100, 55 / 100, 62 / 100, 4 / 100, 53 / 100] : Fin 10 → ℝ) i := by
  exact congr_fun exampleB_def i

/-- Explicit rational vector representation of `exampleC`. -/
theorem exampleC_def :
    exampleC = ![-(836 / 100), 92 / 100, 411 / 100, 236 / 100, -(966 / 100),
      -(887 / 100), 575 / 100, -(478 / 100), 810 / 100, 584 / 100] := by
  ext j; fin_cases j <;> simp [exampleC, exampleCPct, neg_div]

@[simp, grind =]
theorem exampleC_apply (j : Fin 10) :
    exampleC j = (![-(836 / 100), 92 / 100, 411 / 100, 236 / 100, -(966 / 100),
      -(887 / 100), 575 / 100, -(478 / 100), 810 / 100, 584 / 100] : Fin 10 → ℝ) j := by
  exact congr_fun exampleC_def j

/-- Every entry of `exampleA` belongs to $[0, 1]$. -/
theorem exampleA_mem_Icc (i j : Fin 10) : exampleA i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exampleA_pct, nat_div_100_mem_Icc_iff]
  exact (by decide : ∀ r c : Fin 10, exampleAPct r c ≤ 100) i j

/-- Every coordinate of `exampleB` belongs to $[0, 1]$. -/
theorem exampleB_mem_Icc (i : Fin 10) : exampleB i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [exampleB_pct, nat_div_100_mem_Icc_iff]
  exact (by decide : ∀ r : Fin 10, exampleBPct r ≤ 100) i

end ProblemData

/-! ### Column index sets $J_1, \dots, J_{10}$ and row partition $I_1, I_2, I_3$ -/

section IndexSets

private theorem mem_colGeSet_example_iff {i j : Fin 10} :
    j ∈ colGeSet exampleA exampleB i ↔ exampleBPct i ≤ exampleAPct i j := by
  rw [mem_colGeSet_iff, exampleB_le_exampleA_iff]

private theorem mem_rowGtSet_example_iff {i : Fin 10} :
    i ∈ rowGtSet exampleA exampleB ↔ exampleBPct i < exampleAPct i i := by
  rw [mem_rowGtSet_iff, exampleB_lt_exampleA_iff]

private theorem mem_rowEqSet_example_iff {i : Fin 10} :
    i ∈ rowEqSet exampleA exampleB ↔ exampleAPct i i = exampleBPct i := by
  rw [mem_rowEqSet_iff, exampleA_eq_exampleB_iff]

private theorem mem_rowLtSet_example_iff {i : Fin 10} :
    i ∈ rowLtSet exampleA exampleB ↔ exampleAPct i i < exampleBPct i := by
  rw [mem_rowLtSet_iff, exampleA_lt_exampleB_iff]

/-- Weak upper column index set for row `0`: $J_1 = \{0, 3, 6, 7\}$. -/
theorem colGeSet_example_0 : colGeSet exampleA exampleB 0 = {0, 3, 6, 7} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `1`: $J_2 = \{0, 1, 3, 5, 8\}$. -/
theorem colGeSet_example_1 : colGeSet exampleA exampleB 1 = {0, 1, 3, 5, 8} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `2`: $J_3 = \{1, 2, 3, 4, 5, 6, 7, 8, 9\}$. -/
theorem colGeSet_example_2 : colGeSet exampleA exampleB 2 = {1, 2, 3, 4, 5, 6, 7, 8, 9} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `3`: $J_4 = \{1, 2, 3, 6, 7, 8, 9\}$. -/
theorem colGeSet_example_3 : colGeSet exampleA exampleB 3 = {1, 2, 3, 6, 7, 8, 9} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `4`: $J_5 = \{0, 1, 2, 4, 6, 7, 8, 9\}$. -/
theorem colGeSet_example_4 : colGeSet exampleA exampleB 4 = {0, 1, 2, 4, 6, 7, 8, 9} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `5`: $J_6 = \{3, 5, 6, 7\}$. -/
theorem colGeSet_example_5 : colGeSet exampleA exampleB 5 = {3, 5, 6, 7} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `6`: $J_7 = \{0, 2, 3, 5, 8, 9\}$. -/
theorem colGeSet_example_6 : colGeSet exampleA exampleB 6 = {0, 2, 3, 5, 8, 9} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `7`: $J_8 = \{0, 1, 3, 4, 6, 8\}$. -/
theorem colGeSet_example_7 : colGeSet exampleA exampleB 7 = {0, 1, 3, 4, 6, 8} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `8`: $J_9 = \{0, 1, 2, 3, 4, 5, 6, 7, 8\}$. -/
theorem colGeSet_example_8 : colGeSet exampleA exampleB 8 = {0, 1, 2, 3, 4, 5, 6, 7, 8} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Weak upper column index set for row `9`: $J_{10} = \{0, 1, 4, 8\}$. -/
theorem colGeSet_example_9 : colGeSet exampleA exampleB 9 = {0, 1, 4, 8} :=
  ext_fin_set (fun _ ↦ mem_colGeSet_example_iff) (by decide)

/-- Every row of `exampleA` has a nonempty weak upper column index set $J_i \neq \varnothing$. -/
theorem colGeSet_example_nonempty (i : Fin 10) : (colGeSet exampleA exampleB i).Nonempty := by
  obtain ⟨j, hj⟩ := (by decide : ∀ r : Fin 10, ∃ c : Fin 10, exampleBPct r ≤ exampleAPct r c) i
  exact ⟨j, mem_colGeSet_example_iff.mpr hj⟩

/-- Strict-diagonal row index set $I_1 = \{0, 2, 8\}$. -/
theorem rowGtSet_example : rowGtSet exampleA exampleB = {0, 2, 8} :=
  ext_fin_set (fun _ ↦ mem_rowGtSet_example_iff) (by decide)

/-- Equality-diagonal row index set $I_2 = \{1, 3, 4, 5\}$. -/
theorem rowEqSet_example : rowEqSet exampleA exampleB = {1, 3, 4, 5} :=
  ext_fin_set (fun _ ↦ mem_rowEqSet_example_iff) (by decide)

/-- Sub-diagonal row index set $I_3 = \{6, 7, 9\}$. -/
theorem rowLtSet_example : rowLtSet exampleA exampleB = {6, 7, 9} :=
  ext_fin_set (fun _ ↦ mem_rowLtSet_example_iff) (by decide)

theorem mem_rowEqSet_example_1 : (1 : Fin 10) ∈ rowEqSet exampleA exampleB := by
  rw [rowEqSet_example]; simp
theorem mem_rowEqSet_example_3 : (3 : Fin 10) ∈ rowEqSet exampleA exampleB := by
  rw [rowEqSet_example]; simp
theorem mem_rowEqSet_example_4 : (4 : Fin 10) ∈ rowEqSet exampleA exampleB := by
  rw [rowEqSet_example]; simp
theorem mem_rowEqSet_example_5 : (5 : Fin 10) ∈ rowEqSet exampleA exampleB := by
  rw [rowEqSet_example]; simp
theorem mem_rowLtSet_example_6 : (6 : Fin 10) ∈ rowLtSet exampleA exampleB := by
  rw [rowLtSet_example]; simp
theorem mem_rowLtSet_example_7 : (7 : Fin 10) ∈ rowLtSet exampleA exampleB := by
  rw [rowLtSet_example]; simp
theorem mem_rowLtSet_example_9 : (9 : Fin 10) ∈ rowLtSet exampleA exampleB := by
  rw [rowLtSet_example]; simp

/-- Cardinality of $I_1$: $|I_1| = 3$. -/
theorem ncard_rowGtSet_example : (rowGtSet exampleA exampleB).ncard = 3 :=
  ncard_fin10_set {0, 2, 8} (by simpa using rowGtSet_example) (by decide)

/-- Cardinality of $I_2$: $|I_2| = 4$. -/
theorem ncard_rowEqSet_example : (rowEqSet exampleA exampleB).ncard = 4 :=
  ncard_fin10_set {1, 3, 4, 5} (by simpa using rowEqSet_example) (by decide)

/-- Cardinality of $I_3$: $|I_3| = 3$. -/
theorem ncard_rowLtSet_example : (rowLtSet exampleA exampleB).ncard = 3 :=
  ncard_fin10_set {6, 7, 9} (by simpa using rowLtSet_example) (by decide)

/-- Cardinality of $J_7$ (row `6`): $|J_7| = 6$. -/
theorem ncard_colGeSet_example_6 : (colGeSet exampleA exampleB 6).ncard = 6 :=
  ncard_fin10_set {0, 2, 3, 5, 8, 9} (by simpa using colGeSet_example_6) (by decide)

/-- Cardinality of $J_8$ (row `7`): $|J_8| = 6$. -/
theorem ncard_colGeSet_example_7 : (colGeSet exampleA exampleB 7).ncard = 6 :=
  ncard_fin10_set {0, 1, 3, 4, 6, 8} (by simpa using colGeSet_example_7) (by decide)

/-- Cardinality of $J_{10}$ (row `9`): $|J_{10}| = 4$. -/
theorem ncard_colGeSet_example_9 : (colGeSet exampleA exampleB 9).ncard = 4 :=
  ncard_fin10_set {0, 1, 4, 8} (by simpa using colGeSet_example_9) (by decide)

/-- Every row $i \in I_2$ of `exampleA` has a nonempty strict upper column set $J_i^1 \neq
\varnothing$, so both $\overline{X}(i, 1)$ and $\overline{X}(i, 2)$ are distinct maximal solutions
of $S(\mathbf{a}_i, b_i)$. -/
theorem maximal_rowUpperVec1_and_ne_example_of_mem_rowEqSet {i : Fin 10}
    (hi : i ∈ rowEqSet exampleA exampleB) :
    Maximal (· ∈ rowFeasibleSet exampleA exampleB i) (rowUpperVec1 exampleB i) ∧
      rowUpperVec1 exampleB i ≠ rowUpperVec2 exampleA exampleB i := by
  rw [maximal_rowUpperVec1_and_ne_iff_of_mem_rowEqSet hi (exampleA_mem_Icc i)
    (exampleB_mem_Icc i)]
  have hi' : exampleAPct i i = exampleBPct i := mem_rowEqSet_example_iff.mp hi
  obtain ⟨j, hj⟩ := (by decide : ∀ r : Fin 10, exampleAPct r r = exampleBPct r →
    ∃ c : Fin 10, exampleBPct r < exampleAPct r c) i hi'
  exact ⟨j, mem_colGtSet_iff.mpr (exampleB_lt_exampleA_iff.mpr hj)⟩

/-- Every row $i \in I_3$ of `exampleA` has a nonempty strict upper column set $J_i^1 \neq
\varnothing$, so both $\overline{X}(i, 1)$ and $\overline{X}(i, 2)$ are distinct maximal solutions
of $S(\mathbf{a}_i, b_i)$. -/
theorem maximal_rowUpperVec1_and_ne_example_of_mem_rowLtSet {i : Fin 10}
    (hi : i ∈ rowLtSet exampleA exampleB) :
    Maximal (· ∈ rowFeasibleSet exampleA exampleB i) (rowUpperVec1 exampleB i) ∧
      rowUpperVec1 exampleB i ≠ rowUpperVec2 exampleA exampleB i := by
  rw [maximal_rowUpperVec1_and_ne_iff_of_mem_rowLtSet hi (exampleA_mem_Icc i)
    (exampleB_mem_Icc i)]
  have hi' : exampleAPct i i < exampleBPct i := mem_rowLtSet_example_iff.mp hi
  obtain ⟨j, hj⟩ := (by decide : ∀ r : Fin 10, exampleAPct r r < exampleBPct r →
    ∃ c : Fin 10, exampleBPct r < exampleAPct r c) i hi'
  exact ⟨j, mem_colGtSet_iff.mpr (exampleB_lt_exampleA_iff.mpr hj)⟩

end IndexSets

/-! ### Group bound vectors and initial unreduced search space cardinalities -/

section GroupBoundsAndInitialSearchSpace

/-- Group upper bound vector $\overline{\mathbf{X}}_1 = [0.66, 1, 0.14, 1, 1, 1, 1, 1, 0.04, 1]$
for `exampleA` and `exampleB`. -/
noncomputable def exampleXUpper1 : Fin 10 → ℝ :=
  ![66 / 100, 1, 14 / 100, 1, 1, 1, 1, 1, 4 / 100, 1]

/-- Group lower bound vector $\underline{\mathbf{X}}_1 = [0.66, 0, 0.14, 0, 0, 0, 0, 0, 0.04, 0]$
for `exampleA` and `exampleB`. -/
noncomputable def exampleXLower1 : Fin 10 → ℝ :=
  ![66 / 100, 0, 14 / 100, 0, 0, 0, 0, 0, 4 / 100, 0]

/-- Group lower bound vector
$\underline{\mathbf{X}}_2 = [0, 0.57, 0, 0.40, 0.45, 0.79, 0, 0, 0, 0]$ for `exampleA` and
`exampleB`. -/
noncomputable def exampleXLower2 : Fin 10 → ℝ :=
  ![0, 57 / 100, 0, 40 / 100, 45 / 100, 79 / 100, 0, 0, 0, 0]

theorem exampleXUpper1_def :
    exampleXUpper1 = ![66 / 100, 1, 14 / 100, 1, 1, 1, 1, 1, 4 / 100, 1] := by rfl
@[simp, grind =] theorem exampleXUpper1_apply (j : Fin 10) :
    exampleXUpper1 j =
      (![66 / 100, 1, 14 / 100, 1, 1, 1, 1, 1, 4 / 100, 1] : Fin 10 → ℝ) j := by rfl

theorem exampleXLower1_def :
    exampleXLower1 = ![66 / 100, 0, 14 / 100, 0, 0, 0, 0, 0, 4 / 100, 0] := by rfl
@[simp, grind =] theorem exampleXLower1_apply (j : Fin 10) :
    exampleXLower1 j =
      (![66 / 100, 0, 14 / 100, 0, 0, 0, 0, 0, 4 / 100, 0] : Fin 10 → ℝ) j := by rfl

theorem exampleXLower2_def :
    exampleXLower2 = ![0, 57 / 100, 0, 40 / 100, 45 / 100, 79 / 100, 0, 0, 0, 0] := by rfl
@[simp, grind =] theorem exampleXLower2_apply (j : Fin 10) :
    exampleXLower2 j =
      (![0, 57 / 100, 0, 40 / 100, 45 / 100, 79 / 100, 0, 0, 0, 0] : Fin 10 → ℝ) j := by rfl

private theorem exampleXUpper1_pct (j : Fin 10) :
    exampleXUpper1 j = (exampleXUpper1Pct j : ℝ) / 100 := by
  fin_cases j <;> simp [exampleXUpper1, exampleXUpper1Pct]

private theorem exampleXLower1_pct (j : Fin 10) :
    exampleXLower1 j = (exampleXLower1Pct j : ℝ) / 100 := by
  fin_cases j <;> simp [exampleXLower1, exampleXLower1Pct]

private theorem exampleXLower2_pct (j : Fin 10) :
    exampleXLower2 j = (exampleXLower2Pct j : ℝ) / 100 := by
  fin_cases j <;> simp [exampleXLower2, exampleXLower2Pct]

/-- Evaluation of $\overline{\mathbf{X}}_1 = \min_{i \in I_1} \overline{\mathbf{X}}(i)$ on
`exampleA` and `exampleB`. -/
theorem xUpper1_example :
    xUpper1 exampleA exampleB = ![66 / 100, 1, 14 / 100, 1, 1, 1, 1, 1, 4 / 100, 1] := by
  ext j; rw [xUpper1_apply_eq_ite exampleA exampleB_mem_Icc j, rowGtSet_example]
  fin_cases j <;> simp

/-- Identification of `xUpper1 exampleA exampleB` with `exampleXUpper1`. -/
theorem xUpper1_example_eq_exampleXUpper1 : xUpper1 exampleA exampleB = exampleXUpper1 := by
  rw [xUpper1_example, exampleXUpper1_def]

/-- Evaluation of $\underline{\mathbf{X}}_1 = \max_{i \in I_1} \underline{\mathbf{X}}(i)$ on
`exampleA` and `exampleB`. -/
theorem xLower1_example :
    xLower1 exampleA exampleB = ![66 / 100, 0, 14 / 100, 0, 0, 0, 0, 0, 4 / 100, 0] := by
  ext j; rw [xLower1_apply_eq_ite exampleA exampleB_mem_Icc j, rowGtSet_example]
  fin_cases j <;> simp

/-- Identification of `xLower1 exampleA exampleB` with `exampleXLower1`. -/
theorem xLower1_example_eq_exampleXLower1 : xLower1 exampleA exampleB = exampleXLower1 := by
  rw [xLower1_example, exampleXLower1_def]

/-- Evaluation of $\underline{\mathbf{X}}_2 = \max_{i \in I_2} \underline{\mathbf{X}}(i)$ on
`exampleA` and `exampleB`. -/
theorem xLower2_example :
    xLower2 exampleA exampleB =
      ![0, 57 / 100, 0, 40 / 100, 45 / 100, 79 / 100, 0, 0, 0, 0] := by
  ext j; rw [xLower2_apply_eq_ite exampleA exampleB_mem_Icc j, rowEqSet_example]
  fin_cases j <;> simp

/-- Identification of `xLower2 exampleA exampleB` with `exampleXLower2`. -/
theorem xLower2_example_eq_exampleXLower2 : xLower2 exampleA exampleB = exampleXLower2 := by
  rw [xLower2_example, exampleXLower2_def]

/-- Combined lower bound vector $\max\{\underline{\mathbf{X}}_1, \underline{\mathbf{X}}_2\} =
[0.66, 0.57, 0.14, 0.40, 0.45, 0.79, 0, 0, 0.04, 0]$. -/
theorem sup_xLower1_xLower2_example :
    xLower1 exampleA exampleB ⊔ xLower2 exampleA exampleB =
      ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
        79 / 100, 0, 0, 4 / 100, 0] := by
  ext j
  rw [Pi.sup_apply, xLower1_example_eq_exampleXLower1, xLower2_example_eq_exampleXLower2]
  fin_cases j <;> norm_num [exampleXLower1_apply, exampleXLower2_apply]

/-- Necessary feasibility bound check $\max\{\underline{\mathbf{X}}_1, \underline{\mathbf{X}}_2\}
\le \overline{\mathbf{X}}_1$ for `exampleA` and `exampleB`. -/
theorem sup_xLower1_xLower2_le_xUpper1_example :
    xLower1 exampleA exampleB ⊔ xLower2 exampleA exampleB ≤ xUpper1 exampleA exampleB := fun j ↦ by
  rw [Pi.sup_apply, xLower1_example_eq_exampleXLower1, xLower2_example_eq_exampleXLower2,
    xUpper1_example_eq_exampleXUpper1, exampleXLower1_pct, exampleXLower2_pct, exampleXUpper1_pct]
  refine max_le (nat_div_100_le_iff.mpr ?_) (nat_div_100_le_iff.mpr ?_)
  · exact (by decide : ∀ k : Fin 10, exampleXLower1Pct k ≤ exampleXUpper1Pct k) j
  · exact (by decide : ∀ k : Fin 10, exampleXLower2Pct k ≤ exampleXUpper1Pct k) j

private theorem max_xLower1_xLower2_example_pct (j : Fin 10) :
    max (xLower1 exampleA exampleB j) (xLower2 exampleA exampleB j) =
      (exampleSupLow12Pct j : ℝ) / 100 := by
  change (xLower1 exampleA exampleB ⊔ xLower2 exampleA exampleB) j = _
  rw [sup_xLower1_xLower2_example]
  fin_cases j <;> simp [exampleSupLow12Pct]

private theorem xUpper1_example_pct (j : Fin 10) :
    xUpper1 exampleA exampleB j = (exampleXUpper1Pct j : ℝ) / 100 := by
  rw [xUpper1_example_eq_exampleXUpper1, exampleXUpper1_pct]

private theorem rowUpperBranch_example_pct (i : Fin 10) (t : Fin 2) (j : Fin 10) :
    rowUpperBranch exampleA exampleB i t j = (exampleRowUpperBranchPct i t j : ℝ) / 100 := by
  rcases (by fin_cases t <;> simp : t = 0 ∨ t = 1) with rfl | rfl
  · rw [rowUpperBranch_zero, rowUpperVec1_apply, exampleB_pct]
    by_cases hji : j = i <;> simp [exampleRowUpperBranchPct, hji]
  · rw [rowUpperBranch_one]
    by_cases hgt : exampleBPct i < exampleAPct i j
    · rw [rowUpperVec2_eq_of_gt (exampleB_lt_exampleA_iff.mpr hgt), exampleB_pct]
      simp [exampleRowUpperBranchPct, hgt]
    · rw [rowUpperVec2_eq_one_of_le (not_lt.mp (mt exampleB_lt_exampleA_iff.mp hgt))]
      simp [exampleRowUpperBranchPct, hgt]

private theorem rowLowerVecPair_example_pct (i j k : Fin 10) :
    rowLowerVecPair exampleB i j k = (exampleRowLowerPairPct i j k : ℝ) / 100 := by
  rw [rowLowerVecPair_apply, exampleB_pct]
  by_cases hk : k = i ∨ k = j <;> simp [exampleRowLowerPairPct, hk]

private theorem xUpper2_example_eq_of_pct (e' : UpperChoice2 exampleA exampleB)
    (tVal : Fin 10 → Fin 2) (ht : ∀ i : rowEqSet exampleA exampleB, e' i = tVal i.1)
    (vPct : Fin 10 → ℕ) (v : Fin 10 → ℝ) (hv : ∀ j, v j = (vPct j : ℝ) / 100)
    (hle100 : ∀ j : Fin 10, vPct j ≤ 100)
    (hlb : ∀ r : Fin 10, r ∈ ({1, 3, 4, 5} : Finset (Fin 10)) →
      ∀ j : Fin 10, vPct j ≤ exampleRowUpperBranchPct r (tVal r) j)
    (hub : ∀ j : Fin 10, vPct j = 100 ∨
      ∃ r : Fin 10, r ∈ ({1, 3, 4, 5} : Finset (Fin 10)) ∧
        exampleRowUpperBranchPct r (tVal r) j ≤ vPct j) :
    xUpper2 exampleA exampleB e' = v := by
  refine le_antisymm (fun j ↦ ?_) ?_
  · rcases hub j with h100 | ⟨r, hr, hle⟩
    · have hv1 : v j = 1 := by rw [hv j, h100]; norm_num
      exact hv1 ▸ xUpper2_le_one exampleA exampleB e' j
    · have hr' : r ∈ rowEqSet exampleA exampleB := by rw [rowEqSet_example]; simpa using hr
      calc xUpper2 exampleA exampleB e' j
          ≤ rowUpperBranch exampleA exampleB r (e' ⟨r, hr'⟩) j :=
            xUpper2_le_rowUpperBranch exampleA exampleB e' ⟨r, hr'⟩ j
        _ = (exampleRowUpperBranchPct r (tVal r) j : ℝ) / 100 := by
            rw [ht ⟨r, hr'⟩, rowUpperBranch_example_pct]
        _ ≤ v j := by rw [hv j]; exact nat_div_100_le_iff.mpr hle
  · rw [le_xUpper2_iff]
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hv j, Pi.one_apply]; exact (nat_div_100_mem_Icc_iff.mpr (hle100 j)).2
    · have hmem : i.1 ∈ ({1, 3, 4, 5} : Set (Fin 10)) := rowEqSet_example ▸ i.2
      rw [hv j, ht i, rowUpperBranch_example_pct]
      exact nat_div_100_le_iff.mpr (hlb i.1 (by simpa using hmem) j)

private theorem xUpper3_example_eq_of_pct (e'' : UpperChoice3 exampleA exampleB)
    (tVal : Fin 10 → Fin 2) (ht : ∀ i : rowLtSet exampleA exampleB, e'' i = tVal i.1)
    (vPct : Fin 10 → ℕ) (v : Fin 10 → ℝ) (hv : ∀ j, v j = (vPct j : ℝ) / 100)
    (hle100 : ∀ j : Fin 10, vPct j ≤ 100)
    (hlb : ∀ r : Fin 10, r ∈ ({6, 7, 9} : Finset (Fin 10)) →
      ∀ j : Fin 10, vPct j ≤ exampleRowUpperBranchPct r (tVal r) j)
    (hub : ∀ j : Fin 10, vPct j = 100 ∨
      ∃ r : Fin 10, r ∈ ({6, 7, 9} : Finset (Fin 10)) ∧
        exampleRowUpperBranchPct r (tVal r) j ≤ vPct j) :
    xUpper3 exampleA exampleB e'' = v := by
  refine le_antisymm (fun j ↦ ?_) ?_
  · rcases hub j with h100 | ⟨r, hr, hle⟩
    · have hv1 : v j = 1 := by rw [hv j, h100]; norm_num
      exact hv1 ▸ xUpper3_le_one exampleA exampleB e'' j
    · have hr' : r ∈ rowLtSet exampleA exampleB := by rw [rowLtSet_example]; simpa using hr
      calc xUpper3 exampleA exampleB e'' j
          ≤ rowUpperBranch exampleA exampleB r (e'' ⟨r, hr'⟩) j :=
            xUpper3_le_rowUpperBranch exampleA exampleB e'' ⟨r, hr'⟩ j
        _ = (exampleRowUpperBranchPct r (tVal r) j : ℝ) / 100 := by
            rw [ht ⟨r, hr'⟩, rowUpperBranch_example_pct]
        _ ≤ v j := by rw [hv j]; exact nat_div_100_le_iff.mpr hle
  · rw [le_xUpper3_iff]
    refine ⟨fun j ↦ ?_, fun i j ↦ ?_⟩
    · rw [hv j, Pi.one_apply]; exact (nat_div_100_mem_Icc_iff.mpr (hle100 j)).2
    · have hmem : i.1 ∈ ({6, 7, 9} : Set (Fin 10)) := rowLtSet_example ▸ i.2
      rw [hv j, ht i, rowUpperBranch_example_pct]
      exact nat_div_100_le_iff.mpr (hlb i.1 (by simpa using hmem) j)

private theorem xLower3_example_eq_of_pct (eLow : LowerChoice3 exampleA exampleB)
    (cVal : Fin 10 → Fin 10) (hc : ∀ i : rowLtSet exampleA exampleB, (eLow i).1 = cVal i.1)
    (vPct : Fin 10 → ℕ) (v : Fin 10 → ℝ) (hv : ∀ j, v j = (vPct j : ℝ) / 100)
    (hub : ∀ r : Fin 10, r ∈ ({6, 7, 9} : Finset (Fin 10)) →
      ∀ j : Fin 10, exampleRowLowerPairPct r (cVal r) j ≤ vPct j)
    (hlb : ∀ j : Fin 10, vPct j = 0 ∨
      ∃ r : Fin 10, r ∈ ({6, 7, 9} : Finset (Fin 10)) ∧
        vPct j ≤ exampleRowLowerPairPct r (cVal r) j) :
    xLower3 exampleA exampleB eLow = v := by
  refine le_antisymm ?_ (fun j ↦ ?_)
  · rw [xLower3_le_iff]
    refine ⟨fun j ↦ by rw [hv j, Pi.zero_apply]; positivity, fun i j ↦ ?_⟩
    have hmem : i.1 ∈ ({6, 7, 9} : Set (Fin 10)) := rowLtSet_example ▸ i.2
    rw [hv j, hc i, rowLowerVecPair_example_pct]
    exact nat_div_100_le_iff.mpr (hub i.1 (by simpa using hmem) j)
  · rcases hlb j with h0 | ⟨r, hr, hle⟩
    · have hv0 : v j = 0 := by rw [hv j, h0]; simp
      exact hv0 ▸ zero_le_xLower3 exampleA exampleB eLow j
    · have hr' : r ∈ rowLtSet exampleA exampleB := by rw [rowLtSet_example]; simpa using hr
      calc v j = (vPct j : ℝ) / 100 := hv j
        _ ≤ (exampleRowLowerPairPct r (cVal r) j : ℝ) / 100 := nat_div_100_le_iff.mpr hle
        _ = rowLowerVecPair exampleB r (eLow ⟨r, hr'⟩).1 j := by
            rw [hc ⟨r, hr'⟩, rowLowerVecPair_example_pct]
        _ ≤ xLower3 exampleA exampleB eLow j :=
            rowLowerVecPair_le_xLower3 exampleA exampleB eLow ⟨r, hr'⟩ j

/-- Initial cardinality of $\overline{E}_2$: $|\overline{E}_2| = 2^{|I_2|} = 16$. -/
theorem card_upperChoice2_example : Nat.card (UpperChoice2 exampleA exampleB) = 16 := by
  rw [card_upperChoice2, ncard_rowEqSet_example]
  decide

/-- Initial cardinality of $\overline{E}_3$: $|\overline{E}_3| = 2^{|I_3|} = 8$. -/
theorem card_upperChoice3_example : Nat.card (UpperChoice3 exampleA exampleB) = 8 := by
  rw [card_upperChoice3, ncard_rowLtSet_example]
  decide

/-- Initial cardinality of $\underline{E}$:
$|\underline{E}| = |J_7| \times |J_8| \times |J_{10}| = 6 \times 6 \times 4 = 144$. -/
theorem card_lowerChoice3_example : Nat.card (LowerChoice3 exampleA exampleB) = 144 := by
  rw [card_lowerChoice3,
    finprod_subtype_three (by decide : (6 : Fin 10) ≠ 7) (by decide) (by decide) rowLtSet_example]
  simp only [ncard_colGeSet_example_6, ncard_colGeSet_example_7, ncard_colGeSet_example_9]

/-- Total number of unreduced selection triples:
$|\underline{E} \times \overline{E}_2 \times \overline{E}_3| = 144 \times 16 \times 8 = 18432$. -/
theorem card_selectionTriple_example :
    Nat.card (SelectionTriple exampleA exampleB) = 18432 := by
  rw [Nat.card_prod, Nat.card_prod, card_lowerChoice3_example, card_upperChoice2_example,
    card_upperChoice3_example]

/-- Illustrative upper bound evaluation $\overline{\mathbf{X}}_2(e')$ for the sample choice
$e'(1) = 1, e'(3) = 0, e'(4) = 1, e'(5) = 0$. -/
theorem xUpper2_sample_example :
    xUpper2 exampleA exampleB (fun i' ↦ if i'.1 = 1 ∨ i'.1 = 4 then 1 else 0) =
      ![45 / 100, 45 / 100, 45 / 100, 40 / 100, 1,
        57 / 100, 45 / 100, 45 / 100, 45 / 100, 45 / 100] :=
  xUpper2_example_eq_of_pct _ (fun r ↦ if r = 1 ∨ r = 4 then 1 else 0) (fun _ ↦ rfl)
    ![45, 45, 45, 40, 100, 57, 45, 45, 45, 45] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide) (by decide)

/-- Illustrative upper bound evaluation $\overline{\mathbf{X}}_3(e'')$ for the sample choice
$e''(6) = 0, e''(7) = 0, e''(9) = 1$. -/
theorem xUpper3_sample_example :
    xUpper3 exampleA exampleB (fun i'' ↦ if i''.1 = 9 then 1 else 0) =
      ![53 / 100, 53 / 100, 1, 1, 53 / 100, 1, 55 / 100, 62 / 100, 53 / 100, 1] :=
  xUpper3_example_eq_of_pct _ (fun r ↦ if r = 9 then 1 else 0) (fun _ ↦ rfl)
    ![53, 53, 100, 100, 53, 100, 55, 62, 53, 100] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide) (by decide)

/-- Column membership certificate for the sample lower-branch choice
$\underline{e}(6) = 8, \underline{e}(7) = 1, \underline{e}(9) = 4$. -/
theorem sample_lowerChoice3_mem (i : rowLtSet exampleA exampleB) :
    (if i.1 = 6 then (8 : Fin 10) else if i.1 = 7 then 1 else 4) ∈
      colGeSet exampleA exampleB i.1 := by
  have hi : exampleAPct i.1 i.1 < exampleBPct i.1 := mem_rowLtSet_example_iff.mp i.2
  exact mem_colGeSet_example_iff.mpr
    ((by decide : ∀ r : Fin 10, exampleAPct r r < exampleBPct r →
      exampleBPct r ≤ exampleAPct r (if r = 6 then 8 else if r = 7 then 1 else 4)) i.1 hi)

/-- Illustrative lower bound evaluation $\underline{\mathbf{X}}_3(\underline{e})$ for the sample
choice $\underline{e}(6) = 8, \underline{e}(7) = 1, \underline{e}(9) = 4$. -/
theorem xLower3_sample_example :
    xLower3 exampleA exampleB
        (fun i ↦ ⟨if i.1 = 6 then 8 else if i.1 = 7 then 1 else 4, sample_lowerChoice3_mem i⟩) =
      ![0, 62 / 100, 0, 0, 53 / 100, 0, 55 / 100, 62 / 100, 55 / 100, 53 / 100] :=
  xLower3_example_eq_of_pct _ (fun r ↦ if r = 6 then 8 else if r = 7 then 1 else 4) (fun _ ↦ rfl)
    ![0, 62, 0, 0, 53, 0, 55, 62, 55, 53] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide)

end GroupBoundsAndInitialSearchSpace

/-! ### Simplification rules and reduced search space -/

section SimplificationReductions

private theorem mem_rule1Dom_example_iff {i' : rowEqSet exampleA exampleB} {t : Fin 2} :
    t ∈ rule1Dom exampleA exampleB i' ↔
      ∀ j : Fin 10, exampleSupLow12Pct j ≤ exampleRowUpperBranchPct i'.1 t j := by
  simp only [mem_rule1Dom_iff, max_xLower1_xLower2_example_pct, rowUpperBranch_example_pct,
    nat_div_100_le_iff]

private theorem mem_rule2Dom_example_iff {i'' : rowLtSet exampleA exampleB} {t : Fin 2} :
    t ∈ rule2Dom exampleA exampleB i'' ↔
      ∀ j : Fin 10, exampleSupLow12Pct j ≤ exampleRowUpperBranchPct i''.1 t j := by
  simp only [mem_rule2Dom_iff, max_xLower1_xLower2_example_pct, rowUpperBranch_example_pct,
    nat_div_100_le_iff]

private theorem mem_image_rule3Dom_example_iff {i'' : rowLtSet exampleA exampleB} {k : Fin 10} :
    k ∈ Subtype.val '' rule3Dom exampleA exampleB i'' ↔
      exampleBPct i''.1 ≤ exampleAPct i''.1 k ∧ exampleBPct i''.1 ≤ exampleXUpper1Pct k := by
  constructor
  · rintro ⟨⟨j, hj⟩, hmem, rfl⟩
    have hle := mem_rule3Dom_iff.mp hmem
    rw [exampleB_pct, xUpper1_example_pct, nat_div_100_le_iff] at hle
    exact ⟨mem_colGeSet_example_iff.mp hj, hle⟩
  · rintro ⟨hge, hup⟩
    refine ⟨⟨k, mem_colGeSet_example_iff.mpr hge⟩, ?_, rfl⟩
    rw [mem_rule3Dom_iff, exampleB_pct, xUpper1_example_pct]
    exact nat_div_100_le_iff.mpr hup

private theorem mem_reducedDom2_example_iff {i' : rowEqSet exampleA exampleB} {t : Fin 2} :
    t ∈ reducedDom2 exampleA exampleB i' ↔
      (∀ j : Fin 10, exampleSupLow12Pct j ≤ exampleRowUpperBranchPct i'.1 t j) ∧
      ¬ (t = 1 ∧ ∃ r : Fin 10, exampleAPct r r < exampleBPct r ∧
          exampleBPct i'.1 < exampleAPct i'.1 r ∧ exampleBPct i'.1 < exampleBPct r) := by
  rw [mem_reducedDom2_iff, mem_rule1Dom_example_iff]
  refine and_congr_right' (not_congr (and_congr_right' ⟨?_, ?_⟩))
  · rintro ⟨i'', hA, hb⟩
    exact ⟨i''.1, mem_rowLtSet_example_iff.mp i''.2,
      exampleB_lt_exampleA_iff.mp hA, exampleB_lt_exampleB_iff.mp hb⟩
  · rintro ⟨r, hr, hA, hb⟩
    exact ⟨⟨r, mem_rowLtSet_example_iff.mpr hr⟩,
      exampleB_lt_exampleA_iff.mpr hA, exampleB_lt_exampleB_iff.mpr hb⟩

/-- First simplification rule domain at row `1` ($i'_1 = 2$): branch `1` is eliminated, leaving
`{0}`. -/
theorem rule1Dom_example_1 : rule1Dom exampleA exampleB ⟨1, mem_rowEqSet_example_1⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_rule1Dom_example_iff) (by decide)

/-- First simplification rule domain at row `3` ($i'_2 = 4$): both branches `{0, 1}` survive the
first rule. -/
theorem rule1Dom_example_3 : rule1Dom exampleA exampleB ⟨3, mem_rowEqSet_example_3⟩ = {0, 1} :=
  ext_fin_set (fun _ ↦ mem_rule1Dom_example_iff) (by decide)

/-- First simplification rule domain at row `4` ($i'_3 = 5$): branch `1` is eliminated, leaving
`{0}`. -/
theorem rule1Dom_example_4 : rule1Dom exampleA exampleB ⟨4, mem_rowEqSet_example_4⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_rule1Dom_example_iff) (by decide)

/-- First simplification rule domain at row `5` ($i'_4 = 6$): both branches `{0, 1}` survive the
first rule. -/
theorem rule1Dom_example_5 : rule1Dom exampleA exampleB ⟨5, mem_rowEqSet_example_5⟩ = {0, 1} :=
  ext_fin_set (fun _ ↦ mem_rule1Dom_example_iff) (by decide)

/-- Second simplification rule over $I_3$: for every $i'' \in I_3 = \{6, 7, 9\}$, branch `1` falls
strictly below $\max\{\underline{\mathbf{X}}_1, \underline{\mathbf{X}}_2\}$ at coordinate `0`,
leaving `{0}`. -/
theorem rule2Dom_example (i'' : rowLtSet exampleA exampleB) :
    rule2Dom exampleA exampleB i'' = {0} := by
  have hi : exampleAPct i''.1 i''.1 < exampleBPct i''.1 := mem_rowLtSet_example_iff.mp i''.2
  refine ext_fin_set (fun _ ↦ mem_rule2Dom_example_iff) ?_
  exact (by decide : ∀ r : Fin 10, exampleAPct r r < exampleBPct r →
    ∀ t : Fin 2, (∀ j : Fin 10, exampleSupLow12Pct j ≤ exampleRowUpperBranchPct r t j) ↔
      t ∈ ({0} : Set (Fin 2))) i''.1 hi

/-- Third simplification rule at row `6` ($i''_1 = 7$): column indices `2` and `8` are eliminated
from $J_7$, leaving $\{0, 3, 5, 9\}$. -/
theorem image_val_rule3Dom_example_6 :
    Subtype.val '' rule3Dom exampleA exampleB ⟨6, mem_rowLtSet_example_6⟩ = {0, 3, 5, 9} :=
  ext_fin_set (fun _ ↦ mem_image_rule3Dom_example_iff) (by decide)

/-- Third simplification rule at row `7` ($i''_2 = 8$): column index `8` is eliminated from $J_8$,
leaving $\{0, 1, 3, 4, 6\}$. -/
theorem image_val_rule3Dom_example_7 :
    Subtype.val '' rule3Dom exampleA exampleB ⟨7, mem_rowLtSet_example_7⟩ = {0, 1, 3, 4, 6} :=
  ext_fin_set (fun _ ↦ mem_image_rule3Dom_example_iff) (by decide)

/-- Third simplification rule at row `9` ($i''_3 = 10$): column index `8` is eliminated from
$J_{10}$, leaving $\{0, 1, 4\}$. -/
theorem image_val_rule3Dom_example_9 :
    Subtype.val '' rule3Dom exampleA exampleB ⟨9, mem_rowLtSet_example_9⟩ = {0, 1, 4} :=
  ext_fin_set (fun _ ↦ mem_image_rule3Dom_example_iff) (by decide)

/-- Surviving upper-branch domain at row `1` ($i'_1 = 2$) after all $I_2$ simplification rules:
`{0}`. -/
theorem reducedDom2_example_1 :
    reducedDom2 exampleA exampleB ⟨1, mem_rowEqSet_example_1⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_reducedDom2_example_iff) (by decide)

/-- Surviving upper-branch domain at row `3` ($i'_2 = 4$): branch `1` is eliminated by comparison
against row `6` ($A_{3, 6} = 0.99 > 0.40 = b_3 < 0.55 = b_6$), leaving `{0}`. -/
theorem reducedDom2_example_3 :
    reducedDom2 exampleA exampleB ⟨3, mem_rowEqSet_example_3⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_reducedDom2_example_iff) (by decide)

/-- Surviving upper-branch domain at row `4` ($i'_3 = 5$) after all $I_2$ simplification rules:
`{0}`. -/
theorem reducedDom2_example_4 :
    reducedDom2 exampleA exampleB ⟨4, mem_rowEqSet_example_4⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_reducedDom2_example_iff) (by decide)

/-- Surviving upper-branch domain at row `5` ($i'_4 = 6$) after all $I_2$ simplification rules:
`{0, 1}`. -/
theorem reducedDom2_example_5 :
    reducedDom2 exampleA exampleB ⟨5, mem_rowEqSet_example_5⟩ = {0, 1} :=
  ext_fin_set (fun _ ↦ mem_reducedDom2_example_iff) (by decide)

/-- Complete characterization of `reducedDom2` across $I_2 = \{1, 3, 4, 5\}$: `{0, 1}` at row `5`
and `{0}` at rows `1, 3, 4`. -/
theorem reducedDom2_example_eq (i' : rowEqSet exampleA exampleB) :
    reducedDom2 exampleA exampleB i' = if i'.1 = 5 then {0, 1} else {0} := by
  have hi : i'.1 ∈ ({1, 3, 4, 5} : Set (Fin 10)) := rowEqSet_example ▸ i'.2
  rcases hi with h | h | h | h
  · have hi' : i' = ⟨1, mem_rowEqSet_example_1⟩ := Subtype.ext h
    rw [hi', reducedDom2_example_1]; simp
  · have hi' : i' = ⟨3, mem_rowEqSet_example_3⟩ := Subtype.ext h
    rw [hi', reducedDom2_example_3]; simp
  · have hi' : i' = ⟨4, mem_rowEqSet_example_4⟩ := Subtype.ext h
    rw [hi', reducedDom2_example_4]; simp
  · have hi' : i' = ⟨5, mem_rowEqSet_example_5⟩ := Subtype.ext h
    rw [hi', reducedDom2_example_5]; simp

/-- Surviving upper-branch domain across $I_3 = \{6, 7, 9\}$: every row has `reducedDom3 = {0}`. -/
theorem reducedDom3_example (i'' : rowLtSet exampleA exampleB) :
    reducedDom3 exampleA exampleB i'' = {0} := by
  have hsub := reducedDom3_subset_rule2Dom exampleA exampleB i''
  rw [rule2Dom_example i''] at hsub
  have h0 : (0 : Fin 2) ∈ reducedDom3 exampleA exampleB i'' := by
    rw [zero_mem_reducedDom3_iff, rule2Dom_example i'']; exact Set.mem_singleton 0
  exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0)

private theorem one_notMem_reducedDom2_example_iff {i' : rowEqSet exampleA exampleB} :
    (1 : Fin 2) ∉ reducedDom2 exampleA exampleB i' ↔ i'.1 ≠ 5 := by
  rw [reducedDom2_example_eq i']
  by_cases h5 : i'.1 = 5 <;> simp [h5]

private theorem mem_image_reducedLowerDom3_example_iff
    {i'' : rowLtSet exampleA exampleB} {k : Fin 10} :
    k ∈ Subtype.val '' reducedLowerDom3 exampleA exampleB i'' ↔
      (exampleBPct i''.1 ≤ exampleAPct i''.1 k ∧ exampleBPct i''.1 ≤ exampleXUpper1Pct k) ∧
      ¬ (exampleAPct k k = exampleBPct k ∧ k ≠ 5 ∧ exampleBPct k < exampleBPct i''.1) ∧
      ¬ (exampleAPct k k < exampleBPct k ∧ k ≠ i''.1 ∧ exampleBPct k < exampleBPct i''.1) := by
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨h3, h6, h7⟩ := mem_reducedLowerDom3_iff.mp hj
    refine ⟨mem_image_rule3Dom_example_iff.mp ⟨j, h3, rfl⟩, ?_, ?_⟩
    · rintro ⟨heq, hk5, hblt⟩
      exact h6 ⟨⟨j.1, mem_rowEqSet_example_iff.mpr heq⟩, rfl,
        one_notMem_reducedDom2_example_iff.mpr hk5, exampleB_lt_exampleB_iff.mpr hblt⟩
    · rintro ⟨hlt, hne, hblt⟩
      let i_r'' : rowLtSet exampleA exampleB := ⟨j.1, mem_rowLtSet_example_iff.mpr hlt⟩
      have hnot1 : (1 : Fin 2) ∉ reducedDom3 exampleA exampleB i_r'' := by
        rw [reducedDom3_example i_r'']; simp
      exact h7 ⟨i_r'', fun h ↦ hne (congr_arg Subtype.val h), rfl, hnot1,
        exampleB_lt_exampleB_iff.mpr hblt⟩
  · rintro ⟨⟨hge, hup⟩, h6, h7⟩
    let j : colGeSet exampleA exampleB i''.1 := ⟨k, mem_colGeSet_example_iff.mpr hge⟩
    refine ⟨j, mem_reducedLowerDom3_iff.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [mem_rule3Dom_iff, exampleB_pct, xUpper1_example_pct]
      exact nat_div_100_le_iff.mpr hup
    · rintro ⟨i', hi', hnot1, hblt⟩
      have hik : i'.1 = k := hi'
      have heq : exampleAPct k k = exampleBPct k := hik ▸ mem_rowEqSet_example_iff.mp i'.2
      have hk5 : k ≠ 5 := hik ▸ one_notMem_reducedDom2_example_iff.mp hnot1
      have hbk : exampleBPct k < exampleBPct i''.1 := hik ▸ exampleB_lt_exampleB_iff.mp hblt
      exact h6 ⟨heq, hk5, hbk⟩
    · rintro ⟨i_r'', hne, hi_r, _, hblt⟩
      have hik : i_r''.1 = k := hi_r
      have hlt : exampleAPct k k < exampleBPct k := hik ▸ mem_rowLtSet_example_iff.mp i_r''.2
      have hk_ne : k ≠ i''.1 := fun hk ↦ hne (Subtype.ext (hik.trans hk))
      have hbk : exampleBPct k < exampleBPct i''.1 := hik ▸ exampleB_lt_exampleB_iff.mp hblt
      exact h7 ⟨hlt, hk_ne, hbk⟩

/-- Final reduced column selection domain for row `6` ($i''_1 = 7$): $\{0, 5\}$ ($\{1, 6\}$ in
one-based indexing). -/
theorem image_val_reducedLowerDom3_example_6 :
    Subtype.val '' reducedLowerDom3 exampleA exampleB ⟨6, mem_rowLtSet_example_6⟩ = {0, 5} :=
  ext_fin_set (fun _ ↦ mem_image_reducedLowerDom3_example_iff) (by decide)

/-- Final reduced column selection domain for row `7` ($i''_2 = 8$): $\{0\}$ ($\{1\}$ in one-based
indexing). -/
theorem image_val_reducedLowerDom3_example_7 :
    Subtype.val '' reducedLowerDom3 exampleA exampleB ⟨7, mem_rowLtSet_example_7⟩ = {0} :=
  ext_fin_set (fun _ ↦ mem_image_reducedLowerDom3_example_iff) (by decide)

/-- Final reduced column selection domain for row `9` ($i''_3 = 10$): $\{0, 1\}$ ($\{1, 2\}$ in
one-based indexing). -/
theorem image_val_reducedLowerDom3_example_9 :
    Subtype.val '' reducedLowerDom3 exampleA exampleB ⟨9, mem_rowLtSet_example_9⟩ = {0, 1} :=
  ext_fin_set (fun _ ↦ mem_image_reducedLowerDom3_example_iff) (by decide)

private theorem ncard_reducedLowerDom3_example_6 :
    (reducedLowerDom3 exampleA exampleB ⟨6, mem_rowLtSet_example_6⟩).ncard = 2 := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_reducedLowerDom3_example_6]
  exact Set.ncard_pair (by decide)

private theorem ncard_reducedLowerDom3_example_7 :
    (reducedLowerDom3 exampleA exampleB ⟨7, mem_rowLtSet_example_7⟩).ncard = 1 := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_reducedLowerDom3_example_7]
  exact Set.ncard_singleton 0

private theorem ncard_reducedLowerDom3_example_9 :
    (reducedLowerDom3 exampleA exampleB ⟨9, mem_rowLtSet_example_9⟩).ncard = 2 := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_reducedLowerDom3_example_9]
  exact Set.ncard_pair (by decide)

/-- The seven simplification rules reduce the selection-triple search space from $18432$ to
$4 \times 2 \times 1 = 8$ triples. -/
theorem ncard_reducedTripleSet_example :
    (reducedTripleSet exampleA exampleB).ncard = 8 := by
  rw [ncard_reducedTripleSet,
    finprod_subtype_three (by decide : (6 : Fin 10) ≠ 7) (by decide) (by decide) rowLtSet_example,
    finprod_subtype_four (by decide : (1 : Fin 10) ≠ 3) (by decide) (by decide)
      (by decide) (by decide) (by decide) rowEqSet_example,
    finprod_subtype_three (by decide : (6 : Fin 10) ≠ 7) (by decide) (by decide) rowLtSet_example]
  have hd1 : (reducedDom2 exampleA exampleB ⟨1, mem_rowEqSet_example_1⟩).ncard = 1 := by
    rw [reducedDom2_example_1]; exact Set.ncard_singleton 0
  have hd3 : (reducedDom2 exampleA exampleB ⟨3, mem_rowEqSet_example_3⟩).ncard = 1 := by
    rw [reducedDom2_example_3]; exact Set.ncard_singleton 0
  have hd4 : (reducedDom2 exampleA exampleB ⟨4, mem_rowEqSet_example_4⟩).ncard = 1 := by
    rw [reducedDom2_example_4]; exact Set.ncard_singleton 0
  have hd5 : (reducedDom2 exampleA exampleB ⟨5, mem_rowEqSet_example_5⟩).ncard = 2 := by
    rw [reducedDom2_example_5]; exact Set.ncard_pair (by decide)
  rw [ncard_reducedLowerDom3_example_6, ncard_reducedLowerDom3_example_7,
    ncard_reducedLowerDom3_example_9, hd1, hd3, hd4, hd5]
  simp only [reducedDom3_example, Set.ncard_singleton]

end SimplificationReductions

/-! ### Exact feasible region, unique extreme solutions, and global optimal solution -/

section FeasibleIntervalAndGlobalOptimum

/-- First surviving upper-branch choice $\vec{e}'_1 \in \overline{E}_2$: selects branch `0` on all
rows of $I_2$. -/
def exampleUpper2Choice1 : UpperChoice2 exampleA exampleB := fun _ ↦ 0

/-- Second surviving upper-branch choice $\vec{e}'_2 \in \overline{E}_2$: selects branch `1` at
row `5` ($i'_4 = 6$) and branch `0` on rows `1, 3, 4`. -/
def exampleUpper2Choice2 : UpperChoice2 exampleA exampleB :=
  fun i' ↦ if i'.1 = 5 then 1 else 0

/-- Unique surviving upper-branch choice $\vec{e}'' \in \overline{E}_3$: selects branch `0` on all
rows of $I_3$. -/
def exampleUpper3Choice : UpperChoice3 exampleA exampleB := fun _ ↦ 0

/-- Column `0` belongs to $J_i$ for every row $i \in I_3 = \{6, 7, 9\}$ of `exampleA`. -/
theorem zero_mem_colGeSet_of_mem_rowLtSet_example (i : rowLtSet exampleA exampleB) :
    (0 : Fin 10) ∈ colGeSet exampleA exampleB i.1 := by
  have hi : exampleAPct i.1 i.1 < exampleBPct i.1 := mem_rowLtSet_example_iff.mp i.2
  exact mem_colGeSet_example_iff.mpr
    ((by decide : ∀ r : Fin 10, exampleAPct r r < exampleBPct r →
      exampleBPct r ≤ exampleAPct r 0) i.1 hi)

/-- First surviving lower-branch choice $\underline{e}_1 \in \underline{E}$, selecting column `0`
($1$ in one-based indexing) for every row in $I_3$. -/
def exampleLower3Choice1 : LowerChoice3 exampleA exampleB :=
  fun i ↦ ⟨0, zero_mem_colGeSet_of_mem_rowLtSet_example i⟩

theorem exampleUpper2Choice1_def :
    exampleUpper2Choice1 = fun _ : rowEqSet exampleA exampleB ↦ (0 : Fin 2) := by rfl
@[simp, grind =] theorem exampleUpper2Choice1_apply (i' : rowEqSet exampleA exampleB) :
    exampleUpper2Choice1 i' = 0 := by rfl

theorem exampleUpper2Choice2_def :
    exampleUpper2Choice2 =
      fun i' : rowEqSet exampleA exampleB ↦ if i'.1 = 5 then (1 : Fin 2) else 0 := by rfl
@[simp, grind =] theorem exampleUpper2Choice2_apply (i' : rowEqSet exampleA exampleB) :
    exampleUpper2Choice2 i' = if i'.1 = 5 then 1 else 0 := by rfl

theorem exampleUpper3Choice_def :
    exampleUpper3Choice = fun _ : rowLtSet exampleA exampleB ↦ (0 : Fin 2) := by rfl
@[simp, grind =] theorem exampleUpper3Choice_apply (i'' : rowLtSet exampleA exampleB) :
    exampleUpper3Choice i'' = 0 := by rfl

theorem exampleLower3Choice1_def :
    exampleLower3Choice1 =
      fun i : rowLtSet exampleA exampleB ↦ ⟨0, zero_mem_colGeSet_of_mem_rowLtSet_example i⟩ := by
  rfl
@[simp, grind =] theorem exampleLower3Choice1_apply (i : rowLtSet exampleA exampleB) :
    exampleLower3Choice1 i = ⟨0, zero_mem_colGeSet_of_mem_rowLtSet_example i⟩ := by rfl

/-- Evaluation of $\overline{\mathbf{X}}_2(\vec{e}'_1) =
[1, 0.57, 1, 0.40, 0.45, 0.79, 1, 1, 1, 1]$. -/
theorem xUpper2_exampleUpper2Choice1 :
    xUpper2 exampleA exampleB exampleUpper2Choice1 =
      ![1, 57 / 100, 1, 40 / 100, 45 / 100, 79 / 100, 1, 1, 1, 1] :=
  xUpper2_example_eq_of_pct _ (fun _ ↦ 0) (fun _ ↦ by simp)
    ![100, 57, 100, 40, 45, 79, 100, 100, 100, 100] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide) (by decide)

/-- Evaluation of $\overline{\mathbf{X}}_2(\vec{e}'_2) =
[1, 0.57, 1, 0.40, 0.45, 1, 0.79, 0.79, 1, 1]$. -/
theorem xUpper2_exampleUpper2Choice2 :
    xUpper2 exampleA exampleB exampleUpper2Choice2 =
      ![1, 57 / 100, 1, 40 / 100, 45 / 100, 1, 79 / 100, 79 / 100, 1, 1] :=
  xUpper2_example_eq_of_pct _ (fun r ↦ if r = 5 then 1 else 0) (fun _ ↦ by simp)
    ![100, 57, 100, 40, 45, 100, 79, 79, 100, 100] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide) (by decide)

/-- Evaluation of $\overline{\mathbf{X}}_3(\vec{e}'') =
[1, 1, 1, 1, 1, 1, 0.55, 0.62, 1, 0.53]$. -/
theorem xUpper3_exampleUpper3Choice :
    xUpper3 exampleA exampleB exampleUpper3Choice =
      ![1, 1, 1, 1, 1, 1, 55 / 100, 62 / 100, 1, 53 / 100] :=
  xUpper3_example_eq_of_pct _ (fun _ ↦ 0) (fun _ ↦ by simp)
    ![100, 100, 100, 100, 100, 100, 55, 62, 100, 53] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide) (by decide)

/-- Evaluation of $\underline{\mathbf{X}}_3(\underline{e}_1) =
[0.62, 0, 0, 0, 0, 0, 0.55, 0.62, 0, 0.53]$. -/
theorem xLower3_exampleLower3Choice1 :
    xLower3 exampleA exampleB exampleLower3Choice1 =
      ![62 / 100, 0, 0, 0, 0, 0, 55 / 100, 62 / 100, 0, 53 / 100] :=
  xLower3_example_eq_of_pct _ (fun _ ↦ 0) (fun _ ↦ by simp)
    ![62, 0, 0, 0, 0, 0, 55, 62, 0, 53] _
    (fun j ↦ by fin_cases j <;> simp) (by decide) (by decide)

/-- Unique minimum feasible solution of `exampleA` and `exampleB`:
$[0.66, 0.57, 0.14, 0.40, 0.45, 0.79, 0.55, 0.62, 0.04, 0.53]$. -/
noncomputable def exampleMinSol : Fin 10 → ℝ :=
  ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
    79 / 100, 55 / 100, 62 / 100, 4 / 100, 53 / 100]

/-- Unique maximum feasible solution (and global optimal solution) of `exampleA`, `exampleB`, and
`exampleC`: $[0.66, 0.57, 0.14, 0.40, 0.45, 1, 0.55, 0.62, 0.04, 0.53]$. -/
noncomputable def exampleMaxSol : Fin 10 → ℝ :=
  ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
    1, 55 / 100, 62 / 100, 4 / 100, 53 / 100]

theorem exampleMinSol_def :
    exampleMinSol = ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      79 / 100, 55 / 100, 62 / 100, 4 / 100, 53 / 100] := by rfl
@[simp, grind =] theorem exampleMinSol_apply (j : Fin 10) :
    exampleMinSol j = (![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      79 / 100, 55 / 100, 62 / 100, 4 / 100, 53 / 100] : Fin 10 → ℝ) j := by rfl

theorem exampleMaxSol_def :
    exampleMaxSol = ![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      1, 55 / 100, 62 / 100, 4 / 100, 53 / 100] := by rfl
@[simp, grind =] theorem exampleMaxSol_apply (j : Fin 10) :
    exampleMaxSol j = (![66 / 100, 57 / 100, 14 / 100, 40 / 100, 45 / 100,
      1, 55 / 100, 62 / 100, 4 / 100, 53 / 100] : Fin 10 → ℝ) j := by rfl

private theorem exampleMinSol_pct (j : Fin 10) :
    exampleMinSol j = (exampleMinSolPct j : ℝ) / 100 := by
  fin_cases j <;> simp [exampleMinSol, exampleMinSolPct]

private theorem exampleMaxSol_pct (j : Fin 10) :
    exampleMaxSol j = (exampleMaxSolPct j : ℝ) / 100 := by
  fin_cases j <;> simp [exampleMaxSol, exampleMaxSolPct]

/-- Componentwise order `exampleMinSol ≤ exampleMaxSol`. -/
theorem exampleMinSol_le_exampleMaxSol : exampleMinSol ≤ exampleMaxSol := fun j ↦ by
  rw [exampleMinSol_pct, exampleMaxSol_pct]
  exact nat_div_100_le_iff.mpr
    ((by decide : ∀ k : Fin 10, exampleMinSolPct k ≤ exampleMaxSolPct k) j)

private theorem exampleMinSol_eq_exampleMaxSol_of_ne {j : Fin 10} (hj : j ≠ 5) :
    exampleMinSol j = exampleMaxSol j := by
  rw [exampleMinSol_pct, exampleMaxSol_pct]
  exact nat_div_100_eq_iff.mpr
    ((by decide : ∀ k : Fin 10, k ≠ 5 → exampleMinSolPct k = exampleMaxSolPct k) j hj)

/-- Optimal admissible selection triple $e^* = (\underline{e}_1, \vec{e}'_2, \vec{e}'')$. -/
def exampleOptTriple : SelectionTriple exampleA exampleB :=
  (exampleLower3Choice1, exampleUpper2Choice2, exampleUpper3Choice)

theorem exampleOptTriple_def :
    exampleOptTriple = (exampleLower3Choice1, exampleUpper2Choice2, exampleUpper3Choice) := by rfl
@[simp, grind =] theorem exampleOptTriple_fst : exampleOptTriple.1 = exampleLower3Choice1 := by rfl
@[simp, grind =] theorem exampleOptTriple_snd_fst :
    exampleOptTriple.2.1 = exampleUpper2Choice2 := by rfl
@[simp, grind =] theorem exampleOptTriple_snd_snd :
    exampleOptTriple.2.2 = exampleUpper3Choice := by rfl

/-- The selection triple `exampleOptTriple` belongs to the reduced search space surviving the seven
simplification rules. -/
theorem exampleOptTriple_mem_reducedTripleSet :
    exampleOptTriple ∈ reducedTripleSet exampleA exampleB := by
  rw [mem_reducedTripleSet_iff]
  refine ⟨fun i'' ↦ ?_, fun i' ↦ ?_, fun i'' ↦ ?_⟩
  · have hi : i''.1 ∈ ({6, 7, 9} : Set (Fin 10)) := rowLtSet_example ▸ i''.2
    have h0 : (0 : Fin 10) ∈ Subtype.val '' reducedLowerDom3 exampleA exampleB i'' := by
      rcases hi with h | h | h
      · have hi'' : i'' = ⟨6, mem_rowLtSet_example_6⟩ := Subtype.ext h
        subst hi''; rw [image_val_reducedLowerDom3_example_6]; simp
      · have hi'' : i'' = ⟨7, mem_rowLtSet_example_7⟩ := Subtype.ext h
        subst hi''; rw [image_val_reducedLowerDom3_example_7]; simp
      · have hi'' : i'' = ⟨9, mem_rowLtSet_example_9⟩ := Subtype.ext h
        subst hi''; rw [image_val_reducedLowerDom3_example_9]; simp
    obtain ⟨j, hj, hj0⟩ := h0
    have heq : exampleOptTriple.1 i'' = j := Subtype.ext (by simp [hj0])
    exact heq ▸ hj
  · rw [reducedDom2_example_eq i', exampleOptTriple_snd_fst, exampleUpper2Choice2_apply]
    by_cases h5 : i'.1 = 5 <;> simp [h5]
  · rw [reducedDom3_example i'', exampleOptTriple_snd_snd, exampleUpper3Choice_apply]
    exact Set.mem_singleton 0

/-- Every selection triple in the reduced search space has combined lower bound vector equal to
`exampleMinSol`. -/
theorem tripleLowerVec_eq_exampleMinSol_of_mem_reducedTripleSet
    {e : SelectionTriple exampleA exampleB} (he : e ∈ reducedTripleSet exampleA exampleB) :
    tripleLowerVec exampleA exampleB e = exampleMinSol := by
  obtain ⟨heLow, -, -⟩ := mem_reducedTripleSet_iff.mp he
  refine le_antisymm ?_ (fun j ↦ ?_)
  · rw [tripleLowerVec_def]
    refine sup_le (fun j ↦ ?_) ?_
    · rw [Pi.sup_apply, max_xLower1_xLower2_example_pct, exampleMinSol_pct]
      exact nat_div_100_le_iff.mpr
        ((by decide : ∀ k : Fin 10, exampleSupLow12Pct k ≤ exampleMinSolPct k) j)
    · rw [xLower3_le_iff]
      refine ⟨fun j ↦ by rw [exampleMinSol_pct]; positivity, fun i'' j ↦ ?_⟩
      rw [rowLowerVecPair_example_pct, exampleMinSol_pct, nat_div_100_le_iff]
      have hmem : (e.1 i'').1 ∈ Subtype.val '' reducedLowerDom3 exampleA exampleB i'' :=
        ⟨e.1 i'', heLow i'', rfl⟩
      have hi : i''.1 ∈ ({6, 7, 9} : Set (Fin 10)) := rowLtSet_example ▸ i''.2
      rcases hi with h | h | h
      · have hi'' : i'' = ⟨6, mem_rowLtSet_example_6⟩ := Subtype.ext h
        subst hi''
        rw [image_val_reducedLowerDom3_example_6] at hmem
        have hc : (e.1 ⟨6, mem_rowLtSet_example_6⟩).1 = 0 ∨
            (e.1 ⟨6, mem_rowLtSet_example_6⟩).1 = 5 := by simpa using hmem
        exact (by decide : ∀ c : Fin 10, c = 0 ∨ c = 5 →
          ∀ k : Fin 10, exampleRowLowerPairPct 6 c k ≤ exampleMinSolPct k) _ hc j
      · have hi'' : i'' = ⟨7, mem_rowLtSet_example_7⟩ := Subtype.ext h
        subst hi''
        rw [image_val_reducedLowerDom3_example_7] at hmem
        have hc : (e.1 ⟨7, mem_rowLtSet_example_7⟩).1 = 0 := by simpa using hmem
        exact (by decide : ∀ c : Fin 10, c = 0 →
          ∀ k : Fin 10, exampleRowLowerPairPct 7 c k ≤ exampleMinSolPct k) _ hc j
      · have hi'' : i'' = ⟨9, mem_rowLtSet_example_9⟩ := Subtype.ext h
        subst hi''
        rw [image_val_reducedLowerDom3_example_9] at hmem
        have hc : (e.1 ⟨9, mem_rowLtSet_example_9⟩).1 = 0 ∨
            (e.1 ⟨9, mem_rowLtSet_example_9⟩).1 = 1 := by simpa using hmem
        exact (by decide : ∀ c : Fin 10, c = 0 ∨ c = 1 →
          ∀ k : Fin 10, exampleRowLowerPairPct 9 c k ≤ exampleMinSolPct k) _ hc j
  · by_cases hj : j = 6 ∨ j = 7 ∨ j = 9
    · have hmemLt : j ∈ rowLtSet exampleA exampleB := by rw [rowLtSet_example]; simpa using hj
      have hbj : exampleMinSol j = exampleB j := by
        rw [exampleMinSol_pct, exampleB_pct]
        exact nat_div_100_eq_iff.mpr
          ((by decide : ∀ k : Fin 10, k = 6 ∨ k = 7 ∨ k = 9 →
            exampleMinSolPct k = exampleBPct k) j hj)
      calc exampleMinSol j = exampleB j := hbj
        _ = rowLowerVecPair exampleB j (e.1 ⟨j, hmemLt⟩).1 j := (rowLowerVecPair_left _ _ _).symm
        _ ≤ xLower3 exampleA exampleB e.1 j :=
            rowLowerVecPair_le_xLower3 exampleA exampleB e.1 ⟨j, hmemLt⟩ j
        _ ≤ tripleLowerVec exampleA exampleB e j := xLower3_le_tripleLowerVec exampleA exampleB e j
    · have hsup : exampleMinSol j = (xLower1 exampleA exampleB ⊔ xLower2 exampleA exampleB) j := by
        rw [exampleMinSol_pct, Pi.sup_apply, max_xLower1_xLower2_example_pct]
        exact nat_div_100_eq_iff.mpr
          ((by decide : ∀ k : Fin 10, ¬ (k = 6 ∨ k = 7 ∨ k = 9) →
            exampleMinSolPct k = exampleSupLow12Pct k) j hj)
      exact hsup ▸ sup_xLower1_xLower2_le_tripleLowerVec exampleA exampleB e j

/-- Combined upper bound for the first surviving $I_2$ branch choice:
$\min\{\overline{\mathbf{X}}_1, \overline{\mathbf{X}}_2(\vec{e}'_1),
\overline{\mathbf{X}}_3(\vec{e}'')\} = \underline{\mathbf{x}}$. -/
theorem inf_xUpper_exampleUpper2Choice1 :
    xUpper1 exampleA exampleB ⊓ xUpper2 exampleA exampleB exampleUpper2Choice1 ⊓
        xUpper3 exampleA exampleB exampleUpper3Choice =
      exampleMinSol := by
  ext j
  rw [Pi.inf_apply, Pi.inf_apply, xUpper1_example_eq_exampleXUpper1, xUpper2_exampleUpper2Choice1,
    xUpper3_exampleUpper3Choice]
  fin_cases j <;> norm_num [exampleXUpper1_apply, exampleMinSol_apply]

/-- Combined upper bound for the second surviving $I_2$ branch choice:
$\min\{\overline{\mathbf{X}}_1, \overline{\mathbf{X}}_2(\vec{e}'_2),
\overline{\mathbf{X}}_3(\vec{e}'')\} = \overline{\mathbf{x}}$. -/
theorem inf_xUpper_exampleUpper2Choice2 :
    xUpper1 exampleA exampleB ⊓ xUpper2 exampleA exampleB exampleUpper2Choice2 ⊓
        xUpper3 exampleA exampleB exampleUpper3Choice =
      exampleMaxSol := by
  ext j
  rw [Pi.inf_apply, Pi.inf_apply, xUpper1_example_eq_exampleXUpper1, xUpper2_exampleUpper2Choice2,
    xUpper3_exampleUpper3Choice]
  fin_cases j <;> norm_num [exampleXUpper1_apply, exampleMaxSol_apply]

/-- Every selection triple in the reduced search space has combined upper bound vector equal to
either `exampleMinSol` or `exampleMaxSol`. -/
theorem tripleUpperVec_eq_of_mem_reducedTripleSet {e : SelectionTriple exampleA exampleB}
    (he : e ∈ reducedTripleSet exampleA exampleB) :
    tripleUpperVec exampleA exampleB e = exampleMinSol ∨
      tripleUpperVec exampleA exampleB e = exampleMaxSol := by
  obtain ⟨-, he2, he3⟩ := mem_reducedTripleSet_iff.mp he
  have he3_eq : e.2.2 = exampleUpper3Choice := by
    funext i''
    have hmem := he3 i''
    rw [reducedDom3_example i''] at hmem
    rw [Set.mem_singleton_iff.mp hmem, exampleUpper3Choice_apply]
  let i5 : rowEqSet exampleA exampleB := ⟨5, mem_rowEqSet_example_5⟩
  have hi5 := he2 i5
  rw [reducedDom2_example_5] at hi5
  rcases hi5 with h0 | h1
  · left
    have he2_eq : e.2.1 = exampleUpper2Choice1 := by
      funext i'
      rw [exampleUpper2Choice1_apply]
      have hi' := he2 i'
      rw [reducedDom2_example_eq i'] at hi'
      by_cases h5 : i'.1 = 5
      · have hsub : i' = i5 := Subtype.ext h5
        exact hsub ▸ h0
      · simp only [h5, ↓reduceIte, Set.mem_singleton_iff] at hi'
        exact hi'
    rw [tripleUpperVec_def, he2_eq, he3_eq, inf_xUpper_exampleUpper2Choice1]
  · right
    have h1' : e.2.1 i5 = 1 := Set.mem_singleton_iff.mp h1
    have he2_eq : e.2.1 = exampleUpper2Choice2 := by
      funext i'
      rw [exampleUpper2Choice2_apply]
      have hi' := he2 i'
      rw [reducedDom2_example_eq i'] at hi'
      by_cases h5 : i'.1 = 5
      · have hsub : i' = i5 := Subtype.ext h5
        simpa [h5] using hsub ▸ h1'
      · simp only [h5, ↓reduceIte, Set.mem_singleton_iff] at hi'
        simpa [h5] using hi'
    rw [tripleUpperVec_def, he2_eq, he3_eq, inf_xUpper_exampleUpper2Choice2]

/-- Combined lower bound vector of `exampleOptTriple`. -/
theorem tripleLowerVec_exampleOptTriple :
    tripleLowerVec exampleA exampleB exampleOptTriple = exampleMinSol :=
  tripleLowerVec_eq_exampleMinSol_of_mem_reducedTripleSet exampleOptTriple_mem_reducedTripleSet

/-- Combined upper bound vector of `exampleOptTriple`. -/
theorem tripleUpperVec_exampleOptTriple :
    tripleUpperVec exampleA exampleB exampleOptTriple = exampleMaxSol := by
  rw [tripleUpperVec_def, exampleOptTriple_snd_fst, exampleOptTriple_snd_snd,
    inf_xUpper_exampleUpper2Choice2]

/-- Every reduced selection triple of `exampleA` and `exampleB` is admissible, so the admissible
triple set $T$ coincides with the reduced triple set of cardinality $8$. -/
theorem admissibleTripleSet_example_eq_reducedTripleSet :
    admissibleTripleSet exampleA exampleB = reducedTripleSet exampleA exampleB := by
  refine Set.Subset.antisymm (admissibleTripleSet_subset_reducedTripleSet exampleA exampleB) ?_
  intro e he
  rw [mem_admissibleTripleSet_iff, isAdmissibleTriple_iff,
    tripleLowerVec_eq_exampleMinSol_of_mem_reducedTripleSet he]
  rcases tripleUpperVec_eq_of_mem_reducedTripleSet he with hmin | hmax
  · rw [hmin]
  · rw [hmax]; exact exampleMinSol_le_exampleMaxSol

/-- The selection triple `exampleOptTriple` is admissible ($e^* \in T$). -/
theorem exampleOptTriple_mem_admissibleTripleSet :
    exampleOptTriple ∈ admissibleTripleSet exampleA exampleB := by
  rw [admissibleTripleSet_example_eq_reducedTripleSet]
  exact exampleOptTriple_mem_reducedTripleSet

/-- Exact closed-interval characterization of the feasible region:
$S(\mathbf{A}, \mathbf{b}) = [\underline{\mathbf{x}}, \overline{\mathbf{x}}]$. -/
theorem feasibleSet_example :
    feasibleSet exampleA exampleB = Set.Icc exampleMinSol exampleMaxSol := by
  rw [feasibleSet_eq_biUnion_reducedTripleSet exampleB_mem_Icc]
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun e ⟨he, _⟩ ↦ ?_
    rw [tripleLowerVec_eq_exampleMinSol_of_mem_reducedTripleSet he]
    rcases tripleUpperVec_eq_of_mem_reducedTripleSet he with hmin | hmax
    · rw [hmin]; exact Set.Icc_subset_Icc_right exampleMinSol_le_exampleMaxSol
    · rw [hmax]
  · intro x hx
    refine Set.mem_biUnion
      ⟨exampleOptTriple_mem_reducedTripleSet,
        mem_admissibleTripleSet_iff.mp exampleOptTriple_mem_admissibleTripleSet⟩ ?_
    rwa [tripleLowerVec_exampleOptTriple, tripleUpperVec_exampleOptTriple]

/-- `exampleMinSol` is the unique minimum feasible solution of $S(\mathbf{A}, \mathbf{b})$. -/
theorem isLeast_feasibleSet_example :
    IsLeast (feasibleSet exampleA exampleB) exampleMinSol := by
  rw [feasibleSet_example]
  exact ⟨⟨le_rfl, exampleMinSol_le_exampleMaxSol⟩, fun _ hx ↦ hx.1⟩

/-- `exampleMaxSol` is the unique maximum feasible solution of $S(\mathbf{A}, \mathbf{b})$. -/
theorem isGreatest_feasibleSet_example :
    IsGreatest (feasibleSet exampleA exampleB) exampleMaxSol := by
  rw [feasibleSet_example]
  exact ⟨⟨exampleMinSol_le_exampleMaxSol, le_rfl⟩, fun _ hx ↦ hx.2⟩

/-- Nonnegative objective index set $J^+ = \{1, 2, 3, 6, 8, 9\}$ ($\{2, 3, 4, 7, 9, 10\}$ in
one-based indexing). -/
theorem posObjSet_example : posObjSet exampleC = {1, 2, 3, 6, 8, 9} :=
  ext_fin_set (fun _ ↦ by rw [mem_posObjSet_iff, zero_le_exampleC_iff]) (by decide)

/-- Negative objective index set $J^- = \{0, 4, 5, 7\}$ ($\{1, 5, 6, 8\}$ in one-based
indexing). -/
theorem negObjSet_example : negObjSet exampleC = {0, 4, 5, 7} :=
  ext_fin_set (fun _ ↦ by rw [mem_negObjSet_iff, exampleC_lt_zero_iff]) (by decide)

/-- The candidate vector $\mathbf{x}_{e^*}$ associated with `exampleOptTriple` equals
`exampleMaxSol`. -/
theorem minCandidateVec_exampleOptTriple :
    minCandidateVec exampleA exampleB exampleC exampleOptTriple = exampleMaxSol := by
  ext j
  by_cases hcj : 0 ≤ exampleC j
  · rw [minCandidateVec_apply_of_nonneg hcj, tripleLowerVec_exampleOptTriple]
    have hj5 : j ≠ 5 := by
      rintro rfl
      have hpos : (5 : Fin 10) ∈ ({1, 2, 3, 6, 8, 9} : Set (Fin 10)) :=
        posObjSet_example ▸ mem_posObjSet_iff.mpr hcj
      simp at hpos
    exact exampleMinSol_eq_exampleMaxSol_of_ne hj5
  · rw [minCandidateVec_apply_of_neg (lt_of_not_ge hcj), tripleUpperVec_exampleOptTriple]

/-- `exampleMaxSol` is a global minimum of $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{b})$. -/
theorem isGlobalMin_exampleMaxSol :
    IsGlobalMin exampleA exampleB exampleC exampleMaxSol := by
  rw [← minCandidateVec_exampleOptTriple, isGlobalMin_iff]
  refine ⟨minCandidateVec_mem_feasibleSet exampleB_mem_Icc exampleC
    exampleOptTriple_mem_admissibleTripleSet, fun x hx ↦ ?_⟩
  rw [feasibleSet_example, ← tripleLowerVec_exampleOptTriple,
    ← tripleUpperVec_exampleOptTriple] at hx
  exact dotProduct_minCandidateVec_le_of_mem_Icc hx

/-- `exampleMaxSol` is the unique global minimum of $\mathbf{c}^T \mathbf{x}$ over
$S(\mathbf{A}, \mathbf{b})$. -/
theorem isGlobalMin_example_iff {x : Fin 10 → ℝ} :
    IsGlobalMin exampleA exampleB exampleC x ↔ x = exampleMaxSol := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isGlobalMin_exampleMaxSol⟩
  have hx : x ∈ Set.Icc exampleMinSol exampleMaxSol := feasibleSet_example ▸ h.mem_feasibleSet
  have hcoord : ∀ j : Fin 10, j ≠ 5 → x j = exampleMaxSol j := fun j hj ↦
    le_antisymm (hx.2 j) ((exampleMinSol_eq_exampleMaxSol_of_ne hj).symm.trans_le (hx.1 j))
  have hdiff : exampleC ⬝ᵥ x - exampleC ⬝ᵥ exampleMaxSol =
      exampleC 5 * (x 5 - exampleMaxSol 5) := by
    change (∑ j : Fin 10, exampleC j * x j) - (∑ j : Fin 10, exampleC j * exampleMaxSol j) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single 5]
    · ring
    · intro j _ hj; rw [hcoord j hj, sub_self]
    · intro hmem; exact absurd (Finset.mem_univ 5) hmem
  have hle : exampleC ⬝ᵥ x ≤ exampleC ⬝ᵥ exampleMaxSol :=
    h.dotProduct_le isGlobalMin_exampleMaxSol.mem_feasibleSet
  have hc5 : exampleC 5 = -(887 / 100) := by simp
  rw [hc5] at hdiff
  have hx5_le : x 5 ≤ exampleMaxSol 5 := hx.2 5
  have hx5_eq : x 5 = exampleMaxSol 5 := by linarith
  ext j
  by_cases hj : j = 5
  · exact hj ▸ hx5_eq
  · exact hcoord j hj

/-- Exact optimal objective value $\mathbf{c}^T \mathbf{x}_{e^*} = -130727 / 10000 = -13.0727$
(which rounds to $-13.07$ at two decimal places). -/
theorem dotProduct_exampleC_exampleMaxSol :
    exampleC ⬝ᵥ exampleMaxSol = -130727 / 10000 := by
  change ∑ j : Fin 10, exampleC j * exampleMaxSol j = -130727 / 10000
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_one]
  norm_num

end FeasibleIntervalAndGlobalOptimum

attribute [nolint defsWithUnderscore]
  exampleA
  exampleB
  exampleC
  exampleXUpper1
  exampleXLower1
  exampleXLower2
  exampleUpper2Choice1
  exampleUpper2Choice2
  exampleUpper3Choice
  exampleLower3Choice1
  exampleMinSol
  exampleMaxSol
  exampleOptTriple

end Papers.arxiv_2309_12185
