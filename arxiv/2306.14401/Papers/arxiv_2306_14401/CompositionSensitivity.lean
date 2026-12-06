module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon T. Butler, Tsutomu Sasao, Shinobu
   Nagayama, "On the distribution of sensitivities of symmetric Boolean functions",
   arXiv:2306.14401, https://arxiv.org/abs/2306.14401. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14401.Defs

/-!
# Section 3: Relation Between Sensitivity and Composition of Symmetric Boolean Functions

This module formalizes Section 3 of Butler, Sasao, and Nagayama (`arXiv:2306.14401`,
`TOC_Submitted.tex:108-177`) as well as the range bounds recalled in Section 1 (`lines 79-80`) and
Section 4 (`lines 183-184`):

* **Sensitivity range and Turán's bound (`TOC_Submitted.tex:79-80, 183-184`)**:
  `sensitivity_le_vars` ($s(f) \le n$) and `turan_sensitivity_lower_bound`
  ($\lceil (n + 1) / 2 \rceil \le s(f)$ for non-trivial symmetric Boolean functions).
* **Table 1 (`TOC_Submitted.tex:114-156`)**: complete verification of the 16 3-variable symmetric
  Boolean functions, their compact truth tables, run-length compositions of $4$, and
  sensitivities (`table1_rows_verified`, `card_symmetric_three`, `card_max_sensitivity_three`).
* **Theorem 3.1 (`TOC_Submitted.tex:160-175`)**: an $n$-variable symmetric Boolean function $f$ has
  sensitivity $s = n$ if and only if the smallest summand in the composition of $f$ is $1$
  (`theorem_3_1`, `theorem_3_1_neighbor`), together with non-degenerate witnesses at $n = 4$.
-/

public section

namespace Papers.arxiv_2306_14401

open Cslib Cslib.BitString PaperLib

/-! ### 1. Sensitivity Range Bounds (Sections 1 and 4) -/

/-- Every $n$-variable Boolean function has sensitivity at most $n$ (`TOC_Submitted.tex:79-80`). -/
theorem sensitivity_le_vars {n : ℕ} (f : Cslib.BooleanFunction n) :
    Cslib.BitString.sensitivity f ≤ n :=
  Cslib.BitString.sensitivity_le_card f

/-- **Turán's lower bound (`TOC_Submitted.tex:79-80, 183-184`, Turán 1984)**: every non-trivial
(nonconstant) $n$-variable symmetric Boolean function has sensitivity at least
$\lceil (n + 1) / 2 \rceil = (n + 2) / 2$. -/
theorem turan_sensitivity_lower_bound {n : ℕ} {f : Cslib.BooleanFunction n}
    (hf : f.IsSymmetric) (hnonconst : ∃ x y : Cslib.BitString n, f x ≠ f y) :
    (n + 2) / 2 ≤ Cslib.BitString.sensitivity f :=
  PaperLib.BooleanFunction.turan_sensitivity_ge_of_isSymmetric hf hnonconst

/-! ### 2. Table 1 (`TOC_Submitted.tex:114-156`): All 16 3-Variable Symmetric Boolean Functions -/

/-- Helper constructing a length-4 compact truth table `(b₀, b₁, b₂, b₃)` for $n = 3$. -/
@[expose]
def table3Vec (b₀ b₁ b₂ b₃ : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b₀
  | ⟨1, _⟩ => b₁
  | ⟨2, _⟩ => b₂
  | ⟨3, _⟩ => b₃

/-- There are $16$ symmetric $3$-variable Boolean functions (`TOC_Submitted.tex:152`). -/
theorem card_symmetric_three :
    Nat.card {f : Cslib.BooleanFunction 3 | f.IsSymmetric} = 16 := by
  simpa using PaperLib.BooleanFunction.card_isSymmetric 3

private lemma compositionOf_ofCompactTruthTable_blocks_eq {n : ℕ} (w : Fin (n + 1) → Bool)
    (c : Composition (n + 1))
    (hb : (PaperLib.Enumerative.runCompositionAsSet w).boundaries = c.boundaries) :
    (compositionOf (ofCompactTruthTable w)).blocks = c.blocks := by
  have heq : compositionOf (ofCompactTruthTable w) = c := by
    change PaperLib.Enumerative.runComposition
      (PaperLib.BooleanFunction.compactTruthTable
        (PaperLib.BooleanFunction.ofCompactTruthTable w)) = c
    rw [PaperLib.BooleanFunction.compactTruthTable_ofCompactTruthTable,
      PaperLib.Enumerative.runComposition_eq_iff_boundaries]
    exact hb
  exact congrArg Composition.blocks heq

/-- Complete verification of all 16 rows of **Table 1 (`TOC_Submitted.tex:126-141`)**: each
compact truth table `(b₀, b₁, b₂, b₃)` determines a symmetric 3-variable Boolean function whose
run-length composition of `4` and sensitivity match Table 1. -/
theorem table1_rows_verified :
    let row (b₀ b₁ b₂ b₃ : Bool) (parts : List ℕ) (s : ℕ) : Prop :=
      let f := ofCompactTruthTable (table3Vec b₀ b₁ b₂ b₃)
      (compositionOf f).blocks = parts ∧ Cslib.BitString.sensitivity f = s
    row true  true  true  true  [4]          0 ∧
    row true  true  true  false [3, 1]       3 ∧
    row true  true  false true  [2, 1, 1]    3 ∧
    row true  true  false false [2, 2]       2 ∧
    row true  false true  true  [1, 1, 2]    3 ∧
    row true  false true  false [1, 1, 1, 1] 3 ∧
    row true  false false true  [1, 2, 1]    3 ∧
    row true  false false false [1, 3]       3 ∧
    row false true  true  true  [1, 3]       3 ∧
    row false true  true  false [1, 2, 1]    3 ∧
    row false true  false true  [1, 1, 1, 1] 3 ∧
    row false true  false false [1, 1, 2]    3 ∧
    row false false true  true  [2, 2]       2 ∧
    row false false true  false [2, 1, 1]    3 ∧
    row false false false true  [3, 1]       3 ∧
    row false false false false [4]          0 := by
  dsimp only
  refine ⟨⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[4], by decide, by decide⟩ (by decide),
    by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[3, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[2, 1, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[2, 2], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 1, 2], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 1, 1, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 2, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 3], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 3], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 2, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 1, 1, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[1, 1, 2], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[2, 2], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[2, 1, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[3, 1], by decide, by decide⟩ (by decide),
      by decide⟩,
    ⟨compositionOf_ofCompactTruthTable_blocks_eq _ ⟨[4], by decide, by decide⟩ (by decide),
      by decide⟩⟩

/-- Exactly $12$ of the $16$ symmetric $3$-variable Boolean functions in Table 1 have maximum
sensitivity $3$ (`TOC_Submitted.tex:156`). -/
theorem card_max_sensitivity_three :
    Nat.card {f : Cslib.BooleanFunction 3 |
      f.IsSymmetric ∧ Cslib.BitString.sensitivity f = 3} = 12 := by
  rw [PaperLib.BooleanFunction.card_isSymmetric_and_sensitivity_eq 3]
  decide

/-! ### 3. Theorem 3.1 (`TOC_Submitted.tex:160-163`) -/

/-- **Theorem 3.1 (`TOC_Submitted.tex:160-163`)**: an $n$-variable symmetric Boolean function $f$
has maximum sensitivity $s(f) = n$ if and only if the smallest summand in the composition of $f$
equals $1$. -/
theorem theorem_3_1 {n : ℕ} {f : Cslib.BooleanFunction n} (hf : f.IsSymmetric) :
    Cslib.BitString.sensitivity f = n ↔ minSummand (compositionOf f) = 1 :=
  PaperLib.BooleanFunction.sensitivity_eq_iff_minPart_symmComposition_eq_one hf

/-- **Theorem 3.1 (neighbor and permutation-symmetry formulation)**: phrasing Theorem 3.1 directly
in terms of Section 2's `IsPermSymmetric` and `neighborSensitivity`. -/
theorem theorem_3_1_neighbor {n : ℕ} {f : Cslib.BooleanFunction n} (hf : IsPermSymmetric f) :
    neighborSensitivity f = n ↔ minSummand (compositionOf f) = 1 := by
  rw [neighborSensitivity_eq_sensitivity]
  exact theorem_3_1 (isSymmetric_iff_isPermSymmetric.mpr hf)

/-- Non-degenerate witness for Theorem 3.1 at $n = 4$: both the positive case ($s(f) = 4$ with
minimum summand $1$) and the negative case (nonconstant $f$ with $s(f) < 4$ and minimum summand $>
1$)
are inhabited on $4$-variable symmetric Boolean functions. -/
theorem theorem_3_1_nonvacuous_four :
    (∃ f : Cslib.BooleanFunction 4,
      f.IsSymmetric ∧ (∃ x y, f x ≠ f y) ∧
      Cslib.BitString.sensitivity f = 4 ∧ minSummand (compositionOf f) = 1) ∧
    (∃ g : Cslib.BooleanFunction 4,
      g.IsSymmetric ∧ (∃ x y, g x ≠ g y) ∧
      Cslib.BitString.sensitivity g < 4 ∧ 1 < minSummand (compositionOf g)) := by
  constructor
  · let w₁ : Fin 5 → Bool := fun k ↦ decide ((k : ℕ) = 2)
    let f := ofCompactTruthTable w₁
    have hf : f.IsSymmetric := PaperLib.BooleanFunction.isSymmetric_ofCompactTruthTable w₁
    have hs : Cslib.BitString.sensitivity f = 4 := by decide
    refine ⟨f, hf, ⟨fun _ ↦ false, PaperLib.BooleanFunction.canonicalOfWeight 4 2, by decide⟩,
      hs, (theorem_3_1 hf).mp hs⟩
  · let w₂ : Fin 5 → Bool := fun k ↦ decide (2 ≤ (k : ℕ))
    let g := ofCompactTruthTable w₂
    have hg : g.IsSymmetric := PaperLib.BooleanFunction.isSymmetric_ofCompactTruthTable w₂
    have hs : Cslib.BitString.sensitivity g = 3 := by decide
    have hge : 1 ≤ minSummand (compositionOf g) :=
      PaperLib.Enumerative.Composition.one_le_minPart (compositionOf g)
    have hne1 : minSummand (compositionOf g) ≠ 1 := by
      intro h1
      have h4 := (theorem_3_1 hg).mpr h1
      omega
    refine ⟨g, hg, ⟨fun _ ↦ false, fun _ ↦ true, by decide⟩, by omega, by omega⟩

attribute [nolint defsWithUnderscore] table3Vec

end Papers.arxiv_2306_14401
