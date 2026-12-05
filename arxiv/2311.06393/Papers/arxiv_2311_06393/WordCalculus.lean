module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Saha and K. V. Krishna,
   "A Branch Group in a Class of Non-Contracting Weakly Regular Branch Groups",
   arXiv:2311.06393 (v1), https://arxiv.org/abs/2311.06393v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06393.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wreath-Recursion Word Calculus, Exponent Sums, and Even-Degree Counterexample

This module develops symbolic signed and positive word evaluations (`sahaSignedEval`,
`sahaPosEval`), first-level permutations and symbolic section words (`sahaSectionWord`,
`sahaPosSectionWord`, `sahaConcatSections`), section-length doubling, exponent-sum recurrences and
odd-$d$ inversion formulas (`signedExpSum`, `signedTotalExpSum`), and the $G_4$ relator
`evenRelatorWord4`.

## Main declarations

- `sahaLiteralEval`, `sahaSignedEval`, `sahaWordPerm`, `sahaLiteralSection`, `sahaSectionWord`,
  `sahaConcatSections`, `sahaPosEval`, `sahaPosWordPerm`, `sahaPosSectionWord`
- `sum_length_sahaSectionWord`, `sum_length_sahaPosSectionWord`,
  `length_sahaConcatSections_eq_two_mul`
- `literalExp`, `signedExpSum`, `signedTotalExpSum`, `sum_signedExpSum_sahaSectionWord`,
  `sum_signedTotalExpSum_sahaSectionWord`, `two_mul_signedExpSum_eq_of_odd`,
  `signedExpSum_eq_of_odd`, `signedExpSum_eq_zero_of_odd`, `evenRelatorWord4`

## Source correspondence

- `main.tex` (`arXiv:2311.06393v1`), Section 3:
  - Remark : `sum_length_sahaPosSectionWord`,
    `sum_length_sahaSectionWord`, `length_sahaConcatSections_eq_two_mul`.
  - Remark : `sum_signedTotalExpSum_sahaSectionWord`,
    `sum_signedExpSum_sahaSectionWord`, `two_mul_signedExpSum_eq_of_odd`,
    `signedExpSum_eq_of_odd`, `signedExpSum_eq_zero_of_odd`.
  - Remark  and Remark 4.2: `evenRelatorWord4`,
    `sahaSignedEval_evenRelatorWord4`, `signedExpSum_sahaSectionWord_evenRelatorWord4`,
    `signedExpSum_evenRelatorWord4_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_06393

open TreeAut

section WordCalculus

/-- Evaluation of a signed generator literal `(i, b) : Fin d × Bool` in `TreeAut (Fin d)`, sending
`(i, true)` to `sahaGen d i` and `(i, false)` to `(sahaGen d i)⁻¹`. -/
def sahaLiteralEval {d : ℕ} (p : Fin d × Bool) : TreeAut (Fin d) :=
  cond p.2 (sahaGen d p.1) (sahaGen d p.1)⁻¹

/-- Definitional unfolding of `sahaLiteralEval`. -/
theorem sahaLiteralEval_def {d : ℕ} (p : Fin d × Bool) :
    sahaLiteralEval p = cond p.2 (sahaGen d p.1) (sahaGen d p.1)⁻¹ := rfl

@[simp, grind =]
theorem sahaLiteralEval_true {d : ℕ} (i : Fin d) : sahaLiteralEval (i, true) = sahaGen d i := rfl

@[simp, grind =]
theorem sahaLiteralEval_false {d : ℕ} (i : Fin d) :
    sahaLiteralEval (i, false) = (sahaGen d i)⁻¹ := rfl

@[simp, grind =]
theorem firstLevelPerm_sahaLiteralEval {d : ℕ} (p : Fin d × Bool) :
    (sahaLiteralEval p).firstLevelPerm = Equiv.swap p.1 (cycSucc p.1) := by
  rcases p with ⟨i, _ | _⟩ <;> simp

/-- Evaluation of a signed word `w : List (Fin d × Bool)` over $\tilde{A}$ in `TreeAut (Fin d)`. -/
def sahaSignedEval {d : ℕ} (w : List (Fin d × Bool)) : TreeAut (Fin d) :=
  (w.map sahaLiteralEval).prod

/-- Definitional unfolding of `sahaSignedEval`. -/
theorem sahaSignedEval_def {d : ℕ} (w : List (Fin d × Bool)) :
    sahaSignedEval w = (w.map sahaLiteralEval).prod := rfl

@[simp, grind =]
theorem sahaSignedEval_nil {d : ℕ} : sahaSignedEval ([] : List (Fin d × Bool)) = 1 := rfl

@[simp, grind =]
theorem sahaSignedEval_cons {d : ℕ} (p : Fin d × Bool) (w : List (Fin d × Bool)) :
    sahaSignedEval (p :: w) = sahaLiteralEval p * sahaSignedEval w := by
  rw [sahaSignedEval_def, List.map_cons, List.prod_cons, ← sahaSignedEval_def]

@[grind =]
theorem sahaSignedEval_singleton {d : ℕ} (p : Fin d × Bool) :
    sahaSignedEval [p] = sahaLiteralEval p := by
  simp

@[simp, grind =]
theorem sahaSignedEval_append {d : ℕ} (w₁ w₂ : List (Fin d × Bool)) :
    sahaSignedEval (w₁ ++ w₂) = sahaSignedEval w₁ * sahaSignedEval w₂ := by
  rw [sahaSignedEval_def, List.map_append, List.prod_append, ← sahaSignedEval_def,
    ← sahaSignedEval_def]

/-- `sahaSignedEval` coincides with `FreeGroup.lift (sahaGen d)` on `FreeGroup.mk w`. -/
theorem sahaSignedEval_eq_freeGroupLift {d : ℕ} (w : List (Fin d × Bool)) :
    sahaSignedEval w = FreeGroup.lift (sahaGen d) (FreeGroup.mk w) := rfl

@[simp, grind =]
theorem sahaSignedEval_invRev {d : ℕ} (w : List (Fin d × Bool)) :
    sahaSignedEval (FreeGroup.invRev w) = (sahaSignedEval w)⁻¹ := by
  rw [sahaSignedEval_eq_freeGroupLift, ← FreeGroup.inv_mk, map_inv,
    ← sahaSignedEval_eq_freeGroupLift]

/-- Every signed word over `Fin d` evaluates to an element of `sahaGroup d`. -/
theorem sahaSignedEval_mem_sahaGroup {d : ℕ} (w : List (Fin d × Bool)) :
    sahaSignedEval w ∈ sahaGroup d := by
  rw [sahaSignedEval_eq_freeGroupLift, sahaGroup_def, sahaGenSet_def,
    ← FreeGroup.range_lift_eq_closure]
  exact ⟨FreeGroup.mk w, rfl⟩

/-- An automorphism `g : TreeAut (Fin d)` belongs to `sahaGroup d` if and only if it is the
evaluation of some signed word `w : List (Fin d × Bool)`. -/
theorem mem_sahaGroup_iff_exists_sahaSignedEval {d : ℕ} {g : TreeAut (Fin d)} :
    g ∈ sahaGroup d ↔ ∃ w : List (Fin d × Bool), sahaSignedEval w = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ sahaSignedEval_mem_sahaGroup w⟩
  rw [sahaGroup_def, sahaGenSet_def, ← FreeGroup.range_lift_eq_closure] at hg
  obtain ⟨x, rfl⟩ := hg
  obtain ⟨w, rfl⟩ := Quot.exists_rep x
  exact ⟨w, rfl⟩

/-- Symbolic first-level permutation induced by a signed word `w : List (Fin d × Bool)`. -/
def sahaWordPerm {d : ℕ} : List (Fin d × Bool) → Equiv.Perm (Fin d)
  | [] => 1
  | p :: w => Equiv.swap p.1 (cycSucc p.1) * sahaWordPerm w

@[simp, grind =]
theorem sahaWordPerm_nil {d : ℕ} : sahaWordPerm ([] : List (Fin d × Bool)) = 1 := rfl

@[simp, grind =]
theorem sahaWordPerm_cons {d : ℕ} (p : Fin d × Bool) (w : List (Fin d × Bool)) :
    sahaWordPerm (p :: w) = Equiv.swap p.1 (cycSucc p.1) * sahaWordPerm w := rfl

@[simp, grind =]
theorem sahaWordPerm_append {d : ℕ} (w₁ w₂ : List (Fin d × Bool)) :
    sahaWordPerm (w₁ ++ w₂) = sahaWordPerm w₁ * sahaWordPerm w₂ := by
  induction w₁ with
  | nil => simp
  | cons p w₁ ih => rw [List.cons_append, sahaWordPerm_cons, ih, sahaWordPerm_cons, mul_assoc]

@[simp, grind =]
theorem firstLevelPerm_sahaSignedEval {d : ℕ} (w : List (Fin d × Bool)) :
    (sahaSignedEval w).firstLevelPerm = sahaWordPerm w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [sahaSignedEval_cons, firstLevelPerm_mul, firstLevelPerm_sahaLiteralEval, ih,
      sahaWordPerm_cons]

/-- Symbolic single-letter section of a signed literal `p : Fin d × Bool` at `x : Fin d`. -/
def sahaLiteralSection {d : ℕ} (p : Fin d × Bool) (x : Fin d) : List (Fin d × Bool) :=
  if p.2 then
    if x = p.1 then [(p.1, true)] else if x = cycSucc p.1 then [(cycSucc p.1, true)] else []
  else
    if x = p.1 then [(cycSucc p.1, false)] else if x = cycSucc p.1 then [(p.1, false)] else []

/-- Definitional unfolding of `sahaLiteralSection`. -/
theorem sahaLiteralSection_def {d : ℕ} (p : Fin d × Bool) (x : Fin d) :
    sahaLiteralSection p x =
      if p.2 then
        if x = p.1 then [(p.1, true)] else if x = cycSucc p.1 then [(cycSucc p.1, true)] else []
      else
        if x = p.1 then [(cycSucc p.1, false)]
        else if x = cycSucc p.1 then [(p.1, false)] else [] := rfl

@[simp, grind =]
theorem sahaSignedEval_sahaLiteralSection {d : ℕ} (p : Fin d × Bool) (x : Fin d) :
    sahaSignedEval (sahaLiteralSection p x) = (sahaLiteralEval p).restrictLetter x := by
  rcases p with ⟨i, _ | _⟩
  · rw [sahaLiteralSection_def, sahaLiteralEval_false, restrictLetter_sahaGen_inv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp
  · rw [sahaLiteralSection_def, sahaLiteralEval_true, restrictLetter_sahaGen]
    simp only [↓reduceIte]
    split_ifs <;> simp

/-- Every single-letter section of a signed literal has word length at most $1$. -/
theorem length_sahaLiteralSection_le_one {d : ℕ} (p : Fin d × Bool) (x : Fin d) :
    (sahaLiteralSection p x).length ≤ 1 := by
  rw [sahaLiteralSection_def]
  split_ifs <;> simp

/-- Symbolic section word $w|_x$ of a signed word `w : List (Fin d × Bool)` at letter `x : Fin d`.
-/
def sahaSectionWord {d : ℕ} : List (Fin d × Bool) → Fin d → List (Fin d × Bool)
  | [], _ => []
  | p :: w, x => sahaLiteralSection p (sahaWordPerm w x) ++ sahaSectionWord w x

@[simp, grind =]
theorem sahaSectionWord_nil {d : ℕ} (x : Fin d) :
    sahaSectionWord ([] : List (Fin d × Bool)) x = [] := rfl

@[simp, grind =]
theorem sahaSectionWord_cons {d : ℕ} (p : Fin d × Bool) (w : List (Fin d × Bool)) (x : Fin d) :
    sahaSectionWord (p :: w) x =
      sahaLiteralSection p (sahaWordPerm w x) ++ sahaSectionWord w x := rfl

/-- Cocycle decomposition of `sahaSectionWord` over word concatenation `w₁ ++ w₂`. -/
theorem sahaSectionWord_append {d : ℕ} (w₁ w₂ : List (Fin d × Bool)) (x : Fin d) :
    sahaSectionWord (w₁ ++ w₂) x =
      sahaSectionWord w₁ (sahaWordPerm w₂ x) ++ sahaSectionWord w₂ x := by
  induction w₁ with
  | nil => simp
  | cons p w₁ ih =>
    rw [List.cons_append, sahaSectionWord_cons, sahaWordPerm_append, Equiv.Perm.mul_apply, ih,
      sahaSectionWord_cons, List.append_assoc]

@[simp, grind =]
theorem sahaSignedEval_sahaSectionWord {d : ℕ} (w : List (Fin d × Bool)) (x : Fin d) :
    sahaSignedEval (sahaSectionWord w x) = (sahaSignedEval w).restrictLetter x := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [sahaSectionWord_cons, sahaSignedEval_append, sahaSignedEval_sahaLiteralSection, ih,
      sahaSignedEval_cons, restrictLetter_mul, firstLevelPerm_sahaSignedEval]

/-- Restricting `sahaSignedEval w` to letter `x` evaluates `sahaSectionWord w x`. -/
theorem restrictLetter_sahaSignedEval {d : ℕ} (w : List (Fin d × Bool)) (x : Fin d) :
    (sahaSignedEval w).restrictLetter x = sahaSignedEval (sahaSectionWord w x) :=
  (sahaSignedEval_sahaSectionWord w x).symm

/-- Every symbolic section word `sahaSectionWord w x` has length at most `w.length`. -/
theorem length_sahaSectionWord_le {d : ℕ} (w : List (Fin d × Bool)) (x : Fin d) :
    (sahaSectionWord w x).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [sahaSectionWord_cons, List.length_append, List.length_cons]
    have h1 := length_sahaLiteralSection_le_one p (sahaWordPerm w x)
    have h2 := ih
    omega

/-- Concatenation $w_0 w_1 \cdots w_{d-1}$ of all first-level symbolic section words of `w`. -/
def sahaConcatSections {d : ℕ} (w : List (Fin d × Bool)) : List (Fin d × Bool) :=
  ((List.finRange d).map (sahaSectionWord w)).flatten

/-- Definitional unfolding of `sahaConcatSections`. -/
theorem sahaConcatSections_def {d : ℕ} (w : List (Fin d × Bool)) :
    sahaConcatSections w = ((List.finRange d).map (sahaSectionWord w)).flatten := rfl

/-- Length of `sahaConcatSections w` equals the sum of the lengths of `sahaSectionWord w x`. -/
theorem length_sahaConcatSections {d : ℕ} (w : List (Fin d × Bool)) :
    (sahaConcatSections w).length = ∑ x : Fin d, (sahaSectionWord w x).length := by
  rw [sahaConcatSections_def, List.length_flatten, List.map_map, Fin.sum_univ_def]
  rfl

/-- Evaluation of a positive word `w : List (Fin d)` over $A = \{a_0, \dots, a_{d-1}\}$ in
`TreeAut (Fin d)`. -/
def sahaPosEval {d : ℕ} (w : List (Fin d)) : TreeAut (Fin d) :=
  (w.map (sahaGen d)).prod

/-- Definitional unfolding of `sahaPosEval`. -/
theorem sahaPosEval_def {d : ℕ} (w : List (Fin d)) :
    sahaPosEval w = (w.map (sahaGen d)).prod := rfl

@[simp, grind =]
theorem sahaPosEval_nil {d : ℕ} : sahaPosEval ([] : List (Fin d)) = 1 := rfl

@[simp, grind =]
theorem sahaPosEval_cons {d : ℕ} (i : Fin d) (w : List (Fin d)) :
    sahaPosEval (i :: w) = sahaGen d i * sahaPosEval w := by
  rw [sahaPosEval_def, List.map_cons, List.prod_cons, ← sahaPosEval_def]

@[grind =]
theorem sahaPosEval_singleton {d : ℕ} (i : Fin d) : sahaPosEval [i] = sahaGen d i := by
  simp

@[simp, grind =]
theorem sahaPosEval_append {d : ℕ} (w₁ w₂ : List (Fin d)) :
    sahaPosEval (w₁ ++ w₂) = sahaPosEval w₁ * sahaPosEval w₂ := by
  rw [sahaPosEval_def, List.map_append, List.prod_append, ← sahaPosEval_def, ← sahaPosEval_def]

@[simp, grind =]
theorem sahaPosEval_replicate {d : ℕ} (n : ℕ) (i : Fin d) :
    sahaPosEval (List.replicate n i) = sahaGen d i ^ n := by
  rw [sahaPosEval_def, List.map_replicate, List.prod_replicate]

@[simp, grind =]
theorem sahaSignedEval_map_true {d : ℕ} (w : List (Fin d)) :
    sahaSignedEval (w.map (·, true)) = sahaPosEval w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, sahaSignedEval_cons, sahaLiteralEval_true, ih, sahaPosEval_cons]

/-- Every positive word over `Fin d` evaluates to an element of `sahaGroup d`. -/
theorem sahaPosEval_mem_sahaGroup {d : ℕ} (w : List (Fin d)) :
    sahaPosEval w ∈ sahaGroup d := by
  rw [← sahaSignedEval_map_true]
  exact sahaSignedEval_mem_sahaGroup _

/-- Symbolic first-level permutation induced by a positive word `w : List (Fin d)`. -/
def sahaPosWordPerm {d : ℕ} (w : List (Fin d)) : Equiv.Perm (Fin d) :=
  sahaWordPerm (w.map (·, true))

/-- Definitional unfolding of `sahaPosWordPerm`. -/
theorem sahaPosWordPerm_def {d : ℕ} (w : List (Fin d)) :
    sahaPosWordPerm w = sahaWordPerm (w.map (·, true)) := rfl

@[simp, grind =]
theorem sahaPosWordPerm_nil {d : ℕ} : sahaPosWordPerm ([] : List (Fin d)) = 1 := rfl

@[simp, grind =]
theorem sahaPosWordPerm_cons {d : ℕ} (i : Fin d) (w : List (Fin d)) :
    sahaPosWordPerm (i :: w) = Equiv.swap i (cycSucc i) * sahaPosWordPerm w := rfl

@[simp, grind =]
theorem sahaPosWordPerm_append {d : ℕ} (w₁ w₂ : List (Fin d)) :
    sahaPosWordPerm (w₁ ++ w₂) = sahaPosWordPerm w₁ * sahaPosWordPerm w₂ := by
  rw [sahaPosWordPerm_def, List.map_append, sahaWordPerm_append, ← sahaPosWordPerm_def,
    ← sahaPosWordPerm_def]

@[simp, grind =]
theorem firstLevelPerm_sahaPosEval {d : ℕ} (w : List (Fin d)) :
    (sahaPosEval w).firstLevelPerm = sahaPosWordPerm w := by
  rw [← sahaSignedEval_map_true, firstLevelPerm_sahaSignedEval, sahaPosWordPerm_def]

/-- Symbolic positive section word of `w : List (Fin d)` at `x : Fin d`. -/
def sahaPosSectionWord {d : ℕ} : List (Fin d) → Fin d → List (Fin d)
  | [], _ => []
  | i :: w, x =>
    (if sahaPosWordPerm w x = i then [i]
     else if sahaPosWordPerm w x = cycSucc i then [cycSucc i] else []) ++ sahaPosSectionWord w x

@[simp, grind =]
theorem sahaPosSectionWord_nil {d : ℕ} (x : Fin d) :
    sahaPosSectionWord ([] : List (Fin d)) x = [] := rfl

@[simp, grind =]
theorem sahaPosSectionWord_cons {d : ℕ} (i : Fin d) (w : List (Fin d)) (x : Fin d) :
    sahaPosSectionWord (i :: w) x =
      (if sahaPosWordPerm w x = i then [i]
       else if sahaPosWordPerm w x = cycSucc i then [cycSucc i] else []) ++
        sahaPosSectionWord w x := rfl

/-- Cocycle decomposition of `sahaPosSectionWord` over positive word concatenation `w₁ ++ w₂`. -/
theorem sahaPosSectionWord_append {d : ℕ} (w₁ w₂ : List (Fin d)) (x : Fin d) :
    sahaPosSectionWord (w₁ ++ w₂) x =
      sahaPosSectionWord w₁ (sahaPosWordPerm w₂ x) ++ sahaPosSectionWord w₂ x := by
  induction w₁ with
  | nil => simp
  | cons i w₁ ih =>
    rw [List.cons_append, sahaPosSectionWord_cons, sahaPosWordPerm_append, Equiv.Perm.mul_apply, ih,
      sahaPosSectionWord_cons, List.append_assoc]

@[simp, grind =]
theorem map_true_sahaPosSectionWord {d : ℕ} (w : List (Fin d)) (x : Fin d) :
    (sahaPosSectionWord w x).map (·, true) = sahaSectionWord (w.map (·, true)) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [sahaPosSectionWord_cons, List.map_append, ih, List.map_cons, sahaSectionWord_cons,
      ← sahaPosWordPerm_def, sahaLiteralSection_def]
    simp only [↓reduceIte]
    split_ifs <;> rfl

@[simp, grind =]
theorem sahaPosEval_sahaPosSectionWord {d : ℕ} (w : List (Fin d)) (x : Fin d) :
    sahaPosEval (sahaPosSectionWord w x) = (sahaPosEval w).restrictLetter x := by
  rw [← sahaSignedEval_map_true, map_true_sahaPosSectionWord, sahaSignedEval_sahaSectionWord,
    sahaSignedEval_map_true]

/-- Restricting `sahaPosEval w` to letter `x` evaluates `sahaPosSectionWord w x`. -/
theorem restrictLetter_sahaPosEval {d : ℕ} (w : List (Fin d)) (x : Fin d) :
    (sahaPosEval w).restrictLetter x = sahaPosEval (sahaPosSectionWord w x) :=
  (sahaPosEval_sahaPosSectionWord w x).symm

/-- Every positive section word `sahaPosSectionWord w x` has length at most `w.length`. -/
theorem length_sahaPosSectionWord_le {d : ℕ} (w : List (Fin d)) (x : Fin d) :
    (sahaPosSectionWord w x).length ≤ w.length := by
  have h := length_sahaSectionWord_le (w.map (·, true)) x
  rwa [← map_true_sahaPosSectionWord, List.length_map, List.length_map] at h

private theorem sum_length_sahaLiteralSection {d : ℕ} (hd : 2 ≤ d) (p : Fin d × Bool) :
    ∑ x : Fin d, (sahaLiteralSection p x).length = 2 := by
  have hne : cycSucc p.1 ≠ p.1 := cycSucc_ne_self hd p.1
  have hlen : ∀ x : Fin d, (sahaLiteralSection p x).length =
      (if x = p.1 then 1 else 0) + (if x = cycSucc p.1 then 1 else 0) := by
    intro x
    rcases p with ⟨i, _ | _⟩ <;> rw [sahaLiteralSection_def]
    · by_cases h1 : x = i
      · subst h1; simp [hne.symm]
      · by_cases h2 : x = cycSucc i
        · subst h2; simp [h1]
        · simp [h1, h2]
    · by_cases h1 : x = i
      · subst h1; simp [hne.symm]
      · by_cases h2 : x = cycSucc i
        · subst h2; simp [h1]
        · simp [h1, h2]
  simp only [hlen, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- For $d \ge 2$, the sum of the lengths of all $d$ symbolic section words of a signed word `w`
is `2 * w.length`. -/
theorem sum_length_sahaSectionWord {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool)) :
    ∑ x : Fin d, (sahaSectionWord w x).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [List.length_cons]
    have hstep :
        ∑ x : Fin d, (sahaSectionWord (p :: w) x).length =
          (∑ x : Fin d, (sahaLiteralSection p (sahaWordPerm w x)).length) +
            ∑ x : Fin d, (sahaSectionWord w x).length := by
      simp_rw [sahaSectionWord_cons, List.length_append, Finset.sum_add_distrib]
    rw [hstep, Equiv.sum_comp (sahaWordPerm w) (fun y ↦ (sahaLiteralSection p y).length),
      sum_length_sahaLiteralSection hd, ih]
    ring

/-- For $d \ge 2$, the concatenated symbolic section word $w_0 w_1 \cdots w_{d-1}$ of `w` has
length `2 * w.length`. -/
theorem length_sahaConcatSections_eq_two_mul {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool)) :
    (sahaConcatSections w).length = 2 * w.length := by
  rw [length_sahaConcatSections, sum_length_sahaSectionWord hd]

/-- For $d \ge 2$ and any positive word `w` over $A$, the sum of the lengths of its $d$ first-level
section words equals $2 |w|$. -/
theorem sum_length_sahaPosSectionWord {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d)) :
    ∑ x : Fin d, (sahaPosSectionWord w x).length = 2 * w.length := by
  have h := sum_length_sahaSectionWord hd (w.map (·, true))
  simp_rw [← map_true_sahaPosSectionWord, List.length_map] at h
  exact h

/-- Exponent contribution of a single signed literal `p : Fin d × Bool` to generator index `i`. -/
def literalExp {d : ℕ} (p : Fin d × Bool) (i : Fin d) : ℤ :=
  if p.1 = i then cond p.2 1 (-1) else 0

/-- Definitional unfolding of `literalExp`. -/
theorem literalExp_def {d : ℕ} (p : Fin d × Bool) (i : Fin d) :
    literalExp p i = if p.1 = i then cond p.2 1 (-1) else 0 := rfl

/-- Exponent sum $|w|_{a_i} \in \mathbb{Z}$ of generator `i` in a signed word `w`. -/
def signedExpSum {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) : ℤ :=
  (w.map fun p ↦ literalExp p i).sum

/-- Definitional unfolding of `signedExpSum`. -/
theorem signedExpSum_def {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum w i = (w.map fun p ↦ literalExp p i).sum := rfl

@[simp, grind =]
theorem signedExpSum_nil {d : ℕ} (i : Fin d) :
    signedExpSum ([] : List (Fin d × Bool)) i = 0 := rfl

@[simp, grind =]
theorem signedExpSum_cons {d : ℕ} (p : Fin d × Bool) (w : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum (p :: w) i = literalExp p i + signedExpSum w i := by
  rw [signedExpSum_def, List.map_cons, List.sum_cons, ← signedExpSum_def]

@[grind =]
theorem signedExpSum_singleton {d : ℕ} (p : Fin d × Bool) (i : Fin d) :
    signedExpSum [p] i = literalExp p i := by
  simp

@[simp, grind =]
theorem signedExpSum_append {d : ℕ} (w₁ w₂ : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum (w₁ ++ w₂) i = signedExpSum w₁ i + signedExpSum w₂ i := by
  rw [signedExpSum_def, List.map_append, List.sum_append, ← signedExpSum_def, ← signedExpSum_def]

@[simp, grind =]
theorem signedExpSum_invRev {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum (FreeGroup.invRev w) i = -signedExpSum w i := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rw [FreeGroup.invRev_cons, signedExpSum_append, ih, signedExpSum_cons]
    rcases p with ⟨j, _ | _⟩
    · simp only [FreeGroup.invRev, List.map_cons, Bool.not_false, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, signedExpSum_singleton, literalExp_def, Bool.cond_true,
        Bool.cond_false]
      split_ifs <;> ring
    · simp only [FreeGroup.invRev, List.map_cons, Bool.not_true, List.map_nil, List.reverse_cons,
        List.reverse_nil, List.nil_append, signedExpSum_singleton, literalExp_def, Bool.cond_true,
        Bool.cond_false]
      split_ifs <;> ring

/-- Exponent sum of `sahaConcatSections w` at `i` equals the sum of `signedExpSum` across all $d$
sections. -/
theorem signedExpSum_sahaConcatSections {d : ℕ} (w : List (Fin d × Bool)) (i : Fin d) :
    signedExpSum (sahaConcatSections w) i = ∑ x : Fin d, signedExpSum (sahaSectionWord w x) i := by
  have hflat : ∀ L : List (List (Fin d × Bool)),
      signedExpSum L.flatten i = (L.map fun u ↦ signedExpSum u i).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons u L ih => rw [List.flatten_cons, signedExpSum_append, ih, List.map_cons, List.sum_cons]
  rw [sahaConcatSections_def, hflat, List.map_map, Fin.sum_univ_def]
  rfl

/-- Total exponent sum $|w|_A = \sum_{i \in \mathrm{Fin}\,d} |w|_{a_i} \in \mathbb{Z}$ of a signed
word `w`. -/
def signedTotalExpSum {d : ℕ} (w : List (Fin d × Bool)) : ℤ :=
  ∑ i : Fin d, signedExpSum w i

/-- Definitional unfolding of `signedTotalExpSum`. -/
theorem signedTotalExpSum_def {d : ℕ} (w : List (Fin d × Bool)) :
    signedTotalExpSum w = ∑ i : Fin d, signedExpSum w i := rfl

@[simp, grind =]
theorem signedTotalExpSum_nil {d : ℕ} :
    signedTotalExpSum ([] : List (Fin d × Bool)) = 0 := by
  simp [signedTotalExpSum_def]

@[simp, grind =]
theorem signedTotalExpSum_cons {d : ℕ} (p : Fin d × Bool) (w : List (Fin d × Bool)) :
    signedTotalExpSum (p :: w) = cond p.2 1 (-1) + signedTotalExpSum w := by
  simp only [signedTotalExpSum_def, signedExpSum_cons, Finset.sum_add_distrib, literalExp_def,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp, grind =]
theorem signedTotalExpSum_append {d : ℕ} (w₁ w₂ : List (Fin d × Bool)) :
    signedTotalExpSum (w₁ ++ w₂) = signedTotalExpSum w₁ + signedTotalExpSum w₂ := by
  simp_rw [signedTotalExpSum_def, signedExpSum_append, Finset.sum_add_distrib]

@[simp, grind =]
theorem signedTotalExpSum_invRev {d : ℕ} (w : List (Fin d × Bool)) :
    signedTotalExpSum (FreeGroup.invRev w) = -signedTotalExpSum w := by
  simp_rw [signedTotalExpSum_def, signedExpSum_invRev, Finset.sum_neg_distrib]

/-- Total exponent sum of `sahaConcatSections w` equals the sum of `signedTotalExpSum` across all
$d$ sections. -/
theorem signedTotalExpSum_sahaConcatSections {d : ℕ} (w : List (Fin d × Bool)) :
    signedTotalExpSum (sahaConcatSections w) =
      ∑ x : Fin d, signedTotalExpSum (sahaSectionWord w x) := by
  simp_rw [signedTotalExpSum_def, signedExpSum_sahaConcatSections]
  exact Finset.sum_comm

private theorem sum_signedExpSum_sahaLiteralSection {d : ℕ} (hd : 2 ≤ d) (p : Fin d × Bool)
    (i : Fin d) :
    ∑ x : Fin d, signedExpSum (sahaLiteralSection p x) i =
      literalExp p i + literalExp p (cycPred i) := by
  have hne : cycSucc p.1 ≠ p.1 := cycSucc_ne_self hd p.1
  rcases p with ⟨j, _ | _⟩
  · have hterm : ∀ x : Fin d, signedExpSum (sahaLiteralSection (j, false) x) i =
        (if x = j then if cycSucc j = i then -1 else 0 else 0) +
          (if x = cycSucc j then if j = i then -1 else 0 else 0) := by
      intro x
      rw [sahaLiteralSection_def]
      by_cases h1 : x = j
      · subst h1; simp [hne.symm, literalExp_def]
      · by_cases h2 : x = cycSucc j
        · subst h2; simp [h1, literalExp_def]
        · simp [h1, h2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      cycSucc_eq_iff_eq_cycPred, literalExp_def, Bool.cond_false]
    exact add_comm _ _
  · have hterm : ∀ x : Fin d, signedExpSum (sahaLiteralSection (j, true) x) i =
        (if x = j then if j = i then 1 else 0 else 0) +
          (if x = cycSucc j then if cycSucc j = i then 1 else 0 else 0) := by
      intro x
      rw [sahaLiteralSection_def]
      by_cases h1 : x = j
      · subst h1; simp [hne.symm, literalExp_def]
      · by_cases h2 : x = cycSucc j
        · subst h2; simp [h1, literalExp_def]
        · simp [h1, h2]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      cycSucc_eq_iff_eq_cycPred, literalExp_def, Bool.cond_true]

/-- For $d \ge 2$ and any signed word `w` over $\tilde{A}$, the sum of the $a_i$-exponent sums
across all $d$ first-level sections equals $|w|_{a_i} + |w|_{a_{\mathrm{cycPred}(i)}}$. -/
theorem sum_signedExpSum_sahaSectionWord {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool))
    (i : Fin d) :
    ∑ x : Fin d, signedExpSum (sahaSectionWord w x) i =
      signedExpSum w i + signedExpSum w (cycPred i) := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hstep :
        ∑ x : Fin d, signedExpSum (sahaSectionWord (p :: w) x) i =
          (∑ x : Fin d, signedExpSum (sahaLiteralSection p (sahaWordPerm w x)) i) +
            ∑ x : Fin d, signedExpSum (sahaSectionWord w x) i := by
      simp_rw [sahaSectionWord_cons, signedExpSum_append, Finset.sum_add_distrib]
    rw [hstep, Equiv.sum_comp (sahaWordPerm w) (fun y ↦ signedExpSum (sahaLiteralSection p y) i),
      sum_signedExpSum_sahaLiteralSection hd, ih, signedExpSum_cons, signedExpSum_cons]
    ring

/-- Concatenated-section form of the exponent-sum recurrence
$|w_1 \cdots w_d|_{a_i} = |w|_{a_i} + |w|_{a_{\mathrm{cycPred}(i)}}$ for $d \ge 2$. -/
theorem signedExpSum_sahaConcatSections_eq {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool))
    (i : Fin d) :
    signedExpSum (sahaConcatSections w) i =
      signedExpSum w i + signedExpSum w (cycPred i) := by
  rw [signedExpSum_sahaConcatSections, sum_signedExpSum_sahaSectionWord hd]

/-- For $d \ge 2$ and any signed word `w` over $\tilde{A}$, the total exponent sum across all $d$
first-level sections satisfies $\sum_x |w|_x|_A = 2 |w|_A$. -/
theorem sum_signedTotalExpSum_sahaSectionWord {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool)) :
    ∑ x : Fin d, signedTotalExpSum (sahaSectionWord w x) = 2 * signedTotalExpSum w := by
  rw [← signedTotalExpSum_sahaConcatSections, signedTotalExpSum_def]
  simp_rw [signedExpSum_sahaConcatSections_eq hd, Finset.sum_add_distrib,
    ← cycShiftEquiv_symm_apply, Equiv.sum_comp (cycShiftEquiv d).symm, ← signedTotalExpSum_def]
  ring

/-- Concatenated-section form of $|w_1 \cdots w_d|_A = 2 |w|_A$ for $d \ge 2$. -/
theorem signedTotalExpSum_sahaConcatSections_eq {d : ℕ} (hd : 2 ≤ d) (w : List (Fin d × Bool)) :
    signedTotalExpSum (sahaConcatSections w) = 2 * signedTotalExpSum w := by
  rw [signedTotalExpSum_sahaConcatSections, sum_signedTotalExpSum_sahaSectionWord hd]

private theorem sum_univ_eq_sum_range_cycShiftEquiv {d : ℕ} (f : Fin d → ℤ) (i : Fin d) :
    ∑ j : Fin d, f j = ∑ r ∈ Finset.range d, f ((cycShiftEquiv d ^ r) i) := by
  let eFun : Fin d → Fin d := fun r ↦ (cycShiftEquiv d ^ r.1) i
  have hinj : Function.Injective eFun := by
    intro r₁ r₂ h
    have hval := congrArg Fin.val h
    simp only [eFun, val_cycShiftEquiv_pow] at hval
    have hmod : i.1 + r₁.1 ≡ i.1 + r₂.1 [MOD d] := hval
    have hmod' : r₁.1 ≡ r₂.1 [MOD d] := Nat.ModEq.add_left_cancel' i.1 hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] at hmod'
    exact Fin.ext hmod'
  let e : Fin d ≃ Fin d := Equiv.ofBijective eFun (Finite.injective_iff_bijective.mp hinj)
  rw [← Equiv.sum_comp e, ← Fin.sum_univ_eq_sum_range (fun r ↦ f ((cycShiftEquiv d ^ r) i)) d]
  rfl

private theorem sum_range_odd_pairs (m : ℕ) (F : ℕ → ℤ) :
    ∑ r ∈ Finset.range (2 * m + 1), F r =
      F 0 + ∑ k ∈ Finset.Icc 1 m, (F (2 * k - 1) + F (2 * k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrange : 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 := by omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hicc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hicc, Finset.sum_insert hnotmem, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    ring

/-- Integer form of the odd-$d$ exponent-sum inversion formula: for odd $d \ge 2$ and
$t_j = \sum_x |w|_x|_{a_j}$,
$2 |w|_{a_i} = \sum_{j} t_j - 2 \sum_{k=1}^{(d-1)/2} t_{\sigma^{2k}(i)}$. -/
theorem two_mul_signedExpSum_eq_of_odd {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) (i : Fin d) :
    2 * signedExpSum w i =
      (∑ j : Fin d, signedExpSum (sahaConcatSections w) j) -
        2 * ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
          signedExpSum (sahaConcatSections w) ((cycShiftEquiv d ^ (2 * k)) i) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hm_eq, ← signedTotalExpSum_def, signedTotalExpSum_sahaConcatSections_eq hd,
    signedTotalExpSum_def, sum_univ_eq_sum_range_cycShiftEquiv (signedExpSum w) i,
    sum_range_odd_pairs m (fun r ↦ signedExpSum w ((cycShiftEquiv (2 * m + 1) ^ r) i))]
  have hpair : ∀ k ∈ Finset.Icc 1 m,
      signedExpSum (sahaConcatSections w) ((cycShiftEquiv (2 * m + 1) ^ (2 * k)) i) =
        signedExpSum w ((cycShiftEquiv (2 * m + 1) ^ (2 * k - 1)) i) +
          signedExpSum w ((cycShiftEquiv (2 * m + 1) ^ (2 * k)) i) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [signedExpSum_sahaConcatSections_eq hd]
    have hpred : cycPred ((cycShiftEquiv (2 * m + 1) ^ (2 * k)) i) =
        (cycShiftEquiv (2 * m + 1) ^ (2 * k - 1)) i := by
      have hpos : 2 * k = (2 * k - 1) + 1 := by omega
      conv_lhs => rw [hpos, pow_succ', Equiv.Perm.mul_apply, cycShiftEquiv_apply, cycPred_cycSucc]
    rw [hpred, add_comm]
  rw [Finset.sum_congr rfl hpair, pow_zero, Equiv.Perm.one_apply]
  ring

/-- Rational form of the odd-$d$ exponent-sum inversion formula: for odd $d \ge 2$ and
$t_j = |w_1 \cdots w_d|_{a_j}$,
$|w|_{a_i} = \frac{1}{2} \sum_{j=0}^{d-1} t_j - \sum_{k=1}^{(d-1)/2} t_{\sigma^{2k}(i)}$. -/
theorem signedExpSum_eq_of_odd {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d)
    (w : List (Fin d × Bool)) (i : Fin d) :
    (signedExpSum w i : ℚ) =
      (1 / 2 : ℚ) * (∑ j : Fin d, (signedExpSum (sahaConcatSections w) j : ℚ)) -
        ∑ k ∈ Finset.Icc 1 ((d - 1) / 2),
          (signedExpSum (sahaConcatSections w) ((cycShiftEquiv d ^ (2 * k)) i) : ℚ) := by
  have hZ := congrArg (Int.cast (R := ℚ)) (two_mul_signedExpSum_eq_of_odd hd hodd w i)
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_sum] at hZ
  linarith

/-- For odd $d \ge 2$, if $\sum_x |w|_x|_{a_j} = 0$ for every $j \in \mathrm{Fin}\,d$, then
$|w|_{a_i} = 0$ for every $i \in \mathrm{Fin}\,d$. -/
theorem signedExpSum_eq_zero_of_odd {d : ℕ} (hd : 2 ≤ d) (hodd : Odd d)
    {w : List (Fin d × Bool)}
    (hzero : ∀ j : Fin d, ∑ x : Fin d, signedExpSum (sahaSectionWord w x) j = 0)
    (i : Fin d) :
    signedExpSum w i = 0 := by
  have h2 := two_mul_signedExpSum_eq_of_odd hd hodd w i
  simp_rw [signedExpSum_sahaConcatSections, hzero, Finset.sum_const_zero, mul_zero, sub_zero] at h2
  omega

/-- Explicit signed word in $G_4$ representing the relator
$w = a_2 a_1 a_3^{-1} a_2 a_1^{-1} a_4 a_2^{-1} a_1^{-1}$ (under `TreeAut`'s left-action
multiplication order) with vanishing section exponent sums and nonvanishing generator exponent
sums. -/
def evenRelatorWord4 : List (Fin 4 × Bool) :=
  [(0, false), (1, false), (3, true), (0, false), (1, true), (2, false), (0, true), (1, true)]

/-- Definitional unfolding of `evenRelatorWord4`. -/
theorem evenRelatorWord4_def :
    evenRelatorWord4 =
      [(0, false), (1, false), (3, true), (0, false), (1, true), (2, false), (0, true),
        (1, true)] := rfl

/-- `evenRelatorWord4` evaluates to the identity automorphism $1$ in $G_4 \le
\mathrm{Aut}(\mathrm{Fin}(4)^*)$. -/
theorem sahaSignedEval_evenRelatorWord4 : sahaSignedEval evenRelatorWord4 = 1 := by
  rw [← wreathMk_firstLevelPerm_restrictLetter (sahaSignedEval evenRelatorWord4)]
  have hperm : (sahaSignedEval evenRelatorWord4).firstLevelPerm = 1 := by
    rw [firstLevelPerm_sahaSignedEval]
    decide
  have hsec : (sahaSignedEval evenRelatorWord4).restrictLetter = 1 := by
    funext x
    rw [restrictLetter_sahaSignedEval, Pi.one_apply]
    fin_cases x
    · change sahaSignedEval [(0, false), (1, false), (1, true), (0, true)] = 1
      simp
    · change sahaSignedEval [(1, false), (3, true), (3, false), (1, true)] = 1
      simp
    · change sahaSignedEval [(2, false), (1, false), (1, true), (2, true)] = 1
      simp
    · change sahaSignedEval [(0, true), (0, false), (2, true), (2, false)] = 1
      simp
  rw [hperm, hsec, wreathMk_one]

/-- Every first-level section of `evenRelatorWord4` in $G_4$ has zero exponent sum on every
generator. -/
theorem signedExpSum_sahaSectionWord_evenRelatorWord4 (x i : Fin 4) :
    signedExpSum (sahaSectionWord evenRelatorWord4 x) i = 0 := by
  fin_cases x <;> fin_cases i <;> decide

/-- `evenRelatorWord4` has nonzero exponent sum on every generator $i \in \mathrm{Fin}\,4$, showing
that the odd-$d$ exponent-sum vanishing implication fails when $d = 4$. -/
theorem signedExpSum_evenRelatorWord4_ne_zero (i : Fin 4) :
    signedExpSum evenRelatorWord4 i ≠ 0 := by
  fin_cases i <;> decide

end WordCalculus

end Papers.arxiv_2311_06393
