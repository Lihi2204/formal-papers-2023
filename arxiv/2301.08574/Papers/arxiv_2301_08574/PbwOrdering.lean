module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08574.MixedCommutation
public import Papers.arxiv_2301_08574.SameTypeRelations

import Mathlib.Tactic

/-!
# Poincaré–Birkhoff–Witt Ordering Theorem for `U_q(gl_{M|N})`

This module formalizes the Poincaré–Birkhoff–Witt (PBW) ordering theorem at the end of Section 4 of
A. V. Razumov, *"On Poincaré-Birkhoff-Witt basis of quantum general linear superalgebra"*
(`arXiv:2301.08574v1`): every monomial in the Cartan–Weyl generators — and hence every element of
`U_q(gl_{M|N})` at a generic deformation parameter `q = exp ħ` — lies in the `ℂ`-linear span of
lexicographically ordered monomials `F_{i_1 j_1} ⋯ F_{i_r j_r} q^X E_{m_1 n_1} ⋯ E_{m_s n_s}`
(`(\ref{41c})`), refined to odd-square-free ordered monomials via Proposition 4.6.

## Main declarations

- `PosRootIdx`, `PosRootIdx.isEven`, `PosRootIdx.isOdd`, `PosRootIdx.pairHeight`,
  `PosRootIdx.lt_iff_pairLt`, `PosRootIdx.lt_iff_branches`: lexicographically ordered positive-root
  index type `(i, j)` (`i < j`).
- `CWGen`, `evalCWGen`, `evalCWWord`, `evalEWord`, `evalFWord`, `orderedMonomial`,
  `IsOrderedWord`, `IsOddSquareFreeOrdered`, `orderedSubmodule`, `oddSquareFreeOrderedSubmodule`:
  Cartan–Weyl generator words, ordered PBW monomials `(\ref{41c})`, and their spanning submodules.
- `evalEWord_eq_zero_of_ordered_not_oddSquareFree`,
  `evalFWord_eq_zero_of_ordered_not_oddSquareFree`,
  `oddSquareFreeOrderedSubmodule_le_orderedSubmodule`,
  `orderedSubmodule_eq_oddSquareFreeOrderedSubmodule`: odd-square-free reduction via Prop. 4.6.
- `evalEWord_mem_orderedESpan`, `evalFWord_mem_orderedFSpan`, `evalEWord_mem_oddSquareFreeESpan`,
  `evalFWord_mem_oddSquareFreeFSpan`: Stage 1 reordering of arbitrary `E`- and `F`-words.
- `kGen_mul_mem_oddSquareFree`, `rootF_mul_mem_oddSquareFree`,
  `rootE_mul_orderedMonomial_mem_oddSquareFree`, `rootE_mul_mem_oddSquareFree`: Stage 2 left
  closure of the odd-square-free ordered PBW span under Cartan–Weyl generators.
- `pbw_oddSquareFree_span_eq_top`, `pbw_span_eq_top`, `pbw_cwWord_mem_orderedSubmodule`,
  `pbw_cwWord_mem_oddSquareFreeOrderedSubmodule`: Stage 3 PBW spanning theorems for `U_q(gl_{M|N})`.

## Source correspondence

- `arXiv.tex`, Section 4 (lines 261–266, eq. `(\ref{41c})`, and
  line 786).

## Formalization Notes

- None in this module (the ordering proof uses the repaired Proposition 4.12 signs from
  `MixedCommutation.lean`, which only change nonzero scalar signs on the `\calC_{IV}` terms).
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Lexicographically ordered positive-root index type -/

/-- Positive-root index pair `(i, j)` with `i < j` in `Fin (M + N)` (`arXiv.tex` line 261). -/
@[ext]
structure PosRootIdx (M N : ℕ) where
  /-- Lower index `i`. -/
  fst : Fin (M + N)
  /-- Upper index `j`. -/
  snd : Fin (M + N)
  /-- Strict ordering `i < j`. -/
  lt : fst < snd

/-- Even parity predicate `[i] + [j] = 0` for a positive-root index `p = (i, j)`. -/
def PosRootIdx.isEven {M N : ℕ} (p : PosRootIdx M N) : Prop :=
  parityIdx M p.fst + parityIdx M p.snd = 0

/-- Odd parity predicate `[i] + [j] = 1` for a positive-root index `p = (i, j)`. -/
def PosRootIdx.isOdd {M N : ℕ} (p : PosRootIdx M N) : Prop :=
  parityIdx M p.fst + parityIdx M p.snd = 1

theorem PosRootIdx.isEven_def {M N : ℕ} (p : PosRootIdx M N) :
    p.isEven = (parityIdx M p.fst + parityIdx M p.snd = 0) := rfl

theorem PosRootIdx.isOdd_def {M N : ℕ} (p : PosRootIdx M N) :
    p.isOdd = (parityIdx M p.fst + parityIdx M p.snd = 1) := rfl

instance instDecidablePosRootIdxIsEven {M N : ℕ} (p : PosRootIdx M N) : Decidable p.isEven :=
  inferInstanceAs (Decidable (parityIdx M p.fst + parityIdx M p.snd = 0))

instance instDecidablePosRootIdxIsOdd {M N : ℕ} (p : PosRootIdx M N) : Decidable p.isOdd :=
  inferInstanceAs (Decidable (parityIdx M p.fst + parityIdx M p.snd = 1))

theorem PosRootIdx.isEven_or_isOdd {M N : ℕ} (p : PosRootIdx M N) : p.isEven ∨ p.isOdd :=
  Superalgebra.eq_zero_or_eq_one (parityIdx M p.fst + parityIdx M p.snd)

theorem PosRootIdx.not_isEven_iff_isOdd {M N : ℕ} (p : PosRootIdx M N) :
    ¬ p.isEven ↔ p.isOdd := by
  rw [PosRootIdx.isEven_def, PosRootIdx.isOdd_def]
  rcases Superalgebra.eq_zero_or_eq_one (parityIdx M p.fst + parityIdx M p.snd) with h | h <;>
    rw [h] <;> decide

/-- Lexicographic linear order `(i, j) ≼ (m, n)` on `PosRootIdx M N` (`arXiv.tex` line 261). -/
instance instLinearOrderPosRootIdx (M N : ℕ) : LinearOrder (PosRootIdx M N) where
  le p q := p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd)
  lt p q := p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    · exact Or.inl (h1.trans h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩
  lt_iff_le_not_ge p q := by
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact ⟨Or.inl h, fun hqp ↦ by
          rcases hqp with h' | ⟨h', _⟩
          · exact lt_asymm h h'
          · exact h.ne' h'⟩
      · exact ⟨Or.inr ⟨h1, h2.le⟩, fun hqp ↦ by
          rcases hqp with h' | ⟨_, h'⟩
          · exact h'.ne h1.symm
          · exact not_le_of_gt h2 h'⟩
    · rintro ⟨h1 | ⟨h1, h2⟩, hnqp⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h1, lt_of_le_of_ne h2 fun heq ↦ hnqp ?_⟩
        exact Or.inr ⟨h1.symm, heq.symm.le⟩
  le_antisymm p q hpq hqp := by
    apply PosRootIdx.ext
    · rcases hpq with h1 | ⟨h1, _⟩
      · rcases hqp with h2 | ⟨h2, _⟩
        · exact absurd (h1.trans h2) (lt_irrefl _)
        · exact absurd h2.symm h1.ne
      · exact h1
    · rcases hpq with h1 | ⟨h1, h2⟩
      · rcases hqp with h3 | ⟨h3, _⟩
        · exact absurd (h1.trans h3) (lt_irrefl _)
        · exact absurd h3.symm h1.ne
      · rcases hqp with h3 | ⟨_, h4⟩
        · exact absurd h1 h3.ne'
        · exact le_antisymm h2 h4
  le_total p q := by
    rcases lt_trichotomy p.fst q.fst with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total p.snd q.snd with hs | hs
      · exact Or.inl (Or.inr ⟨h, hs⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hs⟩)
    · exact Or.inr (Or.inl h)
  toDecidableLE p q :=
    inferInstanceAs (Decidable (p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd)))
  toDecidableEq p q :=
    decidable_of_iff (p.fst = q.fst ∧ p.snd = q.snd)
      ⟨fun ⟨h1, h2⟩ ↦ PosRootIdx.ext h1 h2, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩
  toDecidableLT p q :=
    inferInstanceAs (Decidable (p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd)))

theorem PosRootIdx.le_iff {M N : ℕ} (p q : PosRootIdx M N) :
    p ≤ q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd ≤ q.snd) := Iff.rfl

theorem PosRootIdx.lt_iff {M N : ℕ} (p q : PosRootIdx M N) :
    p < q ↔ p.fst < q.fst ∨ (p.fst = q.fst ∧ p.snd < q.snd) := Iff.rfl

/-- Strict order on `PosRootIdx M N` matches `pairLt`. -/
theorem PosRootIdx.lt_iff_pairLt {M N : ℕ} (p q : PosRootIdx M N) :
    p < q ↔ pairLt (p.fst, p.snd) (q.fst, q.snd) := by
  rw [PosRootIdx.lt_iff, pairLt_def]

/-- Partition of `p < q` in `PosRootIdx M N` into Table 1 branches `\calC_I`–`\calC_{VI}`. -/
theorem PosRootIdx.lt_iff_branches {M N : ℕ} (p q : PosRootIdx M N) :
    p < q ↔
      BranchI p.fst p.snd q.fst q.snd ∨ BranchII p.fst p.snd q.fst q.snd ∨
        BranchIII p.fst p.snd q.fst q.snd ∨ BranchIV p.fst p.snd q.fst q.snd ∨
        BranchV p.fst p.snd q.fst q.snd ∨ BranchVI p.fst p.snd q.fst q.snd :=
  (p.lt_iff_pairLt q).trans (pairLt_iff_branches p.lt q.lt)

/-- Height `j - i` of a positive-root index `p = (i, j)`. -/
def PosRootIdx.pairHeight {M N : ℕ} (p : PosRootIdx M N) : ℕ :=
  p.snd.val - p.fst.val

theorem PosRootIdx.pairHeight_def {M N : ℕ} (p : PosRootIdx M N) :
    p.pairHeight = p.snd.val - p.fst.val := rfl

theorem PosRootIdx.one_le_pairHeight {M N : ℕ} (p : PosRootIdx M N) :
    1 ≤ p.pairHeight := by
  have h : p.fst.val < p.snd.val := p.lt
  rw [PosRootIdx.pairHeight_def]
  omega

/-! ### Cartan–Weyl generators, words, and ordered PBW monomials `(\ref{41c})` -/

/-- Cartan–Weyl generators of `U_q(gl_{M|N})`: `E_{ij}`, `F_{ij}`, and `q^X` (`arXiv.tex`
line 261). -/
inductive CWGen (M N : ℕ) where
  /-- Raising root vector `E_{ij}`. -/
  | e (p : PosRootIdx M N)
  /-- Lowering root vector `F_{ij}`. -/
  | f (p : PosRootIdx M N)
  /-- Cartan exponential `q^X`. -/
  | k (X : Cartan M N)

/-- Evaluation of a Cartan–Weyl generator in `U_q(gl_{M|N})`. -/
noncomputable def evalCWGen (ħ : ℂ) {M N : ℕ} : CWGen M N → UqGlMN ħ M N
  | .e p => rootE ħ p.fst p.snd
  | .f p => rootF ħ p.fst p.snd
  | .k X => kGen ħ X

/-- Evaluation of a word in the Cartan–Weyl generators as a monomial in `U_q(gl_{M|N})`. -/
noncomputable def evalCWWord (ħ : ℂ) {M N : ℕ} : List (CWGen M N) → UqGlMN ħ M N
  | [] => 1
  | g :: gs => evalCWGen ħ g * evalCWWord ħ gs

@[simp] theorem evalCWWord_nil (ħ : ℂ) (M N : ℕ) :
    evalCWWord ħ ([] : List (CWGen M N)) = 1 := rfl

@[simp] theorem evalCWWord_cons (ħ : ℂ) {M N : ℕ} (g : CWGen M N) (gs : List (CWGen M N)) :
    evalCWWord ħ (g :: gs) = evalCWGen ħ g * evalCWWord ħ gs := rfl

theorem evalCWWord_append (ħ : ℂ) {M N : ℕ} (w₁ w₂ : List (CWGen M N)) :
    evalCWWord ħ (w₁ ++ w₂) = evalCWWord ħ w₁ * evalCWWord ħ w₂ := by
  induction w₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

/-- Product `E_{m_1 n_1} ⋯ E_{m_s n_s}` of raising Cartan–Weyl root vectors. -/
noncomputable def evalEWord (ħ : ℂ) {M N : ℕ} : List (PosRootIdx M N) → UqGlMN ħ M N
  | [] => 1
  | p :: ps => rootE ħ p.fst p.snd * evalEWord ħ ps

@[simp] theorem evalEWord_nil (ħ : ℂ) (M N : ℕ) :
    evalEWord ħ ([] : List (PosRootIdx M N)) = 1 := rfl

@[simp] theorem evalEWord_cons (ħ : ℂ) {M N : ℕ} (p : PosRootIdx M N)
    (ps : List (PosRootIdx M N)) :
    evalEWord ħ (p :: ps) = rootE ħ p.fst p.snd * evalEWord ħ ps := rfl

theorem evalEWord_append (ħ : ℂ) {M N : ℕ} (w₁ w₂ : List (PosRootIdx M N)) :
    evalEWord ħ (w₁ ++ w₂) = evalEWord ħ w₁ * evalEWord ħ w₂ := by
  induction w₁ with
  | nil => simp
  | cons p ps ih => simp [ih, mul_assoc]

/-- Product `F_{i_1 j_1} ⋯ F_{i_r j_r}` of lowering Cartan–Weyl root vectors. -/
noncomputable def evalFWord (ħ : ℂ) {M N : ℕ} : List (PosRootIdx M N) → UqGlMN ħ M N
  | [] => 1
  | p :: ps => rootF ħ p.fst p.snd * evalFWord ħ ps

@[simp] theorem evalFWord_nil (ħ : ℂ) (M N : ℕ) :
    evalFWord ħ ([] : List (PosRootIdx M N)) = 1 := rfl

@[simp] theorem evalFWord_cons (ħ : ℂ) {M N : ℕ} (p : PosRootIdx M N)
    (ps : List (PosRootIdx M N)) :
    evalFWord ħ (p :: ps) = rootF ħ p.fst p.snd * evalFWord ħ ps := rfl

theorem evalFWord_append (ħ : ℂ) {M N : ℕ} (w₁ w₂ : List (PosRootIdx M N)) :
    evalFWord ħ (w₁ ++ w₂) = evalFWord ħ w₁ * evalFWord ħ w₂ := by
  induction w₁ with
  | nil => simp
  | cons p ps ih => simp [ih, mul_assoc]

/-- Ordered PBW monomial `F_{i_1 j_1} ⋯ F_{i_r j_r} q^X E_{m_1 n_1} ⋯ E_{m_s n_s}`
(`(\ref{41c})`). -/
noncomputable def orderedMonomial (ħ : ℂ) {M N : ℕ} (fs : List (PosRootIdx M N)) (X : Cartan M N)
    (es : List (PosRootIdx M N)) : UqGlMN ħ M N :=
  evalFWord ħ fs * kGen ħ X * evalEWord ħ es

theorem orderedMonomial_def (ħ : ℂ) {M N : ℕ} (fs : List (PosRootIdx M N)) (X : Cartan M N)
    (es : List (PosRootIdx M N)) :
    orderedMonomial ħ fs X es = evalFWord ħ fs * kGen ħ X * evalEWord ħ es := rfl

@[simp] theorem orderedMonomial_nil_zero_nil (ħ : ℂ) (M N : ℕ) :
    orderedMonomial ħ ([] : List (PosRootIdx M N)) (0 : Cartan M N) [] = 1 := by
  rw [orderedMonomial_def, evalFWord_nil, evalEWord_nil, kGen_zero, one_mul, mul_one]

/-- Lexicographically weakly increasing word `(i_1, j_1) ≼ ⋯ ≼ (i_r, j_r)`. -/
def IsOrderedWord {M N : ℕ} (w : List (PosRootIdx M N)) : Prop :=
  w.Pairwise (· ≤ ·)

theorem isOrderedWord_def {M N : ℕ} (w : List (PosRootIdx M N)) :
    IsOrderedWord w = w.Pairwise (· ≤ ·) := rfl

/-- Ordered word in which every odd positive root occurs with multiplicity at most `1`. -/
def IsOddSquareFreeOrdered {M N : ℕ} (w : List (PosRootIdx M N)) : Prop :=
  w.Pairwise (fun a b ↦ a < b ∨ (a = b ∧ parityIdx M a.fst + parityIdx M a.snd = 0))

theorem isOddSquareFreeOrdered_def {M N : ℕ} (w : List (PosRootIdx M N)) :
    IsOddSquareFreeOrdered w =
      w.Pairwise (fun a b ↦ a < b ∨ (a = b ∧ parityIdx M a.fst + parityIdx M a.snd = 0)) := rfl

theorem IsOddSquareFreeOrdered.isOrderedWord {M N : ℕ} {w : List (PosRootIdx M N)}
    (h : IsOddSquareFreeOrdered w) : IsOrderedWord w :=
  h.imp fun hab ↦ by
    rcases hab with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le

/-- `ℂ`-submodule spanned by ordered `E`-monomials. -/
noncomputable def orderedESubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ { x | ∃ es : List (PosRootIdx M N), IsOrderedWord es ∧ x = evalEWord ħ es }

/-- `ℂ`-submodule spanned by odd-square-free ordered `E`-monomials. -/
noncomputable def oddSquareFreeESubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ
    { x | ∃ es : List (PosRootIdx M N), IsOddSquareFreeOrdered es ∧ x = evalEWord ħ es }

/-- `ℂ`-submodule spanned by ordered `F`-monomials. -/
noncomputable def orderedFSubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ { x | ∃ fs : List (PosRootIdx M N), IsOrderedWord fs ∧ x = evalFWord ħ fs }

/-- `ℂ`-submodule spanned by odd-square-free ordered `F`-monomials. -/
noncomputable def oddSquareFreeFSubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ
    { x | ∃ fs : List (PosRootIdx M N), IsOddSquareFreeOrdered fs ∧ x = evalFWord ħ fs }

/-- `ℂ`-submodule spanned by ordered PBW monomials `(\ref{41c})`. -/
noncomputable def orderedSubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ
    { x | ∃ fs X es, IsOrderedWord fs ∧ IsOrderedWord es ∧ x = orderedMonomial ħ fs X es }

/-- `ℂ`-submodule spanned by odd-square-free ordered PBW monomials. -/
noncomputable def oddSquareFreeOrderedSubmodule (ħ : ℂ) (M N : ℕ) : Submodule ℂ (UqGlMN ħ M N) :=
  Submodule.span ℂ
    { x | ∃ fs X es,
      IsOddSquareFreeOrdered fs ∧ IsOddSquareFreeOrdered es ∧ x = orderedMonomial ħ fs X es }

theorem oddSquareFreeOrderedSubmodule_le_orderedSubmodule (ħ : ℂ) (M N : ℕ) :
    oddSquareFreeOrderedSubmodule ħ M N ≤ orderedSubmodule ħ M N :=
  Submodule.span_mono fun _ ⟨fs, X, es, hfs, hes, hx⟩ ↦
    ⟨fs, X, es, hfs.isOrderedWord, hes.isOrderedWord, hx⟩

private lemma exists_adj_dup_odd_of_ordered_not_oddSquareFree {M N : ℕ}
    {w : List (PosRootIdx M N)} (hord : IsOrderedWord w) (hnot : ¬ IsOddSquareFreeOrdered w) :
    ∃ pre suf p, w = pre ++ [p, p] ++ suf ∧ p.isOdd := by
  induction w with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons a l ih =>
    rw [isOrderedWord_def, List.pairwise_cons] at hord
    by_cases hl : IsOddSquareFreeOrdered l
    · rw [isOddSquareFreeOrdered_def, List.pairwise_cons] at hnot
      have hnot' : ¬ ∀ b ∈ l, a < b ∨ a = b ∧ parityIdx M a.fst + parityIdx M a.snd = 0 :=
        fun h ↦ hnot ⟨h, hl⟩
      push Not at hnot'
      obtain ⟨b, hbl, hnb⟩ := hnot'
      have hab : a = b := le_antisymm (hord.1 b hbl) hnb.1
      have hodd : a.isOdd := (a.not_isEven_iff_isOdd).mp (hnb.2 hab)
      cases l with
      | nil => simp at hbl
      | cons c t =>
        have hac : a ≤ c := hord.1 c (by simp)
        have hca : c ≤ a := by
          rw [List.mem_cons] at hbl
          rcases hbl with rfl | hbt
          · exact hab.ge
          · exact hab ▸ (List.pairwise_cons.mp hord.2).1 b hbt
        have heq : c = a := le_antisymm hca hac
        exact ⟨[], t, a, by simp [heq], hodd⟩
    · obtain ⟨pre, suf, p, hEq, hodd⟩ := ih hord.2 hl
      exact ⟨a :: pre, suf, p, by simp [hEq], hodd⟩

/-- An ordered `E`-word that is not odd-square-free vanishes by Proposition 4.6. -/
theorem evalEWord_eq_zero_of_ordered_not_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {w : List (PosRootIdx M N)} (hord : IsOrderedWord w) (hnot : ¬ IsOddSquareFreeOrdered w) :
    evalEWord ħ w = 0 := by
  obtain ⟨pre, suf, p, rfl, hodd⟩ := exists_adj_dup_odd_of_ordered_not_oddSquareFree hord hnot
  have hsq : rootE ħ p.fst p.snd * rootE ħ p.fst p.snd = 0 :=
    prop4_6_e hq p.lt ((rootParity_latticePosRoot_all M N p.lt).trans hodd)
  have hmul : evalEWord ħ (pre ++ [p, p] ++ suf) =
      evalEWord ħ pre * ((rootE ħ p.fst p.snd * rootE ħ p.fst p.snd) * evalEWord ħ suf) := by
    simp only [evalEWord_append, evalEWord_cons, evalEWord_nil, mul_one, mul_assoc]
  rw [hmul, hsq, zero_mul, mul_zero]

/-- An ordered `F`-word that is not odd-square-free vanishes by Proposition 4.6. -/
theorem evalFWord_eq_zero_of_ordered_not_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    {w : List (PosRootIdx M N)} (hord : IsOrderedWord w) (hnot : ¬ IsOddSquareFreeOrdered w) :
    evalFWord ħ w = 0 := by
  obtain ⟨pre, suf, p, rfl, hodd⟩ := exists_adj_dup_odd_of_ordered_not_oddSquareFree hord hnot
  have hsq : rootF ħ p.fst p.snd * rootF ħ p.fst p.snd = 0 :=
    prop4_6_f hq p.lt ((rootParity_latticePosRoot_all M N p.lt).trans hodd)
  have hmul : evalFWord ħ (pre ++ [p, p] ++ suf) =
      evalFWord ħ pre * ((rootF ħ p.fst p.snd * rootF ħ p.fst p.snd) * evalFWord ħ suf) := by
    simp only [evalFWord_append, evalFWord_cons, evalFWord_nil, mul_one, mul_assoc]
  rw [hmul, hsq, zero_mul, mul_zero]

/-- At a generic parameter, the ordered and odd-square-free ordered PBW submodules coincide. -/
theorem orderedSubmodule_eq_oddSquareFreeOrderedSubmodule {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) (M N : ℕ) :
    orderedSubmodule ħ M N = oddSquareFreeOrderedSubmodule ħ M N := by
  refine le_antisymm ?_ (oddSquareFreeOrderedSubmodule_le_orderedSubmodule ħ M N)
  refine Submodule.span_le.mpr ?_
  rintro x ⟨fs, X, es, hfs, hes, rfl⟩
  by_cases hfs' : IsOddSquareFreeOrdered fs
  · by_cases hes' : IsOddSquareFreeOrdered es
    · exact Submodule.subset_span ⟨fs, X, es, hfs', hes', rfl⟩
    · rw [orderedMonomial_def, evalEWord_eq_zero_of_ordered_not_oddSquareFree hq hes hes', mul_zero]
      exact Submodule.zero_mem _
  · rw [orderedMonomial_def, evalFWord_eq_zero_of_ordered_not_oddSquareFree hq hfs hfs', zero_mul,
      zero_mul]
    exact Submodule.zero_mem _

/-! ### Stage 1: Reordering arbitrary `E`-words and `F`-words -/

private def spanSq {M N : ℕ} (p : PosRootIdx M N) : ℕ :=
  (p.snd.val - p.fst.val) ^ 2

private def invCount {M N : ℕ} : List (PosRootIdx M N) → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y ↦ decide (y < x)) + invCount xs

private lemma spanSq_le {M N : ℕ} (p : PosRootIdx M N) :
    spanSq p ≤ (M + N) ^ 2 :=
  Nat.pow_le_pow_left (Nat.le_trans (Nat.sub_le _ _) p.snd.isLt.le) 2

private lemma sum_spanSq_le {M N : ℕ} (w : List (PosRootIdx M N)) :
    (w.map spanSq).sum ≤ w.length * (M + N) ^ 2 := by
  induction w with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hp := spanSq_le p
    omega

private lemma exists_adj_inv_of_not_ordered {M N : ℕ} {w : List (PosRootIdx M N)}
    (hnot : ¬ IsOrderedWord w) :
    ∃ pre suf q p, w = pre ++ [q, p] ++ suf ∧ p < q := by
  induction w with
  | nil => exact absurd List.Pairwise.nil hnot
  | cons x l ih =>
    cases l with
    | nil => exact absurd (List.pairwise_singleton _ x) hnot
    | cons y rest =>
      by_cases hxy : x ≤ y
      · have hnot' : ¬ IsOrderedWord (y :: rest) := by
          intro hord
          apply hnot
          rw [isOrderedWord_def, List.pairwise_cons]
          refine ⟨fun z hz ↦ ?_, hord⟩
          rw [List.mem_cons] at hz
          rcases hz with rfl | hzr
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hord).1 z hzr)
        obtain ⟨pre, suf, q, p, hEq, hpq⟩ := ih hnot'
        exact ⟨x :: pre, suf, q, p, by simp [hEq], hpq⟩
      · exact ⟨[], rest, x, y, rfl, not_le.mp hxy⟩

private lemma invCount_swap {M N : ℕ} (pre suf : List (PosRootIdx M N)) {p q : PosRootIdx M N}
    (hpq : p < q) :
    invCount (pre ++ [p, q] ++ suf) + 1 = invCount (pre ++ [q, p] ++ suf) := by
  induction pre with
  | nil =>
    have h1 : decide (q < p) = false := decide_eq_false (not_lt.mpr hpq.le)
    have h2 : decide (p < q) = true := decide_eq_true hpq
    simp [List.nil_append, List.cons_append, invCount, h1, h2]
    omega
  | cons a pre' ih =>
    simp only [List.cons_append, invCount]
    have hcnt :
        (pre' ++ p :: q :: suf).countP (fun y ↦ decide (y < a)) =
          (pre' ++ q :: p :: suf).countP (fun y ↦ decide (y < a)) := by
      simp only [List.countP_append, List.countP_cons]
      omega
    have h1 : (pre' ++ [p, q] ++ suf) = pre' ++ p :: q :: suf := by simp
    have h2 : (pre' ++ [q, p] ++ suf) = pre' ++ q :: p :: suf := by simp
    rw [h1, h2] at ih ⊢
    rw [hcnt]
    omega

private lemma spanSq_branchIV {M N : ℕ} {i j m n : Fin (M + N)} (h : BranchIV i j m n) :
    spanSq (⟨i, j, h.1.trans h.2.1⟩ : PosRootIdx M N) +
        spanSq (⟨m, n, h.2.1.trans h.2.2⟩ : PosRootIdx M N) <
      spanSq (⟨m, j, h.2.1⟩ : PosRootIdx M N) +
        spanSq (⟨i, n, h.1.trans (h.2.1.trans h.2.2)⟩ : PosRootIdx M N) := by
  simp only [spanSq]
  have him : i.val < m.val := h.1
  have hmj : m.val < j.val := h.2.1
  have hjn : j.val < n.val := h.2.2
  zify [him.le, hmj.le, hjn.le, (him.trans hmj).le, (hmj.trans hjn).le,
    (him.trans (hmj.trans hjn)).le]
  nlinarith

private lemma dIdx_sign_sq' (M : ℕ) {N : ℕ} (a b : Fin (M + N)) :
    ((dIdx M a * dIdx M b : ℤ) : ℂ) * ((dIdx M a * dIdx M b : ℤ) : ℂ) = 1 := by
  push_cast
  have ha : (dIdx M a : ℂ) * (dIdx M a : ℂ) = 1 := by exact_mod_cast dIdx_mul_self M a
  have hb : (dIdx M b : ℂ) * (dIdx M b : ℂ) = 1 := by exact_mod_cast dIdx_mul_self M b
  calc (dIdx M a : ℂ) * (dIdx M b : ℂ) * ((dIdx M a : ℂ) * (dIdx M b : ℂ))
      = ((dIdx M a : ℂ) * (dIdx M a : ℂ)) * ((dIdx M b : ℂ) * (dIdx M b : ℂ)) := by ring
    _ = 1 := by rw [ha, hb, mul_one]

private lemma solve_smul_sub {A : Type*} [Ring A] [Algebra ℂ A] {x y z : A} {c : ℂ}
    (hc : c ≠ 0) (h : x - c • y = z) :
    y = c⁻¹ • x + (-c⁻¹) • z := by
  have h1 : c • y = x - z := by rw [← h]; abel
  calc y = (c⁻¹ * c) • y := by rw [inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (c • y) := by rw [mul_smul]
    _ = c⁻¹ • (x - z) := by rw [h1]
    _ = c⁻¹ • x + (-c⁻¹) • z := by rw [smul_sub, sub_eq_add_neg, neg_smul]

private def evalWord {A : Type*} [Monoid A] {M N : ℕ} (f : PosRootIdx M N → A) :
    List (PosRootIdx M N) → A
  | [] => 1
  | p :: ps => f p * evalWord f ps

private lemma evalWord_append {A : Type*} [Monoid A] {M N : ℕ} (f : PosRootIdx M N → A)
    (w₁ w₂ : List (PosRootIdx M N)) :
    evalWord f (w₁ ++ w₂) = evalWord f w₁ * evalWord f w₂ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons p ps ih => simp [evalWord, ih, mul_assoc]

private lemma evalWord_rootE (ħ : ℂ) {M N : ℕ} (w : List (PosRootIdx M N)) :
    evalWord (fun p ↦ rootE ħ p.fst p.snd) w = evalEWord ħ w := by
  induction w with
  | nil => rfl
  | cons p ps ih => simp [evalWord, ih]

private lemma evalWord_rootF (ħ : ℂ) {M N : ℕ} (w : List (PosRootIdx M N)) :
    evalWord (fun p ↦ rootF ħ p.fst p.snd) w = evalFWord ħ w := by
  induction w with
  | nil => rfl
  | cons p ps ih => simp [evalWord, ih]

private lemma evalWord_mem_orderedSpan {M N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]
    (f : PosRootIdx M N → A)
    (hswap : ∀ p q : PosRootIdx M N, p < q →
      (∃ c : ℂ, f q * f p = c • (f p * f q)) ∨
      (∃ (c₁ c₂ : ℂ) (r : PosRootIdx M N), f q * f p = c₁ • (f p * f q) + c₂ • f r) ∨
      (∃ (c₁ c₂ : ℂ) (r₁ r₂ : PosRootIdx M N),
        spanSq p + spanSq q < spanSq r₁ + spanSq r₂ ∧
        f q * f p = c₁ • (f p * f q) + c₂ • (f r₁ * f r₂)))
    (w : List (PosRootIdx M N)) :
    evalWord f w ∈ Submodule.span ℂ { x | ∃ u, IsOrderedWord u ∧ x = evalWord f u } := by
  let measure : List (PosRootIdx M N) → ℕ × (ℕ × ℕ) :=
    fun u ↦ (u.length, (u.length * (M + N) ^ 2 - (u.map spanSq).sum, invCount u))
  have hwf : WellFounded
      (InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) measure) :=
    InvImage.wf measure (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt))
  refine hwf.induction
    (C := fun u ↦ evalWord f u ∈ Submodule.span ℂ { x | ∃ v, IsOrderedWord v ∧ x = evalWord f v })
    w fun u ih ↦ ?_
  by_cases hord : IsOrderedWord u
  · exact Submodule.subset_span ⟨u, hord, rfl⟩
  · obtain ⟨pre, suf, q, p, rfl, hpq⟩ := exists_adj_inv_of_not_ordered hord
    have hlen_swap : (pre ++ [p, q] ++ suf).length = (pre ++ [q, p] ++ suf).length := by
      simp [List.length_append]
    have hsum_swap : ((pre ++ [p, q] ++ suf).map spanSq).sum =
        ((pre ++ [q, p] ++ suf).map spanSq).sum := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil]
      omega
    have hlt_swap :
        Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
          (measure (pre ++ [p, q] ++ suf)) (measure (pre ++ [q, p] ++ suf)) := by
      dsimp only [measure]
      rw [hlen_swap, hsum_swap]
      exact Prod.Lex.right _ (Prod.Lex.right _ (by have := invCount_swap pre suf hpq; omega))
    have hmem_swap := ih (pre ++ [p, q] ++ suf) hlt_swap
    have hsplit : evalWord f (pre ++ [q, p] ++ suf) =
        evalWord f pre * (f q * f p) * evalWord f suf := by
      simp only [evalWord_append, evalWord, mul_one, mul_assoc]
    have hsplit_swap : evalWord f (pre ++ [p, q] ++ suf) =
        evalWord f pre * (f p * f q) * evalWord f suf := by
      simp only [evalWord_append, evalWord, mul_one, mul_assoc]
    rcases hswap p q hpq with ⟨c, hrel⟩ | ⟨c₁, c₂, r, hrel⟩ | ⟨c₁, c₂, r₁, r₂, hsq, hrel⟩
    · rw [hsplit, hrel, mul_smul_comm, smul_mul_assoc, ← hsplit_swap]
      exact Submodule.smul_mem _ c hmem_swap
    · have hlt_short :
          Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
            (measure (pre ++ [r] ++ suf)) (measure (pre ++ [q, p] ++ suf)) := by
        dsimp only [measure]
        refine Prod.Lex.left _ _ ?_
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hmem_short := ih (pre ++ [r] ++ suf) hlt_short
      have hsplit_r : evalWord f (pre ++ [r] ++ suf) = evalWord f pre * f r * evalWord f suf := by
        simp only [evalWord_append, evalWord, mul_one, mul_assoc]
      rw [hsplit, hrel, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, ← hsplit_swap, ← hsplit_r]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ hmem_swap)
        (Submodule.smul_mem _ c₂ hmem_short)
    · have hlen_pair : (pre ++ [r₁, r₂] ++ suf).length = (pre ++ [q, p] ++ suf).length := by
        simp [List.length_append]
      have hlt_def :
          Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
            (measure (pre ++ [r₁, r₂] ++ suf)) (measure (pre ++ [q, p] ++ suf)) := by
        dsimp only [measure]
        rw [hlen_pair]
        refine Prod.Lex.right _ (Prod.Lex.left _ _ ?_)
        have hle := sum_spanSq_le (pre ++ [r₁, r₂] ++ suf)
        rw [hlen_pair] at hle
        simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil] at hle ⊢
        omega
      have hmem_pair := ih (pre ++ [r₁, r₂] ++ suf) hlt_def
      have hsplit_pair : evalWord f (pre ++ [r₁, r₂] ++ suf) =
          evalWord f pre * (f r₁ * f r₂) * evalWord f suf := by
        simp only [evalWord_append, evalWord, mul_one, mul_assoc]
      rw [hsplit, hrel, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, ← hsplit_swap, ← hsplit_pair]
      exact Submodule.add_mem _ (Submodule.smul_mem _ c₁ hmem_swap)
        (Submodule.smul_mem _ c₂ hmem_pair)

private lemma rootE_swap_branches {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (p q : PosRootIdx M N) (hpq : p < q) :
    (∃ c : ℂ, rootE ħ q.fst q.snd * rootE ħ p.fst p.snd =
        c • (rootE ħ p.fst p.snd * rootE ħ q.fst q.snd)) ∨
    (∃ (c₁ c₂ : ℂ) (r : PosRootIdx M N),
      rootE ħ q.fst q.snd * rootE ħ p.fst p.snd =
        c₁ • (rootE ħ p.fst p.snd * rootE ħ q.fst q.snd) + c₂ • rootE ħ r.fst r.snd) ∨
    (∃ (c₁ c₂ : ℂ) (r₁ r₂ : PosRootIdx M N),
      spanSq p + spanSq q < spanSq r₁ + spanSq r₂ ∧
      rootE ħ q.fst q.snd * rootE ħ p.fst p.snd =
        c₁ • (rootE ħ p.fst p.snd * rootE ħ q.fst q.snd) +
          c₂ • (rootE ħ r₁.fst r₁.snd * rootE ħ r₂.fst r₂.snd)) := by
  rcases p with ⟨i, j, hij⟩
  rcases q with ⟨m, n, hmn⟩
  rcases ((PosRootIdx.lt_iff_branches ⟨i, j, hij⟩ ⟨m, n, hmn⟩).mp hpq) with
    h | h | h | h | h | h
  · obtain ⟨rfl, hij', hjn⟩ := h
    left
    have hne : (((dIdx M i * dIdx M j : ℤ) : ℂ) * (qParam ħ M i)⁻¹) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero (dIdx_ne_zero M i) (dIdx_ne_zero M j)))
        (inv_ne_zero (qParam_ne_zero ħ M i))
    have hrel := solve_smul_sub hne (prop4_5_branchI_e_explicit hq hij' hjn)
    rw [smul_zero, add_zero] at hrel
    exact ⟨_, hrel⟩
  · left
    have hne : ((dIdx M m * dIdx M n : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero (dIdx_ne_zero M m) (dIdx_ne_zero M n))
    have hrel := solve_smul_sub hne (prop4_4_e_explicit hq h)
    rw [smul_zero, add_zero] at hrel
    exact ⟨_, hrel⟩
  · obtain ⟨him, hmj, rfl⟩ := h
    left
    have hne : (((dIdx M m * dIdx M j : ℤ) : ℂ) * (qParam ħ M j)⁻¹) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (mul_ne_zero (dIdx_ne_zero M m) (dIdx_ne_zero M j)))
        (inv_ne_zero (qParam_ne_zero ħ M j))
    have hrel := solve_smul_sub hne (prop4_5_branchIII_e_explicit hq him hmj)
    rw [smul_zero, add_zero] at hrel
    exact ⟨_, hrel⟩
  · right; right
    have hne : ((dIdx M m * dIdx M j : ℤ) : ℂ) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero (dIdx_ne_zero M m) (dIdx_ne_zero M j))
    have hrel := solve_smul_sub hne (prop4_7_e_explicit hq h)
    refine ⟨((dIdx M m * dIdx M j : ℤ) : ℂ)⁻¹,
      ((dIdx M m * dIdx M j : ℤ) : ℂ)⁻¹ * (qParam ħ M m - (qParam ħ M m)⁻¹),
      ⟨m, j, h.2.1⟩, ⟨i, n, h.1.trans (h.2.1.trans h.2.2)⟩, spanSq_branchIV h, ?_⟩
    rw [hrel]
    simp only [smul_smul, neg_mul_neg]
  · obtain ⟨hij', rfl, hjn⟩ := h
    right; left
    exact ⟨_, _, ⟨i, n, hij'.trans hjn⟩,
      solve_smul_sub (qParam_ne_zero ħ M j) (prop4_3_e_explicit ħ hij' hjn)⟩
  · left
    exact ⟨1, by rw [one_smul, rootE_comm_of_branchVI ħ h]⟩

private lemma rootF_swap_branches {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (p q : PosRootIdx M N) (hpq : p < q) :
    (∃ c : ℂ, rootF ħ q.fst q.snd * rootF ħ p.fst p.snd =
        c • (rootF ħ p.fst p.snd * rootF ħ q.fst q.snd)) ∨
    (∃ (c₁ c₂ : ℂ) (r : PosRootIdx M N),
      rootF ħ q.fst q.snd * rootF ħ p.fst p.snd =
        c₁ • (rootF ħ p.fst p.snd * rootF ħ q.fst q.snd) + c₂ • rootF ħ r.fst r.snd) ∨
    (∃ (c₁ c₂ : ℂ) (r₁ r₂ : PosRootIdx M N),
      spanSq p + spanSq q < spanSq r₁ + spanSq r₂ ∧
      rootF ħ q.fst q.snd * rootF ħ p.fst p.snd =
        c₁ • (rootF ħ p.fst p.snd * rootF ħ q.fst q.snd) +
          c₂ • (rootF ħ r₁.fst r₁.snd * rootF ħ r₂.fst r₂.snd)) := by
  rcases p with ⟨i, j, hij⟩
  rcases q with ⟨m, n, hmn⟩
  rcases ((PosRootIdx.lt_iff_branches ⟨i, j, hij⟩ ⟨m, n, hmn⟩).mp hpq) with
    h | h | h | h | h | h
  · obtain ⟨rfl, hij', hjn⟩ := h
    exact Or.inl ⟨_, sub_eq_zero.mp (prop4_5_branchI_f_explicit hq hij' hjn)⟩
  · exact Or.inl ⟨_, sub_eq_zero.mp (prop4_4_f_explicit hq h)⟩
  · obtain ⟨him, hmj, rfl⟩ := h
    exact Or.inl ⟨_, sub_eq_zero.mp (prop4_5_branchIII_f_explicit hq him hmj)⟩
  · right; right
    refine ⟨((dIdx M m * dIdx M j : ℤ) : ℂ), (qParam ħ M m - (qParam ħ M m)⁻¹),
      ⟨i, n, h.1.trans (h.2.1.trans h.2.2)⟩, ⟨m, j, h.2.1⟩, ?_, ?_⟩
    · simpa [add_comm] using spanSq_branchIV h
    · exact sub_eq_iff_eq_add'.mp (prop4_7_f_explicit hq h)
  · obtain ⟨hij', rfl, hjn⟩ := h
    right; left
    refine ⟨(qParam ħ M j)⁻¹, 1, ⟨i, n, hij'.trans hjn⟩, ?_⟩
    rw [one_smul]
    exact sub_eq_iff_eq_add'.mp (prop4_3_f_explicit ħ hij' hjn)
  · exact Or.inl ⟨1, by rw [one_smul, rootF_comm_of_branchVI ħ h]⟩

/-- Stage 1 (raising): every `E`-word lies in the `ℂ`-span of ordered `E`-monomials. -/
theorem evalEWord_mem_orderedESpan {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (w : List (PosRootIdx M N)) :
    evalEWord ħ w ∈ orderedESubmodule ħ M N := by
  rw [← evalWord_rootE]
  simpa only [orderedESubmodule, evalWord_rootE] using
    evalWord_mem_orderedSpan (fun p ↦ rootE ħ p.fst p.snd) (rootE_swap_branches hq) w

/-- Stage 1 (lowering): every `F`-word lies in the `ℂ`-span of ordered `F`-monomials. -/
theorem evalFWord_mem_orderedFSpan {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (w : List (PosRootIdx M N)) :
    evalFWord ħ w ∈ orderedFSubmodule ħ M N := by
  rw [← evalWord_rootF]
  simpa only [orderedFSubmodule, evalWord_rootF] using
    evalWord_mem_orderedSpan (fun p ↦ rootF ħ p.fst p.snd) (rootF_swap_branches hq) w

/-- Stage 1 (raising, odd-square-free): every `E`-word lies in the `ℂ`-span of odd-square-free
ordered `E`-monomials. -/
theorem evalEWord_mem_oddSquareFreeESpan {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (w : List (PosRootIdx M N)) :
    evalEWord ħ w ∈ oddSquareFreeESubmodule ħ M N := by
  have hle : orderedESubmodule ħ M N ≤ oddSquareFreeESubmodule ħ M N := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨es, hes, rfl⟩
    by_cases hsf : IsOddSquareFreeOrdered es
    · exact Submodule.subset_span ⟨es, hsf, rfl⟩
    · rw [evalEWord_eq_zero_of_ordered_not_oddSquareFree hq hes hsf]
      exact Submodule.zero_mem _
  exact hle (evalEWord_mem_orderedESpan hq w)

/-- Stage 1 (lowering, odd-square-free): every `F`-word lies in the `ℂ`-span of odd-square-free
ordered `F`-monomials. -/
theorem evalFWord_mem_oddSquareFreeFSpan {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (w : List (PosRootIdx M N)) :
    evalFWord ħ w ∈ oddSquareFreeFSubmodule ħ M N := by
  have hle : orderedFSubmodule ħ M N ≤ oddSquareFreeFSubmodule ħ M N := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨fs, hfs, rfl⟩
    by_cases hsf : IsOddSquareFreeOrdered fs
    · exact Submodule.subset_span ⟨fs, hsf, rfl⟩
    · rw [evalFWord_eq_zero_of_ordered_not_oddSquareFree hq hfs hsf]
      exact Submodule.zero_mem _
  exact hle (evalFWord_mem_orderedFSpan hq w)

/-- Every `F * q^X * E` monomial (even with unordered `F`- and `E`-words) lies in
`oddSquareFreeOrderedSubmodule`. -/
theorem orderedMonomial_mem_oddSquareFreeOrderedSubmodule {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (fs : List (PosRootIdx M N)) (X : Cartan M N) (es : List (PosRootIdx M N)) :
    orderedMonomial ħ fs X es ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  rw [orderedMonomial_def]
  have hf := evalFWord_mem_oddSquareFreeFSpan hq fs
  have he := evalEWord_mem_oddSquareFreeESpan hq es
  refine Submodule.span_induction (p := fun y _ ↦
      y * kGen ħ X * evalEWord ħ es ∈ oddSquareFreeOrderedSubmodule ħ M N)
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨fs', hfs', rfl⟩
    refine Submodule.span_induction (p := fun z _ ↦
        evalFWord ħ fs' * kGen ħ X * z ∈ oddSquareFreeOrderedSubmodule ħ M N)
      ?_ ?_ ?_ ?_ he
    · rintro _ ⟨es', hes', rfl⟩
      exact Submodule.subset_span ⟨fs', X, es', hfs', hes', rfl⟩
    · simp only [mul_zero]; exact Submodule.zero_mem _
    · intro z₁ z₂ _ _ h1 h2
      rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro c z _ hz
      rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz
  · simp only [zero_mul]; exact Submodule.zero_mem _
  · intro y₁ y₂ _ _ h1 h2
    simp only [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro c y _ hy
    simp only [smul_mul_assoc]; exact Submodule.smul_mem _ c hy

/-! ### Stage 2: Commuting `q^X`, `F_{ij}`, and `E_{ij}` past ordered monomials -/

/-- Moving `q^Y` past an arbitrary `F`-word produces a nonzero complex scalar multiple. -/
theorem kGen_mul_evalFWord (ħ : ℂ) {M N : ℕ} (Y : Cartan M N) (fs : List (PosRootIdx M N)) :
    ∃ c : ℂ, kGen ħ Y * evalFWord ħ fs = c • (evalFWord ħ fs * kGen ħ Y) := by
  induction fs with
  | nil => exact ⟨1, by simp⟩
  | cons p fs' ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨qPow ħ (-rootVec M N p.fst p.snd Y) * c, ?_⟩
    rw [evalFWord_cons, ← mul_assoc, kGen_mul_rootF ħ Y p.lt, smul_mul_assoc,
      mul_assoc (rootF ħ p.fst p.snd), hc, mul_smul_comm, smul_smul, ← mul_assoc]

/-- Left multiplication of an ordered monomial by `q^Y` rescales and shifts the Cartan weight. -/
theorem kGen_mul_orderedMonomial (ħ : ℂ) {M N : ℕ} (Y : Cartan M N)
    (fs : List (PosRootIdx M N)) (X : Cartan M N) (es : List (PosRootIdx M N)) :
    ∃ c : ℂ, kGen ħ Y * orderedMonomial ħ fs X es = c • orderedMonomial ħ fs (Y + X) es := by
  obtain ⟨c, hc⟩ := kGen_mul_evalFWord ħ Y fs
  refine ⟨c, ?_⟩
  rw [orderedMonomial_def, orderedMonomial_def, ← mul_assoc, ← mul_assoc, hc, smul_mul_assoc,
    smul_mul_assoc, mul_assoc (evalFWord ħ fs), kGen_add]

/-- Stage 2 (Cartan): `oddSquareFreeOrderedSubmodule` is closed under left multiplication by
`q^Y`. -/
theorem kGen_mul_mem_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (Y : Cartan M N)
    {y : UqGlMN ħ M N} (hy : y ∈ oddSquareFreeOrderedSubmodule ħ M N) :
    kGen ħ Y * y ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  refine Submodule.span_induction (p := fun z _ ↦
      kGen ħ Y * z ∈ oddSquareFreeOrderedSubmodule ħ M N) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨fs, X, es, _, _, rfl⟩
    obtain ⟨c, hc⟩ := kGen_mul_orderedMonomial ħ Y fs X es
    rw [hc]
    exact Submodule.smul_mem _ c
      (orderedMonomial_mem_oddSquareFreeOrderedSubmodule hq fs (Y + X) es)
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro z₁ z₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
  · intro c z _ hz; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

/-- Stage 2 (lowering): `oddSquareFreeOrderedSubmodule` is closed under left multiplication by
`F_{ij}`. -/
theorem rootF_mul_mem_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (p : PosRootIdx M N)
    {y : UqGlMN ħ M N} (hy : y ∈ oddSquareFreeOrderedSubmodule ħ M N) :
    rootF ħ p.fst p.snd * y ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  refine Submodule.span_induction (p := fun z _ ↦
      rootF ħ p.fst p.snd * z ∈ oddSquareFreeOrderedSubmodule ħ M N) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨fs, X, es, _, _, rfl⟩
    have heq : rootF ħ p.fst p.snd * orderedMonomial ħ fs X es =
        orderedMonomial ħ (p :: fs) X es := by
      simp only [orderedMonomial_def, evalFWord_cons, mul_assoc]
    rw [heq]
    exact orderedMonomial_mem_oddSquareFreeOrderedSubmodule hq (p :: fs) X es
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro z₁ z₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
  · intro c z _ hz; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

private lemma mem_of_qcomm_mul_mem {A : Type*} [Ring A] [Algebra ℂ A] {S : Submodule ℂ A}
    {e f r : A} {s : ℂ} (hfr : f * (e * r) ∈ S) (hcomm : (e * f - s • (f * e)) * r ∈ S) :
    e * (f * r) ∈ S := by
  have heq : e * (f * r) = (e * f - s • (f * e)) * r + s • (f * (e * r)) := by
    rw [sub_mul, smul_mul_assoc, mul_assoc, mul_assoc, sub_add_cancel]
  rw [heq]
  exact Submodule.add_mem _ hcomm (Submodule.smul_mem _ s hfr)

/-- Stage 2 (raising on monomials): multiplying an ordered monomial on the left by `E_{ij}` lands
in `oddSquareFreeOrderedSubmodule`, proved by strong induction on
`p.pairHeight + ∑ q ∈ fs, q.pairHeight`. -/
theorem rootE_mul_orderedMonomial_mem_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ}
    (p : PosRootIdx M N) (fs : List (PosRootIdx M N)) (X : Cartan M N)
    (es : List (PosRootIdx M N)) :
    rootE ħ p.fst p.snd * orderedMonomial ħ fs X es ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  suffices hmain : ∀ H : ℕ, ∀ (p : PosRootIdx M N) (fs : List (PosRootIdx M N))
      (X : Cartan M N) (es : List (PosRootIdx M N)),
      p.pairHeight + (fs.map PosRootIdx.pairHeight).sum = H →
      rootE ħ p.fst p.snd * orderedMonomial ħ fs X es ∈ oddSquareFreeOrderedSubmodule ħ M N from
    hmain _ p fs X es rfl
  intro H
  refine Nat.strong_induction_on H fun H ih p fs X es hH ↦ ?_
  cases fs with
  | nil =>
    have heq : rootE ħ p.fst p.snd * orderedMonomial ħ [] X es =
        qPow ħ (-rootVec M N p.fst p.snd X) • orderedMonomial ħ [] X (p :: es) := by
      rw [orderedMonomial_def, orderedMonomial_def, evalFWord_nil, one_mul,
        evalEWord_cons, ← mul_assoc, rootE_mul_kGen ħ p.lt X, smul_mul_assoc, mul_assoc]
    rw [heq]
    exact Submodule.smul_mem _ _ (orderedMonomial_mem_oddSquareFreeOrderedSubmodule hq [] X _)
  | cons q fs' =>
    have hsplit : orderedMonomial ħ (q :: fs') X es =
        rootF ħ q.fst q.snd * orderedMonomial ħ fs' X es := by
      simp only [orderedMonomial_def, evalFWord_cons, mul_assoc]
    rw [hsplit]
    have hq1 : 1 ≤ q.pairHeight := q.one_le_pairHeight
    have hF_ih : rootE ħ p.fst p.snd * orderedMonomial ħ fs' X es ∈
        oddSquareFreeOrderedSubmodule ħ M N := by
      refine ih (p.pairHeight + (fs'.map PosRootIdx.pairHeight).sum) ?_ p fs' X es rfl
      simp only [List.map_cons, List.sum_cons] at hH
      omega
    have hfr : rootF ħ q.fst q.snd * (rootE ħ p.fst p.snd * orderedMonomial ħ fs' X es) ∈
        oddSquareFreeOrderedSubmodule ħ M N :=
      rootF_mul_mem_oddSquareFree hq q hF_ih
    have hR : orderedMonomial ħ fs' X es ∈ oddSquareFreeOrderedSubmodule ħ M N :=
      orderedMonomial_mem_oddSquareFreeOrderedSubmodule hq fs' X es
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · rcases p with ⟨i, j, hij⟩
      rcases q with ⟨m, n, hmn⟩
      simp only [List.map_cons, List.sum_cons, PosRootIdx.pairHeight_def] at hH
      rcases (PosRootIdx.lt_iff_branches ⟨i, j, hij⟩ ⟨m, n, hmn⟩).mp hpq with
        h | h | h | h | h | h
      · obtain ⟨rfl, hij', hjn⟩ := h
        refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M i * dIdx M j : ℤ) : ℂ)) ?_
        rw [prop4_10_e310a_explicit hq ⟨rfl, hij', hjn⟩, smul_mul_assoc, mul_assoc]
        exact Submodule.smul_mem _ _ (kGen_mul_mem_oddSquareFree hq _
          (rootF_mul_mem_oddSquareFree hq ⟨j, n, hjn⟩ hR))
      · refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M n : ℤ) : ℂ)) ?_
        rw [prop4_9_ef_explicit ħ h, zero_mul]
        exact Submodule.zero_mem _
      · obtain ⟨him, hmj, rfl⟩ := h
        refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M j : ℤ) : ℂ)) ?_
        rw [prop4_10_e310c_explicit hq ⟨him, hmj, rfl⟩, mul_assoc]
        have hij_lt : i.val < j.val := hij
        have him_lt : i.val < m.val := him
        have hmj_lt : m.val < j.val := hmj
        have hih : rootE ħ i m * orderedMonomial ħ fs' X es ∈
            oddSquareFreeOrderedSubmodule ħ M N := by
          refine ih ((⟨i, m, him⟩ : PosRootIdx M N).pairHeight +
            (fs'.map PosRootIdx.pairHeight).sum) ?_ ⟨i, m, him⟩ fs' X es rfl
          rw [PosRootIdx.pairHeight_def]
          dsimp only at hH ⊢
          omega
        exact kGen_mul_mem_oddSquareFree hq _ hih
      · refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M j : ℤ) : ℂ)) ?_
        rw [prop4_12_ef_explicit hq h, smul_mul_assoc, mul_assoc, mul_assoc]
        have him_lt : i.val < m.val := h.1
        have hmj_lt : m.val < j.val := h.2.1
        have hjn_lt : j.val < n.val := h.2.2
        have hih : rootE ħ i m * orderedMonomial ħ fs' X es ∈
            oddSquareFreeOrderedSubmodule ħ M N := by
          refine ih ((⟨i, m, h.1⟩ : PosRootIdx M N).pairHeight +
            (fs'.map PosRootIdx.pairHeight).sum) ?_ ⟨i, m, h.1⟩ fs' X es rfl
          rw [PosRootIdx.pairHeight_def]
          dsimp only at hH ⊢
          omega
        exact Submodule.smul_mem _ _ (kGen_mul_mem_oddSquareFree hq _
          (rootF_mul_mem_oddSquareFree hq ⟨j, n, h.2.2⟩ hih))
      · refine mem_of_qcomm_mul_mem hfr (s := 1) ?_
        rw [one_smul, rootE_comm_rootF_of_le ħ h.1 h.2.2 h.2.1.le, sub_self, zero_mul]
        exact Submodule.zero_mem _
      · refine mem_of_qcomm_mul_mem hfr (s := 1) ?_
        rw [one_smul, rootE_comm_rootF_of_le ħ h.1 h.2.2 h.2.1.le, sub_self, zero_mul]
        exact Submodule.zero_mem _
    · refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M p.fst * dIdx M p.snd : ℤ) : ℂ)) ?_
      rw [prop4_11_explicit hq p.lt, smul_mul_assoc, sub_mul]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (kGen_mul_mem_oddSquareFree hq _ hR) (kGen_mul_mem_oddSquareFree hq _ hR))
    · rcases p with ⟨m, n, hmn⟩
      rcases q with ⟨i, j, hij⟩
      simp only [List.map_cons, List.sum_cons, PosRootIdx.pairHeight_def] at hH
      rcases (PosRootIdx.lt_iff_branches ⟨i, j, hij⟩ ⟨m, n, hmn⟩).mp hqp with
        h | h | h | h | h | h
      · obtain ⟨rfl, hij', hjn⟩ := h
        refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M i * dIdx M j : ℤ) : ℂ)) ?_
        obtain ⟨c, hc⟩ := kGen_mul_orderedMonomial ħ (cartanDiff M N i j) fs' X es
        rw [prop4_10_e310b_explicit hq ⟨rfl, hij', hjn⟩, smul_mul_assoc, mul_assoc, hc,
          mul_smul_comm]
        have hij_lt : i.val < j.val := hij'
        have hjn_lt : j.val < n.val := hjn
        have hih : rootE ħ j n * orderedMonomial ħ fs' (cartanDiff M N i j + X) es ∈
            oddSquareFreeOrderedSubmodule ħ M N := by
          refine ih ((⟨j, n, hjn⟩ : PosRootIdx M N).pairHeight +
            (fs'.map PosRootIdx.pairHeight).sum) ?_ ⟨j, n, hjn⟩ fs' _ es rfl
          rw [PosRootIdx.pairHeight_def]
          dsimp only at hH ⊢
          omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ c hih)
      · refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M n : ℤ) : ℂ)) ?_
        rw [prop4_9_fe_explicit ħ h, zero_mul]
        exact Submodule.zero_mem _
      · obtain ⟨him, hmj, rfl⟩ := h
        refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M j : ℤ) : ℂ)) ?_
        rw [prop4_10_e310d_explicit hq ⟨him, hmj, rfl⟩, mul_assoc]
        exact rootF_mul_mem_oddSquareFree hq ⟨i, m, him⟩ (kGen_mul_mem_oddSquareFree hq _ hR)
      · refine mem_of_qcomm_mul_mem hfr (s := ((dIdx M m * dIdx M j : ℤ) : ℂ)) ?_
        obtain ⟨c, hc⟩ := kGen_mul_orderedMonomial ħ (cartanDiff M N m j) fs' X es
        rw [prop4_12_fe_explicit hq h, smul_mul_assoc, mul_assoc, mul_assoc, hc, mul_smul_comm,
          mul_smul_comm]
        have him_lt : i.val < m.val := h.1
        have hmj_lt : m.val < j.val := h.2.1
        have hjn_lt : j.val < n.val := h.2.2
        have hih : rootE ħ j n * orderedMonomial ħ fs' (cartanDiff M N m j + X) es ∈
            oddSquareFreeOrderedSubmodule ħ M N := by
          refine ih ((⟨j, n, h.2.2⟩ : PosRootIdx M N).pairHeight +
            (fs'.map PosRootIdx.pairHeight).sum) ?_ ⟨j, n, h.2.2⟩ fs' _ es rfl
          rw [PosRootIdx.pairHeight_def]
          dsimp only at hH ⊢
          omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ c
          (rootF_mul_mem_oddSquareFree hq ⟨i, m, h.1⟩ hih))
      · refine mem_of_qcomm_mul_mem hfr (s := 1) ?_
        rw [one_smul, rootE_comm_rootF_of_le' ħ h.1 h.2.2 h.2.1.le, sub_self, zero_mul]
        exact Submodule.zero_mem _
      · refine mem_of_qcomm_mul_mem hfr (s := 1) ?_
        rw [one_smul, rootE_comm_rootF_of_le' ħ h.1 h.2.2 h.2.1.le, sub_self, zero_mul]
        exact Submodule.zero_mem _

/-- Stage 2 (raising): `oddSquareFreeOrderedSubmodule` is closed under left multiplication by
`E_{ij}`. -/
theorem rootE_mul_mem_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (p : PosRootIdx M N)
    {y : UqGlMN ħ M N} (hy : y ∈ oddSquareFreeOrderedSubmodule ħ M N) :
    rootE ħ p.fst p.snd * y ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  refine Submodule.span_induction (p := fun z _ ↦
      rootE ħ p.fst p.snd * z ∈ oddSquareFreeOrderedSubmodule ħ M N) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨fs, X, es, _, _, rfl⟩
    exact rootE_mul_orderedMonomial_mem_oddSquareFree hq p fs X es
  · rw [mul_zero]; exact Submodule.zero_mem _
  · intro z₁ z₂ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
  · intro c z _ hz; rw [mul_smul_comm]; exact Submodule.smul_mem _ c hz

/-! ### Stage 3: PBW spanning theorems for `U_q(gl_{M|N})` -/

/-- The unit `1 = orderedMonomial ħ [] 0 []` lies in `oddSquareFreeOrderedSubmodule`. -/
theorem one_mem_oddSquareFreeOrderedSubmodule (ħ : ℂ) (M N : ℕ) :
    (1 : UqGlMN ħ M N) ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  rw [← orderedMonomial_nil_zero_nil ħ M N]
  exact Submodule.subset_span ⟨[], 0, [], List.Pairwise.nil, List.Pairwise.nil, rfl⟩

/-- Left multiplication by any Cartan–Weyl generator preserves `oddSquareFreeOrderedSubmodule`. -/
theorem evalCWGen_mul_mem_oddSquareFree {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (g : CWGen M N)
    {y : UqGlMN ħ M N} (hy : y ∈ oddSquareFreeOrderedSubmodule ħ M N) :
    evalCWGen ħ g * y ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  cases g with
  | e p => exact rootE_mul_mem_oddSquareFree hq p hy
  | f p => exact rootF_mul_mem_oddSquareFree hq p hy
  | k X => exact kGen_mul_mem_oddSquareFree hq X hy

/-- Main PBW spanning theorem (odd-square-free refinement, `arXiv.tex` lines 261–266, 786):
at a generic deformation parameter `q = exp ħ`, the odd-square-free lexicographically ordered
monomials `F_{i_1 j_1} ⋯ F_{i_r j_r} q^X E_{m_1 n_1} ⋯ E_{m_s n_s}` span `U_q(gl_{M|N})` over
`ℂ`. -/
theorem pbw_oddSquareFree_span_eq_top {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) (M N : ℕ) :
    oddSquareFreeOrderedSubmodule ħ M N = ⊤ := by
  have hstab : ∀ x : UqGlMN ħ M N, ∀ y ∈ oddSquareFreeOrderedSubmodule ħ M N,
      x * y ∈ oddSquareFreeOrderedSubmodule ħ M N := by
    intro x
    refine uqGlMN_induction (motive := fun z ↦
        ∀ y ∈ oddSquareFreeOrderedSubmodule ħ M N, z * y ∈ oddSquareFreeOrderedSubmodule ħ M N)
      ?_ ?_ ?_ ?_ ?_ ?_ x
    · intro c y hy
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact Submodule.smul_mem _ c hy
    · intro i y hy
      have hi : (⟨i.val, by omega⟩ : Fin (M + N)) < ⟨i.val + 1, by omega⟩ := by
        simp [Fin.lt_def]
      rw [← rootE_succ ħ i]
      exact rootE_mul_mem_oddSquareFree hq ⟨⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, hi⟩ hy
    · intro i y hy
      have hi : (⟨i.val, by omega⟩ : Fin (M + N)) < ⟨i.val + 1, by omega⟩ := by
        simp [Fin.lt_def]
      rw [← rootF_succ ħ i]
      exact rootF_mul_mem_oddSquareFree hq ⟨⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩, hi⟩ hy
    · intro X y hy
      exact kGen_mul_mem_oddSquareFree hq X hy
    · intro a b ha hb y hy
      rw [mul_assoc]
      exact ha _ (hb _ hy)
    · intro a b ha hb y hy
      rw [add_mul]
      exact Submodule.add_mem _ (ha _ hy) (hb _ hy)
  refine eq_top_iff.mpr fun x _ ↦ ?_
  simpa only [mul_one] using hstab x 1 (one_mem_oddSquareFreeOrderedSubmodule ħ M N)

/-- Main PBW spanning theorem (`arXiv.tex` lines 261–266, eq. `(\ref{41c})`, and line 786):
at a generic deformation parameter `q = exp ħ`, the lexicographically ordered PBW monomials span
`U_q(gl_{M|N})` over `ℂ`. -/
theorem pbw_span_eq_top {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M N : ℕ) : orderedSubmodule ħ M N = ⊤ :=
  top_unique (pbw_oddSquareFree_span_eq_top hq M N ▸
    oddSquareFreeOrderedSubmodule_le_orderedSubmodule ħ M N)

/-- Every monomial in the Cartan–Weyl generators lies in the `ℂ`-span of odd-square-free ordered
PBW monomials (`arXiv.tex` lines 265, 786). -/
theorem pbw_cwWord_mem_oddSquareFreeOrderedSubmodule {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (w : List (CWGen M N)) :
    evalCWWord ħ w ∈ oddSquareFreeOrderedSubmodule ħ M N := by
  induction w with
  | nil => exact one_mem_oddSquareFreeOrderedSubmodule ħ M N
  | cons g gs ih => exact evalCWGen_mul_mem_oddSquareFree hq g ih

/-- Every monomial in the Cartan–Weyl generators can be written as a finite `ℂ`-linear combination
of ordered monomials `(\ref{41c})` (`arXiv.tex` lines 265, 786). -/
theorem pbw_cwWord_mem_orderedSubmodule {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) {M N : ℕ} (w : List (CWGen M N)) :
    evalCWWord ħ w ∈ orderedSubmodule ħ M N :=
  oddSquareFreeOrderedSubmodule_le_orderedSubmodule ħ M N
    (pbw_cwWord_mem_oddSquareFreeOrderedSubmodule hq w)

end Papers.arxiv_2301_08574
