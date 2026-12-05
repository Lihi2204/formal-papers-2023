module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "On Program Completion,
   with an Application to the Sum and Product Puzzle", arXiv:2305.15360,
   https://arxiv.org/abs/2305.15360. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15360.MainLemma

/-!
# Section 4: Application to the Sum and Product Puzzle

This file formalizes Sections 4.1–4.3 (axioms, reverse completion, and unique stable model) of
Lifschitz, *On Program Completion, with an Application to the Sum and Product Puzzle*
(`arXiv:2305.15360`):

* **Section 4.1 (Axioms `(ax1)`–`(ax8)`)**: Formalization of Jayadev Misra's eight first-order
  axioms over the integers (`puzzleAx1`–`puzzleAx8`), the canonical arithmetic predicates
  (`puzzleB0`–`puzzleB3`, `puzzlePuzzling0`–`puzzlePuzzling2`, `puzzlePossiblyEasy`), and the
  uniqueness theorem `puzzleAxioms_unique` showing that `(ax1)`–`(ax8)` uniquely define all eight
  predicates over `ℤ`.
* **Section 4.2 (Reverse completion `(sp)`)**: The 8-rule regular program `sumProductProgram`
  (equation `(sp)`), proof of its tightness (`sumProductProgram_isTight`), and proofs that each
  arithmetic completed definition of `sumProductProgram` is logically equivalent to the universal
  closure of the corresponding axiom (`arithCompletedDef_sp_equiv_ax1`–`ax8`, combined in
  `sumProductProgram_arithComp_equiv_axioms`).
* **Section 4.3 (Unique stable model)**: Using `theorem2` and tightness, proof that
  `sumProductProgram` has a unique stable model `sumProductStableModel`
  (`sumProductProgram_unique_stableModel`). See `SumProductSolution.lean` for the kernel-verified
  arithmetic computation showing `b3(4, 13)` is the unique `b3`-atom in this stable model.
-/

public section

namespace Papers.arxiv_2305_15360

universe v w

/-! ### Predicate Signature for the Sum and Product Puzzle -/

/-- The eight predicate symbols of the Sum and Product Puzzle (equation `(preds)`). -/
inductive PuzzleSym : Type
  | b0
  | puzzling0
  | possiblyEasy
  | b1
  | puzzling1
  | b2
  | puzzling2
  | b3
  deriving DecidableEq, Repr

/-- Topological rank of each puzzle predicate symbol (increasing along definitions). -/
@[expose]
def PuzzleSym.rank : PuzzleSym → ℕ
  | .b0 => 0
  | .puzzling0 => 1
  | .possiblyEasy => 2
  | .b1 => 3
  | .puzzling1 => 4
  | .b2 => 5
  | .puzzling2 => 6
  | .b3 => 7

private theorem PuzzleSym.rank_injective : Function.Injective PuzzleSym.rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | simp [PuzzleSym.rank] at h

/-- Linear order on `PuzzleSym` induced by `PuzzleSym.rank`. -/
@[instance_reducible]
def PuzzleSym.instLinearOrder : LinearOrder PuzzleSym :=
  LinearOrder.lift' PuzzleSym.rank PuzzleSym.rank_injective

/-- Scoped linear order on `PuzzleSym`. -/
scoped instance instLinearOrderPuzzleSym : LinearOrder PuzzleSym :=
  PuzzleSym.instLinearOrder

/-- The eight `(name, arity)` predicate symbols listed in `(preds)`. -/
@[expose]
def puzzlePredSyms : List (PredSym PuzzleSym) :=
  [⟨.b0, 2⟩, ⟨.puzzling0, 1⟩, ⟨.possiblyEasy, 1⟩, ⟨.b1, 2⟩,
   ⟨.puzzling1, 1⟩, ⟨.b2, 2⟩, ⟨.puzzling2, 1⟩, ⟨.b3, 2⟩]

/-! ### Section 4.1: Canonical Predicates and Axioms `(ax1)`–`(ax8)` -/

/-- Axiom `(ax1)` predicate: `1 < m < n ∧ m + n ≤ 100`. -/
@[expose]
def puzzleB0 (m n : ℤ) : Prop :=
  1 < m ∧ m < n ∧ m + n ≤ 100

/-- Axiom `(ax2)` predicate: `i` is puzzling at time 0. -/
@[expose]
def puzzlePuzzling0 (i : ℤ) : Prop :=
  ∃ j₁ k₁ j₂ k₂ : ℤ,
    puzzleB0 j₁ k₁ ∧ puzzleB0 j₂ k₂ ∧ i = j₁ * k₁ ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂

/-- Axiom `(ax3)` predicate: `i` is possibly easy. -/
@[expose]
def puzzlePossiblyEasy (i : ℤ) : Prop :=
  ∃ j k : ℤ, puzzleB0 j k ∧ i = j + k ∧ ¬ puzzlePuzzling0 (j * k)

/-- Axiom `(ax4)` predicate: step-1 possible solutions. -/
@[expose]
def puzzleB1 (m n : ℤ) : Prop :=
  puzzleB0 m n ∧ ¬ puzzlePossiblyEasy (m + n)

/-- Axiom `(ax5)` predicate: `i` is puzzling at time 1. -/
@[expose]
def puzzlePuzzling1 (i : ℤ) : Prop :=
  ∃ j₁ k₁ j₂ k₂ : ℤ,
    puzzleB1 j₁ k₁ ∧ puzzleB1 j₂ k₂ ∧ i = j₁ * k₁ ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂

/-- Axiom `(ax6)` predicate: step-2 possible solutions. -/
@[expose]
def puzzleB2 (m n : ℤ) : Prop :=
  puzzleB1 m n ∧ ¬ puzzlePuzzling1 (m * n)

/-- Axiom `(ax7)` predicate: `i` is puzzling at time 2. -/
@[expose]
def puzzlePuzzling2 (i : ℤ) : Prop :=
  ∃ j₁ k₁ j₂ k₂ : ℤ,
    puzzleB2 j₁ k₁ ∧ puzzleB2 j₂ k₂ ∧ i = j₁ + k₁ ∧ j₁ + k₁ = j₂ + k₂ ∧ j₁ ≠ j₂

/-- Axiom `(ax8)` predicate: step-3 possible solutions. -/
@[expose]
def puzzleB3 (m n : ℤ) : Prop :=
  puzzleB2 m n ∧ ¬ puzzlePuzzling2 (m + n)

/-- Shorthand for an integer variable `⟨k⟩` embedded as a general term over `PuzzleSym`. -/
abbrev spIntVar (k : ℕ) : GenTerm PuzzleSym := .ofInt (.var ⟨k⟩)

/-- Shorthand for the integer sum `I_k + I_l` embedded as a general term over `PuzzleSym`. -/
abbrev spIntAdd (k l : ℕ) : GenTerm PuzzleSym := .ofInt (.binOp .add (.var ⟨k⟩) (.var ⟨l⟩))

/-- Shorthand for the integer product `I_k * I_l` embedded as a general term over `PuzzleSym`. -/
abbrev spIntMul (k l : ℕ) : GenTerm PuzzleSym := .ofInt (.binOp .mul (.var ⟨k⟩) (.var ⟨l⟩))

/-- First-order axiom `(ax1)`:
$b_0(M, N) \leftrightarrow 1 < M \land M < N \land M + N \le 100$. -/
@[expose]
def puzzleAx1 : Formula PuzzleSym :=
  .iff (.atom .b0 [spIntVar 0, spIntVar 1])
    (.conj (.cmp .lt (.ofInt (.num 1)) (spIntVar 0))
      (.conj (.cmp .lt (spIntVar 0) (spIntVar 1))
        (.cmp .le (spIntAdd 0 1) (.ofInt (.num 100)))))

/-- First-order axiom `(ax2)`:
$\mathrm{puzzling}_0(I) \leftrightarrow \exists J_1 K_1 J_2 K_2\,
(b_0(J_1, K_1) \land b_0(J_2, K_2) \land I = J_1 \times K_1 \land
J_1 \times K_1 = J_2 \times K_2 \land J_1 \neq J_2)$. -/
@[expose]
def puzzleAx2 : Formula PuzzleSym :=
  .iff (.atom .puzzling0 [spIntVar 0])
    (Formula.existsInts [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
      (.conj (.atom .b0 [spIntVar 1, spIntVar 2])
        (.conj (.atom .b0 [spIntVar 3, spIntVar 4])
          (.conj (.eq (spIntVar 0) (spIntMul 1 2))
            (.conj (.eq (spIntMul 1 2) (spIntMul 3 4))
              (.cmp .ne (spIntVar 1) (spIntVar 3)))))))

/-- First-order axiom `(ax3)`:
$\mathrm{possibly\_easy}(I) \leftrightarrow \exists J K\,
(b_0(J, K) \land I = J + K \land \neg \mathrm{puzzling}_0(J \times K))$. -/
@[expose]
def puzzleAx3 : Formula PuzzleSym :=
  .iff (.atom .possiblyEasy [spIntVar 0])
    (Formula.existsInts [⟨1⟩, ⟨2⟩]
      (.conj (.atom .b0 [spIntVar 1, spIntVar 2])
        (.conj (.eq (spIntVar 0) (spIntAdd 1 2))
          (.neg (.atom .puzzling0 [spIntMul 1 2])))))

/-- First-order axiom `(ax4)`:
$b_1(M, N) \leftrightarrow b_0(M, N) \land \neg \mathrm{possibly\_easy}(M + N)$. -/
@[expose]
def puzzleAx4 : Formula PuzzleSym :=
  .iff (.atom .b1 [spIntVar 0, spIntVar 1])
    (.conj (.atom .b0 [spIntVar 0, spIntVar 1])
      (.neg (.atom .possiblyEasy [spIntAdd 0 1])))

/-- First-order axiom `(ax5)`:
$\mathrm{puzzling}_1(I) \leftrightarrow \exists J_1 K_1 J_2 K_2\,
(b_1(J_1, K_1) \land b_1(J_2, K_2) \land I = J_1 \times K_1 \land
J_1 \times K_1 = J_2 \times K_2 \land J_1 \neq J_2)$. -/
@[expose]
def puzzleAx5 : Formula PuzzleSym :=
  .iff (.atom .puzzling1 [spIntVar 0])
    (Formula.existsInts [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
      (.conj (.atom .b1 [spIntVar 1, spIntVar 2])
        (.conj (.atom .b1 [spIntVar 3, spIntVar 4])
          (.conj (.eq (spIntVar 0) (spIntMul 1 2))
            (.conj (.eq (spIntMul 1 2) (spIntMul 3 4))
              (.cmp .ne (spIntVar 1) (spIntVar 3)))))))

/-- First-order axiom `(ax6)`:
$b_2(M, N) \leftrightarrow b_1(M, N) \land \neg \mathrm{puzzling}_1(M \times N)$. -/
@[expose]
def puzzleAx6 : Formula PuzzleSym :=
  .iff (.atom .b2 [spIntVar 0, spIntVar 1])
    (.conj (.atom .b1 [spIntVar 0, spIntVar 1])
      (.neg (.atom .puzzling1 [spIntMul 0 1])))

/-- First-order axiom `(ax7)`:
$\mathrm{puzzling}_2(I) \leftrightarrow \exists J_1 K_1 J_2 K_2\,
(b_2(J_1, K_1) \land b_2(J_2, K_2) \land I = J_1 + K_1 \land
J_1 + K_1 = J_2 + K_2 \land J_1 \neq J_2)$. -/
@[expose]
def puzzleAx7 : Formula PuzzleSym :=
  .iff (.atom .puzzling2 [spIntVar 0])
    (Formula.existsInts [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
      (.conj (.atom .b2 [spIntVar 1, spIntVar 2])
        (.conj (.atom .b2 [spIntVar 3, spIntVar 4])
          (.conj (.eq (spIntVar 0) (spIntAdd 1 2))
            (.conj (.eq (spIntAdd 1 2) (spIntAdd 3 4))
              (.cmp .ne (spIntVar 1) (spIntVar 3)))))))

/-- First-order axiom `(ax8)`:
$b_3(M, N) \leftrightarrow b_2(M, N) \land \neg \mathrm{puzzling}_2(M + N)$. -/
@[expose]
def puzzleAx8 : Formula PuzzleSym :=
  .iff (.atom .b3 [spIntVar 0, spIntVar 1])
    (.conj (.atom .b2 [spIntVar 0, spIntVar 1])
      (.neg (.atom .puzzling2 [spIntAdd 0 1])))

/-- The theory consisting of the universal closures of axioms `(ax1)`–`(ax8)`. -/
@[expose]
def puzzleAxioms : Set (Formula PuzzleSym) :=
  {puzzleAx1.universalClosure, puzzleAx2.universalClosure, puzzleAx3.universalClosure,
   puzzleAx4.universalClosure, puzzleAx5.universalClosure, puzzleAx6.universalClosure,
   puzzleAx7.universalClosure, puzzleAx8.universalClosure}

/-- **Unique definability of `(ax1)`–`(ax8)` over `ℤ`** (Section 4.1, lines 505–515):
Since `(ax1)`–`(ax8)` form a chain of explicit definitions, any eight predicates on `ℤ`
satisfying `(ax1)`–`(ax8)` with standard `+`, `×`, `<`, `≤` coincide with the canonical
predicates `puzzleB0`–`puzzleB3`, `puzzlePuzzling0`–`puzzlePuzzling2`, `puzzlePossiblyEasy`. -/
theorem puzzleAxioms_unique
    (B0 B1 B2 B3 : ℤ → ℤ → Prop) (P0 P1 P2 PE : ℤ → Prop)
    (h1 : ∀ m n, B0 m n ↔ 1 < m ∧ m < n ∧ m + n ≤ 100)
    (h2 : ∀ i, P0 i ↔ ∃ j₁ k₁ j₂ k₂, B0 j₁ k₁ ∧ B0 j₂ k₂ ∧
      i = j₁ * k₁ ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂)
    (h3 : ∀ i, PE i ↔ ∃ j k, B0 j k ∧ i = j + k ∧ ¬ P0 (j * k))
    (h4 : ∀ m n, B1 m n ↔ B0 m n ∧ ¬ PE (m + n))
    (h5 : ∀ i, P1 i ↔ ∃ j₁ k₁ j₂ k₂, B1 j₁ k₁ ∧ B1 j₂ k₂ ∧
      i = j₁ * k₁ ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂)
    (h6 : ∀ m n, B2 m n ↔ B1 m n ∧ ¬ P1 (m * n))
    (h7 : ∀ i, P2 i ↔ ∃ j₁ k₁ j₂ k₂, B2 j₁ k₁ ∧ B2 j₂ k₂ ∧
      i = j₁ + k₁ ∧ j₁ + k₁ = j₂ + k₂ ∧ j₁ ≠ j₂)
    (h8 : ∀ m n, B3 m n ↔ B2 m n ∧ ¬ P2 (m + n)) :
    (∀ m n, B0 m n ↔ puzzleB0 m n) ∧
    (∀ i, P0 i ↔ puzzlePuzzling0 i) ∧
    (∀ i, PE i ↔ puzzlePossiblyEasy i) ∧
    (∀ m n, B1 m n ↔ puzzleB1 m n) ∧
    (∀ i, P1 i ↔ puzzlePuzzling1 i) ∧
    (∀ m n, B2 m n ↔ puzzleB2 m n) ∧
    (∀ i, P2 i ↔ puzzlePuzzling2 i) ∧
    (∀ m n, B3 m n ↔ puzzleB3 m n) := by
  have eB0 : ∀ m n, B0 m n ↔ puzzleB0 m n := h1
  have eP0 : ∀ i, P0 i ↔ puzzlePuzzling0 i := fun i => by
    rw [h2 i]; unfold puzzlePuzzling0
    exact exists_congr fun j₁ => exists_congr fun k₁ => exists_congr fun j₂ =>
      exists_congr fun k₂ => and_congr (eB0 j₁ k₁) (and_congr (eB0 j₂ k₂) Iff.rfl)
  have ePE : ∀ i, PE i ↔ puzzlePossiblyEasy i := fun i => by
    rw [h3 i]; unfold puzzlePossiblyEasy
    exact exists_congr fun j => exists_congr fun k =>
      and_congr (eB0 j k) (and_congr Iff.rfl (not_congr (eP0 (j * k))))
  have eB1 : ∀ m n, B1 m n ↔ puzzleB1 m n := fun m n => by
    rw [h4 m n]; exact and_congr (eB0 m n) (not_congr (ePE (m + n)))
  have eP1 : ∀ i, P1 i ↔ puzzlePuzzling1 i := fun i => by
    rw [h5 i]; unfold puzzlePuzzling1
    exact exists_congr fun j₁ => exists_congr fun k₁ => exists_congr fun j₂ =>
      exists_congr fun k₂ => and_congr (eB1 j₁ k₁) (and_congr (eB1 j₂ k₂) Iff.rfl)
  have eB2 : ∀ m n, B2 m n ↔ puzzleB2 m n := fun m n => by
    rw [h6 m n]; exact and_congr (eB1 m n) (not_congr (eP1 (m * n)))
  have eP2 : ∀ i, P2 i ↔ puzzlePuzzling2 i := fun i => by
    rw [h7 i]; unfold puzzlePuzzling2
    exact exists_congr fun j₁ => exists_congr fun k₁ => exists_congr fun j₂ =>
      exists_congr fun k₂ => and_congr (eB2 j₁ k₁) (and_congr (eB2 j₂ k₂) Iff.rfl)
  have eB3 : ∀ m n, B3 m n ↔ puzzleB3 m n := fun m n => by
    rw [h8 m n]; exact and_congr (eB2 m n) (not_congr (eP2 (m + n)))
  exact ⟨eB0, eP0, ePE, eB1, eP1, eB2, eP2, eB3⟩

/-! ### Section 4.2: Reverse Completion Regular Program `(sp)` -/

/-- Shorthand for a general variable `⟨k⟩` as a regular argument over `PuzzleSym`. -/
abbrev spGenVar (k : ℕ) : RegularArg PuzzleSym := .term (.var ⟨k⟩)

/-- Shorthand for the sum `X_k + X_l` as a regular argument over `PuzzleSym`. -/
abbrev spGenAdd (k l : ℕ) : RegularArg PuzzleSym :=
  .term (.binOp .add (.var ⟨k⟩) (.var ⟨l⟩))

/-- Shorthand for the product `X_k * X_l` as a regular argument over `PuzzleSym`. -/
abbrev spGenMul (k l : ℕ) : RegularArg PuzzleSym :=
  .term (.binOp .mul (.var ⟨k⟩) (.var ⟨l⟩))

/-- Rule 1 of `(sp)`: $b_0(XM, XN) \leftarrow 1 < XM \land XM < XN \land XM + XN \le 100$. -/
@[expose]
def spRuleB0 : RegularRule PuzzleSym :=
  { head := .basic ⟨.b0, [spGenVar 0, spGenVar 1]⟩
    body := [.comp (.cmp .lt (.term (.num 1)) (spGenVar 0)),
             .comp (.cmp .lt (spGenVar 0) (spGenVar 1)),
             .comp (.cmp .le (spGenAdd 0 1) (.term (.num 100)))] }

/-- Rule 2 of `(sp)`: defining rule for `puzzling0`. -/
@[expose]
def spRulePuzzling0 : RegularRule PuzzleSym :=
  { head := .basic ⟨.puzzling0, [spGenVar 0]⟩
    body := [.posAtom ⟨.b0, [spGenVar 1, spGenVar 2]⟩,
             .posAtom ⟨.b0, [spGenVar 3, spGenVar 4]⟩,
             .comp (.cmp .eq (spGenVar 0) (spGenMul 1 2)),
             .comp (.cmp .eq (spGenMul 1 2) (spGenMul 3 4)),
             .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] }

/-- Rule 3 of `(sp)`: defining rule for `possiblyEasy`. -/
@[expose]
def spRulePossiblyEasy : RegularRule PuzzleSym :=
  { head := .basic ⟨.possiblyEasy, [spGenVar 0]⟩
    body := [.posAtom ⟨.b0, [spGenVar 1, spGenVar 2]⟩,
             .comp (.cmp .eq (spGenVar 0) (spGenAdd 1 2)),
             .negAtom ⟨.puzzling0, [spGenMul 1 2]⟩] }

/-- Rule 4 of `(sp)`: defining rule for `b1`. -/
@[expose]
def spRuleB1 : RegularRule PuzzleSym :=
  { head := .basic ⟨.b1, [spGenVar 0, spGenVar 1]⟩
    body := [.posAtom ⟨.b0, [spGenVar 0, spGenVar 1]⟩,
             .negAtom ⟨.possiblyEasy, [spGenAdd 0 1]⟩] }

/-- Rule 5 of `(sp)`: defining rule for `puzzling1`. -/
@[expose]
def spRulePuzzling1 : RegularRule PuzzleSym :=
  { head := .basic ⟨.puzzling1, [spGenVar 0]⟩
    body := [.posAtom ⟨.b1, [spGenVar 1, spGenVar 2]⟩,
             .posAtom ⟨.b1, [spGenVar 3, spGenVar 4]⟩,
             .comp (.cmp .eq (spGenVar 0) (spGenMul 1 2)),
             .comp (.cmp .eq (spGenMul 1 2) (spGenMul 3 4)),
             .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] }

/-- Rule 6 of `(sp)`: defining rule for `b2`. -/
@[expose]
def spRuleB2 : RegularRule PuzzleSym :=
  { head := .basic ⟨.b2, [spGenVar 0, spGenVar 1]⟩
    body := [.posAtom ⟨.b1, [spGenVar 0, spGenVar 1]⟩,
             .negAtom ⟨.puzzling1, [spGenMul 0 1]⟩] }

/-- Rule 7 of `(sp)`: defining rule for `puzzling2`. -/
@[expose]
def spRulePuzzling2 : RegularRule PuzzleSym :=
  { head := .basic ⟨.puzzling2, [spGenVar 0]⟩
    body := [.posAtom ⟨.b2, [spGenVar 1, spGenVar 2]⟩,
             .posAtom ⟨.b2, [spGenVar 3, spGenVar 4]⟩,
             .comp (.cmp .eq (spGenVar 0) (spGenAdd 1 2)),
             .comp (.cmp .eq (spGenAdd 1 2) (spGenAdd 3 4)),
             .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] }

/-- Rule 8 of `(sp)`: defining rule for `b3`. -/
@[expose]
def spRuleB3 : RegularRule PuzzleSym :=
  { head := .basic ⟨.b3, [spGenVar 0, spGenVar 1]⟩
    body := [.posAtom ⟨.b2, [spGenVar 0, spGenVar 1]⟩,
             .negAtom ⟨.puzzling2, [spGenAdd 0 1]⟩] }

/-- The 8-rule regular program `(sp)` (Section 4.2, lines 523–543) obtained by reverse completion
from axioms `(ax1)`–`(ax8)`. -/
@[expose]
def sumProductProgram : RegularProgram PuzzleSym :=
  [spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1,
   spRulePuzzling1, spRuleB2, spRulePuzzling2, spRuleB3]

private theorem posDepEdge_sp_rank_lt {p q : PredSym PuzzleSym}
    (h : posDepEdge sumProductProgram p q) : q.name.rank < p.name.rank := by
  rcases h with ⟨R, hR, hhead, a, ha, rfl⟩
  simp only [sumProductProgram, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [spRuleB0] at ha
  all_goals
    simp only [spRulePuzzling0, spRulePossiblyEasy, spRuleB1, spRulePuzzling1, spRuleB2,
      spRulePuzzling2, spRuleB3, RegularRule.headPredSym_mk, RuleHead.headPredSym_basic,
      RegularAtom.predSym_mk, Option.some.injEq] at hhead
    subst hhead
    simp only [spRulePuzzling0, spRulePossiblyEasy, spRuleB1, spRulePuzzling1, spRuleB2,
      spRulePuzzling2, spRuleB3, List.mem_cons, BodyElem.posAtom.injEq, List.not_mem_nil,
      or_false, reduceCtorEq] at ha
    first | (subst ha; decide) | (rcases ha with rfl | rfl <;> decide)

/-- The reverse-completion program `sumProductProgram` (`(sp)`) is tight: every edge in its
positive dependency graph strictly decreases `PuzzleSym.rank`. -/
theorem sumProductProgram_isTight : IsTight sumProductProgram := by
  refine ⟨fun ps hcycle => ?_⟩
  have hlt : ∀ p q, Relation.TransGen (posDepEdge sumProductProgram) p q →
      q.name.rank < p.name.rank := by
    intro p q h
    induction h with
    | single h1 => exact posDepEdge_sp_rank_lt h1
    | tail _ hstep ih => exact lt_trans (posDepEdge_sp_rank_lt hstep) ih
  exact Nat.lt_irrefl _ (hlt ps ps hcycle)

/-! ### Completed Definitions and Arithmetic Completed Definitions of `(sp)` -/

private theorem sp_no_constraints :
    ∀ R ∈ sumProductProgram, R.head ≠ .constraint := by
  intro R hR
  simp only [sumProductProgram, List.mem_cons, List.not_mem_nil, or_false] at hR
  rcases hR with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1, spRulePuzzling1, spRuleB2,
      spRulePuzzling2, spRuleB3]

private theorem spRuleB0_vars :
    spRuleB0.nonCritVars = [] ∧ spRuleB0.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩] ∧
      spRuleB0.criticalVars = [⟨0⟩, ⟨1⟩] := by
  simp [spRuleB0, List.dedup, List.pwFilter]

private theorem spRulePuzzling0_vars :
    spRulePuzzling0.nonCritVars = [⟨0⟩] ∧
      spRulePuzzling0.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] ∧
      spRulePuzzling0.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] := by
  simp [spRulePuzzling0, List.dedup, List.pwFilter]

private theorem spRulePossiblyEasy_vars :
    spRulePossiblyEasy.nonCritVars = [⟨0⟩] ∧
      spRulePossiblyEasy.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩] ∧
      spRulePossiblyEasy.criticalVars = [⟨1⟩, ⟨2⟩] := by
  simp [spRulePossiblyEasy, List.dedup, List.pwFilter]

private theorem spRuleB1_vars :
    spRuleB1.nonCritVars = [] ∧ spRuleB1.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩] ∧
      spRuleB1.criticalVars = [⟨0⟩, ⟨1⟩] := by
  simp [spRuleB1, List.dedup, List.pwFilter]

private theorem spRulePuzzling1_vars :
    spRulePuzzling1.nonCritVars = [⟨0⟩] ∧
      spRulePuzzling1.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] ∧
      spRulePuzzling1.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] := by
  simp [spRulePuzzling1, List.dedup, List.pwFilter]

private theorem spRuleB2_vars :
    spRuleB2.nonCritVars = [] ∧ spRuleB2.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩] ∧
      spRuleB2.criticalVars = [⟨0⟩, ⟨1⟩] := by
  simp [spRuleB2, List.dedup, List.pwFilter]

private theorem spRulePuzzling2_vars :
    spRulePuzzling2.nonCritVars = [⟨0⟩] ∧
      spRulePuzzling2.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] ∧
      spRulePuzzling2.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] := by
  simp [spRulePuzzling2, List.dedup, List.pwFilter]

private theorem spRuleB3_vars :
    spRuleB3.nonCritVars = [] ∧ spRuleB3.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩] ∧
      spRuleB3.criticalVars = [⟨0⟩, ⟨1⟩] := by
  simp [spRuleB3, List.dedup, List.pwFilter]

private theorem sp_freshGenVarIdx : freshGenVarIdx sumProductProgram.vars = 5 := by
  simp [sumProductProgram, spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1,
    spRulePuzzling1, spRuleB2, spRulePuzzling2, spRuleB3, List.dedup, List.pwFilter]

private theorem sp_freshIntVarIdx : freshIntVarIdx sumProductProgram.critIntVars = 5 := by
  simp [sumProductProgram, spRuleB0_vars.2.1, spRulePuzzling0_vars.2.1,
    spRulePossiblyEasy_vars.2.1, spRuleB1_vars.2.1, spRulePuzzling1_vars.2.1,
    spRuleB2_vars.2.1, spRulePuzzling2_vars.2.1, spRuleB3_vars.2.1, List.dedup, List.pwFilter]

private theorem sp_predSyms :
    ∀ ps : PredSym PuzzleSym, ps ∈ sumProductProgram.predSyms ↔ ps ∈ puzzlePredSyms := by
  intro ps
  simp [sumProductProgram, spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1,
    spRulePuzzling1, spRuleB2, spRulePuzzling2, spRuleB3, puzzlePredSyms]
  tauto

private theorem sp_mem_def_iff (R : RegularRule PuzzleSym) (ps : PredSym PuzzleSym) :
    R ∈ sumProductProgram.definitionOf ps ↔
      (ps = ⟨.b0, 2⟩ ∧ R = spRuleB0) ∨ (ps = ⟨.puzzling0, 1⟩ ∧ R = spRulePuzzling0) ∨
      (ps = ⟨.possiblyEasy, 1⟩ ∧ R = spRulePossiblyEasy) ∨ (ps = ⟨.b1, 2⟩ ∧ R = spRuleB1) ∨
      (ps = ⟨.puzzling1, 1⟩ ∧ R = spRulePuzzling1) ∨ (ps = ⟨.b2, 2⟩ ∧ R = spRuleB2) ∨
      (ps = ⟨.puzzling2, 1⟩ ∧ R = spRulePuzzling2) ∨ (ps = ⟨.b3, 2⟩ ∧ R = spRuleB3) := by
  rw [RegularProgram.mem_definitionOf_iff]
  simp only [sumProductProgram, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hh⟩ <;>
      simp only [spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1, spRulePuzzling1,
        spRuleB2, spRulePuzzling2, spRuleB3, RegularRule.headPredSym_mk, RuleHead.headPredSym_basic,
        RegularAtom.predSym_mk, List.length_cons, List.length_nil, Option.some.injEq] at hh <;>
      subst hh <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      exact ⟨by simp, by simp [spRuleB0, spRulePuzzling0, spRulePossiblyEasy, spRuleB1,
        spRulePuzzling1, spRuleB2, spRulePuzzling2, spRuleB3]⟩

private theorem sp_mem_def_b0 (R) : R ∈ sumProductProgram.definitionOf ⟨.b0, 2⟩ ↔ R = spRuleB0 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_puzzling0 (R) :
    R ∈ sumProductProgram.definitionOf ⟨.puzzling0, 1⟩ ↔ R = spRulePuzzling0 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_possiblyEasy (R) :
    R ∈ sumProductProgram.definitionOf ⟨.possiblyEasy, 1⟩ ↔ R = spRulePossiblyEasy := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_b1 (R) : R ∈ sumProductProgram.definitionOf ⟨.b1, 2⟩ ↔ R = spRuleB1 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_puzzling1 (R) :
    R ∈ sumProductProgram.definitionOf ⟨.puzzling1, 1⟩ ↔ R = spRulePuzzling1 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_b2 (R) : R ∈ sumProductProgram.definitionOf ⟨.b2, 2⟩ ↔ R = spRuleB2 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_puzzling2 (R) :
    R ∈ sumProductProgram.definitionOf ⟨.puzzling2, 1⟩ ↔ R = spRulePuzzling2 := by
  rw [sp_mem_def_iff]; simp
private theorem sp_mem_def_b3 (R) : R ∈ sumProductProgram.definitionOf ⟨.b3, 2⟩ ↔ R = spRuleB3 := by
  rw [sp_mem_def_iff]; simp

private theorem satisfies_natRuleDisjunct_b0 {M : TwoSortedStructure.{0, v, w} PuzzleSym}
    {ρ : Valuation M} {u₁ u₂ : GenTerm PuzzleSym}
    (hu₁ : ∀ k ∈ [0, 1], (⟨k⟩ : IntVar) ∉ u₁.intVars)
    (hu₂ : ∀ k ∈ [0, 1], (⟨k⟩ : IntVar) ∉ u₂.intVars) :
    Satisfies M ρ (natRuleDisjunct spRuleB0 canonicalRename [u₁, u₂]) ↔
      ∃ m n : M.IntDom,
        (M.cmp .lt (M.coeInt (M.num 1)) (M.coeInt m) ∧
         M.cmp .lt (M.coeInt m) (M.coeInt n) ∧
         M.cmp .le (M.coeInt (M.arith .add m n)) (M.coeInt (M.num 100))) ∧
        evalGenTerm M ρ u₁ = M.coeInt m ∧ evalGenTerm M ρ u₂ = M.coeInt n := by
  have hne01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  have h1 : ∀ m n : M.IntDom,
      evalGenTerm M ((ρ.updateInt ⟨0⟩ m).updateInt ⟨1⟩ n) u₁ = evalGenTerm M ρ u₁ := fun m n => by
    refine evalGenTerm_congr (fun _ _ => rfl) fun i hi => ?_
    have hi0 : i ≠ ⟨0⟩ := fun h => hu₁ 0 (by simp) (h ▸ hi)
    have hi1 : i ≠ ⟨1⟩ := fun h => hu₁ 1 (by simp) (h ▸ hi)
    rw [Valuation.updateInt_of_ne _ hi1, Valuation.updateInt_of_ne _ hi0]
  have h2 : ∀ m n : M.IntDom,
      evalGenTerm M ((ρ.updateInt ⟨0⟩ m).updateInt ⟨1⟩ n) u₂ = evalGenTerm M ρ u₂ := fun m n => by
    refine evalGenTerm_congr (fun _ _ => rfl) fun i hi => ?_
    have hi0 : i ≠ ⟨0⟩ := fun h => hu₂ 0 (by simp) (h ▸ hi)
    have hi1 : i ≠ ⟨1⟩ := fun h => hu₂ 1 (by simp) (h ▸ hi)
    rw [Valuation.updateInt_of_ne _ hi1, Valuation.updateInt_of_ne _ hi0]
  rw [natRuleDisjunct_eq_exists, natRuleFormula_basic (show spRuleB0.head = _ from rfl),
    spRuleB0_vars.1, spRuleB0_vars.2.1, spRuleB0_vars.2.2]
  simp only [Formula.existsGens_nil, Formula.existsInts_cons, Formula.existsInts_nil, spRuleB0,
    renameBody_cons, renameBody_nil, renameBodyElem_comp, renameComp_cmp, renameArg_term,
    renameTerm_num, renameTerm_var, renameTerm_binOp, renameIntTerm_var, Formula.tupleEq_cons_cons,
    Formula.tupleEq_nil_left, List.map_cons, List.map_nil, Formula.ofCmpOp_lt, Formula.ofCmpOp_le,
    canonicalRename_mk, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true,
    satisfies_existsInt, satisfies_conj, satisfies_cmp, satisfies_eq, satisfies_truth, and_true]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [h1, h2]
  simp only [evalGenTerm_ofInt, evalIntTerm_num, evalIntTerm_var, evalIntTerm_binOp,
    Valuation.updateInt_of_ne _ hne01, Valuation.updateInt_self]

private theorem satisfies_natRuleDisjunct_binary_neg {M : TwoSortedStructure.{0, v, w} PuzzleSym}
    {ρ : Valuation M} {p q r : PuzzleSym} {op : ArithOp} {u₁ u₂ : GenTerm PuzzleSym}
    (hu₁ : ∀ k ∈ [0, 1], (⟨k⟩ : IntVar) ∉ u₁.intVars)
    (hu₂ : ∀ k ∈ [0, 1], (⟨k⟩ : IntVar) ∉ u₂.intVars) :
    let R : RegularRule PuzzleSym :=
      { head := .basic ⟨p, [spGenVar 0, spGenVar 1]⟩
        body := [.posAtom ⟨q, [spGenVar 0, spGenVar 1]⟩,
                 .negAtom ⟨r, [.term (.binOp op (.var ⟨0⟩) (.var ⟨1⟩))]⟩] }
    R.nonCritVars = [] → R.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩] →
    R.criticalVars = [⟨0⟩, ⟨1⟩] →
    (Satisfies M ρ (natRuleDisjunct R canonicalRename [u₁, u₂]) ↔
      ∃ m n : M.IntDom,
        (M.pred q [M.coeInt m, M.coeInt n] ∧ ¬ M.pred r [M.coeInt (M.arith op m n)]) ∧
        evalGenTerm M ρ u₁ = M.coeInt m ∧ evalGenTerm M ρ u₂ = M.coeInt n) := by
  intro R hnc hci hc
  have hne01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  have h1 : ∀ m n : M.IntDom,
      evalGenTerm M ((ρ.updateInt ⟨0⟩ m).updateInt ⟨1⟩ n) u₁ = evalGenTerm M ρ u₁ := fun m n => by
    refine evalGenTerm_congr (fun _ _ => rfl) fun i hi => ?_
    have hi0 : i ≠ ⟨0⟩ := fun h => hu₁ 0 (by simp) (h ▸ hi)
    have hi1 : i ≠ ⟨1⟩ := fun h => hu₁ 1 (by simp) (h ▸ hi)
    rw [Valuation.updateInt_of_ne _ hi1, Valuation.updateInt_of_ne _ hi0]
  have h2 : ∀ m n : M.IntDom,
      evalGenTerm M ((ρ.updateInt ⟨0⟩ m).updateInt ⟨1⟩ n) u₂ = evalGenTerm M ρ u₂ := fun m n => by
    refine evalGenTerm_congr (fun _ _ => rfl) fun i hi => ?_
    have hi0 : i ≠ ⟨0⟩ := fun h => hu₂ 0 (by simp) (h ▸ hi)
    have hi1 : i ≠ ⟨1⟩ := fun h => hu₂ 1 (by simp) (h ▸ hi)
    rw [Valuation.updateInt_of_ne _ hi1, Valuation.updateInt_of_ne _ hi0]
  rw [natRuleDisjunct_eq_exists, natRuleFormula_basic (show R.head = _ from rfl), hnc, hci, hc]
  simp only [Formula.existsGens_nil, Formula.existsInts_cons, Formula.existsInts_nil, R,
    renameBody_cons, renameBody_nil, renameBodyElem_posAtom, renameBodyElem_negAtom,
    renameAtom_mk, renameArg_term, renameTerm_var, renameTerm_binOp, renameIntTerm_var,
    Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left, List.map_cons, List.map_nil,
    canonicalRename_mk, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true,
    satisfies_existsInt, satisfies_conj, satisfies_atom, satisfies_neg, satisfies_eq,
    satisfies_truth, and_true]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [h1, h2]
  simp only [evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp,
    Valuation.updateInt_of_ne _ hne01, Valuation.updateInt_self]

private theorem satisfies_natRuleDisjunct_puzzling {M : TwoSortedStructure.{0, v, w} PuzzleSym}
    {ρ : Valuation M} {p q : PuzzleSym} {op : ArithOp} {u : GenTerm PuzzleSym}
    (huG : (⟨0⟩ : GenVar) ∉ u.genVars)
    (huI : ∀ k ∈ [1, 2, 3, 4], (⟨k⟩ : IntVar) ∉ u.intVars) :
    let R : RegularRule PuzzleSym :=
      { head := .basic ⟨p, [spGenVar 0]⟩
        body := [.posAtom ⟨q, [spGenVar 1, spGenVar 2]⟩,
                 .posAtom ⟨q, [spGenVar 3, spGenVar 4]⟩,
                 .comp (.cmp .eq (spGenVar 0) (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))),
                 .comp (.cmp .eq (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))
                   (.term (.binOp op (.var ⟨3⟩) (.var ⟨4⟩)))),
                 .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] }
    R.nonCritVars = [⟨0⟩] → R.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] →
    R.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] →
    (Satisfies M ρ (natRuleDisjunct R canonicalRename [u]) ↔
      ∃ j₁ k₁ j₂ k₂ : M.IntDom,
        M.pred q [M.coeInt j₁, M.coeInt k₁] ∧
        M.pred q [M.coeInt j₂, M.coeInt k₂] ∧
        evalGenTerm M ρ u = M.coeInt (M.arith op j₁ k₁) ∧
        M.coeInt (M.arith op j₁ k₁) = M.coeInt (M.arith op j₂ k₂) ∧
        M.cmp .ne (M.coeInt j₁) (M.coeInt j₂)) := by
  intro R hnc hci hc
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  have h13 : (⟨1⟩ : IntVar) ≠ ⟨3⟩ := by intro h; cases h
  have h14 : (⟨1⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h23 : (⟨2⟩ : IntVar) ≠ ⟨3⟩ := by intro h; cases h
  have h24 : (⟨2⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h34 : (⟨3⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h0not : (⟨0⟩ : GenVar) ∉ ([⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩] : List GenVar) := by simp
  have huEq : ∀ (x : M.Gen) (j₁ k₁ j₂ k₂ : M.IntDom),
      evalGenTerm M (((((ρ.updateGen ⟨0⟩ x).updateInt ⟨1⟩ j₁).updateInt ⟨2⟩ k₁).updateInt
        ⟨3⟩ j₂).updateInt ⟨4⟩ k₂) u = evalGenTerm M ρ u := fun x j₁ k₁ j₂ k₂ => by
    refine evalGenTerm_congr (fun g hg => ?_) (fun i hi => ?_)
    · have hg0 : g ≠ ⟨0⟩ := fun h => huG (h ▸ hg)
      simp [Valuation.updateGen_of_ne _ hg0]
    · have hi1 : i ≠ ⟨1⟩ := fun h => huI 1 (by simp) (h ▸ hi)
      have hi2 : i ≠ ⟨2⟩ := fun h => huI 2 (by simp) (h ▸ hi)
      have hi3 : i ≠ ⟨3⟩ := fun h => huI 3 (by simp) (h ▸ hi)
      have hi4 : i ≠ ⟨4⟩ := fun h => huI 4 (by simp) (h ▸ hi)
      rw [Valuation.updateInt_of_ne _ hi4, Valuation.updateInt_of_ne _ hi3,
        Valuation.updateInt_of_ne _ hi2, Valuation.updateInt_of_ne _ hi1,
        Valuation.updateGen_int]
  rw [natRuleDisjunct_eq_exists, natRuleFormula_basic (show R.head = _ from rfl), hnc, hci, hc]
  simp only [Formula.existsGens_cons, Formula.existsGens_nil, Formula.existsInts_cons,
    Formula.existsInts_nil, R, renameBody_cons, renameBody_nil, renameBodyElem_posAtom,
    renameBodyElem_comp, renameAtom_mk, renameComp_cmp, renameArg_term, renameTerm_var,
    renameTerm_binOp, renameIntTerm_var, Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left,
    List.map_cons, List.map_nil, Formula.ofCmpOp_eq, Formula.ofCmpOp_ne, canonicalRename_mk, h0not,
    ite_false, List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, ite_true,
    satisfies_existsGen, satisfies_existsInt, satisfies_conj, satisfies_atom, satisfies_eq,
    satisfies_cmp, satisfies_truth, and_true]
  constructor
  · rintro ⟨x, j₁, k₁, j₂, k₂, hbody, hux⟩
    rw [huEq] at hux
    simp only [evalGenTerm_ofInt, evalGenTerm_var, evalIntTerm_var, evalIntTerm_binOp,
      Valuation.updateInt_gen, Valuation.updateGen_self, Valuation.updateInt_of_ne _ h14,
      Valuation.updateInt_of_ne _ h13, Valuation.updateInt_of_ne _ h12,
      Valuation.updateInt_of_ne _ h24, Valuation.updateInt_of_ne _ h23,
      Valuation.updateInt_of_ne _ h34, Valuation.updateInt_self] at hbody hux
    rcases hbody with ⟨hb1, hb2, hx1, heq, hne⟩
    exact ⟨j₁, k₁, j₂, k₂, hb1, hb2, hux.trans hx1, heq, hne⟩
  · rintro ⟨j₁, k₁, j₂, k₂, hb1, hb2, hu1, heq, hne⟩
    refine ⟨evalGenTerm M ρ u, j₁, k₁, j₂, k₂, ?_, ?_⟩
    · simp only [evalGenTerm_ofInt, evalGenTerm_var, evalIntTerm_var, evalIntTerm_binOp,
        Valuation.updateInt_gen, Valuation.updateGen_self, Valuation.updateInt_of_ne _ h14,
        Valuation.updateInt_of_ne _ h13, Valuation.updateInt_of_ne _ h12,
        Valuation.updateInt_of_ne _ h24, Valuation.updateInt_of_ne _ h23,
        Valuation.updateInt_of_ne _ h34, Valuation.updateInt_self]
      exact ⟨hb1, hb2, hu1, heq, hne⟩
    · rw [huEq]
      simp only [evalGenTerm_var, Valuation.updateInt_gen, Valuation.updateGen_self]

private theorem satisfies_natRuleDisjunct_possiblyEasy {M : TwoSortedStructure.{0, v, w} PuzzleSym}
    {ρ : Valuation M} {u : GenTerm PuzzleSym}
    (huG : (⟨0⟩ : GenVar) ∉ u.genVars)
    (huI : ∀ k ∈ [1, 2], (⟨k⟩ : IntVar) ∉ u.intVars) :
    Satisfies M ρ (natRuleDisjunct spRulePossiblyEasy canonicalRename [u]) ↔
      ∃ j k : M.IntDom,
        M.pred .b0 [M.coeInt j, M.coeInt k] ∧
        evalGenTerm M ρ u = M.coeInt (M.arith .add j k) ∧
        ¬ M.pred .puzzling0 [M.coeInt (M.arith .mul j k)] := by
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  have h0not : (⟨0⟩ : GenVar) ∉ ([⟨1⟩, ⟨2⟩] : List GenVar) := by simp
  have huEq : ∀ (x : M.Gen) (j k : M.IntDom),
      evalGenTerm M (((ρ.updateGen ⟨0⟩ x).updateInt ⟨1⟩ j).updateInt ⟨2⟩ k) u =
        evalGenTerm M ρ u := fun x j k => by
    refine evalGenTerm_congr (fun g hg => ?_) (fun i hi => ?_)
    · have hg0 : g ≠ ⟨0⟩ := fun h => huG (h ▸ hg)
      simp [Valuation.updateGen_of_ne _ hg0]
    · have hi1 : i ≠ ⟨1⟩ := fun h => huI 1 (by simp) (h ▸ hi)
      have hi2 : i ≠ ⟨2⟩ := fun h => huI 2 (by simp) (h ▸ hi)
      rw [Valuation.updateInt_of_ne _ hi2, Valuation.updateInt_of_ne _ hi1, Valuation.updateGen_int]
  rw [natRuleDisjunct_eq_exists,
    natRuleFormula_basic (show spRulePossiblyEasy.head = _ from rfl),
    spRulePossiblyEasy_vars.1, spRulePossiblyEasy_vars.2.1, spRulePossiblyEasy_vars.2.2]
  simp only [Formula.existsGens_cons, Formula.existsGens_nil, Formula.existsInts_cons,
    Formula.existsInts_nil, spRulePossiblyEasy, renameBody_cons, renameBody_nil,
    renameBodyElem_posAtom, renameBodyElem_negAtom, renameBodyElem_comp, renameAtom_mk,
    renameComp_cmp, renameArg_term, renameTerm_var, renameTerm_binOp, renameIntTerm_var,
    Formula.tupleEq_cons_cons, Formula.tupleEq_nil_left, List.map_cons, List.map_nil,
    Formula.ofCmpOp_eq, canonicalRename_mk, h0not, ite_false, List.mem_cons, List.not_mem_nil,
    or_false, or_true, true_or, ite_true, satisfies_existsGen, satisfies_existsInt, satisfies_conj,
    satisfies_atom, satisfies_neg, satisfies_eq, satisfies_truth, and_true]
  constructor
  · rintro ⟨x, j, k, hbody, hux⟩
    rw [huEq] at hux
    simp only [evalGenTerm_ofInt, evalGenTerm_var, evalIntTerm_var, evalIntTerm_binOp,
      Valuation.updateInt_gen, Valuation.updateGen_self, Valuation.updateInt_of_ne _ h12,
      Valuation.updateInt_self] at hbody hux
    rcases hbody with ⟨hb, hx, hnp⟩
    exact ⟨j, k, hb, hux.trans hx, hnp⟩
  · rintro ⟨j, k, hb, hu1, hnp⟩
    refine ⟨evalGenTerm M ρ u, j, k, ?_, ?_⟩
    · simp only [evalGenTerm_ofInt, evalGenTerm_var, evalIntTerm_var, evalIntTerm_binOp,
        Valuation.updateInt_gen, Valuation.updateGen_self, Valuation.updateInt_of_ne _ h12,
        Valuation.updateInt_self]
      exact ⟨hb, hu1, hnp⟩
    · rw [huEq]
      simp only [evalGenTerm_var, Valuation.updateInt_gen, Valuation.updateGen_self]

/-- Semantic characterization of `puzzleAx3` under a valuation `ρ`. -/
theorem satisfies_puzzleAx3_iff {M : TwoSortedStructure.{0, v, w} PuzzleSym} {ρ : Valuation M} :
    Satisfies M ρ puzzleAx3 ↔
      (M.pred .possiblyEasy [M.coeInt (ρ.int ⟨0⟩)] ↔
        ∃ j k : M.IntDom, M.pred .b0 [M.coeInt j, M.coeInt k] ∧
          M.coeInt (ρ.int ⟨0⟩) = M.coeInt (M.arith .add j k) ∧
          ¬ M.pred .puzzling0 [M.coeInt (M.arith .mul j k)]) := by
  have h01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  have h02 : (⟨0⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  simp only [puzzleAx3, Formula.existsInts_cons, Formula.existsInts_nil, satisfies_iff,
    satisfies_atom, satisfies_existsInt, satisfies_conj, satisfies_eq, satisfies_neg,
    List.map_cons, List.map_nil, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp,
    Valuation.updateInt_of_ne _ h02, Valuation.updateInt_of_ne _ h01,
    Valuation.updateInt_of_ne _ h12, Valuation.updateInt_self]

/-- Semantic characterization of `puzzleAx4` under a valuation `ρ`. -/
theorem satisfies_puzzleAx4_iff {M : TwoSortedStructure.{0, v, w} PuzzleSym} {ρ : Valuation M} :
    Satisfies M ρ puzzleAx4 ↔
      (M.pred .b1 [M.coeInt (ρ.int ⟨0⟩), M.coeInt (ρ.int ⟨1⟩)] ↔
        M.pred .b0 [M.coeInt (ρ.int ⟨0⟩), M.coeInt (ρ.int ⟨1⟩)] ∧
        ¬ M.pred .possiblyEasy [M.coeInt (M.arith .add (ρ.int ⟨0⟩) (ρ.int ⟨1⟩))]) := by
  simp only [puzzleAx4, satisfies_iff, satisfies_atom, satisfies_conj, satisfies_neg,
    List.map_cons, List.map_nil, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp]

/-- Arithmetic completed definition of `b0/2` in `(sp)` is logically equivalent to the universal
closure of `(ax1)` (Section 4.2, lines 570–578). -/
theorem arithCompletedDef_sp_equiv_ax1 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.b0, 2⟩) puzzleAx1.universalClosure := by
  intro M ρ
  rw [satisfies_arithCompletedDef_iff, satisfies_arithCompletedDefOf_iff, sp_freshIntVarIdx,
    satisfies_universalClosure_iff]
  have hblk : intVarBlock 5 2 = [⟨5⟩, ⟨6⟩] := rfl
  have h56 : (⟨5⟩ : IntVar) ≠ ⟨6⟩ := by intro h; cases h
  have h01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  rw [hblk]
  constructor
  · intro h ρ'
    have hinst := h [ρ'.int ⟨0⟩, ρ'.int ⟨1⟩] rfl
    simp only [sp_mem_def_b0, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_b0 (by simp) (by simp)] at hinst
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInts_cons,
      Valuation.updateInts_nil, Valuation.updateInt_of_ne _ h56, Valuation.updateInt_self] at hinst
    simp only [puzzleAx1, satisfies_iff, satisfies_atom, satisfies_conj, satisfies_cmp,
      List.map_cons, List.map_nil, evalGenTerm_ofInt, evalIntTerm_num, evalIntTerm_var,
      evalIntTerm_binOp]
    rw [hinst]
    constructor
    · rintro ⟨m, n, hbody, hm, hn⟩
      rw [M.coeInt.injective hm, M.coeInt.injective hn]
      exact hbody
    · intro hbody
      exact ⟨ρ'.int ⟨0⟩, ρ'.int ⟨1⟩, hbody, rfl, rfl⟩
  · intro h as has
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at has
    simp only [sp_mem_def_b0, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_b0 (by simp) (by simp)]
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInts_cons,
      Valuation.updateInts_nil, Valuation.updateInt_of_ne _ h56, Valuation.updateInt_self]
    have hinst := h ((ρ.updateInt ⟨0⟩ a).updateInt ⟨1⟩ b)
    simp only [puzzleAx1, satisfies_iff, satisfies_atom, satisfies_conj, satisfies_cmp,
      List.map_cons, List.map_nil, evalGenTerm_ofInt, evalIntTerm_num, evalIntTerm_var,
      evalIntTerm_binOp, Valuation.updateInt_of_ne _ h01, Valuation.updateInt_self] at hinst
    rw [hinst]
    constructor
    · intro hbody; exact ⟨a, b, hbody, rfl, rfl⟩
    · rintro ⟨m, n, hbody, hm, hn⟩
      rw [M.coeInt.injective hm, M.coeInt.injective hn]
      exact hbody

private theorem arithCompletedDef_sp_equiv_puzzling {p q : PuzzleSym} {op : ArithOp}
    {R : RegularRule PuzzleSym}
    (hR : R = { head := .basic ⟨p, [spGenVar 0]⟩
                body := [.posAtom ⟨q, [spGenVar 1, spGenVar 2]⟩,
                         .posAtom ⟨q, [spGenVar 3, spGenVar 4]⟩,
                         .comp (.cmp .eq (spGenVar 0) (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))),
                         .comp (.cmp .eq (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))
                           (.term (.binOp op (.var ⟨3⟩) (.var ⟨4⟩)))),
                         .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] })
    (hdef : ∀ R', R' ∈ sumProductProgram.definitionOf ⟨p, 1⟩ ↔ R' = R)
    (hnc : R.nonCritVars = [⟨0⟩])
    (hci : R.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩])
    (hc : R.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]) :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨p, 1⟩)
      (Formula.iff (.atom p [spIntVar 0])
        (Formula.existsInts [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
          (.conj (.atom q [spIntVar 1, spIntVar 2])
            (.conj (.atom q [spIntVar 3, spIntVar 4])
              (.conj (.eq (spIntVar 0) (.ofInt (.binOp op (.var ⟨1⟩) (.var ⟨2⟩))))
                (.conj (.eq (.ofInt (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))
                  (.ofInt (.binOp op (.var ⟨3⟩) (.var ⟨4⟩))))
                  (.cmp .ne (spIntVar 1) (spIntVar 3)))))))).universalClosure := by
  subst hR
  intro M ρ
  rw [satisfies_arithCompletedDef_iff, satisfies_arithCompletedDefOf_iff, sp_freshIntVarIdx,
    satisfies_universalClosure_iff]
  have hblk : intVarBlock 5 1 = [⟨5⟩] := rfl
  rw [hblk]
  have h12 : (⟨1⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  have h13 : (⟨1⟩ : IntVar) ≠ ⟨3⟩ := by intro h; cases h
  have h14 : (⟨1⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h23 : (⟨2⟩ : IntVar) ≠ ⟨3⟩ := by intro h; cases h
  have h24 : (⟨2⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h34 : (⟨3⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have h01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  have h02 : (⟨0⟩ : IntVar) ≠ ⟨2⟩ := by intro h; cases h
  have h03 : (⟨0⟩ : IntVar) ≠ ⟨3⟩ := by intro h; cases h
  have h04 : (⟨0⟩ : IntVar) ≠ ⟨4⟩ := by intro h; cases h
  have hax : ∀ ρ' : Valuation M,
      Satisfies M ρ'
        (Formula.iff (.atom p [spIntVar 0])
          (Formula.existsInts [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]
            (.conj (.atom q [spIntVar 1, spIntVar 2])
              (.conj (.atom q [spIntVar 3, spIntVar 4])
                (.conj (.eq (spIntVar 0) (.ofInt (.binOp op (.var ⟨1⟩) (.var ⟨2⟩))))
                  (.conj (.eq (.ofInt (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))
                    (.ofInt (.binOp op (.var ⟨3⟩) (.var ⟨4⟩))))
                    (.cmp .ne (spIntVar 1) (spIntVar 3)))))))) ↔
      (M.pred p [M.coeInt (ρ'.int ⟨0⟩)] ↔
        ∃ j₁ k₁ j₂ k₂ : M.IntDom,
          M.pred q [M.coeInt j₁, M.coeInt k₁] ∧ M.pred q [M.coeInt j₂, M.coeInt k₂] ∧
          M.coeInt (ρ'.int ⟨0⟩) = M.coeInt (M.arith op j₁ k₁) ∧
          M.coeInt (M.arith op j₁ k₁) = M.coeInt (M.arith op j₂ k₂) ∧
          M.cmp .ne (M.coeInt j₁) (M.coeInt j₂)) := fun ρ' => by
    simp only [Formula.existsInts_cons, Formula.existsInts_nil, satisfies_iff, satisfies_atom,
      satisfies_existsInt, satisfies_conj, satisfies_eq, satisfies_cmp, List.map_cons, List.map_nil,
      evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp, Valuation.updateInt_of_ne _ h04,
      Valuation.updateInt_of_ne _ h03, Valuation.updateInt_of_ne _ h02,
      Valuation.updateInt_of_ne _ h01, Valuation.updateInt_of_ne _ h14,
      Valuation.updateInt_of_ne _ h13, Valuation.updateInt_of_ne _ h12,
      Valuation.updateInt_of_ne _ h24, Valuation.updateInt_of_ne _ h23,
      Valuation.updateInt_of_ne _ h34, Valuation.updateInt_self]
  constructor
  · intro h ρ'
    rw [hax]
    have hinst := h [ρ'.int ⟨0⟩] rfl
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_puzzling (by simp) (by simp) hnc hci hc] at hinst
    simpa [Valuation.updateInts_cons, Valuation.updateInts_nil, Valuation.updateInt_self]
      using hinst
  · intro h as has
    rcases as with _ | ⟨a, _ | _⟩ <;> simp at has
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_puzzling (by simp) (by simp) hnc hci hc]
    have hinst := (hax (ρ.updateInt ⟨0⟩ a)).mp (h (ρ.updateInt ⟨0⟩ a))
    simpa [Valuation.updateInts_cons, Valuation.updateInts_nil, Valuation.updateInt_self]
      using hinst

/-- Arithmetic completed definition of `puzzling0/1` in `(sp)` is logically equivalent to the
universal closure of `(ax2)` (Section 4.2, lines 579–581). -/
theorem arithCompletedDef_sp_equiv_ax2 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.puzzling0, 1⟩) puzzleAx2.universalClosure :=
  arithCompletedDef_sp_equiv_puzzling rfl sp_mem_def_puzzling0 spRulePuzzling0_vars.1
    spRulePuzzling0_vars.2.1 spRulePuzzling0_vars.2.2

/-- Arithmetic completed definition of `possiblyEasy/1` in `(sp)` is logically equivalent to the
universal closure of `(ax3)`. -/
theorem arithCompletedDef_sp_equiv_ax3 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.possiblyEasy, 1⟩) puzzleAx3.universalClosure := by
  intro M ρ
  rw [satisfies_arithCompletedDef_iff, satisfies_arithCompletedDefOf_iff, sp_freshIntVarIdx,
    satisfies_universalClosure_iff]
  have hblk : intVarBlock 5 1 = [⟨5⟩] := rfl
  rw [hblk]
  constructor
  · intro h ρ'
    rw [satisfies_puzzleAx3_iff]
    have hinst := h [ρ'.int ⟨0⟩] rfl
    simp only [sp_mem_def_possiblyEasy, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_possiblyEasy (by simp) (by simp)] at hinst
    simpa [Valuation.updateInts_cons, Valuation.updateInts_nil, Valuation.updateInt_self]
      using hinst
  · intro h as has
    rcases as with _ | ⟨a, _ | _⟩ <;> simp at has
    simp only [sp_mem_def_possiblyEasy, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_possiblyEasy (by simp) (by simp)]
    have hinst := satisfies_puzzleAx3_iff.mp (h (ρ.updateInt ⟨0⟩ a))
    simpa [Valuation.updateInts_cons, Valuation.updateInts_nil, Valuation.updateInt_self]
      using hinst

private theorem arithCompletedDef_sp_equiv_binary_neg {p q r : PuzzleSym} {op : ArithOp}
    {R : RegularRule PuzzleSym}
    (hR : R = { head := .basic ⟨p, [spGenVar 0, spGenVar 1]⟩
                body := [.posAtom ⟨q, [spGenVar 0, spGenVar 1]⟩,
                         .negAtom ⟨r, [.term (.binOp op (.var ⟨0⟩) (.var ⟨1⟩))]⟩] })
    (hdef : ∀ R', R' ∈ sumProductProgram.definitionOf ⟨p, 2⟩ ↔ R' = R)
    (hnc : R.nonCritVars = [])
    (hci : R.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩])
    (hc : R.criticalVars = [⟨0⟩, ⟨1⟩]) :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨p, 2⟩)
      (Formula.iff (.atom p [spIntVar 0, spIntVar 1])
        (.conj (.atom q [spIntVar 0, spIntVar 1])
          (.neg (.atom r [.ofInt (.binOp op (.var ⟨0⟩) (.var ⟨1⟩))])))).universalClosure := by
  subst hR
  intro M ρ
  rw [satisfies_arithCompletedDef_iff, satisfies_arithCompletedDefOf_iff, sp_freshIntVarIdx,
    satisfies_universalClosure_iff]
  have hblk : intVarBlock 5 2 = [⟨5⟩, ⟨6⟩] := rfl
  have h56 : (⟨5⟩ : IntVar) ≠ ⟨6⟩ := by intro h; cases h
  have h01 : (⟨0⟩ : IntVar) ≠ ⟨1⟩ := by intro h; cases h
  rw [hblk]
  constructor
  · intro h ρ'
    have hinst := h [ρ'.int ⟨0⟩, ρ'.int ⟨1⟩] rfl
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_binary_neg (by simp) (by simp) hnc hci hc] at hinst
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInts_cons,
      Valuation.updateInts_nil, Valuation.updateInt_of_ne _ h56, Valuation.updateInt_self] at hinst
    simp only [satisfies_iff, satisfies_atom, satisfies_conj, satisfies_neg, List.map_cons,
      List.map_nil, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp]
    rw [hinst]
    constructor
    · rintro ⟨m, n, hbody, hm, hn⟩
      rw [M.coeInt.injective hm, M.coeInt.injective hn]
      exact hbody
    · intro hbody
      exact ⟨ρ'.int ⟨0⟩, ρ'.int ⟨1⟩, hbody, rfl, rfl⟩
  · intro h as has
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at has
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_binary_neg (by simp) (by simp) hnc hci hc]
    simp only [evalGenTerm_ofInt, evalIntTerm_var, Valuation.updateInts_cons,
      Valuation.updateInts_nil, Valuation.updateInt_of_ne _ h56, Valuation.updateInt_self]
    have hinst := h ((ρ.updateInt ⟨0⟩ a).updateInt ⟨1⟩ b)
    simp only [satisfies_iff, satisfies_atom, satisfies_conj, satisfies_neg, List.map_cons,
      List.map_nil, evalGenTerm_ofInt, evalIntTerm_var, evalIntTerm_binOp,
      Valuation.updateInt_of_ne _ h01, Valuation.updateInt_self] at hinst
    rw [hinst]
    constructor
    · intro hbody; exact ⟨a, b, hbody, rfl, rfl⟩
    · rintro ⟨m, n, hbody, hm, hn⟩
      rw [M.coeInt.injective hm, M.coeInt.injective hn]
      exact hbody

/-- Arithmetic completed definition of `b1/2` in `(sp)` is logically equivalent to the universal
closure of `(ax4)`. -/
theorem arithCompletedDef_sp_equiv_ax4 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.b1, 2⟩) puzzleAx4.universalClosure :=
  arithCompletedDef_sp_equiv_binary_neg rfl sp_mem_def_b1 spRuleB1_vars.1 spRuleB1_vars.2.1
    spRuleB1_vars.2.2

/-- Arithmetic completed definition of `puzzling1/1` in `(sp)` is logically equivalent to the
universal closure of `(ax5)`. -/
theorem arithCompletedDef_sp_equiv_ax5 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.puzzling1, 1⟩) puzzleAx5.universalClosure :=
  arithCompletedDef_sp_equiv_puzzling rfl sp_mem_def_puzzling1 spRulePuzzling1_vars.1
    spRulePuzzling1_vars.2.1 spRulePuzzling1_vars.2.2

/-- Arithmetic completed definition of `b2/2` in `(sp)` is logically equivalent to the universal
closure of `(ax6)`. -/
theorem arithCompletedDef_sp_equiv_ax6 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.b2, 2⟩) puzzleAx6.universalClosure :=
  arithCompletedDef_sp_equiv_binary_neg rfl sp_mem_def_b2 spRuleB2_vars.1 spRuleB2_vars.2.1
    spRuleB2_vars.2.2

/-- Arithmetic completed definition of `puzzling2/1` in `(sp)` is logically equivalent to the
universal closure of `(ax7)`. -/
theorem arithCompletedDef_sp_equiv_ax7 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.puzzling2, 1⟩) puzzleAx7.universalClosure :=
  arithCompletedDef_sp_equiv_puzzling rfl sp_mem_def_puzzling2 spRulePuzzling2_vars.1
    spRulePuzzling2_vars.2.1 spRulePuzzling2_vars.2.2

/-- Arithmetic completed definition of `b3/2` in `(sp)` is logically equivalent to the universal
closure of `(ax8)`. -/
theorem arithCompletedDef_sp_equiv_ax8 :
    LogicallyEquiv.{0, v, w}
      (arithCompletedDef sumProductProgram ⟨.b3, 2⟩) puzzleAx8.universalClosure :=
  arithCompletedDef_sp_equiv_binary_neg rfl sp_mem_def_b3 spRuleB3_vars.1 spRuleB3_vars.2.1
    spRuleB3_vars.2.2

/-- The set of arithmetic completed definitions of all eight predicate symbols in `(sp)` is
logically equivalent to the theory `puzzleAxioms` (`(ax1)`–`(ax8)`) (Section 4.2, lines 557–581).
-/
theorem sumProductProgram_arithComp_equiv_axioms :
    TheoryEquiv.{0, v, w}
      {φ | ∃ ps ∈ sumProductProgram.predSyms, φ = arithCompletedDef sumProductProgram ps}
      puzzleAxioms := by
  intro M
  constructor
  · intro h φ hφ
    have hget : ∀ ps ∈ puzzlePredSyms,
        SatisfiesAll M (arithCompletedDef sumProductProgram ps) :=
      fun ps hps => h _ ⟨ps, (sp_predSyms _).mpr hps, rfl⟩
    simp only [puzzleAxioms, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax1 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax2 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax3 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax4 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax5 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax6 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax7 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax8 M ρ).mp (hget _ (by simp [puzzlePredSyms]) ρ)
  · rintro h _ ⟨ps, hps, rfl⟩
    rw [sp_predSyms] at hps
    simp only [puzzlePredSyms, List.mem_cons, List.not_mem_nil, or_false] at hps
    rcases hps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax1 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax2 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax3 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax4 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax5 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax6 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax7 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)
    · exact fun ρ => (arithCompletedDef_sp_equiv_ax8 M ρ).mpr (h _ (by simp [puzzleAxioms]) ρ)

/-! ### Section 4.3: Unique Stable Model of `(sp)` via Theorem 2 -/

/-- The canonical Herbrand model of `(sp)` consisting of the numeral tuples satisfying the
eight canonical predicates `puzzleB0`–`puzzleB3`, `puzzlePuzzling0`–`puzzlePuzzling2`, and
`puzzlePossiblyEasy`. -/
@[expose]
def sumProductStableModel : Set (GroundAtom PuzzleSym) :=
  {a | match a with
       | ⟨.b0, [.num m, .num n]⟩ => puzzleB0 m n
       | ⟨.puzzling0, [.num i]⟩ => puzzlePuzzling0 i
       | ⟨.possiblyEasy, [.num i]⟩ => puzzlePossiblyEasy i
       | ⟨.b1, [.num m, .num n]⟩ => puzzleB1 m n
       | ⟨.puzzling1, [.num i]⟩ => puzzlePuzzling1 i
       | ⟨.b2, [.num m, .num n]⟩ => puzzleB2 m n
       | ⟨.puzzling2, [.num i]⟩ => puzzlePuzzling2 i
       | ⟨.b3, [.num m, .num n]⟩ => puzzleB3 m n
       | _ => False}

private theorem herbrand_coeInt {S : Set (GroundAtom PuzzleSym)}
    (z : (herbrandStructure S).IntDom) :
    (herbrandStructure S).coeInt z = PrecomputedTerm.num z := rfl

private theorem herbrand_coeInt_int {S : Set (GroundAtom PuzzleSym)} (z : ℤ) :
    (herbrandStructure S).coeInt z = PrecomputedTerm.num z := rfl

private theorem herbrand_num {S : Set (GroundAtom PuzzleSym)} (z : ℤ) :
    (herbrandStructure S).num z = z := rfl

private theorem herbrand_arith {S : Set (GroundAtom PuzzleSym)} (op : ArithOp)
    (a b : (herbrandStructure S).IntDom) :
    (herbrandStructure S).arith op a b = op.eval a b := rfl

private theorem herbrand_arith_add {S : Set (GroundAtom PuzzleSym)}
    (a b : (herbrandStructure S).IntDom) :
    (herbrandStructure S).arith .add a b = @HAdd.hAdd ℤ ℤ ℤ _ a b := rfl

private theorem herbrand_arith_mul {S : Set (GroundAtom PuzzleSym)}
    (a b : (herbrandStructure S).IntDom) :
    (herbrandStructure S).arith .mul a b = @HMul.hMul ℤ ℤ ℤ _ a b := rfl

private theorem herbrand_updateGens_single_gen {S : Set (GroundAtom PuzzleSym)}
    (ρ : Valuation (herbrandStructure S)) (x : GenVar) (a : PrecomputedTerm PuzzleSym) :
    (ρ.updateGens [x] [a]).gen x = a :=
  Valuation.updateGen_self ρ x a

private theorem herbrand_updateGens_pair_gen_fst {S : Set (GroundAtom PuzzleSym)}
    (ρ : Valuation (herbrandStructure S)) {x y : GenVar} (hxy : x ≠ y)
    (a b : PrecomputedTerm PuzzleSym) :
    (ρ.updateGens [x, y] [a, b]).gen x = a :=
  (Valuation.updateGen_of_ne (ρ.updateGen x a) hxy b).trans (Valuation.updateGen_self ρ x a)

private theorem herbrand_updateGens_pair_gen_snd {S : Set (GroundAtom PuzzleSym)}
    (ρ : Valuation (herbrandStructure S)) (x y : GenVar) (a b : PrecomputedTerm PuzzleSym) :
    (ρ.updateGens [x, y] [a, b]).gen y = b :=
  Valuation.updateGen_self (ρ.updateGen x a) y b

private theorem herbrand_pred {S : Set (GroundAtom PuzzleSym)} (p : PuzzleSym)
    (args : List (herbrandStructure S).Gen) :
    (herbrandStructure S).pred p args ↔ (⟨p, args⟩ : GroundAtom PuzzleSym) ∈ S := Iff.rfl

private theorem herbrand_cmp {S : Set (GroundAtom PuzzleSym)} (c : CmpPred)
    (a b : PrecomputedTerm PuzzleSym) :
    (herbrandStructure S).cmp c a b ↔ c.eval a b := Iff.rfl

private theorem sumProductStableModel_subset_herbrandBase :
    sumProductStableModel ⊆ sumProductProgram.herbrandBase := by
  intro a ha
  simp only [sumProductStableModel, Set.mem_ofPred_eq] at ha
  split at ha <;> first
    | exact False.elim ha
    | exact (sp_predSyms _).mpr (by simp [puzzlePredSyms])

private theorem satisfies_completedDef_sp_b0 {S : Set (GroundAtom PuzzleSym)}
    (ρ : Valuation (herbrandStructure S)) :
    Satisfies (herbrandStructure S) ρ (completedDef sumProductProgram ⟨.b0, 2⟩) ↔
      ∀ v₁ v₂ : PrecomputedTerm PuzzleSym,
        (⟨.b0, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
          ∃ m n : ℤ, puzzleB0 m n ∧ v₁ = .num m ∧ v₂ = .num n := by
  rw [satisfies_completedDef_iff, satisfies_completedDefOf_iff, sp_freshGenVarIdx]
  have hblk : genVarBlock 5 2 = [⟨5⟩, ⟨6⟩] := rfl
  have h56 : (⟨5⟩ : GenVar) ≠ ⟨6⟩ := by intro h; cases h
  rw [hblk]
  constructor
  · intro h v₁ v₂
    have hinst := h [v₁, v₂] rfl
    simp only [sp_mem_def_b0, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_b0 (by simp) (by simp)] at hinst
    simp only [herbrand_pred, herbrand_arith_add, herbrand_coeInt, herbrand_coeInt_int,
      herbrand_num, herbrand_cmp, CmpPred.eval_lt, CmpPred.eval_le,
      IsPrecomputedOrder.num_le_num_iff, evalGenTerm_var,
      herbrand_updateGens_pair_gen_fst _ h56, herbrand_updateGens_pair_gen_snd] at hinst
    change (⟨.b0, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
      ∃ m n : ℤ, (PrecomputedTerm.num (Sym := PuzzleSym) 1 < .num m ∧
        PrecomputedTerm.num (Sym := PuzzleSym) m < .num n ∧ m + n ≤ 100) ∧
        v₁ = .num m ∧ v₂ = .num n at hinst
    simp only [IsPrecomputedOrder.num_lt_num_iff] at hinst
    exact hinst
  · intro h vs hvs
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
    simp only [sp_mem_def_b0, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_b0 (by simp) (by simp)]
    simp only [herbrand_pred, herbrand_arith_add, herbrand_coeInt, herbrand_coeInt_int,
      herbrand_num, herbrand_cmp, CmpPred.eval_lt, CmpPred.eval_le,
      IsPrecomputedOrder.num_le_num_iff, evalGenTerm_var, Valuation.updateGens_cons,
      Valuation.updateGens_nil, Valuation.updateGen_of_ne _ h56, Valuation.updateGen_self]
    change (⟨.b0, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
      ∃ m n : ℤ, (PrecomputedTerm.num (Sym := PuzzleSym) 1 < .num m ∧
        PrecomputedTerm.num (Sym := PuzzleSym) m < .num n ∧ m + n ≤ 100) ∧
        v₁ = .num m ∧ v₂ = .num n
    simp only [IsPrecomputedOrder.num_lt_num_iff]
    exact h v₁ v₂

private theorem satisfies_completedDef_sp_puzzling {S : Set (GroundAtom PuzzleSym)}
    {p q : PuzzleSym} {op : ArithOp} {R : RegularRule PuzzleSym}
    (hR : R = { head := .basic ⟨p, [spGenVar 0]⟩
                body := [.posAtom ⟨q, [spGenVar 1, spGenVar 2]⟩,
                         .posAtom ⟨q, [spGenVar 3, spGenVar 4]⟩,
                         .comp (.cmp .eq (spGenVar 0) (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))),
                         .comp (.cmp .eq (.term (.binOp op (.var ⟨1⟩) (.var ⟨2⟩)))
                           (.term (.binOp op (.var ⟨3⟩) (.var ⟨4⟩)))),
                         .comp (.cmp .ne (spGenVar 1) (spGenVar 3))] })
    (hdef : ∀ R', R' ∈ sumProductProgram.definitionOf ⟨p, 1⟩ ↔ R' = R)
    (hnc : R.nonCritVars = [⟨0⟩])
    (hci : R.critIntVars canonicalRename = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩])
    (hc : R.criticalVars = [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩])
    (ρ : Valuation (herbrandStructure S)) :
    Satisfies (herbrandStructure S) ρ (completedDef sumProductProgram ⟨p, 1⟩) ↔
      ∀ v : PrecomputedTerm PuzzleSym,
        (⟨p, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
          ∃ j₁ k₁ j₂ k₂ : ℤ,
            (⟨q, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
            (⟨q, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
            v = .num (op.eval j₁ k₁) ∧
            op.eval j₁ k₁ = op.eval j₂ k₂ ∧
            j₁ ≠ j₂ := by
  subst hR
  rw [satisfies_completedDef_iff, satisfies_completedDefOf_iff, sp_freshGenVarIdx]
  have hblk : genVarBlock 5 1 = [⟨5⟩] := rfl
  rw [hblk]
  constructor
  · intro h v
    have hinst := h [v] rfl
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_puzzling (by simp) (by simp) hnc hci hc] at hinst
    simp only [herbrand_pred, herbrand_arith, herbrand_coeInt, herbrand_coeInt_int, herbrand_cmp,
      CmpPred.eval_ne, evalGenTerm_var, herbrand_updateGens_single_gen] at hinst
    change (⟨p, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
      ∃ j₁ k₁ j₂ k₂ : ℤ,
        (⟨q, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
        (⟨q, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
        v = .num (op.eval j₁ k₁) ∧
        (PrecomputedTerm.num (Sym := PuzzleSym) (op.eval j₁ k₁) = .num (op.eval j₂ k₂)) ∧
        (PrecomputedTerm.num (Sym := PuzzleSym) j₁ ≠ .num j₂) at hinst
    simp only [ne_eq, PrecomputedTerm.num.injEq] at hinst
    exact hinst
  · intro h vs hvs
    rcases vs with _ | ⟨v, _ | _⟩ <;> simp at hvs
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_puzzling (by simp) (by simp) hnc hci hc]
    simp only [herbrand_pred, herbrand_arith, herbrand_coeInt, herbrand_coeInt_int, herbrand_cmp,
      CmpPred.eval_ne, evalGenTerm_var, Valuation.updateGens_cons, Valuation.updateGens_nil,
      Valuation.updateGen_self]
    change (⟨p, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
      ∃ j₁ k₁ j₂ k₂ : ℤ,
        (⟨q, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
        (⟨q, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
        v = .num (op.eval j₁ k₁) ∧
        (PrecomputedTerm.num (Sym := PuzzleSym) (op.eval j₁ k₁) = .num (op.eval j₂ k₂)) ∧
        (PrecomputedTerm.num (Sym := PuzzleSym) j₁ ≠ .num j₂)
    simp only [ne_eq, PrecomputedTerm.num.injEq]
    exact h v

private theorem satisfies_completedDef_sp_possiblyEasy {S : Set (GroundAtom PuzzleSym)}
    (ρ : Valuation (herbrandStructure S)) :
    Satisfies (herbrandStructure S) ρ (completedDef sumProductProgram ⟨.possiblyEasy, 1⟩) ↔
      ∀ v : PrecomputedTerm PuzzleSym,
        (⟨.possiblyEasy, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
          ∃ j k : ℤ,
            (⟨.b0, [.num j, .num k]⟩ : GroundAtom PuzzleSym) ∈ S ∧
            v = .num (j + k) ∧
            (⟨.puzzling0, [.num (j * k)]⟩ : GroundAtom PuzzleSym) ∉ S := by
  rw [satisfies_completedDef_iff, satisfies_completedDefOf_iff, sp_freshGenVarIdx]
  have hblk : genVarBlock 5 1 = [⟨5⟩] := rfl
  rw [hblk]
  constructor
  · intro h v
    have hinst := h [v] rfl
    simp only [sp_mem_def_possiblyEasy, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_possiblyEasy (by simp) (by simp)] at hinst
    simp only [herbrand_pred, herbrand_arith_add, herbrand_arith_mul, herbrand_coeInt,
      herbrand_coeInt_int, evalGenTerm_var, herbrand_updateGens_single_gen] at hinst
    exact hinst
  · intro h vs hvs
    rcases vs with _ | ⟨v, _ | _⟩ <;> simp at hvs
    simp only [sp_mem_def_possiblyEasy, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_possiblyEasy (by simp) (by simp)]
    simp only [herbrand_pred, herbrand_arith_add, herbrand_arith_mul, herbrand_coeInt,
      herbrand_coeInt_int, evalGenTerm_var, Valuation.updateGens_cons, Valuation.updateGens_nil,
      Valuation.updateGen_self]
    exact h v

private theorem satisfies_completedDef_sp_binary_neg {S : Set (GroundAtom PuzzleSym)}
    {p q r : PuzzleSym} {op : ArithOp} {R : RegularRule PuzzleSym}
    (hR : R = { head := .basic ⟨p, [spGenVar 0, spGenVar 1]⟩
                body := [.posAtom ⟨q, [spGenVar 0, spGenVar 1]⟩,
                         .negAtom ⟨r, [.term (.binOp op (.var ⟨0⟩) (.var ⟨1⟩))]⟩] })
    (hdef : ∀ R', R' ∈ sumProductProgram.definitionOf ⟨p, 2⟩ ↔ R' = R)
    (hnc : R.nonCritVars = [])
    (hci : R.critIntVars canonicalRename = [⟨0⟩, ⟨1⟩])
    (hc : R.criticalVars = [⟨0⟩, ⟨1⟩])
    (ρ : Valuation (herbrandStructure S)) :
    Satisfies (herbrandStructure S) ρ (completedDef sumProductProgram ⟨p, 2⟩) ↔
      ∀ v₁ v₂ : PrecomputedTerm PuzzleSym,
        (⟨p, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
          ∃ m n : ℤ,
            ((⟨q, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S ∧
             (⟨r, [.num (op.eval m n)]⟩ : GroundAtom PuzzleSym) ∉ S) ∧
            v₁ = .num m ∧ v₂ = .num n := by
  subst hR
  rw [satisfies_completedDef_iff, satisfies_completedDefOf_iff, sp_freshGenVarIdx]
  have hblk : genVarBlock 5 2 = [⟨5⟩, ⟨6⟩] := rfl
  have h56 : (⟨5⟩ : GenVar) ≠ ⟨6⟩ := by intro h; cases h
  rw [hblk]
  constructor
  · intro h v₁ v₂
    have hinst := h [v₁, v₂] rfl
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil] at hinst
    rw [satisfies_natRuleDisjunct_binary_neg (by simp) (by simp) hnc hci hc] at hinst
    simp only [herbrand_pred, herbrand_arith, herbrand_coeInt, herbrand_coeInt_int,
      evalGenTerm_var, herbrand_updateGens_pair_gen_fst _ h56,
      herbrand_updateGens_pair_gen_snd] at hinst
    exact hinst
  · intro h vs hvs
    rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hvs
    simp only [hdef, exists_eq_left, List.map_cons, List.map_nil]
    rw [satisfies_natRuleDisjunct_binary_neg (by simp) (by simp) hnc hci hc]
    simp only [herbrand_pred, herbrand_arith, herbrand_coeInt, herbrand_coeInt_int,
      evalGenTerm_var, Valuation.updateGens_cons, Valuation.updateGens_nil,
      Valuation.updateGen_of_ne _ h56, Valuation.updateGen_self]
    exact h v₁ v₂

/-- For any Herbrand interpretation `S ⊆ sumProductProgram.herbrandBase`, $S^\uparrow$ models
$\mathrm{NCOMP}(\mathrm{sp})$ if and only if `S = sumProductStableModel`. -/
theorem sumProductProgram_satisfies_ncomp_iff
    {S : Set (GroundAtom PuzzleSym)} (hsub : S ⊆ sumProductProgram.herbrandBase) :
    SatisfiesTheory (herbrandStructure S) (ncomp sumProductProgram) ↔
      S = sumProductStableModel := by
  let ρ₀ : Valuation (herbrandStructure S) := ⟨fun _ => .num 0, fun _ => (0 : ℤ)⟩
  constructor
  · intro hmod
    have hb0 : ∀ v₁ v₂, (⟨.b0, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ m n : ℤ, puzzleB0 m n ∧ v₁ = .num m ∧ v₂ = .num n :=
      (satisfies_completedDef_sp_b0 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.b0, 2⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hp0 : ∀ v, (⟨.puzzling0, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ j₁ k₁ j₂ k₂ : ℤ,
          (⟨.b0, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          (⟨.b0, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          v = .num (j₁ * k₁) ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂ :=
      (satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling0 spRulePuzzling0_vars.1
        spRulePuzzling0_vars.2.1 spRulePuzzling0_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.puzzling0, 1⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hpe : ∀ v, (⟨.possiblyEasy, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ j k : ℤ,
          (⟨.b0, [.num j, .num k]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          v = .num (j + k) ∧
          (⟨.puzzling0, [.num (j * k)]⟩ : GroundAtom PuzzleSym) ∉ S :=
      (satisfies_completedDef_sp_possiblyEasy ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.possiblyEasy, 1⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hb1 : ∀ v₁ v₂, (⟨.b1, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ m n : ℤ,
          ((⟨.b0, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S ∧
           (⟨.possiblyEasy, [.num (m + n)]⟩ : GroundAtom PuzzleSym) ∉ S) ∧
          v₁ = .num m ∧ v₂ = .num n :=
      (satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b1 spRuleB1_vars.1 spRuleB1_vars.2.1
        spRuleB1_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.b1, 2⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hp1 : ∀ v, (⟨.puzzling1, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ j₁ k₁ j₂ k₂ : ℤ,
          (⟨.b1, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          (⟨.b1, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          v = .num (j₁ * k₁) ∧ j₁ * k₁ = j₂ * k₂ ∧ j₁ ≠ j₂ :=
      (satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling1 spRulePuzzling1_vars.1
        spRulePuzzling1_vars.2.1 spRulePuzzling1_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.puzzling1, 1⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hb2 : ∀ v₁ v₂, (⟨.b2, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ m n : ℤ,
          ((⟨.b1, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S ∧
           (⟨.puzzling1, [.num (m * n)]⟩ : GroundAtom PuzzleSym) ∉ S) ∧
          v₁ = .num m ∧ v₂ = .num n :=
      (satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b2 spRuleB2_vars.1 spRuleB2_vars.2.1
        spRuleB2_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.b2, 2⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hp2 : ∀ v, (⟨.puzzling2, [v]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ j₁ k₁ j₂ k₂ : ℤ,
          (⟨.b2, [.num j₁, .num k₁]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          (⟨.b2, [.num j₂, .num k₂]⟩ : GroundAtom PuzzleSym) ∈ S ∧
          v = .num (j₁ + k₁) ∧ j₁ + k₁ = j₂ + k₂ ∧ j₁ ≠ j₂ :=
      (satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling2 spRulePuzzling2_vars.1
        spRulePuzzling2_vars.2.1 spRulePuzzling2_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.puzzling2, 1⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have hb3 : ∀ v₁ v₂, (⟨.b3, [v₁, v₂]⟩ : GroundAtom PuzzleSym) ∈ S ↔
        ∃ m n : ℤ,
          ((⟨.b2, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S ∧
           (⟨.puzzling2, [.num (m + n)]⟩ : GroundAtom PuzzleSym) ∉ S) ∧
          v₁ = .num m ∧ v₂ = .num n :=
      (satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b3 spRuleB3_vars.1 spRuleB3_vars.2.1
        spRuleB3_vars.2.2 ρ₀).mp
        (hmod _ ((mem_ncomp_iff).mpr (Or.inl ⟨⟨.b3, 2⟩, (sp_predSyms _).mpr
          (by simp [puzzlePredSyms]), rfl⟩)) ρ₀)
    have huniq := puzzleAxioms_unique
      (fun m n => (⟨.b0, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun m n => (⟨.b1, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun m n => (⟨.b2, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun m n => (⟨.b3, [.num m, .num n]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun i => (⟨.puzzling0, [.num i]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun i => (⟨.puzzling1, [.num i]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun i => (⟨.puzzling2, [.num i]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun i => (⟨.possiblyEasy, [.num i]⟩ : GroundAtom PuzzleSym) ∈ S)
      (fun m n => by rw [hb0]; simp [puzzleB0])
      (fun i => by rw [hp0]; simp)
      (fun i => by rw [hpe]; simp)
      (fun m n => by rw [hb1]; simp)
      (fun i => by rw [hp1]; simp)
      (fun m n => by rw [hb2]; simp)
      (fun i => by rw [hp2]; simp)
      (fun m n => by rw [hb3]; simp)
    rcases huniq with ⟨eB0, eP0, ePE, eB1, eP1, eB2, eP2, eB3⟩
    ext a
    constructor
    · intro haS
      have hhb := (sp_predSyms a.predSym).mp (hsub haS)
      rcases a with ⟨p, args⟩
      simp only [GroundAtom.predSym_mk, puzzlePredSyms, List.mem_cons, PredSym.mk.injEq,
        List.not_mem_nil, or_false] at hhb
      cases p with
      | b0 =>
        have hlen : args.length = 2 := by simpa using hhb
        rcases args with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hlen
        rcases (hb0 v₁ v₂).mp haS with ⟨m, n, hmn, rfl, rfl⟩
        exact hmn
      | puzzling0 =>
        have hlen : args.length = 1 := by simpa using hhb
        rcases args with _ | ⟨v, _ | _⟩ <;> simp at hlen
        rcases (hp0 v).mp haS with ⟨j₁, k₁, j₂, k₂, h1, h2, rfl, heq, hne⟩
        exact ⟨j₁, k₁, j₂, k₂, (eB0 _ _).mp h1, (eB0 _ _).mp h2, rfl, heq, hne⟩
      | possiblyEasy =>
        have hlen : args.length = 1 := by simpa using hhb
        rcases args with _ | ⟨v, _ | _⟩ <;> simp at hlen
        rcases (hpe v).mp haS with ⟨j, k, h1, rfl, h2⟩
        exact ⟨j, k, (eB0 _ _).mp h1, rfl, fun h => h2 ((eP0 _).mpr h)⟩
      | b1 =>
        have hlen : args.length = 2 := by simpa using hhb
        rcases args with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hlen
        rcases (hb1 v₁ v₂).mp haS with ⟨m, n, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨(eB0 _ _).mp h1, fun h => h2 ((ePE _).mpr h)⟩
      | puzzling1 =>
        have hlen : args.length = 1 := by simpa using hhb
        rcases args with _ | ⟨v, _ | _⟩ <;> simp at hlen
        rcases (hp1 v).mp haS with ⟨j₁, k₁, j₂, k₂, h1, h2, rfl, heq, hne⟩
        exact ⟨j₁, k₁, j₂, k₂, (eB1 _ _).mp h1, (eB1 _ _).mp h2, rfl, heq, hne⟩
      | b2 =>
        have hlen : args.length = 2 := by simpa using hhb
        rcases args with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hlen
        rcases (hb2 v₁ v₂).mp haS with ⟨m, n, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨(eB1 _ _).mp h1, fun h => h2 ((eP1 _).mpr h)⟩
      | puzzling2 =>
        have hlen : args.length = 1 := by simpa using hhb
        rcases args with _ | ⟨v, _ | _⟩ <;> simp at hlen
        rcases (hp2 v).mp haS with ⟨j₁, k₁, j₂, k₂, h1, h2, rfl, heq, hne⟩
        exact ⟨j₁, k₁, j₂, k₂, (eB2 _ _).mp h1, (eB2 _ _).mp h2, rfl, heq, hne⟩
      | b3 =>
        have hlen : args.length = 2 := by simpa using hhb
        rcases args with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩ <;> simp at hlen
        rcases (hb3 v₁ v₂).mp haS with ⟨m, n, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨(eB2 _ _).mp h1, fun h => h2 ((eP2 _).mpr h)⟩
    · intro haM
      simp only [sumProductStableModel, Set.mem_ofPred_eq] at haM
      split at haM
      · exact (eB0 _ _).mpr haM
      · exact (eP0 _).mpr haM
      · exact (ePE _).mpr haM
      · exact (eB1 _ _).mpr haM
      · exact (eP1 _).mpr haM
      · exact (eB2 _ _).mpr haM
      · exact (eP2 _).mpr haM
      · exact (eB3 _ _).mpr haM
      · cases haM
  · rintro rfl φ hφ ρ
    rcases (mem_ncomp_iff).mp hφ with ⟨ps, hps, rfl⟩ | ⟨R, hR, hcon, _⟩
    · rw [sp_predSyms] at hps
      simp only [puzzlePredSyms, List.mem_cons, List.not_mem_nil, or_false] at hps
      rcases hps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [satisfies_completedDef_sp_b0]
        intro v₁ v₂
        cases v₁ <;> cases v₂ <;> simp [sumProductStableModel]
      · rw [satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling0 spRulePuzzling0_vars.1
          spRulePuzzling0_vars.2.1 spRulePuzzling0_vars.2.2]
        intro v
        cases v <;> simp [sumProductStableModel, puzzlePuzzling0]
      · rw [satisfies_completedDef_sp_possiblyEasy]
        intro v
        cases v <;> simp [sumProductStableModel, puzzlePossiblyEasy]
      · rw [satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b1 spRuleB1_vars.1 spRuleB1_vars.2.1
          spRuleB1_vars.2.2]
        intro v₁ v₂
        cases v₁ <;> cases v₂ <;> simp [sumProductStableModel, puzzleB1]
      · rw [satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling1 spRulePuzzling1_vars.1
          spRulePuzzling1_vars.2.1 spRulePuzzling1_vars.2.2]
        intro v
        cases v <;> simp [sumProductStableModel, puzzlePuzzling1]
      · rw [satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b2 spRuleB2_vars.1 spRuleB2_vars.2.1
          spRuleB2_vars.2.2]
        intro v₁ v₂
        cases v₁ <;> cases v₂ <;> simp [sumProductStableModel, puzzleB2]
      · rw [satisfies_completedDef_sp_puzzling rfl sp_mem_def_puzzling2 spRulePuzzling2_vars.1
          spRulePuzzling2_vars.2.1 spRulePuzzling2_vars.2.2]
        intro v
        cases v <;> simp [sumProductStableModel, puzzlePuzzling2]
      · rw [satisfies_completedDef_sp_binary_neg rfl sp_mem_def_b3 spRuleB3_vars.1 spRuleB3_vars.2.1
          spRuleB3_vars.2.2]
        intro v₁ v₂
        cases v₁ <;> cases v₂ <;> simp [sumProductStableModel, puzzleB3]
    · exact absurd hcon (sp_no_constraints R hR)

/-- Characterization of `b3`-atoms in `sumProductStableModel`. -/
theorem mem_sumProductStableModel_b3_iff {args : List (PrecomputedTerm PuzzleSym)} :
    (⟨.b3, args⟩ : GroundAtom PuzzleSym) ∈ sumProductStableModel ↔
      ∃ m n : ℤ, args = [.num m, .num n] ∧ puzzleB3 m n := by
  rcases args with _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩
  · simp [sumProductStableModel]
  · simp [sumProductStableModel]
  · cases v₁ <;> cases v₂ <;> simp [sumProductStableModel]
  · simp [sumProductStableModel]

/-- Characterization of the stable models of `sumProductProgram` via `theorem2` and tightness:
`sumProductStableModel` is the exact and unique stable model of `(sp)`. -/
theorem sumProductProgram_stableModel_iff (S : Set (GroundAtom PuzzleSym)) :
    IsStableModel sumProductProgram S ↔ S = sumProductStableModel := by
  constructor
  · intro hS
    have hsub : S ⊆ sumProductProgram.herbrandBase := hS.1
    exact (sumProductProgram_satisfies_ncomp_iff hsub).mp
      ((theorem2 sumProductProgram sumProductProgram_isTight S hsub).mp hS)
  · rintro rfl
    exact (theorem2 sumProductProgram sumProductProgram_isTight sumProductStableModel
      sumProductStableModel_subset_herbrandBase).mpr
      ((sumProductProgram_satisfies_ncomp_iff sumProductStableModel_subset_herbrandBase).mpr rfl)

/-- **Existence and uniqueness of the stable model of `(sp)`** (Section 4.3, lines 585–586). -/
theorem sumProductProgram_unique_stableModel :
    ∃! S : Set (GroundAtom PuzzleSym), IsStableModel sumProductProgram S :=
  ⟨sumProductStableModel,
    (sumProductProgram_stableModel_iff _).mpr rfl,
    fun S hS => (sumProductProgram_stableModel_iff S).mp hS⟩

end Papers.arxiv_2305_15360
