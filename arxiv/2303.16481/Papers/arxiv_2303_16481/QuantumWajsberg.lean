module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.Defs

/-!
# Quantum-Wajsberg Algebras: Identities, Counterexamples, and Non-Quantum-B Separation

This module formalizes Section 3 (*Quantum-Wajsberg algebras*) of Lavinia Corina Ciungu,
*Quantum-Wajsberg algebras* (`arXiv:2303.16481`, `main.tex`)
inside `namespace Papers.arxiv_2303_16481`, building on `Papers.arxiv_2303_16481.Defs` and
`PaperLib.Logic.QuantumAlgebra.{MBEAlgebra,BEAlgebra,BCKAlgebra,QuantumWajsberg}`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_16481`:

- `bCompl_bCompl_imp_imp_left`: $(x^* \to y)^* \to z = x^* \to (y^* \to z)$ in any involutive BE
  algebra.
- `cap_cap_eq_of_satisfiesQW1`: $(x \Cap y) \Cap (z \Cap x) = y \Cap (z \Cap x)$ in any involutive
  BE algebra satisfying `InvolutiveBEAlgebra.SatisfiesQW1`.
- `SevenElemInvolutiveBE`: the seven-element involutive BE algebra $\{0, 1, 2, 3, 4, 5, 6\}$ with
  derived meet table `SevenElemInvolutiveBE.capTable`, separation of $\le$ from $\le_Q$
  (`SevenElemInvolutiveBE.three_le_two`, `SevenElemInvolutiveBE.not_three_leQ_two`,
  `exists_le_and_not_leQ`), non-transitivity of $\le_Q$ (`SevenElemInvolutiveBE.four_leQ_six`,
  `SevenElemInvolutiveBE.six_leQ_three`, `SevenElemInvolutiveBE.not_four_leQ_three`,
  `exists_not_trans_leQ`), repaired meet evaluations (`SevenElemInvolutiveBE.cap_three_three`,
  `SevenElemInvolutiveBE.cap_three_five`), and failure of `(QW)`
  (`SevenElemInvolutiveBE.not_qw`, `SevenElemInvolutiveBE.not_exists_quantumWajsbergAlgebra`).
- `FiveElemQW`: the five-element quantum-Wajsberg algebra $\{0, a, b, c, 1\}$ with derived meet
  table `FiveElemQW.capTable`, non-vacuity witness `FiveElemQW.satisfiesQW1_witness`, failure of
  right monotonicity and prefixing (`FiveElemQW.not_imp_a_c_le_imp_a_b`,
  `FiveElemQW.not_imp_c_b_le_imp_imp`), non-antisymmetry (`FiveElemQW.not_antisymm_le`), and
  absence of any compatible commutative quantum-B algebra
  (`FiveElemQW.not_exists_commQuantumBAlgebra`, `qw_exists_not_commQuantumBAlgebra`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.16481`), Section 3 (with
upstream recalls from `PaperLib.Logic.QuantumAlgebra`):

- `\label{qbe-05}`–`\label{qbe-30}`: upstream in `BEAlgebra`/`MBEAlgebra`, plus part (7) of
  `\label{qbe-10}` in `Papers.arxiv_2303_16481.bCompl_bCompl_imp_imp_left`.
- `\label{qbe-40}`: `SevenElemInvolutiveBE`, `SevenElemInvolutiveBE.capTable`,
  `SevenElemInvolutiveBE.cap_eq_capTable`, `SevenElemInvolutiveBE.three_le_two`,
  `SevenElemInvolutiveBE.cap_three_two`, `SevenElemInvolutiveBE.not_three_leQ_two`,
  `exists_le_and_not_leQ`, `SevenElemInvolutiveBE.four_leQ_six`,
  `SevenElemInvolutiveBE.six_leQ_three`, `SevenElemInvolutiveBE.cap_four_three`,
  `SevenElemInvolutiveBE.not_four_leQ_three`, `exists_not_trans_leQ`.
- `\label{qbe-70}`–`\label{qbe-100-10}`: upstream in `QuantumWajsbergAlgebra`, plus
  `\label{qbe-70-20}` in `Papers.arxiv_2303_16481.cap_cap_eq_of_satisfiesQW1` and non-vacuity
  witness `Papers.arxiv_2303_16481.FiveElemQW.satisfiesQW1_witness`.
- `\label{qbe-110}`: `SevenElemInvolutiveBE.imp_two_cap_two_zero_cap_six_two`,
  `SevenElemInvolutiveBE.imp_two_cap_two_zero_cap_six_zero`,
  `SevenElemInvolutiveBE.cap_imp_two_zero_imp_two_six`, `SevenElemInvolutiveBE.not_qw`,
  `SevenElemInvolutiveBE.not_exists_quantumWajsbergAlgebra`.
- `\label{qbe-110-10}` and `\label{qbe-120}`: `FiveElemQW`,
  `FiveElemQW.instQuantumWajsbergAlgebra`, `FiveElemQW.capTable`, `FiveElemQW.cap_eq_capTable`,
  `FiveElemQW.c_le_b`, `FiveElemQW.imp_a_c`, `FiveElemQW.imp_a_b`,
  `FiveElemQW.not_imp_a_c_le_imp_a_b`, `FiveElemQW.not_imp_c_b_le_imp_imp`,
  `FiveElemQW.not_antisymm_le`, `FiveElemQW.not_exists_commQuantumBAlgebra`,
  `qw_exists_not_commQuantumBAlgebra`.

## Formalization Notes

- Remark `\label{qbe-40}` (`main.tex`, line 502): row `3` of the printed $\wedge$ table prints `0`
  at `(3, 3)` and `(3, 5)`, whereas direct evaluation gives $3 \wedge 3 = 3$
  (`SevenElemInvolutiveBE.cap_three_three`, `SevenElemInvolutiveBE.cap_three_three_ne_zero`) and
  $3 \wedge 5 = 5$ (`SevenElemInvolutiveBE.cap_three_five`,
  `SevenElemInvolutiveBE.cap_three_five_ne_zero`).
- Example `\label{qbe-110}` (`main.tex`, line 747): the `(QW)` evaluation at $(2, 0, 6)$ writes
  $6 \wedge 0$ in place of $6 \wedge 2$; both evaluate to $2 \neq 3 = (2 \to 0) \wedge (2 \to 6)$
  (`SevenElemInvolutiveBE.imp_two_cap_two_zero_cap_six_two`,
  `SevenElemInvolutiveBE.imp_two_cap_two_zero_cap_six_zero`).
- Example `\label{qbe-120}` (`main.tex`, line 778): right monotonicity is cited as `(QB_2)` rather
  than `(QB_3)`; in `FiveElemQW`, both right monotonicity (`FiveElemQW.not_imp_a_c_le_imp_a_b`) and
  prefixing (`FiveElemQW.not_imp_c_b_le_imp_imp`) fail, and no partial order yields a commutative
  quantum-B algebra (`FiveElemQW.not_exists_commQuantumBAlgebra`).
-/

public section

namespace Papers.arxiv_2303_16481

section InvolutiveBEIdentities

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- In any involutive BE algebra, $(x^* \to y)^* \to z = x^* \to (y^* \to z)$. -/
theorem bCompl_bCompl_imp_imp_left {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    BEAlgebra.imp (BoundedBEAlgebra.bCompl (BEAlgebra.imp (BoundedBEAlgebra.bCompl x) y)) z =
      BEAlgebra.imp (BoundedBEAlgebra.bCompl x) (BEAlgebra.imp (BoundedBEAlgebra.bCompl y) z) :=
  bCompl_imp_imp (bCompl x) y z

/-- In any involutive BE algebra satisfying `(QW1)` ($x \to (x \Cap y) = x \to y$), the derived
meet satisfies $(x \Cap y) \Cap (z \Cap x) = y \Cap (z \Cap x)$ for all $x, y, z$. -/
theorem cap_cap_eq_of_satisfiesQW1 {X : Type*} [InvolutiveBEAlgebra X]
    (h : SatisfiesQW1 X) (x y z : X) :
    cap (cap x y) (cap z x) = cap y (cap z x) := by
  have hinner :
      imp (bCompl (cap x y)) (bCompl (cap z x)) = imp (bCompl y) (bCompl (cap z x)) := by
    calc
      imp (bCompl (cap x y)) (bCompl (cap z x))
        = imp (bCompl (cap x y)) (imp (imp (bCompl z) (bCompl x)) (bCompl x)) := by
          rw [bCompl_cap z x, cup_def]
      _ = imp (imp (bCompl z) (bCompl x)) (imp (bCompl (cap x y)) (bCompl x)) := by
          rw [imp_left_comm]
      _ = imp (imp (bCompl z) (bCompl x)) (imp x (cap x y)) := by
          rw [bCompl_imp_bCompl (cap x y) x]
      _ = imp (imp (bCompl z) (bCompl x)) (imp x y) := by
          rw [satisfiesQW1_iff.1 h x y]
      _ = imp (imp (bCompl z) (bCompl x)) (imp (bCompl y) (bCompl x)) := by
          rw [← bCompl_imp_bCompl y x]
      _ = imp (bCompl y) (imp (imp (bCompl z) (bCompl x)) (bCompl x)) := by
          rw [imp_left_comm]
      _ = imp (bCompl y) (bCompl (cap z x)) := by
          rw [← cup_def, ← bCompl_cap z x]
  rw [cap_def (cap x y) (cap z x), cap_def y (cap z x), hinner]

end InvolutiveBEIdentities

section SevenElemCounterexample

/-- Seven-element carrier $\{0, 1, 2, 3, 4, 5, 6\}$ of an involutive BE algebra in which the BE
preorder $\le$ does not imply $\le_Q$, the quantum relation $\le_Q$ is not transitive, and the
quantum-Wajsberg axiom `(QW)` fails. -/
inductive SevenElemInvolutiveBE : Type
  | zero : SevenElemInvolutiveBE
  | one : SevenElemInvolutiveBE
  | two : SevenElemInvolutiveBE
  | three : SevenElemInvolutiveBE
  | four : SevenElemInvolutiveBE
  | five : SevenElemInvolutiveBE
  | six : SevenElemInvolutiveBE
  deriving DecidableEq, Repr

namespace SevenElemInvolutiveBE

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Finite enumeration of the seven elements of `SevenElemInvolutiveBE`. -/
instance instFintype : Fintype SevenElemInvolutiveBE where
  elems := {.zero, .one, .two, .three, .four, .five, .six}
  complete x := by cases x <;> simp

/-- `SevenElemInvolutiveBE` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial SevenElemInvolutiveBE := ⟨⟨.zero, .one, by decide⟩⟩

/-- Bottom element `0` of `SevenElemInvolutiveBE`. -/
instance instZero : Zero SevenElemInvolutiveBE := ⟨.zero⟩

/-- Top element `1` of `SevenElemInvolutiveBE`. -/
instance instOne : One SevenElemInvolutiveBE := ⟨.one⟩

/-- Implication table on `SevenElemInvolutiveBE`. -/
@[expose] def impTable : SevenElemInvolutiveBE → SevenElemInvolutiveBE → SevenElemInvolutiveBE
  | .zero, _ => .one
  | .one, y => y
  | .two, .zero => .two
  | .two, .six => .three
  | .two, _ => .one
  | .three, .zero => .four
  | .three, .four => .two
  | .three, .five => .three
  | .three, .six => .five
  | .three, _ => .one
  | .four, .zero => .three
  | .four, _ => .one
  | .five, .zero => .six
  | .five, .two => .three
  | .five, .four => .five
  | .five, _ => .one
  | .six, .zero => .five
  | .six, .four => .three
  | .six, _ => .one

/-- BE preorder $x \le y \iff x \to y = 1$ on `SevenElemInvolutiveBE`. -/
instance instLE : LE SevenElemInvolutiveBE := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `SevenElemInvolutiveBE`. -/
instance instDecidableLE : DecidableRel (LE.le (α := SevenElemInvolutiveBE)) :=
  fun x y ↦ inferInstanceAs (Decidable (impTable x y = .one))

/-- `SevenElemInvolutiveBE` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra SevenElemInvolutiveBE where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `SevenElemInvolutiveBE` is a bounded BE algebra with bottom `zero`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra SevenElemInvolutiveBE where
  zero_le x := by cases x <;> rfl

/-- `SevenElemInvolutiveBE` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra SevenElemInvolutiveBE where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    cases x <;> rfl

/-- Agreement of `BEAlgebra.imp` with `impTable` on `SevenElemInvolutiveBE`. -/
@[scoped simp]
theorem imp_eq (x y : SevenElemInvolutiveBE) : imp x y = impTable x y := rfl

/-- Agreement of `BoundedBEAlgebra.bCompl` with `impTable · .zero` on `SevenElemInvolutiveBE`. -/
@[scoped simp]
theorem bCompl_eq (x : SevenElemInvolutiveBE) : bCompl x = impTable x .zero := by
  rw [bCompl_def]
  rfl

/-- The true $7 \times 7$ derived meet table $x \Cap y = ((x^* \to y^*) \to y^*)^*$ on
`SevenElemInvolutiveBE`. -/
@[expose] def capTable : SevenElemInvolutiveBE → SevenElemInvolutiveBE → SevenElemInvolutiveBE
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .two, .two => .two
  | .two, .three => .three
  | .two, .four => .four
  | .two, .five => .six
  | .two, .six => .six
  | .three, .two => .two
  | .three, .three => .three
  | .three, .four => .four
  | .three, .five => .five
  | .three, .six => .six
  | .four, .two => .two
  | .four, .three => .zero
  | .four, .four => .four
  | .four, .five => .zero
  | .four, .six => .four
  | .five, .two => .two
  | .five, .three => .two
  | .five, .four => .four
  | .five, .five => .five
  | .five, .six => .six
  | .six, .two => .zero
  | .six, .three => .six
  | .six, .four => .four
  | .six, .five => .five
  | .six, .six => .six

/-- Agreement of the derived meet `cap` with `capTable` at all 49 pairs on
`SevenElemInvolutiveBE`. -/
@[scoped simp]
theorem cap_eq_capTable (x y : SevenElemInvolutiveBE) : cap x y = capTable x y := by
  rw [cap_def, bCompl_eq, bCompl_eq, bCompl_eq, imp_eq, imp_eq]
  cases x <;> cases y <;> rfl

/-- Characterization of `leQ` via `capTable` on `SevenElemInvolutiveBE`. -/
@[scoped simp]
theorem leQ_iff_eq_capTable (x y : SevenElemInvolutiveBE) : leQ x y ↔ x = capTable x y := by
  rw [leQ_iff, cap_eq_capTable]

/-- In `SevenElemInvolutiveBE`, $3 \le 2$ holds because $3 \to 2 = 1$. -/
theorem three_le_two : (.three : SevenElemInvolutiveBE) ≤ .two := by decide

/-- In `SevenElemInvolutiveBE`, $3 \Cap 2 = 2$. -/
theorem cap_three_two : cap (.three : SevenElemInvolutiveBE) .two = .two :=
  cap_eq_capTable .three .two

/-- In `SevenElemInvolutiveBE`, $3 \le_Q 2$ fails since $3 \Cap 2 = 2 \neq 3$. -/
theorem not_three_leQ_two : ¬ leQ (.three : SevenElemInvolutiveBE) .two := by
  rw [leQ_iff_eq_capTable]
  decide

/-- In `SevenElemInvolutiveBE`, $4 \le_Q 6$ holds since $4 \Cap 6 = 4$. -/
theorem four_leQ_six : leQ (.four : SevenElemInvolutiveBE) .six :=
  (leQ_iff_eq_capTable .four .six).2 rfl

/-- In `SevenElemInvolutiveBE`, $6 \le_Q 3$ holds since $6 \Cap 3 = 6$. -/
theorem six_leQ_three : leQ (.six : SevenElemInvolutiveBE) .three :=
  (leQ_iff_eq_capTable .six .three).2 rfl

/-- In `SevenElemInvolutiveBE`, $4 \Cap 3 = 0$. -/
theorem cap_four_three : cap (.four : SevenElemInvolutiveBE) .three = .zero :=
  cap_eq_capTable .four .three

/-- In `SevenElemInvolutiveBE`, $4 \le_Q 3$ fails since $4 \Cap 3 = 0 \neq 4$. -/
theorem not_four_leQ_three : ¬ leQ (.four : SevenElemInvolutiveBE) .three := by
  rw [leQ_iff_eq_capTable]
  decide

/-- Repaired evaluation $3 \Cap 3 = 3$ on `SevenElemInvolutiveBE`. -/
theorem cap_three_three : cap (.three : SevenElemInvolutiveBE) .three = .three :=
  cap_eq_capTable .three .three

/-- Disproof of $3 \Cap 3 = 0$ on `SevenElemInvolutiveBE`. -/
theorem cap_three_three_ne_zero : cap (.three : SevenElemInvolutiveBE) .three ≠ .zero := by
  rw [cap_eq_capTable]
  decide

/-- Repaired evaluation $3 \Cap 5 = 5$ on `SevenElemInvolutiveBE`. -/
theorem cap_three_five : cap (.three : SevenElemInvolutiveBE) .five = .five :=
  cap_eq_capTable .three .five

/-- Disproof of $3 \Cap 5 = 0$ on `SevenElemInvolutiveBE`. -/
theorem cap_three_five_ne_zero : cap (.three : SevenElemInvolutiveBE) .five ≠ .zero := by
  rw [cap_eq_capTable]
  decide

/-- Left-hand side of `(QW)` at $(2, 0, 6)$ in `SevenElemInvolutiveBE`:
$2 \to ((2 \Cap 0) \Cap (6 \Cap 2)) = 2$. -/
theorem imp_two_cap_two_zero_cap_six_two :
    imp (.two : SevenElemInvolutiveBE) (cap (cap .two .zero) (cap .six .two)) = .two := by
  simp only [cap_eq_capTable, imp_eq]
  rfl

/-- Evaluation $2 \to ((2 \Cap 0) \Cap (6 \Cap 0)) = 2$ in `SevenElemInvolutiveBE`. -/
theorem imp_two_cap_two_zero_cap_six_zero :
    imp (.two : SevenElemInvolutiveBE) (cap (cap .two .zero) (cap .six .zero)) = .two := by
  simp only [cap_eq_capTable, imp_eq]
  rfl

/-- Right-hand side of `(QW)` at $(2, 0, 6)$ in `SevenElemInvolutiveBE`:
$(2 \to 0) \Cap (2 \to 6) = 3$. -/
theorem cap_imp_two_zero_imp_two_six :
    cap (imp (.two : SevenElemInvolutiveBE) .zero) (imp .two .six) = .three := by
  simp only [cap_eq_capTable, imp_eq]
  rfl

/-- `SevenElemInvolutiveBE` fails the quantum-Wajsberg identity `(QW)` at
$(x, y, z) = (2, 0, 6)$. -/
theorem not_qw :
    ¬ ∀ x y z : SevenElemInvolutiveBE,
      imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z) := by
  intro h
  have h26 := h .two .zero .six
  rw [imp_two_cap_two_zero_cap_six_two, cap_imp_two_zero_imp_two_six] at h26
  exact absurd h26 (by decide)

/-- `SevenElemInvolutiveBE` admits no `QuantumWajsbergAlgebra` structure extending its
`InvolutiveBEAlgebra` structure. -/
theorem not_exists_quantumWajsbergAlgebra :
    ¬ ∃ (Q : QuantumWajsbergAlgebra SevenElemInvolutiveBE),
      Q.toInvolutiveBEAlgebra = instInvolutiveBEAlgebra := by
  rintro ⟨⟨hQW⟩, hQ⟩
  dsimp only at hQ
  subst hQ
  exact not_qw hQW

end SevenElemInvolutiveBE

/-- In general in an involutive BE algebra, $x \le y$ does not imply $x \le_Q y$. -/
theorem exists_le_and_not_leQ :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X) (x y : X),
      x ≤ y ∧ ¬ InvolutiveBEAlgebra.leQ x y :=
  ⟨SevenElemInvolutiveBE, inferInstance, .three, .two,
    SevenElemInvolutiveBE.three_le_two, SevenElemInvolutiveBE.not_three_leQ_two⟩

/-- In general in an involutive BE algebra, the quantum relation $\le_Q$ is not transitive. -/
theorem exists_not_trans_leQ :
    ∃ (X : Type) (_ : InvolutiveBEAlgebra X) (x y z : X),
      InvolutiveBEAlgebra.leQ x y ∧ InvolutiveBEAlgebra.leQ y z ∧
        ¬ InvolutiveBEAlgebra.leQ x z :=
  ⟨SevenElemInvolutiveBE, inferInstance, .four, .six, .three,
    SevenElemInvolutiveBE.four_leQ_six, SevenElemInvolutiveBE.six_leQ_three,
    SevenElemInvolutiveBE.not_four_leQ_three⟩

end SevenElemCounterexample

section FiveElemNonQuantumB

/-- Five-element carrier $\{0, a, b, c, 1\}$ of a quantum-Wajsberg algebra whose implication cannot
underlie any commutative quantum-B algebra. -/
inductive FiveElemQW : Type
  | zero : FiveElemQW
  | a : FiveElemQW
  | b : FiveElemQW
  | c : FiveElemQW
  | one : FiveElemQW
  deriving DecidableEq, Repr

namespace FiveElemQW

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

/-- Finite enumeration of the five elements of `FiveElemQW`. -/
instance instFintype : Fintype FiveElemQW where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

/-- `FiveElemQW` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial FiveElemQW := ⟨⟨.zero, .one, by decide⟩⟩

/-- Bottom element `0` of `FiveElemQW`. -/
instance instZero : Zero FiveElemQW := ⟨.zero⟩

/-- Top element `1` of `FiveElemQW`. -/
instance instOne : One FiveElemQW := ⟨.one⟩

/-- Implication table on `FiveElemQW`. -/
@[expose] def impTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .b => .a
  | .a, _ => .one
  | .b, .zero => .a
  | .b, _ => .one
  | .c, .zero => .c
  | .c, _ => .one
  | .one, y => y

/-- BE preorder $x \le y \iff x \to y = 1$ on `FiveElemQW`. -/
instance instLE : LE FiveElemQW := ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `FiveElemQW`. -/
instance instDecidableLE : DecidableRel (LE.le (α := FiveElemQW)) :=
  fun x y ↦ inferInstanceAs (Decidable (impTable x y = .one))

/-- `FiveElemQW` is a BE algebra. -/
instance instBEAlgebra : BEAlgebra FiveElemQW where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

/-- `FiveElemQW` is a bounded BE algebra with bottom `zero`. -/
instance instBoundedBEAlgebra : BoundedBEAlgebra FiveElemQW where
  zero_le x := by cases x <;> rfl

/-- `FiveElemQW` is an involutive BE algebra. -/
instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra FiveElemQW where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    cases x <;> rfl

/-- Agreement of `BEAlgebra.imp` with `impTable` on `FiveElemQW`. -/
@[scoped simp]
theorem imp_eq (x y : FiveElemQW) : imp x y = impTable x y := rfl

/-- Agreement of `BoundedBEAlgebra.bCompl` with `impTable · .zero` on `FiveElemQW`. -/
@[scoped simp]
theorem bCompl_eq (x : FiveElemQW) : bCompl x = impTable x .zero := by
  rw [bCompl_def]
  rfl

/-- The $5 \times 5$ derived meet table $x \Cap y = ((x^* \to y^*) \to y^*)^*$ on `FiveElemQW`. -/
@[expose] def capTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | .a, .a => .a
  | .a, .b => .b
  | .a, .c => .c
  | .b, .a => .b
  | .b, .b => .b
  | .b, .c => .c
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c => .c

/-- Agreement of the derived meet `cap` with `capTable` at all 25 pairs on `FiveElemQW`. -/
@[scoped simp]
theorem cap_eq_capTable (x y : FiveElemQW) : cap x y = capTable x y := by
  rw [cap_def, bCompl_eq, bCompl_eq, bCompl_eq, imp_eq, imp_eq]
  cases x <;> cases y <;> rfl

/-- `FiveElemQW` is a quantum-Wajsberg algebra. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra FiveElemQW where
  imp_cap_cap x y z := by
    simp only [cap_eq_capTable, imp_eq]
    cases x <;> cases y <;> cases z <;> rfl

/-- Non-vacuity witness confirming `(QW1)` holds on the non-Boolean, non-Wajsberg model
`FiveElemQW`, so `cap_cap_eq_of_satisfiesQW1` applies non-trivially. -/
theorem satisfiesQW1_witness : InvolutiveBEAlgebra.SatisfiesQW1 FiveElemQW :=
  QuantumWajsbergAlgebra.satisfiesQW1

/-- In `FiveElemQW`, $c \le b$ holds because $c \to b = 1$. -/
theorem c_le_b : (.c : FiveElemQW) ≤ .b := by decide

/-- Evaluation $a \to c = 1$ in `FiveElemQW`. -/
theorem imp_a_c : imp (.a : FiveElemQW) .c = .one := rfl

/-- Evaluation $a \to b = a$ in `FiveElemQW`. -/
theorem imp_a_b : imp (.a : FiveElemQW) .b = .a := rfl

/-- Failure of right monotonicity on `FiveElemQW` at $(x, y, z) = (a, c, b)$: although $c \le b$,
$a \to c = 1 \not\le a = a \to b$. -/
theorem not_imp_a_c_le_imp_a_b : ¬ (imp (.a : FiveElemQW) .c ≤ imp .a .b) := by decide

/-- Failure of the prefixing inequality on `FiveElemQW` at $(x, y, z) = (a, c, b)$:
$c \to b = 1 \not\le a = (a \to c) \to (a \to b)$. -/
theorem not_imp_c_b_le_imp_imp :
    ¬ (imp (.c : FiveElemQW) .b ≤ imp (imp .a .c) (imp .a .b)) := by
  decide

/-- Failure of antisymmetry for the BE preorder $\le$ on `FiveElemQW`: $b \le c$ and $c \le b$, yet
$b \neq c$. -/
theorem not_antisymm_le :
    (.b : FiveElemQW) ≤ .c ∧ (.c : FiveElemQW) ≤ .b ∧ (.b : FiveElemQW) ≠ .c := by
  decide

/-- No partial order on `FiveElemQW` can equip its implication operation with the structure of a
commutative quantum-B algebra. -/
theorem not_exists_commQuantumBAlgebra :
    ¬ ∃ (Q : QuantumBAlgebra FiveElemQW),
      Q.qbImp = BEAlgebra.imp ∧ QuantumBAlgebra.IsCommutative FiveElemQW := by
  rintro ⟨Q, hImp, hComm⟩
  have hstep : ∀ {u v : FiveElemQW}, imp u v = .one → @LE.le FiveElemQW Q.toLE u v := by
    intro u v huv
    have h1 : @LE.le FiveElemQW Q.toLE .one (Q.qbImp u v) := by
      rw [hImp, huv]
    have h2 : @LE.le FiveElemQW Q.toLE u (Q.qbRImp .one v) :=
      (@QuantumBAlgebra.le_qbImp_iff FiveElemQW Q .one u v).1 h1
    have h1v : imp .one v = v := one_imp v
    rwa [← (@QuantumBAlgebra.isCommutative_iff FiveElemQW Q).1 hComm .one v, hImp, h1v] at h2
  have hbc : (.b : FiveElemQW) = .c :=
    @le_antisymm FiveElemQW Q.toPartialOrder .b .c (hstep rfl) (hstep rfl)
  exact absurd hbc (by decide)

end FiveElemQW

/-- Existence of a quantum-Wajsberg algebra whose implication cannot underlie any commutative
quantum-B algebra. -/
theorem qw_exists_not_commQuantumBAlgebra :
    ∃ (X : Type) (_ : QuantumWajsbergAlgebra X),
      ¬ ∃ (Q : QuantumBAlgebra X),
        Q.qbImp = BEAlgebra.imp ∧ QuantumBAlgebra.IsCommutative X :=
  ⟨FiveElemQW, inferInstance, FiveElemQW.not_exists_commQuantumBAlgebra⟩

end FiveElemNonQuantumB

end Papers.arxiv_2303_16481

end
