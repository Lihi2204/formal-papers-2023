module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ismael Calomino, Gustavo Pelaitay, William Zuluaga Botero,
"An alternative definition of tense operators on residuated lattices",
arXiv:2312.10876 (v1), https://arxiv.org/abs/2312.10876.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_10876.TenseICRDL

/-!
# Finite Separation Models and Counterexamples for Tense ICRDL-Algebras

This module provides concrete finite algebraic models for Section 3 of Calomino, Pelaitay, and
Zuluaga Botero, *An alternative definition of tense operators on residuated lattices*
(`arXiv:2312.10876v1`):

- `SixElemRemark1`: the 6-element lattice of Remark 8; records both the
  discrepancy witnesses showing the published `G, H, F, P` table violates `(T1)` and `(T5)` and
  the valid identity-operator `StrongTenseICRDLAlgebra` structure on the same 6-element lattice
  showing it is not a Bakhshi tense residuated lattice (`F a ≠ ¬G(¬a)` and `P c ≠ ¬H(¬c)`).
- `FourChainRemark2`: the 4-element chain of Remark 9 with `G = H = 1`, which is
  a Bakhshi tense residuated lattice but not a tense ICRDL-algebra (`G 0 = 1 ≠ 0`, `H 0 = 1 ≠ 0`).
- `ThreeChainCounterexample`: the 3-element Heyting chain with `G = H = F = P = id`, proving that
  the `(2) ⇒ (1)` direction of Theorem 16 fails for conditions `(A1)` and `(A2)`.

## Main declarations

- `SixElemRemark1.published_table_fails_T1`, `SixElemRemark1.published_table_fails_T5`,
  `SixElemRemark1.id_not_bakhshi_F_P`.
- `FourChainRemark2.bakhshi_not_tenseICRDL`.
- `ThreeChainCounterexample.regular_tenseBoolean_and_not_A1A2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2312.10876v1`), Section 3:

- Remark 8 (lines 180–230): `SixElemRemark1`.
- Remark 9 (lines 232–254): `FourChainRemark2`.
- Theorem 16 (lines 354–373): `ThreeChainCounterexample.regular_tenseBoolean_and_not_A1A2`.
-/

public section

namespace Papers.arxiv_2312_10876

open ICRDLAlgebra

/-! ### Remark 8: 6-Element Separating Lattice -/

/-- The 6-element Heyting algebra `0 < a, b < c; a < d; c, d < 1` with `* = ⊓`. -/
inductive SixElemRemark1 : Type
  | zero | a | b | c | d | one
  deriving DecidableEq

namespace SixElemRemark1

/-- Order relation on `SixElemRemark1`. -/
@[expose]
def le : SixElemRemark1 → SixElemRemark1 → Prop
  | zero, _ => True
  | _, one => True
  | a, a | a, c | a, d => True
  | b, b | b, c => True
  | c, c | d, d => True
  | _, _ => False

instance instDecidableRelLe : DecidableRel le := fun x y ↦ by
  cases x <;> cases y <;> unfold le <;> infer_instance

/-- Join on `SixElemRemark1`. -/
@[expose]
def sup : SixElemRemark1 → SixElemRemark1 → SixElemRemark1
  | zero, y => y
  | x, zero => x
  | one, _ | _, one => one
  | a, a => a
  | a, b | b, a => c
  | a, c | c, a => c
  | a, d | d, a => d
  | b, b => b
  | b, c | c, b => c
  | c, c => c
  | d, d => d
  | _, _ => one

/-- Meet on `SixElemRemark1` (also the monoidal product `* = ⊓`). -/
@[expose]
def inf : SixElemRemark1 → SixElemRemark1 → SixElemRemark1
  | one, y => y
  | x, one => x
  | zero, _ | _, zero => zero
  | a, a => a
  | a, c | c, a => a
  | a, d | d, a => a
  | b, b => b
  | b, c | c, b => b
  | c, c => c
  | c, d | d, c => a
  | d, d => d
  | _, _ => zero

/-- Heyting implication table on `SixElemRemark1`. -/
@[expose]
def himp : SixElemRemark1 → SixElemRemark1 → SixElemRemark1
  | zero, _ => one
  | a, zero | a, b => b
  | a, _ => one
  | b, zero | b, a | b, d => d
  | b, _ => one
  | c, zero => zero
  | c, a | c, d => d
  | c, b => b
  | c, _ => one
  | d, zero | d, b => b
  | d, a | d, c => c
  | d, _ => one
  | one, y => y

instance instDistribLattice : DistribLattice SixElemRemark1 where
  le := le
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_sup_inf x y z := by cases x <;> cases y <;> cases z <;> decide

instance instBoundedOrder : BoundedOrder SixElemRemark1 where
  top := one
  bot := zero
  le_top x := by cases x <;> trivial
  bot_le x := by cases x <;> trivial

instance instICRDLAlgebra : ICRDLAlgebra SixElemRemark1 where
  mul := inf
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by
    change le (inf x y) z ↔ le y (himp x z)
    cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Candidate operator `G` from the printed six-element operator table. -/
@[expose]
def pubG : SixElemRemark1 → SixElemRemark1
  | zero => zero | a => a | b => zero | c => c | d => d | one => one

/-- Candidate operator `H` from the printed six-element operator table. -/
@[expose]
def pubH : SixElemRemark1 → SixElemRemark1
  | zero => zero | a => zero | b => b | c => c | d => zero | one => one

/-- Candidate operator `F` from the printed six-element operator table. -/
@[expose]
def pubF : SixElemRemark1 → SixElemRemark1
  | zero => zero | a => c | b => b | c => c | d => one | one => one

/-- Candidate operator `P` from the printed six-element operator table. -/
@[expose]
def pubP : SixElemRemark1 → SixElemRemark1 := id

/-- Discrepancy witness: the printed operator table violates `(T1)` at `x = b, y = b`, since
`pubP b = b ≤ b` while `b ≤ pubG b = 0` is false. -/
theorem published_table_fails_T1 :
    ¬(pubP b ≤ b ↔ b ≤ pubG b) := by
  change ¬(le (pubP b) b ↔ le b (pubG b))
  decide

/-- Discrepancy witness: the printed operator table violates `(T5)` for `H` at `x = a, y = b`,
since `pubH (a ⊔ b) = c` is not below `pubH a ⊔ pubP b = b`. -/
theorem published_table_fails_T5 :
    ¬(pubH (a ⊔ b) ≤ pubH a ⊔ pubP b) := by
  change ¬le (pubH (sup a b)) (sup (pubH a) (pubP b))
  decide

/-- Valid strong tense ICRDL-algebra structure on `SixElemRemark1` using identity tense operators
`G = H = F = P = id`. -/
instance instStrongTenseICRDLAlgebra : StrongTenseICRDLAlgebra SixElemRemark1 where
  G := id
  H := id
  F := id
  P := id
  P_le_iff_le_G := Iff.rfl
  F_le_iff_le_H := Iff.rfl
  G_bot := rfl
  H_bot := rfl
  G_mul_F_le _ _ := le_rfl
  H_mul_P_le _ _ := le_rfl
  G_sup_le _ _ := le_rfl
  H_sup_le _ _ := le_rfl
  G_himp_le _ _ := le_rfl
  H_himp_le _ _ := le_rfl
  G_inf_F_le _ _ := le_rfl
  H_inf_P_le _ _ := le_rfl

/-- Separation witness: `SixElemRemark1` with `G = H = F = P = id` is a tense ICRDL-algebra in
which Bakhshi's definitional relations `F(x) = ¬G(¬x)` and `P(x) = ¬H(¬x)` both fail:
`F(a) = a ≠ d = ¬G(¬a)` and `P(c) = c ≠ 1 = ¬H(¬c)`. -/
theorem id_not_bakhshi_F_P :
    TenseICRDLAlgebra.F a ≠ neg (TenseICRDLAlgebra.G (neg a)) ∧
    TenseICRDLAlgebra.P c ≠ neg (TenseICRDLAlgebra.H (neg c)) := by
  decide

end SixElemRemark1

/-! ### Remark 9: 4-Element Chain Separation -/

/-- The 4-element chain `0 < a < b < 1` equipped with Łukasiewicz product
(`b * b = a`, `a * a = a * b = 0`). -/
inductive FourChainRemark2 : Type
  | zero | a | b | one
  deriving DecidableEq

namespace FourChainRemark2

/-- Linear order on `FourChainRemark2`: `zero < a < b < one`. -/
@[expose]
def rank : FourChainRemark2 → Nat
  | zero => 0 | a => 1 | b => 2 | one => 3

/-- Monoidal product table on the 4-element Łukasiewicz chain. -/
@[expose]
def mul : FourChainRemark2 → FourChainRemark2 → FourChainRemark2
  | one, y => y
  | x, one => x
  | b, b => a
  | _, _ => zero

/-- Residual implication table on the 4-element Łukasiewicz chain. -/
@[expose]
def himp : FourChainRemark2 → FourChainRemark2 → FourChainRemark2
  | zero, _ => one
  | a, zero => b
  | a, _ => one
  | b, zero => a
  | b, a => b
  | b, _ => one
  | one, y => y

instance instLinearOrder : LinearOrder FourChainRemark2 :=
  LinearOrder.lift' rank (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)

instance instBoundedOrder : BoundedOrder FourChainRemark2 where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

instance instICRDLAlgebra : ICRDLAlgebra FourChainRemark2 where
  mul := mul
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

/-- Constant-top operators `G(x) = H(x) = 1` define a `BakhshiTenseRL` on `FourChainRemark2`. -/
instance instBakhshiTenseRL : BakhshiTenseRL FourChainRemark2 where
  G _ := one
  H _ := one
  G_top := rfl
  H_top := rfl
  G_himp_le x y := by cases x <;> cases y <;> decide
  H_himp_le x y := by cases x <;> cases y <;> decide
  le_G_neg_H_neg x := by cases x <;> decide
  le_H_neg_G_neg x := by cases x <;> decide

/-- Separation witness: `FourChainRemark2` with `G = H = 1` satisfies Bakhshi's axioms
`(TRL0)`–`(TRL2)` while violating `(T3)` (`G 0 = 1 ≠ 0` and `H 0 = 1 ≠ 0`). -/
theorem bakhshi_not_tenseICRDL :
    BakhshiTenseRL.G (⊥ : FourChainRemark2) ≠ ⊥ ∧
    BakhshiTenseRL.H (⊥ : FourChainRemark2) ≠ ⊥ := by
  decide

end FourChainRemark2

/-! ### Counterexample to Theorem 16 `(2) ⇒ (1)` for Conditions `(A1)` and `(A2)` -/

/-- The 3-element Heyting chain `0 < a < 1` with identity tense operators `G = H = F = P = id`.
It is pseudocomplemented, so `(Regular L, regG, regH)` is a 2-element tense Boolean algebra (with
`regF = F_B` and `regP = P_B`), yet both `(A1)` and `(A2)` fail at the middle element `a`. -/
inductive ThreeChainCounterexample : Type
  | zero | mid | one
  deriving DecidableEq

namespace ThreeChainCounterexample

/-- Numeric rank `zero ↦ 0, mid ↦ 1, one ↦ 2`. -/
@[expose]
def rank : ThreeChainCounterexample → Nat
  | zero => 0 | mid => 1 | one => 2

/-- Heyting implication on the 3-element chain. -/
@[expose]
def himp : ThreeChainCounterexample → ThreeChainCounterexample → ThreeChainCounterexample
  | x, y => if rank x ≤ rank y then one else y

instance instLinearOrder : LinearOrder ThreeChainCounterexample :=
  LinearOrder.lift' rank (fun x y h ↦ by cases x <;> cases y <;> cases h <;> rfl)

instance instBoundedOrder : BoundedOrder ThreeChainCounterexample where
  top := one
  bot := zero
  le_top x := by cases x <;> decide
  bot_le x := by cases x <;> decide

instance instICRDLAlgebra : ICRDLAlgebra ThreeChainCounterexample where
  mul := min
  one := one
  himp := himp
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> decide
  one_mul x := by cases x <;> decide
  mul_one x := by cases x <;> decide
  mul_comm x y := by cases x <;> cases y <;> decide
  mul_le_iff_le_himp {x y z} := by cases x <;> cases y <;> cases z <;> decide
  one_eq_top := rfl

instance instStrongTenseICRDLAlgebra : StrongTenseICRDLAlgebra ThreeChainCounterexample where
  G := id
  H := id
  F := id
  P := id
  P_le_iff_le_G := Iff.rfl
  F_le_iff_le_H := Iff.rfl
  G_bot := rfl
  H_bot := rfl
  G_mul_F_le _ _ := le_rfl
  H_mul_P_le _ _ := le_rfl
  G_sup_le _ _ := le_rfl
  H_sup_le _ _ := le_rfl
  G_himp_le _ _ := le_rfl
  H_himp_le _ _ := le_rfl
  G_inf_F_le _ _ := le_rfl
  H_inf_P_le _ _ := le_rfl

/-- `ThreeChainCounterexample` is pseudocomplemented (`x ⊓ ¬x = 0` for all `x`). -/
theorem isPseudocomplemented : IsPseudocomplemented ThreeChainCounterexample := by
  intro x; cases x <;> decide

/-- Disproof showing that `(Regular L, regG, regH)` being a `TenseBooleanAlgebra` does not imply
conditions `(A1)` and `(A2)`: on `ThreeChainCounterexample`, `(Regular L, regG, regH)` is a
`TenseBooleanAlgebra` (with `regF = F_B` and `regP = P_B`), yet `¬F(¬mid) = 1 ≰ mid = G(mid)` and
`¬P(¬mid) = 1 ≰ mid = H(mid)`, so `¬HasA1A2 ThreeChainCounterexample`. -/
theorem regular_tenseBoolean_and_not_A1A2 :
    (∃ T : TenseBooleanAlgebra (Regular ThreeChainCounterexample),
      T.toLattice = Regular.instLattice ∧ T.top = ⊤ ∧ T.bot = ⊥ ∧
      T.G = TenseICRDLAlgebra.regG ∧ T.H = TenseICRDLAlgebra.regH) ∧
    ¬TenseICRDLAlgebra.HasA1A2 ThreeChainCounterexample := by
  refine ⟨⟨TenseICRDLAlgebra.regularTenseBooleanAlgebra isPseudocomplemented,
    rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨hA1, _⟩
  have h := hA1 mid
  revert h
  decide

end ThreeChainCounterexample

end Papers.arxiv_2312_10876
