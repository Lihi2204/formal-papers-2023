module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Quantum-Wajsberg
   algebras", arXiv:2303.16481v5, https://arxiv.org/abs/2303.16481. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16481/README.md.
-/

public import Papers.arxiv_2303_16481.QuantumWajsberg
public import Papers.arxiv_2303_16481.WajsbergConnection

/-!
# Finite Quantum-MV and MV Examples and Non-Quantum-B Separation (`arXiv:2303.16481v5`)

This module formalizes Section 5 finite examples and separation corollaries of Lavinia Corina
Ciungu, *Quantum-Wajsberg algebras* (`arXiv:2303.16481v5`, `Quantum-Wajsberg_algebras.tex`)
inside `namespace Papers.arxiv_2303_16481`, connecting `QuantumWajsbergAlgebra`,
`LeftQuantumMVAlgebra`, `RightQuantumMVAlgebra`, `LeftMVAlgebra`, and `WajsbergAlgebra` on
`FiveElemQW` and `FiveElemWajsberg`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2303_16481`:

- `FiveElemQW.instLeftQuantumMVAlgebra`, `FiveElemQW.instRightQuantumMVAlgebra`,
  `leftQMV_exists_not_commQuantumBAlgebra`: canonical left/right-QMV instances on `FiveElemQW` and
  separation from commutative quantum-B algebras.
- `FiveElemQW.odotTable`, `FiveElemQW.odot_eq_odotTable`, `FiveElemQW.mOdot_eq_odotTable`,
  `FiveElemQW.oplusTable`, `FiveElemQW.oplus_eq_oplusTable`, `FiveElemQW.mOplus_eq_oplusTable`:
  explicit $5 \times 5$ derived $\odot$ and $\oplus$ tables on `FiveElemQW`.
- `FiveElemQW.mCap_a_c`, `FiveElemQW.mCap_c_a`, `FiveElemQW.mCap_a_c_ne_mCap_c_a`,
  `FiveElemQW.mCap_mCup_witness`, `FiveElemQW.not_exists_leftMVAlgebra`,
  `leftQMV_exists_not_leftMVAlgebra`, `qw_exists_not_wajsbergAlgebra`: non-MV and Theorem 5.14
  witnesses on `FiveElemQW`, separating QMV and QW algebras from MV and Wajsberg algebras.
- `FiveElemQW.mOplus_one_left`, `FiveElemQW.mOplus_one_zero_ne_zero`,
  `FiveElemQW.mOplus_one_a_ne_a`, `FiveElemQW.mOplus_one_b_ne_b`, `FiveElemQW.mOplus_one_c_ne_c`:
  repaired evaluations and disproofs for row `1` of $\oplus$ in `FiveElemQW`.
- `FiveElemWajsberg.instLeftMVAlgebra`, `FiveElemWajsberg.instLeftQuantumMVAlgebra`,
  `FiveElemWajsberg.instLeftMVAlgebra_toLeftQuantumMVAlgebra_eq`,
  `FiveElemWajsberg.instLeftQuantumMVAlgebra_eq_toLeftQuantumMVAlgebra`: left-MV and left-QMV
  instances on `FiveElemWajsberg` compatible with its quantum-Wajsberg structure.
- `FiveElemWajsberg.odotTable`, `FiveElemWajsberg.mOdot_eq_odotTable`,
  `FiveElemWajsberg.oplusTable`, `FiveElemWajsberg.mOplus_eq_oplusTable`,
  `FiveElemWajsberg.mOplus_b_c`, `FiveElemWajsberg.mOplus_b_c_ne_one`,
  `FiveElemWajsberg.mOplus_one_left`, `FiveElemWajsberg.mOplus_one_zero_ne_zero`,
  `FiveElemWajsberg.mOplus_one_a_ne_a`, `FiveElemWajsberg.mOplus_one_b_ne_b`,
  `FiveElemWajsberg.mOplus_one_c_ne_c`: derived tables, repaired evaluations, and disproofs for
  `b ⊕ c` and row `1` of $\oplus$ in `FiveElemWajsberg`.

## Source correspondence

Corresponds to `Quantum-Wajsberg_algebras.tex` (`arXiv:2303.16481v5`), Section 5:
Corollary 5.2 (lines 1047–1051), Example 5.7 (lines 1110–1135), Example 5.8
(lines 1137–1161), Remark 5.9 (lines 1163–1165), and Theorem 5.14. See
`Papers/arxiv_2303_16481/README.md` (`## Formalization Notes`) for notes on the derived
$\oplus$ tables in Examples 5.7 and 5.8.
-/

public section

namespace Papers.arxiv_2303_16481

section FiveElemQWExamples

namespace FiveElemQW

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra LeftMBEAlgebra InvolutiveLeftMBEAlgebra

/-- Canonical left-quantum-MV algebra structure on `FiveElemQW`, induced by its quantum-Wajsberg
algebra structure. -/
instance instLeftQuantumMVAlgebra : LeftQuantumMVAlgebra FiveElemQW :=
  instQuantumWajsbergAlgebra.toLeftQuantumMVAlgebra

/-- Canonical right-quantum-MV algebra structure on `FiveElemQW`. -/
instance instRightQuantumMVAlgebra : RightQuantumMVAlgebra FiveElemQW :=
  instLeftQuantumMVAlgebra.toRightQuantumMVAlgebra

/-- Explicit $5 \times 5$ derived multiplication table $x \odot y = (x \to y^*)^*$ on
`FiveElemQW`. -/
@[expose] def odotTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .a, .a => .b
  | .one, y => y
  | x, .one => x
  | _, _ => .zero

/-- Explicit $5 \times 5$ derived disjunction table $x \oplus y = x^* \to y$ on `FiveElemQW`. -/
@[expose] def oplusTable : FiveElemQW → FiveElemQW → FiveElemQW
  | .zero, y => y
  | x, .zero => x
  | .b, .b => .a
  | _, _ => .one

/-- Agreement of `InvolutiveBEAlgebra.odot` with `odotTable` on `FiveElemQW`. -/
@[scoped simp]
theorem odot_eq_odotTable (x y : FiveElemQW) : odot x y = odotTable x y := by
  rw [odot_def, bCompl_eq, bCompl_eq, imp_eq]
  cases x <;> cases y <;> rfl

/-- Agreement of `LeftMBEAlgebra.mOdot` with `odotTable` on `FiveElemQW`. -/
theorem mOdot_eq_odotTable (x y : FiveElemQW) : mOdot x y = odotTable x y :=
  (toInvolutiveLeftMBEAlgebra_mOdot instInvolutiveBEAlgebra x y).trans (odot_eq_odotTable x y)

/-- Agreement of `InvolutiveBEAlgebra.oplus` with `oplusTable` on `FiveElemQW`. -/
@[scoped simp]
theorem oplus_eq_oplusTable (x y : FiveElemQW) : oplus x y = oplusTable x y := by
  rw [oplus_eq_bCompl_odot, odot_eq_odotTable, bCompl_eq, bCompl_eq, bCompl_eq]
  cases x <;> cases y <;> rfl

/-- Agreement of `LeftMBEAlgebra.mOplus` with `oplusTable` on `FiveElemQW`. -/
theorem mOplus_eq_oplusTable (x y : FiveElemQW) : mOplus x y = oplusTable x y :=
  (toInvolutiveLeftMBEAlgebra_mOplus instInvolutiveBEAlgebra x y).trans (oplus_eq_oplusTable x y)

/-- Evaluation $(a^* \odot c)^* \odot c = c$ in `FiveElemQW`. -/
theorem mCap_a_c : mCap FiveElemQW.a .c = .c :=
  (toInvolutiveLeftMBEAlgebra_mCap instInvolutiveBEAlgebra .a .c).trans (cap_eq_capTable .a .c)

/-- Evaluation $(c^* \odot a)^* \odot a = a$ in `FiveElemQW`. -/
theorem mCap_c_a : mCap FiveElemQW.c .a = .a :=
  (toInvolutiveLeftMBEAlgebra_mCap instInvolutiveBEAlgebra .c .a).trans (cap_eq_capTable .c .a)

/-- Non-commutativity witness for `mCap` in `FiveElemQW`:
$(a^* \odot c)^* \odot c = c \neq a = (c^* \odot a)^* \odot a$. -/
theorem mCap_a_c_ne_mCap_c_a : mCap FiveElemQW.a .c ≠ mCap .c .a := by
  rw [mCap_a_c, mCap_c_a]; decide

/-- Non-vacuity witness for Theorem 5.14 on `FiveElemQW`: while
$(y^* \sqcup_m x) \odot y = x \odot y$ holds for all $x, y$ (as in every left-QMV algebra),
absorption $x \sqcap_m (x \sqcup_m y) = x$ holds at $(a, b)$ (`a ⊓_m (a ⊔_m b) = a`) yet fails at
$(a, c)$ (`a ⊓_m (a ⊔_m c) = c ≠ a`), witnessing non-commutativity of `mCap`. -/
theorem mCap_mCup_witness :
    mCap FiveElemQW.a (mCup .a .b) = .a ∧
      mCap FiveElemQW.a (mCup .a .c) ≠ .a ∧
      ∀ x y : FiveElemQW, mOdot (mCup (mCompl y) x) y = mOdot x y := by
  have hmCap : ∀ u v : FiveElemQW, mCap u v = capTable u v := fun u v ↦
    (toInvolutiveLeftMBEAlgebra_mCap instInvolutiveBEAlgebra u v).trans (cap_eq_capTable u v)
  have hmCompl : ∀ u : FiveElemQW, mCompl u = impTable u .zero := fun u ↦
    (toInvolutiveLeftMBEAlgebra_mCompl instInvolutiveBEAlgebra u).trans (bCompl_eq u)
  have hmCup : ∀ u v : FiveElemQW,
      mCup u v = impTable (capTable (impTable u .zero) (impTable v .zero)) .zero := by
    intro u v; rw [mCup_def, hmCompl, hmCompl, hmCap, hmCompl]
  refine ⟨?_, ?_, fun x y ↦ ?_⟩
  · rw [hmCup, hmCap]; rfl
  · rw [hmCup, hmCap]; decide
  · rw [hmCup, hmCompl, mOdot_eq_odotTable, mOdot_eq_odotTable]
    cases x <;> cases y <;> rfl

/-- `FiveElemQW` carries no `LeftMVAlgebra` structure extending its involutive left-m-BE
structure. -/
theorem not_exists_leftMVAlgebra :
    ¬ ∃ (M : LeftMVAlgebra FiveElemQW),
      M.toInvolutiveLeftMBEAlgebra = instLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra := by
  rintro ⟨M, hM⟩
  have h1 : @mCap FiveElemQW M.toInvolutiveLeftMBEAlgebra .a .c =
      @mCap FiveElemQW M.toInvolutiveLeftMBEAlgebra .c .a := M.mCap_comm .a .c
  rw [hM] at h1
  exact mCap_a_c_ne_mCap_c_a h1

/-- Repaired evaluation of row `1` of $\oplus$ in `FiveElemQW`: $1 \oplus y = 1$ for every $y$. -/
theorem mOplus_one_left (y : FiveElemQW) : mOplus .one y = .one := by
  rw [mOplus_eq_oplusTable]; cases y <;> rfl

/-- Disproof of the printed value $1 \oplus 0 = 0$ in `FiveElemQW`: $1 \oplus 0 = 1 \neq 0$. -/
theorem mOplus_one_zero_ne_zero : mOplus FiveElemQW.one .zero ≠ .zero := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus a = a$ in `FiveElemQW`: $1 \oplus a = 1 \neq a$. -/
theorem mOplus_one_a_ne_a : mOplus FiveElemQW.one .a ≠ .a := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus b = b$ in `FiveElemQW`: $1 \oplus b = 1 \neq b$. -/
theorem mOplus_one_b_ne_b : mOplus FiveElemQW.one .b ≠ .b := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus c = c$ in `FiveElemQW`: $1 \oplus c = 1 \neq c$. -/
theorem mOplus_one_c_ne_c : mOplus FiveElemQW.one .c ≠ .c := by
  rw [mOplus_one_left]; decide

end FiveElemQW

/-- In general, a left-quantum-MV algebra need not be a commutative quantum-B algebra (nor can any
partial order make its induced BE implication a commutative quantum-B algebra). -/
theorem leftQMV_exists_not_commQuantumBAlgebra :
    ∃ (X : Type) (M : LeftQuantumMVAlgebra X),
      ¬ ∃ (Q : QuantumBAlgebra X),
        Q.qbImp = @BEAlgebra.imp X M.toQuantumWajsbergAlgebra.toBEAlgebra ∧
          QuantumBAlgebra.IsCommutative X := by
  refine ⟨FiveElemQW, FiveElemQW.instLeftQuantumMVAlgebra, ?_⟩
  have hQW :
      FiveElemQW.instLeftQuantumMVAlgebra.toQuantumWajsbergAlgebra =
        FiveElemQW.instQuantumWajsbergAlgebra :=
    (QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra FiveElemQW).left_inv
      FiveElemQW.instQuantumWajsbergAlgebra
  rw [congrArg (fun Q : QuantumWajsbergAlgebra FiveElemQW ↦ Q.toBEAlgebra) hQW]
  exact FiveElemQW.not_exists_commQuantumBAlgebra

/-- Existence of a left-quantum-MV algebra that is not a left-MV algebra. -/
theorem leftQMV_exists_not_leftMVAlgebra :
    ∃ (X : Type) (M : LeftQuantumMVAlgebra X),
      ¬ ∃ (N : LeftMVAlgebra X), N.toInvolutiveLeftMBEAlgebra = M.toInvolutiveLeftMBEAlgebra :=
  ⟨FiveElemQW, FiveElemQW.instLeftQuantumMVAlgebra, FiveElemQW.not_exists_leftMVAlgebra⟩

/-- Existence of a quantum-Wajsberg algebra that does not arise from any Wajsberg algebra
(equivalently, obtained via $\Psi$ from a non-MV quantum-MV algebra). -/
theorem qw_exists_not_wajsbergAlgebra :
    ∃ (X : Type) (Q : QuantumWajsbergAlgebra X),
      ¬ ∃ (W : WajsbergAlgebra X),
        @WajsbergAlgebra.toQuantumWajsbergAlgebra X W = Q := by
  refine ⟨FiveElemQW, FiveElemQW.instQuantumWajsbergAlgebra, ?_⟩
  rw [qw_exists_wajsbergAlgebra_iff_le_imp_leQ]
  intro h
  exact FiveElemQW.not_antisymm_le.2.2
    (InvolutiveBEAlgebra.leQ_antisymm
      (h .b .c FiveElemQW.not_antisymm_le.1) (h .c .b FiveElemQW.not_antisymm_le.2.1))

end FiveElemQWExamples

section FiveElemWajsbergExamples

namespace FiveElemWajsberg

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

/-- Canonical left-MV algebra structure on `FiveElemWajsberg`, sharing `1` (`.one`), `0` (`.zero`),
multiplication, and complementation with `FiveElemWajsberg.instQuantumWajsbergAlgebra`. -/
instance instLeftMVAlgebra : LeftMVAlgebra FiveElemWajsberg where
  one := .one
  zero := .zero
  mOdot x y := negTable (impTable x (negTable y))
  mCompl := negTable
  one_mOdot x := by cases x <;> rfl
  mOdot_comm x y := by cases x <;> cases y <;> rfl
  mOdot_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  mOdot_zero x := by cases x <;> rfl
  mOdot_mCompl_self x := by cases x <;> rfl
  zero_eq_mCompl_one := rfl
  mCompl_mCompl x := by cases x <;> rfl
  mCap_comm x y := by cases x <;> cases y <;> rfl

/-- Canonical left-quantum-MV algebra structure on `FiveElemWajsberg`, obtained directly from
`FiveElemWajsberg.instLeftMVAlgebra`. -/
instance instLeftQuantumMVAlgebra : LeftQuantumMVAlgebra FiveElemWajsberg :=
  LeftMVAlgebra.toLeftQuantumMVAlgebra

/-- Compatibility of the left-MV-induced left-quantum-MV structure with
`instLeftQuantumMVAlgebra`. -/
theorem instLeftMVAlgebra_toLeftQuantumMVAlgebra_eq :
    LeftMVAlgebra.toLeftQuantumMVAlgebra = instLeftQuantumMVAlgebra :=
  rfl

/-- Agreement between `FiveElemWajsberg.instLeftQuantumMVAlgebra` and the quantum-MV structure
induced via $\Phi$ from `FiveElemWajsberg.instQuantumWajsbergAlgebra`. -/
theorem instLeftQuantumMVAlgebra_eq_toLeftQuantumMVAlgebra :
    instLeftQuantumMVAlgebra = instQuantumWajsbergAlgebra.toLeftQuantumMVAlgebra := by
  let Q := instQuantumWajsbergAlgebra
  refine LeftQuantumMVAlgebra.ext ?_ ?_ (fun x y ↦ ?_) (fun x ↦ ?_)
  · exact ((InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_one Q.toInvolutiveBEAlgebra).trans
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra_one FiveElemWajsberg instWajsbergAlgebra)).symm
  · exact ((InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_zero Q.toInvolutiveBEAlgebra).trans
      (@WajsbergAlgebra.toQuantumWajsbergAlgebra_zero FiveElemWajsberg instWajsbergAlgebra)).symm
  · rw [InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot Q.toInvolutiveBEAlgebra,
      @InvolutiveBEAlgebra.odot_def FiveElemWajsberg Q.toInvolutiveBEAlgebra,
      @WajsbergAlgebra.toQuantumWajsbergAlgebra_imp FiveElemWajsberg instWajsbergAlgebra,
      bCompl_eq_negTable, bCompl_eq_negTable, wImp_eq]
    rfl
  · rw [InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCompl Q.toInvolutiveBEAlgebra,
      bCompl_eq_negTable]
    rfl

/-- Explicit $5 \times 5$ derived multiplication table on `FiveElemWajsberg`. -/
@[expose] def odotTable : FiveElemWajsberg → FiveElemWajsberg → FiveElemWajsberg
  | .a, .a => .c
  | .a, .c => .b
  | .c, .a => .b
  | .one, y => y
  | x, .one => x
  | _, _ => .zero

/-- Explicit $5 \times 5$ derived disjunction table $x \oplus y = x^* \to y$ on
`FiveElemWajsberg`. -/
@[expose] def oplusTable : FiveElemWajsberg → FiveElemWajsberg → FiveElemWajsberg
  | .zero, y => y
  | x, .zero => x
  | .b, .b => .c
  | .b, .c => .a
  | .c, .b => .a
  | _, _ => .one

/-- Agreement of `LeftMBEAlgebra.mOdot` with `odotTable` on `FiveElemWajsberg`. -/
@[scoped simp]
theorem mOdot_eq_odotTable (x y : FiveElemWajsberg) : mOdot x y = odotTable x y := by
  cases x <;> cases y <;> rfl

/-- Agreement of `LeftMBEAlgebra.mOplus` with `oplusTable` on `FiveElemWajsberg`. -/
@[scoped simp]
theorem mOplus_eq_oplusTable (x y : FiveElemWajsberg) : mOplus x y = oplusTable x y := by
  rw [mOplus_def, mOdot_eq_odotTable]
  cases x <;> cases y <;> rfl

/-- Repaired evaluation $b \oplus c = a$ in `FiveElemWajsberg`. -/
theorem mOplus_b_c : mOplus FiveElemWajsberg.b .c = .a :=
  mOplus_eq_oplusTable .b .c

/-- Disproof of the printed entry $b \oplus c = 1$ in `FiveElemWajsberg`:
$b \oplus c = a \neq 1$. -/
theorem mOplus_b_c_ne_one : mOplus FiveElemWajsberg.b .c ≠ .one := by
  rw [mOplus_b_c]; decide

/-- Repaired evaluation of row `1` of $\oplus$ in `FiveElemWajsberg`: $1 \oplus y = 1$ for every
$y$. -/
theorem mOplus_one_left (y : FiveElemWajsberg) : mOplus .one y = .one :=
  one_mOplus y

/-- Disproof of the printed value $1 \oplus 0 = 0$ in `FiveElemWajsberg`:
$1 \oplus 0 = 1 \neq 0$. -/
theorem mOplus_one_zero_ne_zero : mOplus FiveElemWajsberg.one .zero ≠ .zero := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus a = a$ in `FiveElemWajsberg`:
$1 \oplus a = 1 \neq a$. -/
theorem mOplus_one_a_ne_a : mOplus FiveElemWajsberg.one .a ≠ .a := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus b = b$ in `FiveElemWajsberg`:
$1 \oplus b = 1 \neq b$. -/
theorem mOplus_one_b_ne_b : mOplus FiveElemWajsberg.one .b ≠ .b := by
  rw [mOplus_one_left]; decide

/-- Disproof of the printed value $1 \oplus c = c$ in `FiveElemWajsberg`:
$1 \oplus c = 1 \neq c$. -/
theorem mOplus_one_c_ne_c : mOplus FiveElemWajsberg.one .c ≠ .c := by
  rw [mOplus_one_left]; decide

end FiveElemWajsberg

end FiveElemWajsbergExamples

end Papers.arxiv_2303_16481

end
