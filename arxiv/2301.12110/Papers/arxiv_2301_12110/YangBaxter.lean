module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slava Naprienko, "Free fermionic Schur
   functions", arXiv:2301.12110, https://arxiv.org/abs/2301.12110, DOI:
   https://doi.org/10.1016/j.aim.2023.109413. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12110.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Yang–Baxter Equations and Row Transfer Operator Relations

This module formalizes Section 3.3 (and the mixed operator relation from Section 3.4) of Slava
Naprienko, *Free fermionic Schur functions* (`arXiv:2301.12110`).

## Main declarations

- `smul_RMat_eq_R1Mat_mul_R2Mat`, `RMat_eq_inv_smul_R1Mat_mul_R2Mat`: factorization of $R$ into
  $R^1$ and $R^2$.
- `op12`, `op23`, `refined_ybe_R1`, `refined_ybe_R2`, `refined_ybe_R`: the refined Yang–Baxter
  equations ($RRR = RRR$).
- `R1Mat_mul_inv`, `R2Mat_mul_inv`, `RMat_mul_inv`: natural inverses of $R^1, R^2, R$.
- `EMat`, `EPrimeMat`, `siteOp`, `R1Mat_eq_sub_EMat`, `R2Mat_eq_add_EPrimeMat`, `EMat_braid`,
  `EPrimeMat_braid`, `siteOp_mul`, `siteOp_comm_of_far`, `siteOp_braid`: braid-idempotent
  decomposition of $R^1$ and $R^2$.
- `refined_startriangle_R1`, `refined_startriangle_R2`, `refined_startriangle_R`: Theorem
  `thm:refinedstartriangle` ($RTT = TTR$).
- `RCheck`, `rowT`, `rowT_startriangle_R1`, `rowT_startriangle_R2`, `rowT_startriangle_R`,
  `monodromy_ybe_R1`, `monodromy_ybe_R2`, `monodromy_ybe_R`, `dualOpM_eq_opM_rev`,
  `dualR1Mat`, `dualR2Mat`, `dualRMat`, `dual_monodromy_ybe_R1`, `dual_monodromy_ybe_R2`,
  `dual_monodromy_ybe_R`: multi-column star-triangle and monodromy YBE (`lem:ybmonodromy`).
- `opA_symm_x`, `opA_symm_y`, `opA_comm`, `opD_symm_x`, `opD_symm_y`, `opD_comm`,
  `opB_partial_symm_x`, `opB_partial_symm_y`, `opC_partial_symm_x`, `opC_partial_symm_y`,
  `dualOpA_symm_x`, `dualOpA_symm_y`, `dualOpA_comm`, `dualOpD_symm_x`, `dualOpD_symm_y`,
  `dualOpD_comm`, `dualOpB_partial_symm_x`, `dualOpB_partial_symm_y`, `dualOpC_partial_symm_x`,
  `dualOpC_partial_symm_y`: Proposition `lem:operatorrelations` over any commutative ring $R$.
- `mixed_ybe`, `mixed_ybe_rev`, `monodromy_ybe_mixed`, `monodromy_ybe_mixed_rev`,
  `mixed_rel_AA_CC`, `mixed_rel_AA_BB`, `mixed_rel_DD_BB`, `mixed_rel_DD_CC`, `mixed_comm_AD`,
  `finite_operator_cauchy`, `mixed_rel_AA_CC_DD`: mixed Yang–Baxter equation, Corollary
  `lem:dualybmonodromy`, mixed operator relations, Proposition `lem:finiteoperatorcauchy`, and
  the mixed relation from Section 3.4.

## Formalization Notes

- In Section 3.3 (lines 710, 720, 729, 732, 735), the Remark writes $(x + y_2) I_4$ for
  $(x_2 + y_2) I_4$ and puts $1$ instead of $0$ in the $(0,0),(0,0)$ entry of $E'$; with $0$ in the
  $(0,0),(0,0)$ entry, $R^2 = (x_2 + y_2) I_4 + (y_1 - y_2) E'$, $(E')^2 = E'$, $E E' = E'$,
  $E' E = E$, and the braid relation all hold identically.
- In Section 3.3 (lines 767, 769, 828), $\check{R} = R P$ should be $P R P$ (`RCheck`) for the
  row-major non-commutative Kronecker product $(M_1 \otimes M_2)_{(i_1,i_2),(j_1,j_2)} =
  M_1(i_1,j_1) M_2(i_2,j_2)$.
- In Section 3.4 (line 1201), $C(x, u)$ is a typographical slip for $C(x, y)$.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Three-fold tensor embeddings `op12`, `op23` and $R$-matrix identities -/

section RMatrixIdentities

variable {R : Type*} [CommRing R]

/-- Factorization of the six-vertex $R$-matrix into the two five-vertex matrices $R^1$ and $R^2$
(Section 3.3, cleared-denominator form over any commutative ring):
$(x_2 + y_2) R(x_1, y_1; x_2, y_2) = R^1(x_1, y_2; x_2, y_1) R^2(x_1, y_1; x_2, y_2)$. -/
theorem smul_RMat_eq_R1Mat_mul_R2Mat (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₂) • RMat x₁ y₁ x₂ y₂ = R1Mat x₁ y₂ x₂ y₁ * R2Mat x₁ y₁ x₂ y₂ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Fintype.sum_bool, RMat_apply, R1Mat_apply, R2Mat_apply,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- Factorization of $R$ into $R^1$ and $R^2$ over a field when $x_2 + y_2 \ne 0$:
$R(x_1, y_1; x_2, y_2) = (x_2 + y_2)^{-1} R^1(x_1, y_2; x_2, y_1) R^2(x_1, y_1; x_2, y_2)$. -/
theorem RMat_eq_inv_smul_R1Mat_mul_R2Mat {K : Type*} [Field K] {x₁ y₁ x₂ y₂ : K}
    (h : x₂ + y₂ ≠ 0) :
    RMat x₁ y₁ x₂ y₂ = (x₂ + y₂)⁻¹ • (R1Mat x₁ y₂ x₂ y₁ * R2Mat x₁ y₁ x₂ y₂) := by
  rw [← smul_RMat_eq_R1Mat_mul_R2Mat, inv_smul_smul₀ h]

/-- Embed a $4 \times 4$ matrix on `Bool × Bool` into the first two tensor factors of
`Bool × Bool × Bool` (acting as identity on the third factor). -/
def op12 (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

@[simp]
theorem op12_apply (M : Matrix (Bool × Bool) (Bool × Bool) R) (a b c a' b' c' : Bool) :
    op12 M (a, b, c) (a', b', c') = if c = c' then M (a, b) (a', b') else 0 := by rfl

/-- Embed a $4 \times 4$ matrix on `Bool × Bool` into the last two tensor factors of
`Bool × Bool × Bool` (acting as identity on the first factor). -/
def op23 (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (Bool × Bool × Bool) (Bool × Bool × Bool) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0

@[simp]
theorem op23_apply (M : Matrix (Bool × Bool) (Bool × Bool) R) (a b c a' b' c' : Bool) :
    op23 M (a, b, c) (a', b', c') = if a = a' then M (b, c) (b', c') else 0 := by rfl

/-- Entrywise expansion of `op12 A * op23 B * op12 C` on `Bool × Bool × Bool`. -/
theorem op12_mul_op23_mul_op12_apply (A B C : Matrix (Bool × Bool) (Bool × Bool) R)
    (a b c a' b' c' : Bool) :
    (op12 A * op23 B * op12 C) (a, b, c) (a', b', c') =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool,
        A (a, b) (u, v) * B (v, c) (w, c') * C (u, w) (a', b') := by
  cases c <;> cases c' <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, op12_apply, op23_apply,
      Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- Entrywise expansion of `op23 A * op12 B * op23 C` on `Bool × Bool × Bool`. -/
theorem op23_mul_op12_mul_op23_apply (A B C : Matrix (Bool × Bool) (Bool × Bool) R)
    (a b c a' b' c' : Bool) :
    (op23 A * op12 B * op23 C) (a, b, c) (a', b', c') =
      ∑ u : Bool, ∑ v : Bool, ∑ w : Bool,
        A (b, c) (u, v) * B (a, u) (a', w) * C (w, v) (b', c') := by
  cases a <;> cases a' <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, op12_apply, op23_apply,
      Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Theorem (The refined Yang–Baxter equations, $R^1$)** (Section 3.3). -/
theorem refined_ybe_R1 (x₁ y₁ x₂ y₂ x₃ y₃ : R) :
    op12 (R1Mat x₁ y₁ x₂ y₂) * op23 (RMat x₁ y₁ x₃ y₃) * op12 (RMat x₂ y₂ x₃ y₃) =
      op23 (RMat x₂ y₁ x₃ y₃) * op12 (RMat x₁ y₂ x₃ y₃) * op23 (R1Mat x₁ y₁ x₂ y₂) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp only [Fintype.sum_bool, R1Mat_apply, RMat_apply,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Theorem (The refined Yang–Baxter equations, $R^2$)** (Section 3.3). -/
theorem refined_ybe_R2 (x₁ y₁ x₂ y₂ x₃ y₃ : R) :
    op12 (R2Mat x₁ y₁ x₂ y₂) * op23 (RMat x₁ y₁ x₃ y₃) * op12 (RMat x₂ y₂ x₃ y₃) =
      op23 (RMat x₁ y₂ x₃ y₃) * op12 (RMat x₂ y₁ x₃ y₃) * op23 (R2Mat x₁ y₁ x₂ y₂) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp only [Fintype.sum_bool, R2Mat_apply, RMat_apply,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Theorem (The refined Yang–Baxter equations, $R$)** (Section 3.3). -/
theorem refined_ybe_R (x₁ y₁ x₂ y₂ x₃ y₃ : R) :
    op12 (RMat x₁ y₁ x₂ y₂) * op23 (RMat x₁ y₁ x₃ y₃) * op12 (RMat x₂ y₂ x₃ y₃) =
      op23 (RMat x₂ y₂ x₃ y₃) * op12 (RMat x₁ y₁ x₃ y₃) * op23 (RMat x₁ y₁ x₂ y₂) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp only [Fintype.sum_bool, RMat_apply,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Proposition (Natural inverse of $R^1$)** (Section 3.3). -/
theorem R1Mat_mul_inv (x₁ y₁ x₂ y₂ : R) :
    R1Mat x₁ y₁ x₂ y₂ * R1Mat x₂ y₁ x₁ y₂ =
      ((x₁ + y₁) * (x₂ + y₁)) • (1 : Matrix (Bool × Bool) (Bool × Bool) R) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Fintype.sum_bool, R1Mat_apply, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Proposition (Natural inverse of $R^2$)** (Section 3.3). -/
theorem R2Mat_mul_inv (x₁ y₁ x₂ y₂ : R) :
    R2Mat x₁ y₁ x₂ y₂ * R2Mat x₁ y₂ x₂ y₁ =
      ((x₂ + y₁) * (x₂ + y₂)) • (1 : Matrix (Bool × Bool) (Bool × Bool) R) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Fintype.sum_bool, R2Mat_apply, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Proposition (Natural inverse of $R$)** (Section 3.3). -/
theorem RMat_mul_inv (x₁ y₁ x₂ y₂ : R) :
    RMat x₁ y₁ x₂ y₂ * RMat x₂ y₂ x₁ y₁ =
      ((x₁ + y₂) * (x₂ + y₁)) • (1 : Matrix (Bool × Bool) (Bool × Bool) R) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Fintype.sum_bool, RMat_apply, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, and_self, and_false, false_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

end RMatrixIdentities

/-! ### Braid-idempotent algebra of $E$ and $E'$ (Remark, Section 3.3) -/

section BraidIdempotents

variable {R : Type*} [CommRing R]

/-- The braid-idempotent generator $E$ appearing in $R^1 = (x_1 + y_1) I_4 - (x_1 - x_2) E$. -/
def EMat (S : Type*) [Ring S] : Matrix (Bool × Bool) (Bool × Bool) S :=
  Matrix.of fun p q ↦ match p, q with
    | (false, true), (false, true) => 1
    | (true, false), (false, true) => -1
    | (true, true),  (true, true)  => 1
    | _,             _             => 0

@[simp]
theorem EMat_apply (S : Type*) [Ring S] (p q : Bool × Bool) :
    EMat S p q = match p, q with
      | (false, true), (false, true) => 1
      | (true, false), (false, true) => -1
      | (true, true),  (true, true)  => 1
      | _,             _             => 0 := by rfl

/-- The braid-idempotent generator $E'$ appearing in $R^2 = (x_2 + y_2) I_4 + (y_1 - y_2) E'$
(with $(0,0),(0,0)$ entry $0$; see `## Source discrepancies`). -/
def EPrimeMat (S : Type*) [Ring S] : Matrix (Bool × Bool) (Bool × Bool) S :=
  Matrix.of fun p q ↦ match p, q with
    | (false, true), (true, false) => -1
    | (true, false), (true, false) => 1
    | (true, true),  (true, true)  => 1
    | _,             _             => 0

@[simp]
theorem EPrimeMat_apply (S : Type*) [Ring S] (p q : Bool × Bool) :
    EPrimeMat S p q = match p, q with
      | (false, true), (true, false) => -1
      | (true, false), (true, false) => 1
      | (true, true),  (true, true)  => 1
      | _,             _             => 0 := by rfl

/-- Decomposition $R^1(x_1, y_1; x_2, y_2) = (x_1 + y_1) I_4 - (x_1 - x_2) E$. -/
theorem R1Mat_eq_sub_EMat (x₁ y₁ x₂ y₂ : R) :
    R1Mat x₁ y₁ x₂ y₂ =
      (x₁ + y₁) • (1 : Matrix (Bool × Bool) (Bool × Bool) R) - (x₁ - x₂) • EMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [R1Mat_apply, EMat_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte] <;> ring

/-- Decomposition $R^2(x_1, y_1; x_2, y_2) = (x_2 + y_2) I_4 + (y_1 - y_2) E'$. -/
theorem R2Mat_eq_add_EPrimeMat (x₁ y₁ x₂ y₂ : R) :
    R2Mat x₁ y₁ x₂ y₂ =
      (x₂ + y₂) • (1 : Matrix (Bool × Bool) (Bool × Bool) R) + (y₁ - y₂) • EPrimeMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [R2Mat_apply, EPrimeMat_apply, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, ↓reduceIte] <;> ring

/-- Idempotence $E^2 = E$. -/
theorem EMat_mul_EMat : EMat R * EMat R = EMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [EMat_apply]

/-- Idempotence $(E')^2 = E'$. -/
theorem EPrimeMat_mul_EPrimeMat : EPrimeMat R * EPrimeMat R = EPrimeMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [EPrimeMat_apply]

/-- Absorption $E E' = E'$. -/
theorem EMat_mul_EPrimeMat : EMat R * EPrimeMat R = EPrimeMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [EMat_apply, EPrimeMat_apply]

/-- Absorption $E' E = E$. -/
theorem EPrimeMat_mul_EMat : EPrimeMat R * EMat R = EMat R := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  cases a <;> cases b <;> cases c <;> cases d <;> simp [EMat_apply, EPrimeMat_apply]

/-- Braid relation $E_{12} E_{23} E_{12} = E_{23} E_{12} E_{23}$. -/
theorem EMat_braid :
    op12 (EMat R) * op23 (EMat R) * op12 (EMat R) =
      op23 (EMat R) * op12 (EMat R) * op23 (EMat R) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [EMat_apply]

/-- Braid relation $E'_{12} E'_{23} E'_{12} = E'_{23} E'_{12} E'_{23}$. -/
theorem EPrimeMat_braid :
    op12 (EPrimeMat R) * op23 (EPrimeMat R) * op12 (EPrimeMat R) =
      op23 (EPrimeMat R) * op12 (EPrimeMat R) * op23 (EPrimeMat R) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [EPrimeMat_apply]

/-- Lift a two-site operator `M` on `Bool × Bool` to adjacent sites `i` and `i + 1` of
`ColState n`, acting as identity on all other sites. -/
def siteOp {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) : Matrix (ColState n) (ColState n) R :=
  Matrix.of fun v w ↦
    if ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → v k = w k then
      M (v ⟨i, by omega⟩, v ⟨i + 1, hi⟩) (w ⟨i, by omega⟩, w ⟨i + 1, hi⟩)
    else 0

theorem siteOp_apply {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (M : Matrix (Bool × Bool) (Bool × Bool) R) (v w : ColState n) :
    siteOp i hi M v w =
      if ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → v k = w k then
        M (v ⟨i, by omega⟩, v ⟨i + 1, hi⟩) (w ⟨i, by omega⟩, w ⟨i + 1, hi⟩)
      else 0 := by rfl

/-- Composition of two operators acting on the same adjacent sites `(i, i + 1)`. -/
theorem siteOp_mul {n : ℕ} (i : ℕ) (hi : i + 1 < n)
    (M₁ M₂ : Matrix (Bool × Bool) (Bool × Bool) R) :
    siteOp i hi M₁ * siteOp i hi M₂ = siteOp i hi (M₁ * M₂) := by
  apply Matrix.ext; intro v w
  rw [Matrix.mul_apply, siteOp_apply]
  by_cases hvw : ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → v k = w k
  · rw [ite_eq_left hvw, Matrix.mul_apply]
    let f : Bool × Bool → ColState n := fun p k ↦
      if k.1 = i then p.1 else if k.1 = i + 1 then p.2 else v k
    have hf_inj : Function.Injective f := fun p q hpq ↦ by
      have h1 := congrFun hpq ⟨i, by omega⟩
      have h2 := congrFun hpq ⟨i + 1, hi⟩
      simp only [f, ↓reduceIte, Nat.add_eq_left, one_ne_zero] at h1 h2
      exact Prod.ext h1 h2
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)),
      Finset.sum_image (fun _ _ _ _ h ↦ hf_inj h)]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [siteOp_apply, siteOp_apply,
        ite_eq_left (fun k hk1 hk2 ↦ by simp [f, hk1, hk2]),
        ite_eq_left (fun k hk1 hk2 ↦ by simp [f, hk1, hk2, hvw k hk1 hk2])]
      simp [f]
    · intro u _ hu
      rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exfalso; apply hu
      refine Finset.mem_image.mpr ⟨(u ⟨i, by omega⟩, u ⟨i + 1, hi⟩), Finset.mem_univ _, ?_⟩
      funext k
      by_cases hk1 : k.1 = i
      · have hk : k = ⟨i, by omega⟩ := Fin.ext hk1; simp [f, hk]
      · by_cases hk2 : k.1 = i + 1
        · have hk : k = ⟨i + 1, hi⟩ := Fin.ext hk2; simp [f, hk]
        · simp [f, hk1, hk2, h1 k hk1 hk2]
  · rw [ite_eq_right hvw]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
    exact absurd (fun k hk1 hk2 ↦ (h1 k hk1 hk2).trans (h2 k hk1 hk2)) hvw

/-- Far commutativity: operators acting on disjoint adjacent pairs `i + 1 < j` commute. -/
theorem siteOp_comm_of_far {n : ℕ} {i j : ℕ} (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j)
    (M₁ M₂ : Matrix (Bool × Bool) (Bool × Bool) R) :
    siteOp i hi M₁ * siteOp j hj M₂ = siteOp j hj M₂ * siteOp i hi M₁ := by
  apply Matrix.ext; intro v w
  rw [Matrix.mul_apply, Matrix.mul_apply]
  by_cases hvw : ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ j → k.1 ≠ j + 1 → v k = w k
  · let u₁ : ColState n := fun k ↦ if k.1 = i ∨ k.1 = i + 1 then w k else v k
    let u₂ : ColState n := fun k ↦ if k.1 = j ∨ k.1 = j + 1 then w k else v k
    rw [Fintype.sum_eq_single u₁, Fintype.sum_eq_single u₂]
    · have ha2 : ∀ k : Fin n, k.1 ≠ j → k.1 ≠ j + 1 → u₁ k = w k := fun k hk3 hk4 ↦ by
        by_cases h : k.1 = i ∨ k.1 = i + 1
        · simp [u₁, h]
        · push Not at h; simp [u₁, h.1, h.2, hvw k h.1 h.2 hk3 hk4]
      have hb2 : ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → u₂ k = w k := fun k hk1 hk2 ↦ by
        by_cases h : k.1 = j ∨ k.1 = j + 1
        · simp [u₂, h]
        · push Not at h; simp [u₂, h.1, h.2, hvw k hk1 hk2 h.1 h.2]
      rw [siteOp_apply, siteOp_apply, siteOp_apply, siteOp_apply,
        ite_eq_left (fun k hk1 hk2 ↦ by simp [u₁, hk1, hk2]), ite_eq_left ha2,
        ite_eq_left (fun k hk3 hk4 ↦ by simp [u₂, hk3, hk4]), ite_eq_left hb2]
      have h1 : i ≠ j := by omega
      have h2 : i + 1 ≠ j := by omega
      have h3 : j + 1 ≠ i := by omega
      have h4 : j ≠ i + 1 := by omega
      have h5 : i ≠ j + 1 := by omega
      simp [u₁, u₂, h1, h1.symm, h2, h3, h4, h5, mul_comm]
    · intro u hu; rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exfalso; apply hu; funext k
      by_cases h : k.1 = j ∨ k.1 = j + 1
      · rcases h with hk | hk <;> simp [u₂, hk, h2 k (by omega) (by omega)]
      · push Not at h; simp [u₂, h.1, h.2, (h1 k h.1 h.2).symm]
    · intro u hu; rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exfalso; apply hu; funext k
      by_cases h : k.1 = i ∨ k.1 = i + 1
      · rcases h with hk | hk <;> simp [u₁, hk, h2 k (by omega) (by omega)]
      · push Not at h; simp [u₁, h.1, h.2, (h1 k h.1 h.2).symm]
  · trans (0 : R)
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exact absurd (fun k hk1 hk2 hk3 hk4 ↦ (h1 k hk1 hk2).trans (h2 k hk3 hk4)) hvw
    · symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exact absurd (fun k hk1 hk2 hk3 hk4 ↦ (h1 k hk3 hk4).trans (h2 k hk1 hk2)) hvw

/-- Lifting a 3-site braid relation to adjacent operators `siteOp i` and `siteOp (i + 1)` on
`ColState n`. -/
theorem siteOp_braid {n : ℕ} (i : ℕ) (hi : i + 2 < n)
    (M : Matrix (Bool × Bool) (Bool × Bool) R)
    (hbraid : op12 M * op23 M * op12 M = op23 M * op12 M * op23 M) :
    siteOp i (by omega) M * siteOp (i + 1) hi M * siteOp i (by omega) M =
      siteOp (i + 1) hi M * siteOp i (by omega) M * siteOp (i + 1) hi M := by
  have hi1 : i + 1 < n := by omega
  apply Matrix.ext; intro v w
  by_cases hvw : ∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 → v k = w k
  · let emb : Bool × Bool × Bool → ColState n := fun p k ↦
      if k.1 = i then p.1 else if k.1 = i + 1 then p.2.1 else if k.1 = i + 2 then p.2.2 else v k
    have heq : ∀ u : ColState n,
        (∀ k : Fin n, k.1 ≠ i → k.1 ≠ i + 1 → k.1 ≠ i + 2 → v k = u k) →
        u = emb (u ⟨i, by omega⟩, u ⟨i + 1, hi1⟩, u ⟨i + 2, hi⟩) := fun u hu ↦ by
      funext k
      by_cases hk1 : k.1 = i
      · have hk : k = ⟨i, by omega⟩ := Fin.ext hk1; simp [emb, hk]
      · by_cases hk2 : k.1 = i + 1
        · have hk : k = ⟨i + 1, hi1⟩ := Fin.ext hk2; simp [emb, hk]
        · by_cases hk3 : k.1 = i + 2
          · have hk : k = ⟨i + 2, hi⟩ := Fin.ext hk3; simp [emb, hk]
          · simp [emb, hk1, hk2, hk3, hu k hk1 hk2 hk3]
    have hemb_inj : Function.Injective emb := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h ↦ by
      have h1 := congrFun h ⟨i, by omega⟩; have h2 := congrFun h ⟨i + 1, hi1⟩
      have h3 := congrFun h ⟨i + 2, hi⟩
      have hne1 : i + 1 ≠ i := by omega
      have hne2 : i + 2 ≠ i := by omega
      have hne3 : i + 2 ≠ i + 1 := by omega
      simp only [emb, ↓reduceIte, hne1, hne2, hne3] at h1 h2 h3; simp [h1, h2, h3]
    have hmul : ∀ (A B : Matrix (ColState n) (ColState n) R) (p : Bool × Bool × Bool)
        (y : ColState n),
        (∀ u, A (emb p) u ≠ 0 → u ∈ Finset.univ.image emb) →
        (A * B) (emb p) y = ∑ q : Bool × Bool × Bool, A (emb p) (emb q) * B (emb q) y :=
      fun A B p y hsupp ↦ by
        rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
        · exact Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)
        · intro u _ hu
          have h0 : A (emb p) u = 0 := by by_contra hne; exact hu (hsupp u hne)
          rw [h0, zero_mul]
    have hs12 : ∀ p u, siteOp i hi1 M (emb p) u ≠ 0 → u ∈ Finset.univ.image emb := fun p u hne ↦ by
      rw [siteOp_apply] at hne; split_ifs at hne with h
      · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (heq u fun k hk1 hk2 hk3 ↦ by
          simpa [emb, hk1, hk2, hk3] using h k hk1 hk2).symm⟩
      · exact absurd rfl hne
    have hs23 : ∀ p u, siteOp (i + 1) hi M (emb p) u ≠ 0 → u ∈ Finset.univ.image emb :=
      fun p u hne ↦ by
        rw [siteOp_apply] at hne; split_ifs at hne with h
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (heq u fun k hk1 hk2 hk3 ↦ by
            simpa [emb, hk1, hk2, hk3] using h k hk2 hk3).symm⟩
        · exact absurd rfl hne
    have he12 : ∀ p q : Bool × Bool × Bool, siteOp i hi1 M (emb p) (emb q) = op12 M p q := by
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩; rw [siteOp_apply, op12_apply]
      by_cases hcf : c = f
      · rw [ite_eq_left hcf, ite_eq_left]
        · simp [emb]
        · intro k hk1 hk2; by_cases hk3 : k.1 = i + 2 <;> simp [emb, hk1, hk2, hk3, hcf]
      · rw [ite_eq_right hcf, ite_eq_right]; intro hall
        exact hcf (by simpa [emb] using hall ⟨i + 2, hi⟩ (by dsimp; omega) (by dsimp; omega))
    have he23 : ∀ p q : Bool × Bool × Bool, siteOp (i + 1) hi M (emb p) (emb q) = op23 M p q := by
      rintro ⟨a, b, c⟩ ⟨d, e, f⟩; rw [siteOp_apply, op23_apply]
      by_cases had : a = d
      · rw [ite_eq_left had, ite_eq_left]
        · have hne2 : i + 2 ≠ i := by omega
          simp [emb, hne2]
        · intro k hk1 hk2; by_cases hk0 : k.1 = i <;> simp [emb, hk0, hk1, hk2, had]
      · rw [ite_eq_right had, ite_eq_right]; intro hall
        exact had (by simpa [emb] using hall ⟨i, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    let pv := (v ⟨i, by omega⟩, v ⟨i + 1, hi1⟩, v ⟨i + 2, hi⟩)
    let pw := (w ⟨i, by omega⟩, w ⟨i + 1, hi1⟩, w ⟨i + 2, hi⟩)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, heq v (fun _ _ _ _ ↦ rfl), heq w hvw,
      hmul _ _ pv (emb pw) (hs12 pv), hmul _ _ pv (emb pw) (hs23 pv)]
    simp_rw [hmul _ _ _ (emb pw) (hs23 _), hmul _ _ _ (emb pw) (hs12 _), he12, he23]
    have hb := congrFun (congrFun hbraid pv) pw
    rw [Matrix.mul_assoc, Matrix.mul_assoc] at hb
    simpa only [Matrix.mul_apply] using hb
  · trans (0 : R)
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [siteOp_apply]; split_ifs with h3 <;> try simp
      rw [Finset.sum_eq_zero, zero_mul]; intro x _
      rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exact absurd (fun k hk1 hk2 hk3 ↦ (h1 k hk1 hk2).trans ((h2 k hk2 hk3).trans (h3 k hk1 hk2)))
        hvw
    · symm; simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [siteOp_apply]; split_ifs with h3 <;> try simp
      rw [Finset.sum_eq_zero, zero_mul]; intro x _
      rw [siteOp_apply, siteOp_apply]; split_ifs with h1 h2 <;> try simp
      exact absurd (fun k hk1 hk2 hk3 ↦ (h1 k hk2 hk3).trans ((h2 k hk1 hk2).trans (h3 k hk2 hk3)))
        hvw

end BraidIdempotents

/-! ### Star-triangle equations (`thm:refinedstartriangle`) and monodromy (`lem:ybmonodromy`) -/

section StarTriangleAndMonodromy

variable {R : Type*} [CommRing R]

private theorem vertexWeight_match (x y a b : R) (l t bt r : Bool) :
    vertexWeight x y a b l t bt r =
      match l, t, bt, r with
      | false, false, false, false => 1 - b * x
      | true,  true,  true,  true  => y + a
      | false, true,  true,  false => 1 + b * y
      | true,  false, false, true  => x - a
      | false, true,  false, true  => 1 - a * b
      | true,  false, true,  false => x + y
      | _,     _,     _,     _     => 0 := by
  cases l <;> cases t <;> cases bt <;> cases r <;>
    simp [vertexWeight_def, VertexWeights.eval_eq_zero_of_ne_sum]

private theorem dualVertexWeight_match (x y a b : R) (l t bt r : Bool) :
    dualVertexWeight x y a b l t bt r =
      match l, t, bt, r with
      | false, false, false, false => 1 - a * x
      | true,  true,  true,  true  => y + b
      | false, true,  true,  false => 1 + a * y
      | true,  false, false, true  => x - b
      | true,  true,  false, false => 1 - b * a
      | false, false, true,  true  => x + y
      | _,     _,     _,     _     => 0 := by
  rw [dualVertexWeight_eq_vertexWeight_swap, vertexWeight_match]
  cases l <;> cases t <;> cases bt <;> cases r <;> rfl

private theorem vertexT_eq_of (x y a b : R) :
    vertexT x y a b = Matrix.of fun p q ↦ vertexWeight x y a b p.1 p.2 q.1 q.2 := by
  apply Matrix.ext; intro p q; exact vertexT_apply x y a b p q

private theorem dualVertexT_eq_of (x y a b : R) :
    dualVertexT x y a b = Matrix.of fun p q ↦ dualVertexWeight x y a b p.1 p.2 q.1 q.2 := by
  apply Matrix.ext; intro p q; exact dualVertexT_apply x y a b p q

/-- **Theorem `thm:refinedstartriangle` ($R^1$)** (Section 3.3). -/
theorem refined_startriangle_R1 (x₁ y₁ x₂ y₂ a b : R) :
    op12 (R1Mat x₁ y₁ x₂ y₂) * op23 (vertexT x₁ y₁ a b) * op12 (vertexT x₂ y₂ a b) =
      op23 (vertexT x₂ y₁ a b) * op12 (vertexT x₁ y₂ a b) * op23 (R1Mat x₁ y₁ x₂ y₂) := by
  ext ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp only [Fintype.sum_bool, R1Mat_apply, vertexT_apply, vertexWeight_match,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Theorem `thm:refinedstartriangle` ($R^2$)** (Section 3.3). -/
theorem refined_startriangle_R2 (x₁ y₁ x₂ y₂ a b : R) :
    op12 (R2Mat x₁ y₁ x₂ y₂) * op23 (vertexT x₁ y₁ a b) * op12 (vertexT x₂ y₂ a b) =
      op23 (vertexT x₁ y₂ a b) * op12 (vertexT x₂ y₁ a b) * op23 (R2Mat x₁ y₁ x₂ y₂) := by
  ext ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp only [Fintype.sum_bool, R2Mat_apply, vertexT_apply, vertexWeight_match,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Theorem `thm:refinedstartriangle` ($R$)** (Section 3.3). -/
theorem refined_startriangle_R (x₁ y₁ x₂ y₂ a b : R) :
    op12 (RMat x₁ y₁ x₂ y₂) * op23 (vertexT x₁ y₁ a b) * op12 (vertexT x₂ y₂ a b) =
      op23 (vertexT x₂ y₂ a b) * op12 (vertexT x₁ y₁ a b) * op23 (RMat x₁ y₁ x₂ y₂) := by
  ext ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp only [Fintype.sum_bool, RMat_apply, vertexT_apply, vertexWeight_match,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- The conjugated $R$-matrix $\check{R} = P R P$ intertwining the row-major non-commutative
Kronecker product of monodromy matrices (see `## Source discrepancies`). -/
def RCheck (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (Bool × Bool) (Bool × Bool) R :=
  swapMat R * M * swapMat R

@[simp]
theorem RCheck_apply (M : Matrix (Bool × Bool) (Bool × Bool) R) (p q : Bool × Bool) :
    RCheck M p q = M p.swap q.swap := by
  rw [RCheck, Matrix.mul_apply, Fintype.sum_eq_single q.swap]
  · rw [Matrix.mul_apply, Fintype.sum_eq_single p.swap]
    · simp [swapMat_apply]
    · intro r hr; simp only [swapMat_apply]
      rw [ite_eq_right (fun h ↦ hr (by simpa [Prod.swap_swap] using congrArg Prod.swap h.symm)),
        zero_mul]
  · intro r hr; simp only [swapMat_apply]; rw [ite_eq_right hr, mul_zero]

@[simp]
theorem RCheck_RCheck (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    RCheck (RCheck M) = M := by
  ext p q; simp [RCheck_apply]

private theorem local_ybe_entry (Rmat : Matrix (Bool × Bool) (Bool × Bool) R)
    (w₁ w₂ w₁' w₂' : Bool → Bool → Bool → Bool → R)
    (hlocal :
      op12 Rmat * op23 (Matrix.of fun p q ↦ w₁ p.1 p.2 q.1 q.2) *
          op12 (Matrix.of fun p q ↦ w₂ p.1 p.2 q.1 q.2) =
        op23 (Matrix.of fun p q ↦ w₁' p.1 p.2 q.1 q.2) *
          op12 (Matrix.of fun p q ↦ w₂' p.1 p.2 q.1 q.2) * op23 Rmat)
    (i j : Bool × Bool) (v w : Bool) :
    ∑ k : Bool × Bool, RCheck Rmat i k * (∑ u : Bool, w₁ k.1 v u j.1 * w₂ k.2 u w j.2) =
      ∑ k : Bool × Bool, RCheck Rmat k j * (∑ u : Bool, w₁' i.1 v u k.1 * w₂' i.2 u w k.2) := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  have h := congrFun (congrFun hlocal (i₂, i₁, v)) (w, j₂, j₁)
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply] at h
  simp only [Matrix.of_apply] at h
  calc
    ∑ k : Bool × Bool, RCheck Rmat (i₁, i₂) k * (∑ u : Bool, w₁ k.1 v u j₁ * w₂ k.2 u w j₂)
      = ∑ k₂ : Bool, ∑ k₁ : Bool, ∑ u : Bool,
          Rmat (i₂, i₁) (k₂, k₁) * w₁ k₁ v u j₁ * w₂ k₂ u w j₂ := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [RCheck_apply, Prod.swap_prod_mk, Prod.swap_prod_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ u : Bool, ∑ k₁ : Bool, ∑ k₂ : Bool,
          w₁' i₁ v u k₁ * w₂' i₂ u w k₂ * Rmat (k₂, k₁) (j₂, j₁) := h
    _ = ∑ k : Bool × Bool,
          RCheck Rmat k (j₁, j₂) * (∑ u : Bool, w₁' i₁ v u k.1 * w₂' i₂ u w k.2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [RCheck_apply, Prod.swap_prod_mk, Prod.swap_prod_mk, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring

private theorem rowTransferOp_mul_succ {m : ℕ}
    (wt₁ wt₂ : Fin (m + 1) → Bool → Bool → Bool → Bool → R)
    (l₁ r₁ l₂ r₂ : Bool) (v w : ColState (m + 1)) :
    (rowTransferOp wt₁ l₁ r₁ * rowTransferOp wt₂ l₂ r₂) v w =
      ∑ mid : Bool × Bool,
        (rowTransferOp (fun k ↦ wt₁ k.castSucc) l₁ mid.1 *
          rowTransferOp (fun k ↦ wt₂ k.castSucc) l₂ mid.2)
            (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) *
        (∑ uL : Bool,
          wt₁ (Fin.last m) mid.1 (v (Fin.last m)) uL r₁ *
            wt₂ (Fin.last m) mid.2 uL (w (Fin.last m)) r₂) := by
  let e : ColState (m + 1) ≃ ColState m × Bool :=
    { toFun := fun u ↦ (u ∘ Fin.castSucc, u (Fin.last m))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun u ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
  have hsnoc : ∀ (u' : ColState m) (uL : Bool),
      ((Fin.snoc u' uL : ColState (m + 1)) ∘ Fin.castSucc) = u' ∧
        (Fin.snoc u' uL : ColState (m + 1)) (Fin.last m) = uL := fun _ _ ↦
    ⟨funext fun _ ↦ by simp, by simp⟩
  calc
    (rowTransferOp wt₁ l₁ r₁ * rowTransferOp wt₂ l₂ r₂) v w
      = ∑ u' : ColState m, ∑ uL : Bool, ∑ m₁ : Bool, ∑ m₂ : Bool,
          rowTransferOp (fun k ↦ wt₁ k.castSucc) l₁ m₁ (v ∘ Fin.castSucc) u' *
            wt₁ (Fin.last m) m₁ (v (Fin.last m)) uL r₁ *
          (rowTransferOp (fun k ↦ wt₂ k.castSucc) l₂ m₂ u' (w ∘ Fin.castSucc) *
            wt₂ (Fin.last m) m₂ uL (w (Fin.last m)) r₂) := by
        rw [Matrix.mul_apply, Fintype.sum_equiv e _ (fun p ↦
          rowTransferOp wt₁ l₁ r₁ v (Fin.snoc p.1 p.2) *
            rowTransferOp wt₂ l₂ r₂ (Fin.snoc p.1 p.2) w)
          (fun u ↦ by
            have hu : Fin.snoc (u ∘ Fin.castSucc) (u (Fin.last m)) = u := e.left_inv u
            simp [e, hu]), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun uL _ ↦ ?_
        rw [rowTransferOp_succ, rowTransferOp_succ, (hsnoc u' uL).1, (hsnoc u' uL).2,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ mid : Bool × Bool,
          (rowTransferOp (fun k ↦ wt₁ k.castSucc) l₁ mid.1 *
            rowTransferOp (fun k ↦ wt₂ k.castSucc) l₂ mid.2)
              (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) *
          (∑ uL : Bool,
            wt₁ (Fin.last m) mid.1 (v (Fin.last m)) uL r₁ *
              wt₂ (Fin.last m) mid.2 uL (w (Fin.last m)) r₂) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        conv_lhs => arg 2; ext uL; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext u'; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- General multi-column monodromy Yang–Baxter induction: any local single-column star-triangle
equation lifts to an entrywise monodromy intertwiner on `m` columns. -/
theorem rowTransferOp_monodromy_ybe {m : ℕ}
    (Rmat : Matrix (Bool × Bool) (Bool × Bool) R)
    (wt₁ wt₂ wt₁' wt₂' : Fin m → Bool → Bool → Bool → Bool → R)
    (hlocal : ∀ k : Fin m,
      op12 Rmat * op23 (Matrix.of fun p q ↦ wt₁ k p.1 p.2 q.1 q.2) *
          op12 (Matrix.of fun p q ↦ wt₂ k p.1 p.2 q.1 q.2) =
        op23 (Matrix.of fun p q ↦ wt₁' k p.1 p.2 q.1 q.2) *
          op12 (Matrix.of fun p q ↦ wt₂' k p.1 p.2 q.1 q.2) * op23 Rmat)
    (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck Rmat i k •
        (rowTransferOp wt₁ k.1 j.1 * rowTransferOp wt₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck Rmat k j •
        (rowTransferOp wt₁' i.1 k.1 * rowTransferOp wt₂' i.2 k.2) := by
  induction m generalizing i j with
  | zero =>
    apply Matrix.ext; intro v w
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      rowTransferOp_zero, Fintype.sum_unique]
    have hL : ∑ k : Bool × Bool,
        RCheck Rmat i k * ((if k.1 = j.1 then (1 : R) else 0) * (if k.2 = j.2 then 1 else 0)) =
        RCheck Rmat i j := by
      rw [Fintype.sum_eq_single j]
      · simp
      · intro k hk; by_cases h1 : k.1 = j.1
        · have h2 : k.2 ≠ j.2 := fun h2 ↦ hk (Prod.ext h1 h2); simp [h1, h2]
        · simp [h1]
    have hR : ∑ k : Bool × Bool,
        RCheck Rmat k j * ((if i.1 = k.1 then (1 : R) else 0) * (if i.2 = k.2 then 1 else 0)) =
        RCheck Rmat i j := by
      rw [Fintype.sum_eq_single i]
      · simp
      · intro k hk; by_cases h1 : i.1 = k.1
        · have h2 : i.2 ≠ k.2 := fun h2 ↦ hk (Prod.ext h1.symm h2.symm); simp [h1, h2]
        · simp [h1]
    exact hL.trans hR.symm
  | succ m ih =>
    apply Matrix.ext; intro v w
    let Lpre : Bool × Bool → Bool × Bool → R := fun p q ↦
      (rowTransferOp (fun r ↦ wt₁ r.castSucc) p.1 q.1 *
        rowTransferOp (fun r ↦ wt₂ r.castSucc) p.2 q.2)
          (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    let Lpre' : Bool × Bool → Bool × Bool → R := fun p q ↦
      (rowTransferOp (fun r ↦ wt₁' r.castSucc) p.1 q.1 *
        rowTransferOp (fun r ↦ wt₂' r.castSucc) p.2 q.2)
          (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    let Llast : Bool × Bool → Bool × Bool → R := fun p q ↦
      ∑ uL : Bool, wt₁ (Fin.last m) p.1 (v (Fin.last m)) uL q.1 *
        wt₂ (Fin.last m) p.2 uL (w (Fin.last m)) q.2
    let Llast' : Bool × Bool → Bool × Bool → R := fun p q ↦
      ∑ uL : Bool, wt₁' (Fin.last m) p.1 (v (Fin.last m)) uL q.1 *
        wt₂' (Fin.last m) p.2 uL (w (Fin.last m)) q.2
    have hih : ∀ mid : Bool × Bool,
        ∑ k : Bool × Bool, RCheck Rmat i k * Lpre k mid =
          ∑ k : Bool × Bool, RCheck Rmat k mid * Lpre' i k := fun mid ↦ by
      have h := congrFun (congrFun (ih (fun r ↦ wt₁ r.castSucc) (fun r ↦ wt₂ r.castSucc)
        (fun r ↦ wt₁' r.castSucc) (fun r ↦ wt₂' r.castSucc)
        (fun r ↦ hlocal r.castSucc) i mid) (v ∘ Fin.castSucc)) (w ∘ Fin.castSucc)
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
    have hloc : ∀ k : Bool × Bool,
        ∑ mid : Bool × Bool, RCheck Rmat k mid * Llast mid j =
          ∑ mid : Bool × Bool, RCheck Rmat mid j * Llast' k mid := fun k ↦
      local_ybe_entry Rmat (wt₁ (Fin.last m)) (wt₂ (Fin.last m))
        (wt₁' (Fin.last m)) (wt₂' (Fin.last m)) (hlocal (Fin.last m)) k j
        (v (Fin.last m)) (w (Fin.last m))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ k : Bool × Bool,
          RCheck Rmat i k * (rowTransferOp wt₁ k.1 j.1 * rowTransferOp wt₂ k.2 j.2) v w
        = ∑ k : Bool × Bool, RCheck Rmat i k * ∑ mid : Bool × Bool, Lpre k mid * Llast mid j :=
          Finset.sum_congr rfl fun k _ ↦ by rw [rowTransferOp_mul_succ]
      _ = ∑ mid : Bool × Bool, (∑ k : Bool × Bool, RCheck Rmat i k * Lpre k mid) * Llast mid j := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun mid _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ mid : Bool × Bool, (∑ k : Bool × Bool, RCheck Rmat k mid * Lpre' i k) * Llast mid j :=
          Finset.sum_congr rfl fun mid _ ↦ by rw [hih mid]
      _ = ∑ k : Bool × Bool, Lpre' i k * ∑ mid : Bool × Bool, RCheck Rmat k mid * Llast mid j := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun mid _ ↦ by ring
      _ = ∑ k : Bool × Bool, Lpre' i k * ∑ mid : Bool × Bool, RCheck Rmat mid j * Llast' k mid :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hloc k]
      _ = ∑ mid : Bool × Bool, RCheck Rmat mid j * ∑ k : Bool × Bool, Lpre' i k * Llast' k mid := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun mid _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ mid : Bool × Bool, RCheck Rmat mid j *
            (rowTransferOp wt₁' i.1 mid.1 * rowTransferOp wt₂' i.2 mid.2) v w :=
          Finset.sum_congr rfl fun mid _ ↦ by rw [rowTransferOp_mul_succ]

/-- **Corollary `lem:ybmonodromy` ($R^1$)** (Section 3.3): monodromy intertwiner for $R^1$. -/
theorem monodromy_ybe_R1 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (R1Mat x₁ y₁ x₂ y₂) i k •
        (opM a b x₁ y₁ k.1 j.1 * opM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (R1Mat x₁ y₁ x₂ y₂) k j •
        (opM a b x₂ y₁ i.1 k.1 * opM a b x₁ y₂ i.2 k.2) := by
  simp only [opM_def]
  exact rowTransferOp_monodromy_ybe (R1Mat x₁ y₁ x₂ y₂)
    (fun k ↦ vertexWeight x₁ y₁ (a k) (b k)) (fun k ↦ vertexWeight x₂ y₂ (a k) (b k))
    (fun k ↦ vertexWeight x₂ y₁ (a k) (b k)) (fun k ↦ vertexWeight x₁ y₂ (a k) (b k))
    (fun k ↦ by simpa only [vertexT_eq_of] using refined_startriangle_R1 x₁ y₁ x₂ y₂ (a k) (b k))
    i j

/-- **Corollary `lem:ybmonodromy` ($R^2$)** (Section 3.3): monodromy intertwiner for $R^2$. -/
theorem monodromy_ybe_R2 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (R2Mat x₁ y₁ x₂ y₂) i k •
        (opM a b x₁ y₁ k.1 j.1 * opM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (R2Mat x₁ y₁ x₂ y₂) k j •
        (opM a b x₁ y₂ i.1 k.1 * opM a b x₂ y₁ i.2 k.2) := by
  simp only [opM_def]
  exact rowTransferOp_monodromy_ybe (R2Mat x₁ y₁ x₂ y₂)
    (fun k ↦ vertexWeight x₁ y₁ (a k) (b k)) (fun k ↦ vertexWeight x₂ y₂ (a k) (b k))
    (fun k ↦ vertexWeight x₁ y₂ (a k) (b k)) (fun k ↦ vertexWeight x₂ y₁ (a k) (b k))
    (fun k ↦ by simpa only [vertexT_eq_of] using refined_startriangle_R2 x₁ y₁ x₂ y₂ (a k) (b k))
    i j

/-- **Corollary `lem:ybmonodromy` ($R$)** (Section 3.3): monodromy intertwiner for $R$. -/
theorem monodromy_ybe_R {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (RMat x₁ y₁ x₂ y₂) i k •
        (opM a b x₁ y₁ k.1 j.1 * opM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (RMat x₁ y₁ x₂ y₂) k j •
        (opM a b x₂ y₂ i.1 k.1 * opM a b x₁ y₁ i.2 k.2) := by
  simp only [opM_def]
  exact rowTransferOp_monodromy_ybe (RMat x₁ y₁ x₂ y₂)
    (fun k ↦ vertexWeight x₁ y₁ (a k) (b k)) (fun k ↦ vertexWeight x₂ y₂ (a k) (b k))
    (fun k ↦ vertexWeight x₂ y₂ (a k) (b k)) (fun k ↦ vertexWeight x₁ y₁ (a k) (b k))
    (fun k ↦ by simpa only [vertexT_eq_of] using refined_startriangle_R x₁ y₁ x₂ y₂ (a k) (b k))
    i j

/-- Multi-column row operator $T(x, y; a, b) : V(x,y) \otimes W(a,b) \to W(a,b) \otimes V(x,y)$. -/
def rowT {m : ℕ} (a b : Fin m → R) (x y : R) :
    Matrix (Bool × ColState m) (ColState m × Bool) R :=
  Matrix.of fun p q ↦ opM a b x y p.1 q.2 p.2 q.1

@[simp]
theorem rowT_apply {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) (v w : ColState m) :
    rowT a b x y (l, v) (w, r) = opM a b x y l r v w := by rfl

/-- Embed an $R$-matrix on the first two tensor factors of `Bool × Bool × ColState m`. -/
def op12Col {m : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (Bool × Bool × ColState m) (Bool × Bool × ColState m) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embed `rowT` on factors `(2, 3)` of `Bool × Bool × ColState m → Bool × ColState m × Bool`. -/
def op23Col {m : ℕ} (T : Matrix (Bool × ColState m) (ColState m × Bool) R) :
    Matrix (Bool × Bool × ColState m) (Bool × ColState m × Bool) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then T p.2 q.2 else 0

/-- Embed `rowT` on factors `(1, 2)` of `Bool × ColState m × Bool → ColState m × Bool × Bool`. -/
def op12Col' {m : ℕ} (T : Matrix (Bool × ColState m) (ColState m × Bool) R) :
    Matrix (Bool × ColState m × Bool) (ColState m × Bool × Bool) R :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then T (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embed an $R$-matrix on the last two tensor factors of `ColState m × Bool × Bool`. -/
def op23ColR {m : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) R) :
    Matrix (ColState m × Bool × Bool) (ColState m × Bool × Bool) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M p.2 q.2 else 0

private theorem op12Col_mul_op23Col_apply {m : ℕ} (a b : Fin m → R)
    (Rmat : Matrix (Bool × Bool) (Bool × Bool) R) (x y : R)
    (i₂ i₁ k₂ r₁ : Bool) (v u : ColState m) :
    ((op12Col (m := m) Rmat * op23Col (rowT a b x y)) : Matrix _ _ R) (i₂, i₁, v) (k₂, u, r₁) =
      ∑ k₁ : Bool, Rmat (i₂, i₁) (k₂, k₁) * opM a b x y k₁ r₁ v u := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, op12Col, op23Col, rowT_apply,
    Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Fintype.sum_eq_single k₂]
  · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Fintype.sum_eq_single v]
    · simp
    · intro v' hv'; simp [hv'.symm]
  · intro y₁ hy₁; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [hy₁]

private theorem op23Col_mul_op12Col'_apply {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R)
    (i₂ i₁ k₂ k₁ : Bool) (v w : ColState m) :
    ((op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂)) : Matrix _ _ R)
        (i₂, i₁, v) (w, k₂, k₁) =
      (opM a b x₁ y₁ i₁ k₁ * opM a b x₂ y₂ i₂ k₂) v w := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, op23Col, op12Col', rowT_apply,
    Matrix.of_apply, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [Fintype.sum_eq_single i₂]
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_eq_single k₁]
    · simp
    · intro r hr; simp [hr]
  · intro y₁ hy₁; refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    simp [hy₁.symm]

private theorem rowT_startriangle_of_monodromy {m : ℕ} (a b : Fin m → R)
    (Rmat : Matrix (Bool × Bool) (Bool × Bool) R) (x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : R)
    (hmono : ∀ i j : Bool × Bool,
      ∑ k : Bool × Bool, RCheck Rmat i k • (opM a b x₁ y₁ k.1 j.1 * opM a b x₂ y₂ k.2 j.2) =
        ∑ k : Bool × Bool, RCheck Rmat k j • (opM a b x₁' y₁' i.1 k.1 * opM a b x₂' y₂' i.2 k.2)) :
    op12Col Rmat * op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂) =
      op23Col (rowT a b x₁' y₁') * op12Col' (rowT a b x₂' y₂') * op23ColR Rmat := by
  apply Matrix.ext; rintro ⟨i₂, i₁, v⟩ ⟨w, j₂, j₁⟩
  have h := congrFun (congrFun (hmono (i₁, i₂) (j₁, j₂)) v) w
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RCheck_apply, Prod.swap_prod_mk,
    Fintype.sum_prod_type] at h
  have hL :
      ((op12Col (m := m) Rmat * op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂)) :
        Matrix _ _ R) (i₂, i₁, v) (w, j₂, j₁) =
      ∑ k₁ : Bool, ∑ k₂ : Bool,
        Rmat (i₂, i₁) (k₂, k₁) * (opM a b x₁ y₁ k₁ j₁ * opM a b x₂ y₂ k₂ j₂) v w := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, op12Col_mul_op23Col_apply, op12Col', rowT_apply,
      Matrix.of_apply, mul_ite, mul_zero]
    have collapse : ∀ k₂ u,
        (∑ r : Bool, if r = j₁ then
            (∑ k₁ : Bool, Rmat (i₂, i₁) (k₂, k₁) * opM a b x₁ y₁ k₁ r v u) *
              opM a b x₂ y₂ k₂ j₂ u w else 0) =
        ∑ k₁ : Bool, Rmat (i₂, i₁) (k₂, k₁) *
          (opM a b x₁ y₁ k₁ j₁ v u * opM a b x₂ y₂ k₂ j₂ u w) := by
      intro k₂ u
      rw [Fintype.sum_eq_single j₁ (fun r hr ↦ by simp [hr]), ite_eq_left rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [collapse]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
  have hR :
      ((op23Col (rowT a b x₁' y₁') * op12Col' (rowT a b x₂' y₂') * op23ColR (m := m) Rmat) :
        Matrix _ _ R) (i₂, i₁, v) (w, j₂, j₁) =
      ∑ k₁ : Bool, ∑ k₂ : Bool,
        Rmat (k₂, k₁) (j₂, j₁) * (opM a b x₁' y₁' i₁ k₁ * opM a b x₂' y₂' i₂ k₂) v w := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single w]
    · simp only [Fintype.sum_prod_type, op23Col_mul_op12Col'_apply, op23ColR, Matrix.of_apply,
        ↓reduceIte]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · intro w' hw'
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      simp [op23ColR, hw']
  exact hL.trans (h.trans hR.symm)

/-- **Corollary (Multi-column star-triangle equation, $R^1$)** (Section 3.3). -/
theorem rowT_startriangle_R1 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    op12Col (R1Mat x₁ y₁ x₂ y₂) * op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂) =
      op23Col (rowT a b x₂ y₁) * op12Col' (rowT a b x₁ y₂) * op23ColR (R1Mat x₁ y₁ x₂ y₂) :=
  rowT_startriangle_of_monodromy a b (R1Mat x₁ y₁ x₂ y₂) _ _ _ _ _ _ _ _
    (monodromy_ybe_R1 a b x₁ y₁ x₂ y₂)

/-- **Corollary (Multi-column star-triangle equation, $R^2$)** (Section 3.3). -/
theorem rowT_startriangle_R2 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    op12Col (R2Mat x₁ y₁ x₂ y₂) * op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂) =
      op23Col (rowT a b x₁ y₂) * op12Col' (rowT a b x₂ y₁) * op23ColR (R2Mat x₁ y₁ x₂ y₂) :=
  rowT_startriangle_of_monodromy a b (R2Mat x₁ y₁ x₂ y₂) _ _ _ _ _ _ _ _
    (monodromy_ybe_R2 a b x₁ y₁ x₂ y₂)

/-- **Corollary (Multi-column star-triangle equation, $R$)** (Section 3.3). -/
theorem rowT_startriangle_R {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    op12Col (RMat x₁ y₁ x₂ y₂) * op23Col (rowT a b x₁ y₁) * op12Col' (rowT a b x₂ y₂) =
      op23Col (rowT a b x₂ y₂) * op12Col' (rowT a b x₁ y₁) * op23ColR (RMat x₁ y₁ x₂ y₂) :=
  rowT_startriangle_of_monodromy a b (RMat x₁ y₁ x₂ y₂) _ _ _ _ _ _ _ _
    (monodromy_ybe_R a b x₁ y₁ x₂ y₂)

/-- Horizontal reflection relates the dual monodromy matrix $\widehat{M}(x, y; a, b)$ to the
standard monodromy matrix $M(x, y; b^{\mathrm{rev}}, a^{\mathrm{rev}})$ with left and right
boundaries swapped. -/
theorem dualOpM_eq_opM_rev {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) :
    dualOpM a b x y l r =
      (opM (b ∘ Fin.rev) (a ∘ Fin.rev) x y r l).submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) := by
  apply Matrix.ext; intro v w
  rw [Matrix.submatrix_apply, dualOpM_def, opM_def, rowTransferOp_apply, rowTransferOp_apply]
  let e : {h : Fin (m + 1) → Bool // h 0 = l ∧ h (Fin.last m) = r} ≃
      {h : Fin (m + 1) → Bool // h 0 = r ∧ h (Fin.last m) = l} :=
    { toFun := fun h ↦ ⟨h.1 ∘ Fin.rev, by simp [h.2.2], by simp [h.2.1]⟩
      invFun := fun h ↦ ⟨h.1 ∘ Fin.rev, by simp [h.2.2], by simp [h.2.1]⟩
      left_inv := fun h ↦ by apply Subtype.ext; funext i; simp
      right_inv := fun h ↦ by apply Subtype.ext; funext i; simp }
  refine Fintype.sum_equiv e _ _ fun h ↦ Fintype.prod_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hc1 : (k.rev.castSucc).rev = k.succ := Fin.ext (by simp [Fin.rev]; omega)
  have hc2 : (k.rev.succ).rev = k.castSucc := Fin.ext (by simp [Fin.rev]; omega)
  simp only [e, Equiv.coe_fn_mk, Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev,
    dualVertexWeight_eq_vertexWeight_swap, hc1, hc2]

private theorem submatrix_rev_mul {m : ℕ} (M₁ M₂ : Matrix (ColState m) (ColState m) R) :
    M₁.submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) * M₂.submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) =
      (M₁ * M₂).submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) := by
  apply Matrix.ext; intro v w
  rw [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.mul_apply]
  let e : ColState m ≃ ColState m :=
    { toFun := (· ∘ Fin.rev), invFun := (· ∘ Fin.rev),
      left_inv := fun _ ↦ funext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  exact Fintype.sum_equiv e _ _ fun _ ↦ by simp [e]

private theorem submatrix_rev_smul {m : ℕ} (c : R) (M : Matrix (ColState m) (ColState m) R) :
    c • M.submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) =
      (c • M).submatrix (· ∘ Fin.rev) (· ∘ Fin.rev) := by
  apply Matrix.ext; intro v w; rfl

/-- Dual refined five-vertex $R$-matrix $\widehat{R}^1(x_1, y_1; x_2, y_2) =
R^1(x_2, y_1; x_1, y_2)^{\mathsf{T}}$. -/
def dualR1Mat (x₁ y₁ x₂ y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  (R1Mat x₂ y₁ x₁ y₂).transpose

/-- Dual refined five-vertex $R$-matrix $\widehat{R}^2(x_1, y_1; x_2, y_2) =
R^2(x_1, y_2; x_2, y_1)^{\mathsf{T}}$. -/
def dualR2Mat (x₁ y₁ x₂ y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  (R2Mat x₁ y₂ x₂ y₁).transpose

/-- Dual six-vertex $R$-matrix $\widehat{R}(x_1, y_1; x_2, y_2) =
R(x_2, y_2; x_1, y_1)^{\mathsf{T}}$. -/
def dualRMat (x₁ y₁ x₂ y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  (RMat x₂ y₂ x₁ y₁).transpose

private theorem dual_monodromy_of_std {m : ℕ} (a b : Fin m → R)
    (Rmat : Matrix (Bool × Bool) (Bool × Bool) R) (x₁ y₁ x₂ y₂ x₁' y₁' x₂' y₂' : R)
    (hstd : ∀ i j : Bool × Bool,
      ∑ k : Bool × Bool, RCheck Rmat i k •
          (opM (b ∘ Fin.rev) (a ∘ Fin.rev) x₁' y₁' k.1 j.1 *
            opM (b ∘ Fin.rev) (a ∘ Fin.rev) x₂' y₂' k.2 j.2) =
        ∑ k : Bool × Bool, RCheck Rmat k j •
          (opM (b ∘ Fin.rev) (a ∘ Fin.rev) x₁ y₁ i.1 k.1 *
            opM (b ∘ Fin.rev) (a ∘ Fin.rev) x₂ y₂ i.2 k.2))
    (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck Rmat.transpose i k •
        (dualOpM a b x₁ y₁ k.1 j.1 * dualOpM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck Rmat.transpose k j •
        (dualOpM a b x₁' y₁' i.1 k.1 * dualOpM a b x₂' y₂' i.2 k.2) := by
  apply Matrix.ext; intro v w
  have h := congrFun (congrFun (hstd j i).symm (v ∘ Fin.rev)) (w ∘ Fin.rev)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RCheck_apply,
    Matrix.transpose_apply] at h ⊢
  simpa only [dualOpM_eq_opM_rev, submatrix_rev_mul, Matrix.submatrix_apply] using h

/-- Dual monodromy Yang–Baxter equation for $\widehat{R}^1$ (Section 3.3). -/
theorem dual_monodromy_ybe_R1 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (dualR1Mat x₁ y₁ x₂ y₂) i k •
        (dualOpM a b x₁ y₁ k.1 j.1 * dualOpM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (dualR1Mat x₁ y₁ x₂ y₂) k j •
        (dualOpM a b x₂ y₁ i.1 k.1 * dualOpM a b x₁ y₂ i.2 k.2) :=
  dual_monodromy_of_std a b (R1Mat x₂ y₁ x₁ y₂) x₁ y₁ x₂ y₂ x₂ y₁ x₁ y₂
    (monodromy_ybe_R1 (b ∘ Fin.rev) (a ∘ Fin.rev) x₂ y₁ x₁ y₂) i j

/-- Dual monodromy Yang–Baxter equation for $\widehat{R}^2$ (Section 3.3). -/
theorem dual_monodromy_ybe_R2 {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (dualR2Mat x₁ y₁ x₂ y₂) i k •
        (dualOpM a b x₁ y₁ k.1 j.1 * dualOpM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (dualR2Mat x₁ y₁ x₂ y₂) k j •
        (dualOpM a b x₁ y₂ i.1 k.1 * dualOpM a b x₂ y₁ i.2 k.2) :=
  dual_monodromy_of_std a b (R2Mat x₁ y₂ x₂ y₁) x₁ y₁ x₂ y₂ x₁ y₂ x₂ y₁
    (monodromy_ybe_R2 (b ∘ Fin.rev) (a ∘ Fin.rev) x₁ y₂ x₂ y₁) i j

/-- Dual monodromy Yang–Baxter equation for $\widehat{R}$ (Section 3.3). -/
theorem dual_monodromy_ybe_R {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (dualRMat x₁ y₁ x₂ y₂) i k •
        (dualOpM a b x₁ y₁ k.1 j.1 * dualOpM a b x₂ y₂ k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (dualRMat x₁ y₁ x₂ y₂) k j •
        (dualOpM a b x₂ y₂ i.1 k.1 * dualOpM a b x₁ y₁ i.2 k.2) :=
  dual_monodromy_of_std a b (RMat x₂ y₂ x₁ y₁) x₁ y₁ x₂ y₂ x₂ y₂ x₁ y₁
    (monodromy_ybe_R (b ∘ Fin.rev) (a ∘ Fin.rev) x₂ y₂ x₁ y₁) i j

end StarTriangleAndMonodromy

/-! ### Proposition `lem:operatorrelations` (Section 3.3) -/

section OperatorRelations

variable {R : Type*} [CommRing R]

private theorem map_vertexWeight {S : Type*} [CommRing S] (f : R →+* S) (x y a b : R)
    (l t bt r : Bool) :
    f (vertexWeight x y a b l t bt r) = vertexWeight (f x) (f y) (f a) (f b) l t bt r := by
  cases l <;> cases t <;> cases bt <;> cases r <;> simp [vertexWeight_match]

private theorem map_opM {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} (a b : Fin m → R)
    (x y : R) (l r : Bool) :
    (opM a b x y l r).map f = opM (f ∘ a) (f ∘ b) (f x) (f y) l r := by
  apply Matrix.ext; intro v w
  simp only [Matrix.map_apply, opM_def, rowTransferOp_apply, map_sum, map_prod,
    Function.comp_apply, map_vertexWeight]

private theorem map_dualOpM {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} (a b : Fin m → R)
    (x y : R) (l r : Bool) :
    (dualOpM a b x y l r).map f = dualOpM (f ∘ a) (f ∘ b) (f x) (f y) l r := by
  simp only [dualOpM_eq_opM_rev, ← Matrix.submatrix_map, map_opM]; rfl

private abbrev ParamIdx (m : ℕ) := Fin 4 ⊕ Fin m ⊕ Fin m
private abbrev UnivRing (m : ℕ) := MvPolynomial (ParamIdx m) ℤ

private noncomputable def uX₁ (m : ℕ) : UnivRing m := MvPolynomial.X (Sum.inl 0)
private noncomputable def uY₁ (m : ℕ) : UnivRing m := MvPolynomial.X (Sum.inl 1)
private noncomputable def uX₂ (m : ℕ) : UnivRing m := MvPolynomial.X (Sum.inl 2)
private noncomputable def uY₂ (m : ℕ) : UnivRing m := MvPolynomial.X (Sum.inl 3)
private noncomputable def uA (m : ℕ) : Fin m → UnivRing m :=
  fun k ↦ MvPolynomial.X (Sum.inr (Sum.inl k))
private noncomputable def uB (m : ℕ) : Fin m → UnivRing m :=
  fun k ↦ MvPolynomial.X (Sum.inr (Sum.inr k))

private noncomputable def specHom {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    UnivRing m →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) fun
    | Sum.inl 0 => x₁ | Sum.inl 1 => y₁ | Sum.inl 2 => x₂ | Sum.inl 3 => y₂
    | Sum.inr (Sum.inl k) => a k | Sum.inr (Sum.inr k) => b k

private theorem specHom_uX₁ {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ (uX₁ m) = x₁ := by simp [specHom, uX₁]

private theorem specHom_uY₁ {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ (uY₁ m) = y₁ := by simp [specHom, uY₁]

private theorem specHom_uX₂ {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ (uX₂ m) = x₂ := by simp [specHom, uX₂]

private theorem specHom_uY₂ {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ (uY₂ m) = y₂ := by simp [specHom, uY₂]

private theorem specHom_comp_uA {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ ∘ uA m = a := funext fun _ ↦ by simp [specHom, uA]

private theorem specHom_comp_uB {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    specHom a b x₁ y₁ x₂ y₂ ∘ uB m = b := funext fun _ ↦ by simp [specHom, uB]

private theorem univ_smul_cancel {m : ℕ} {c : UnivRing m} (hc : c ≠ 0)
    {M₁ M₂ : Matrix (ColState m) (ColState m) (UnivRing m)} (h : c • M₁ = c • M₂) :
    M₁ = M₂ := by
  apply Matrix.ext; intro v w
  have hvw := congrFun (congrFun h v) w
  simp only [Matrix.smul_apply, smul_eq_mul] at hvw
  exact mul_left_cancel₀ hc hvw

private theorem univ_add_X_ne_zero {m : ℕ} (p q : ParamIdx m) :
    (MvPolynomial.X p + MvPolynomial.X q : UnivRing m) ≠ 0 := fun h ↦ by
  have := congrArg (MvPolynomial.eval fun _ ↦ (1 : ℤ)) h; simp at this

private theorem univ_one_sub_mul_X_ne_zero {m : ℕ} (p q : ParamIdx m) :
    (1 - MvPolynomial.X p * MvPolynomial.X q : UnivRing m) ≠ 0 := fun h ↦ by
  have := congrArg (MvPolynomial.eval fun _ ↦ (0 : ℤ)) h; simp at this

/-- **Proposition `lem:operatorrelations`** ($A$, symmetry in $x$):
$A(x_1, y_1) A(x_2, y_2) = A(x_2, y_1) A(x_1, y_2)$ over any commutative ring $R$. -/
theorem opA_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opA a b x₁ y₁ * opA a b x₂ y₂ = opA a b x₂ y₁ * opA a b x₁ y₂ := by
  have hsmul : (uX₁ m + uY₁ m) • (opA (uA m) (uB m) (uX₁ m) (uY₁ m) *
      opA (uA m) (uB m) (uX₂ m) (uY₂ m)) =
      (uX₁ m + uY₁ m) • (opA (uA m) (uB m) (uX₂ m) (uY₁ m) *
      opA (uA m) (uB m) (uX₁ m) (uY₂ m)) := by
    have h := monodromy_ybe_R1 (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
      (false, false) (false, false)
    simpa [Fintype.sum_prod_type, RCheck_apply, R1Mat_apply, opA_def] using h
  have hmap := congrArg (fun M ↦ M.map (specHom a b x₁ y₁ x₂ y₂))
    (univ_smul_cancel (univ_add_X_ne_zero _ _) hsmul)
  simpa only [Matrix.map_mul, opA_def, map_opM, specHom_comp_uA, specHom_comp_uB,
    specHom_uX₁, specHom_uY₁, specHom_uX₂, specHom_uY₂] using hmap

/-- **Proposition `lem:operatorrelations`** ($A$, symmetry in $y$):
$A(x_1, y_1) A(x_2, y_2) = A(x_1, y_2) A(x_2, y_1)$ over any commutative ring $R$. -/
theorem opA_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opA a b x₁ y₁ * opA a b x₂ y₂ = opA a b x₁ y₂ * opA a b x₂ y₁ := by
  have hsmul : (uX₂ m + uY₂ m) • (opA (uA m) (uB m) (uX₁ m) (uY₁ m) *
      opA (uA m) (uB m) (uX₂ m) (uY₂ m)) =
      (uX₂ m + uY₂ m) • (opA (uA m) (uB m) (uX₁ m) (uY₂ m) *
      opA (uA m) (uB m) (uX₂ m) (uY₁ m)) := by
    have h := monodromy_ybe_R2 (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
      (false, false) (false, false)
    simpa [Fintype.sum_prod_type, RCheck_apply, R2Mat_apply, opA_def] using h
  have hmap := congrArg (fun M ↦ M.map (specHom a b x₁ y₁ x₂ y₂))
    (univ_smul_cancel (univ_add_X_ne_zero _ _) hsmul)
  simpa only [Matrix.map_mul, opA_def, map_opM, specHom_comp_uA, specHom_comp_uB,
    specHom_uX₁, specHom_uY₁, specHom_uX₂, specHom_uY₂] using hmap

/-- **Proposition `lem:operatorrelations`** ($A$, commutativity). -/
theorem opA_comm {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opA a b x₁ y₁ * opA a b x₂ y₂ = opA a b x₂ y₂ * opA a b x₁ y₁ :=
  (opA_symm_x a b x₁ y₁ x₂ y₂).trans (opA_symm_y a b x₂ y₁ x₁ y₂)

/-- **Proposition `lem:operatorrelations`** ($D$, symmetry in $x$):
$D(x_1, y_1) D(x_2, y_2) = D(x_2, y_1) D(x_1, y_2)$ over any commutative ring $R$. -/
theorem opD_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opD a b x₁ y₁ * opD a b x₂ y₂ = opD a b x₂ y₁ * opD a b x₁ y₂ := by
  have hsmul : (uX₂ m + uY₁ m) • (opD (uA m) (uB m) (uX₁ m) (uY₁ m) *
      opD (uA m) (uB m) (uX₂ m) (uY₂ m)) =
      (uX₂ m + uY₁ m) • (opD (uA m) (uB m) (uX₂ m) (uY₁ m) *
      opD (uA m) (uB m) (uX₁ m) (uY₂ m)) := by
    have h := monodromy_ybe_R1 (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
      (true, true) (true, true)
    simpa [Fintype.sum_prod_type, RCheck_apply, R1Mat_apply, opD_def] using h
  have hmap := congrArg (fun M ↦ M.map (specHom a b x₁ y₁ x₂ y₂))
    (univ_smul_cancel (univ_add_X_ne_zero _ _) hsmul)
  simpa only [Matrix.map_mul, opD_def, map_opM, specHom_comp_uA, specHom_comp_uB,
    specHom_uX₁, specHom_uY₁, specHom_uX₂, specHom_uY₂] using hmap

/-- **Proposition `lem:operatorrelations`** ($D$, symmetry in $y$):
$D(x_1, y_1) D(x_2, y_2) = D(x_1, y_2) D(x_2, y_1)$ over any commutative ring $R$. -/
theorem opD_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opD a b x₁ y₁ * opD a b x₂ y₂ = opD a b x₁ y₂ * opD a b x₂ y₁ := by
  have hsmul : (uX₂ m + uY₁ m) • (opD (uA m) (uB m) (uX₁ m) (uY₁ m) *
      opD (uA m) (uB m) (uX₂ m) (uY₂ m)) =
      (uX₂ m + uY₁ m) • (opD (uA m) (uB m) (uX₁ m) (uY₂ m) *
      opD (uA m) (uB m) (uX₂ m) (uY₁ m)) := by
    have h := monodromy_ybe_R2 (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
      (true, true) (true, true)
    simpa [Fintype.sum_prod_type, RCheck_apply, R2Mat_apply, opD_def] using h
  have hmap := congrArg (fun M ↦ M.map (specHom a b x₁ y₁ x₂ y₂))
    (univ_smul_cancel (univ_add_X_ne_zero _ _) hsmul)
  simpa only [Matrix.map_mul, opD_def, map_opM, specHom_comp_uA, specHom_comp_uB,
    specHom_uX₁, specHom_uY₁, specHom_uX₂, specHom_uY₂] using hmap

/-- **Proposition `lem:operatorrelations`** ($D$, commutativity). -/
theorem opD_comm {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    opD a b x₁ y₁ * opD a b x₂ y₂ = opD a b x₂ y₂ * opD a b x₁ y₁ :=
  (opD_symm_x a b x₁ y₁ x₂ y₂).trans (opD_symm_y a b x₂ y₁ x₁ y₂)

/-- **Proposition `lem:operatorrelations`** ($B$, partial symmetry in $x$). -/
theorem opB_partial_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₁ + y₁) • (opB a b x₁ y₁ * opB a b x₂ y₂) =
      (x₂ + y₁) • (opB a b x₂ y₁ * opB a b x₁ y₂) := by
  have h := monodromy_ybe_R1 a b x₁ y₁ x₂ y₂ (false, false) (true, true)
  simpa [Fintype.sum_prod_type, RCheck_apply, R1Mat_apply, opB_def] using h

/-- **Proposition `lem:operatorrelations`** ($B$, partial symmetry in $y$). -/
theorem opB_partial_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₂) • (opB a b x₁ y₁ * opB a b x₂ y₂) =
      (x₂ + y₁) • (opB a b x₁ y₂ * opB a b x₂ y₁) := by
  have h := monodromy_ybe_R2 a b x₁ y₁ x₂ y₂ (false, false) (true, true)
  simpa [Fintype.sum_prod_type, RCheck_apply, R2Mat_apply, opB_def] using h

/-- **Proposition `lem:operatorrelations`** ($C$, partial symmetry in $x$). -/
theorem opC_partial_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₁) • (opC a b x₁ y₁ * opC a b x₂ y₂) =
      (x₁ + y₁) • (opC a b x₂ y₁ * opC a b x₁ y₂) := by
  have h := monodromy_ybe_R1 a b x₁ y₁ x₂ y₂ (true, true) (false, false)
  simpa [Fintype.sum_prod_type, RCheck_apply, R1Mat_apply, opC_def] using h

/-- **Proposition `lem:operatorrelations`** ($C$, partial symmetry in $y$). -/
theorem opC_partial_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₁) • (opC a b x₁ y₁ * opC a b x₂ y₂) =
      (x₂ + y₂) • (opC a b x₁ y₂ * opC a b x₂ y₁) := by
  have h := monodromy_ybe_R2 a b x₁ y₁ x₂ y₂ (true, true) (false, false)
  simpa [Fintype.sum_prod_type, RCheck_apply, R2Mat_apply, opC_def] using h

/-- Dual operator $\widehat{A}$ separate symmetry in $x$. -/
theorem dualOpA_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpA a b x₁ y₁ * dualOpA a b x₂ y₂ = dualOpA a b x₂ y₁ * dualOpA a b x₁ y₂ := by
  simp only [dualOpA_def, dualOpM_eq_opM_rev, submatrix_rev_mul, ← opA_def]; rw [opA_symm_x]

/-- Dual operator $\widehat{A}$ separate symmetry in $y$. -/
theorem dualOpA_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpA a b x₁ y₁ * dualOpA a b x₂ y₂ = dualOpA a b x₁ y₂ * dualOpA a b x₂ y₁ := by
  simp only [dualOpA_def, dualOpM_eq_opM_rev, submatrix_rev_mul, ← opA_def]; rw [opA_symm_y]

/-- Dual operator $\widehat{A}$ commutativity. -/
theorem dualOpA_comm {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpA a b x₁ y₁ * dualOpA a b x₂ y₂ = dualOpA a b x₂ y₂ * dualOpA a b x₁ y₁ :=
  (dualOpA_symm_x a b x₁ y₁ x₂ y₂).trans (dualOpA_symm_y a b x₂ y₁ x₁ y₂)

/-- Dual operator $\widehat{D}$ separate symmetry in $x$. -/
theorem dualOpD_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpD a b x₁ y₁ * dualOpD a b x₂ y₂ = dualOpD a b x₂ y₁ * dualOpD a b x₁ y₂ := by
  simp only [dualOpD_def, dualOpM_eq_opM_rev, submatrix_rev_mul, ← opD_def]; rw [opD_symm_x]

/-- Dual operator $\widehat{D}$ separate symmetry in $y$. -/
theorem dualOpD_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpD a b x₁ y₁ * dualOpD a b x₂ y₂ = dualOpD a b x₁ y₂ * dualOpD a b x₂ y₁ := by
  simp only [dualOpD_def, dualOpM_eq_opM_rev, submatrix_rev_mul, ← opD_def]; rw [opD_symm_y]

/-- Dual operator $\widehat{D}$ commutativity. -/
theorem dualOpD_comm {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    dualOpD a b x₁ y₁ * dualOpD a b x₂ y₂ = dualOpD a b x₂ y₂ * dualOpD a b x₁ y₁ :=
  (dualOpD_symm_x a b x₁ y₁ x₂ y₂).trans (dualOpD_symm_y a b x₂ y₁ x₁ y₂)

/-- Dual operator $\widehat{B}$ partial symmetry in $x$. -/
theorem dualOpB_partial_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₁) • (dualOpB a b x₁ y₁ * dualOpB a b x₂ y₂) =
      (x₁ + y₁) • (dualOpB a b x₂ y₁ * dualOpB a b x₁ y₂) := by
  simp only [dualOpB_def, dualOpM_eq_opM_rev, submatrix_rev_mul, submatrix_rev_smul, ← opC_def]
  rw [opC_partial_symm_x]

/-- Dual operator $\widehat{B}$ partial symmetry in $y$. -/
theorem dualOpB_partial_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₁) • (dualOpB a b x₁ y₁ * dualOpB a b x₂ y₂) =
      (x₂ + y₂) • (dualOpB a b x₁ y₂ * dualOpB a b x₂ y₁) := by
  simp only [dualOpB_def, dualOpM_eq_opM_rev, submatrix_rev_mul, submatrix_rev_smul, ← opC_def]
  rw [opC_partial_symm_y]

/-- Dual operator $\widehat{C}$ partial symmetry in $x$. -/
theorem dualOpC_partial_symm_x {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₁ + y₁) • (dualOpC a b x₁ y₁ * dualOpC a b x₂ y₂) =
      (x₂ + y₁) • (dualOpC a b x₂ y₁ * dualOpC a b x₁ y₂) := by
  simp only [dualOpC_def, dualOpM_eq_opM_rev, submatrix_rev_mul, submatrix_rev_smul, ← opB_def]
  rw [opB_partial_symm_x]

/-- Dual operator $\widehat{C}$ partial symmetry in $y$. -/
theorem dualOpC_partial_symm_y {m : ℕ} (a b : Fin m → R) (x₁ y₁ x₂ y₂ : R) :
    (x₂ + y₂) • (dualOpC a b x₁ y₁ * dualOpC a b x₂ y₂) =
      (x₂ + y₁) • (dualOpC a b x₁ y₂ * dualOpC a b x₂ y₁) := by
  simp only [dualOpC_def, dualOpM_eq_opM_rev, submatrix_rev_mul, submatrix_rev_smul, ← opB_def]
  rw [opB_partial_symm_y]

end OperatorRelations

/-! ### Mixed Yang–Baxter equation, dual monodromy, and `lem:finiteoperatorcauchy` -/

section MixedYangBaxter

variable {R : Type*} [CommRing R]

/-- **Theorem (The Yang–Baxter equation of mixed type)** (Section 3.3). -/
theorem mixed_ybe (x y z w a b : R) :
    op12 (RBarMat x y z w) * op23 (vertexT x y a b) * op12 (dualVertexT z w a b) =
      op23 (dualVertexT z w a b) * op12 (vertexT x y a b) * op23 (RBarMat x y z w) := by
  ext ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp only [Fintype.sum_bool, RBarMat_apply, vertexT_apply, dualVertexT_apply,
      vertexWeight_match, dualVertexWeight_match, mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- Reversed mixed Yang–Baxter equation intertwining $\widehat{T}(z,w)$ and $T(x,y)$ via the
adjugate mixed $R$-matrix $\check{\overline{R}}(y, x; w, z)$. -/
theorem mixed_ybe_rev (x y z w a b : R) :
    op12 (RCheck (RBarMat y x w z)) * op23 (dualVertexT z w a b) * op12 (vertexT x y a b) =
      op23 (vertexT x y a b) * op12 (dualVertexT z w a b) *
        op23 (RCheck (RBarMat y x w z)) := by
  ext ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩
  rw [op12_mul_op23_mul_op12_apply, op23_mul_op12_mul_op23_apply]
  cases p₁ <;> cases p₂ <;> cases p₃ <;> cases q₁ <;> cases q₂ <;> cases q₃ <;>
    simp only [Fintype.sum_bool, RCheck_apply, Prod.swap_prod_mk, RBarMat_apply, vertexT_apply,
      dualVertexT_apply, vertexWeight_match, dualVertexWeight_match,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring

/-- **Corollary `lem:dualybmonodromy`** (Section 3.3): mixed monodromy Yang–Baxter equation. -/
theorem monodromy_ybe_mixed {m : ℕ} (a b : Fin m → R) (x y z w : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RCheck (RBarMat x y z w) i k •
        (opM a b x y k.1 j.1 * dualOpM a b z w k.2 j.2) =
      ∑ k : Bool × Bool, RCheck (RBarMat x y z w) k j •
        (dualOpM a b z w i.1 k.1 * opM a b x y i.2 k.2) := by
  simp only [opM_def, dualOpM_def]
  exact rowTransferOp_monodromy_ybe (RBarMat x y z w)
    (fun k ↦ vertexWeight x y (a k) (b k)) (fun k ↦ dualVertexWeight z w (a k) (b k))
    (fun k ↦ dualVertexWeight z w (a k) (b k)) (fun k ↦ vertexWeight x y (a k) (b k))
    (fun k ↦ by
      simpa only [vertexT_eq_of, dualVertexT_eq_of] using mixed_ybe x y z w (a k) (b k)) i j

/-- Reversed mixed monodromy Yang–Baxter equation intertwining $\widehat{M}(z, w) \otimes M(x, y)$
and $M(x, y) \otimes \widehat{M}(z, w)$. -/
theorem monodromy_ybe_mixed_rev {m : ℕ} (a b : Fin m → R) (x y z w : R) (i j : Bool × Bool) :
    ∑ k : Bool × Bool, RBarMat y x w z i k •
        (dualOpM a b z w k.1 j.1 * opM a b x y k.2 j.2) =
      ∑ k : Bool × Bool, RBarMat y x w z k j •
        (opM a b x y i.1 k.1 * dualOpM a b z w i.2 k.2) := by
  simp only [opM_def, dualOpM_def]
  have h := rowTransferOp_monodromy_ybe (RCheck (RBarMat y x w z))
    (fun k ↦ dualVertexWeight z w (a k) (b k)) (fun k ↦ vertexWeight x y (a k) (b k))
    (fun k ↦ vertexWeight x y (a k) (b k)) (fun k ↦ dualVertexWeight z w (a k) (b k))
    (fun k ↦ by
      simpa only [vertexT_eq_of, dualVertexT_eq_of] using mixed_ybe_rev x y z w (a k) (b k)) i j
  simpa only [RCheck_RCheck] using h

/-- **Proposition (Mixed operator relations, eq. 1)** (Section 3.3). -/
theorem mixed_rel_AA_CC {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    (1 - y * w) • (opA a b x y * dualOpA a b z w) +
        (z + w) • (opC a b x y * dualOpC a b z w) =
      (1 - y * w) • (dualOpA a b z w * opA a b x y) +
        (x + y) • (dualOpB a b z w * opB a b x y) := by
  have h := monodromy_ybe_mixed a b x y z w (false, false) (false, false)
  simpa [Fintype.sum_prod_type, RCheck_apply, RBarMat_apply, opA_def, opB_def, opC_def,
    dualOpA_def, dualOpB_def, dualOpC_def, add_comm] using h

/-- **Proposition (Mixed operator relations, eq. 2)** (Section 3.3). -/
theorem mixed_rel_AA_BB {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    (1 - x * z) • (dualOpA a b z w * opA a b x y) +
        (z + w) • (dualOpC a b z w * opC a b x y) =
      (1 - x * z) • (opA a b x y * dualOpA a b z w) +
        (x + y) • (opB a b x y * dualOpB a b z w) := by
  have h := monodromy_ybe_mixed_rev a b x y z w (false, false) (false, false)
  simpa [Fintype.sum_prod_type, RBarMat_apply, opA_def, opB_def, opC_def,
    dualOpA_def, dualOpB_def, dualOpC_def, add_comm, mul_comm] using h

/-- **Proposition (Mixed operator relations, eq. 3)** (Section 3.3). -/
theorem mixed_rel_DD_BB {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    (1 - x * z) • (opD a b x y * dualOpD a b z w) +
        (z + w) • (dualOpC a b z w * opC a b x y) =
      (1 - x * z) • (dualOpD a b z w * opD a b x y) +
        (x + y) • (opB a b x y * dualOpB a b z w) := by
  have h := monodromy_ybe_mixed a b x y z w (true, true) (true, true)
  apply Matrix.ext; intro v w'
  have hv := congrFun (congrFun h v) w'
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, RCheck_apply, Prod.swap_prod_mk, RBarMat_apply,
    ← opB_def, ← opC_def, ← opD_def, ← dualOpB_def, ← dualOpC_def, ← dualOpD_def,
    zero_mul, add_zero, zero_add] at hv ⊢
  linear_combination -hv

/-- **Proposition (Mixed operator relations, eq. 4)** (Section 3.3). -/
theorem mixed_rel_DD_CC {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    (1 - y * w) • (dualOpD a b z w * opD a b x y) +
        (z + w) • (opC a b x y * dualOpC a b z w) =
      (1 - y * w) • (opD a b x y * dualOpD a b z w) +
        (x + y) • (dualOpB a b z w * opB a b x y) := by
  have h := monodromy_ybe_mixed_rev a b x y z w (true, true) (true, true)
  apply Matrix.ext; intro v w'
  have hv := congrFun (congrFun h v) w'
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, RBarMat_apply,
    ← opB_def, ← opC_def, ← opD_def, ← dualOpB_def, ← dualOpC_def, ← dualOpD_def,
    zero_mul, add_zero, zero_add] at hv ⊢
  linear_combination -hv

/-- **Proposition (Mixed commutator of $A$ and $D$)** (Section 3.3):
$A(x,y)\widehat{A}(z,w) - \widehat{A}(z,w)A(x,y) =
\widehat{D}(z,w)D(x,y) - D(x,y)\widehat{D}(z,w)$ over any commutative ring $R$. -/
theorem mixed_comm_AD {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    opA a b x y * dualOpA a b z w - dualOpA a b z w * opA a b x y =
      dualOpD a b z w * opD a b x y - opD a b x y * dualOpD a b z w := by
  have hsmul : (1 - uY₁ m * uY₂ m) •
      (opA (uA m) (uB m) (uX₁ m) (uY₁ m) * dualOpA (uA m) (uB m) (uX₂ m) (uY₂ m) -
        dualOpA (uA m) (uB m) (uX₂ m) (uY₂ m) * opA (uA m) (uB m) (uX₁ m) (uY₁ m)) =
      (1 - uY₁ m * uY₂ m) •
      (dualOpD (uA m) (uB m) (uX₂ m) (uY₂ m) * opD (uA m) (uB m) (uX₁ m) (uY₁ m) -
        opD (uA m) (uB m) (uX₁ m) (uY₁ m) * dualOpD (uA m) (uB m) (uX₂ m) (uY₂ m)) := by
    have h1 := mixed_rel_AA_CC (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
    have h2 := mixed_rel_DD_CC (uA m) (uB m) (uX₁ m) (uY₁ m) (uX₂ m) (uY₂ m)
    apply Matrix.ext; intro v w'
    have hv1 := congrFun (congrFun h1 v) w'
    have hv2 := congrFun (congrFun h2 v) w'
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hv1 hv2 ⊢
    linear_combination hv1 - hv2
  have huniv := univ_smul_cancel (univ_one_sub_mul_X_ne_zero _ _) hsmul
  have hsub : ∀ A B : Matrix (ColState m) (ColState m) (UnivRing m),
      (A - B).map (specHom a b x y z w) =
        A.map (specHom a b x y z w) - B.map (specHom a b x y z w) := fun _ _ ↦ by
    apply Matrix.ext; intro v w'; simp
  have hmap := congrArg (fun M ↦ M.map (specHom a b x y z w)) huniv
  simpa only [hsub, Matrix.map_mul, opA_def, opD_def, dualOpA_def, dualOpD_def,
    map_opM, map_dualOpM, specHom_comp_uA, specHom_comp_uB,
    specHom_uX₁, specHom_uY₁, specHom_uX₂, specHom_uY₂] using hmap

/-- **Proposition `lem:finiteoperatorcauchy`** (Section 3.3): finite operator Cauchy identity. -/
theorem finite_operator_cauchy {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    ((1 + y * z) * (1 + x * w)) • (dualOpA a b z w * opA a b x y) -
        ((1 - x * z) * (1 - y * w)) • (opA a b x y * dualOpA a b z w) =
      ((1 - y * w) * (x + y)) • (opB a b x y * dualOpB a b z w) +
        ((1 - x * z) * (z + w)) • (opC a b x y * dualOpC a b z w) +
        ((x + y) * (z + w)) • (opD a b x y * dualOpD a b z w) := by
  have h1 := mixed_rel_AA_CC a b x y z w
  have h4 := monodromy_ybe_mixed a b x y z w (false, false) (true, true)
  apply Matrix.ext; intro v w'
  have hv1 := congrFun (congrFun h1 v) w'
  have hv4 := congrFun (congrFun h4 v) w'
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, RCheck_apply, Prod.swap_prod_mk, RBarMat_apply,
    ← opA_def, ← opB_def, ← opD_def, ← dualOpA_def, ← dualOpB_def, ← dualOpD_def,
    zero_mul, add_zero, zero_add] at hv1 hv4 ⊢
  linear_combination -(1 - x * z) * hv1 - (x + y) * hv4

/-- Mixed operator relation from `lem:dualybmonodromy` (Section 3.4, eq. 1201):
$(x + y) A(x,y)\widehat{A}(z,w) - (1 - xz) C(x,y)\widehat{C}(z,w) =
(1 - yw) \widehat{C}(z,w)C(x,y) + (x + y) \widehat{D}(z,w)D(x,y)$. -/
theorem mixed_rel_AA_CC_DD {m : ℕ} (a b : Fin m → R) (x y z w : R) :
    (x + y) • (opA a b x y * dualOpA a b z w) -
        (1 - x * z) • (opC a b x y * dualOpC a b z w) =
      (1 - y * w) • (dualOpC a b z w * opC a b x y) +
        (x + y) • (dualOpD a b z w * opD a b x y) := by
  have h := monodromy_ybe_mixed a b x y z w (true, true) (false, false)
  apply Matrix.ext; intro v w'
  have hv := congrFun (congrFun h v) w'
  simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.smul_apply,
    Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, RCheck_apply, Prod.swap_prod_mk, RBarMat_apply,
    ← opA_def, ← opC_def, ← opD_def, ← dualOpA_def, ← dualOpC_def, ← dualOpD_def,
    zero_mul, add_zero, zero_add] at hv ⊢
  linear_combination hv

end MixedYangBaxter

end Papers.arxiv_2301_12110
