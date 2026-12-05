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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries and the Free Fermionic Six-Vertex Model

This module establishes the foundational algebraic and combinatorial definitions for the free
fermionic six-vertex model and its dual model from Sections 2, 3.1, and 3.2 of Slava Naprienko,
*Free fermionic Schur functions* (`arXiv:2301.12110`).

## Main declarations

- `dualSeq`, `shiftSeq`: sequence duality $a'_i = -a_{-i+1}$ and index shift
  $(\tau^r a)_i = a_{i+r}$.
- `shiftedPowNat`, `dualShiftedPowNat`, `shiftedPow`, `dualShiftedPow`, `doubleShiftedPow`:
  shifted powers $(x \mid a)^k$, $(x; a)^k$, and double shifted powers $(x \mid a, b)^k$, with
  inversion and reciprocal identities.
- `VertexWeights`, `VertexWeights.IsFreeFermionic`, `ffWeights`, `dualFFWeights`: general
  six-vertex Boltzmann weights, the free-fermionic condition $a_1 a_2 + b_1 b_2 = c_1 c_2$, and the
  explicit free-fermionic standard and dual weight functions.
- `vertexWeight`, `dualVertexWeight`, `vertexT`, `dualVertexT`, `swapMat`, `R1Mat`, `R2Mat`,
  `RMat`, `RBarMat`: single-vertex operators $T, \widehat{T}$ and $R$-matrices $R^1, R^2, R,
  \overline{R}$ on $\mathrm{Bool} \times \mathrm{Bool}$.
- `ColState`, `rowTransferOp`, `opM`, `opA`, `opB`, `opC`, `opD`, `dualOpM`, `dualOpA`,
  `dualOpB`, `dualOpC`, `dualOpD`, `gridPartitionFn`: multi-column row transfer operators and
  combinatorial grid partition functions, together with `gridPartitionFn_eq_prod_rowTransferOp`.
- `opA_cancel_ne`, `opA_cancel_eq`, `dualOpA_cancel_ne`, `dualOpA_cancel_eq`: vanishing of
  off-diagonal entries and diagonal evaluation of $A(t, -t)$ and $\widehat{A}(t, -t)$.

## Source correspondence

Source file: `ffschur.tex` (`arXiv:2301.12110`).

- Section 2 (lines 146–161): `dualSeq`, `shiftSeq`, `shiftedPowNat`, `dualShiftedPowNat`,
  `shiftedPow`, `dualShiftedPow`, `doubleShiftedPow`, `doubleShiftedPow_neg`,
  `doubleShiftedPow_inv`.
- Section 3 (lines 240–271): `VertexWeights`, `ffWeights`, `ffWeights_isFreeFermionic`,
  `vertexWeight`.
- Section 3.1 (lines 287–508): `vertexT`, `swapMat`, `rowTransferOp`, `opM`, `opA`, `opB`, `opC`,
  `opD`, `gridPartitionFn`, `gridPartitionFn_eq_prod_rowTransferOp`.
- Lemma `lem:vanishing` (lines 490–495): `opA_cancel_ne`, `opA_cancel_eq`.
- Section 3.2 (lines 589–619): `dualFFWeights`, `dualVertexWeight`, `dualVertexT`, `dualOpM`,
  `dualOpA`, `dualOpB`, `dualOpC`, `dualOpD`.
- Section 3.3 (lines 634–654, 808–815): `R1Mat`, `R2Mat`, `RMat`, `RBarMat`.

## Formalization Notes

In Section 3.1 (line 483), the matrix-coefficient formula for $B(x, y)$ duplicates the $C(x, y)$
entry $\langle e_1 \otimes v \mid T \mid w \otimes e_0 \rangle$ instead of
$\langle e_0 \otimes v \mid T \mid w \otimes e_1 \rangle$; `opB` follows Figure 3
(`fig:rowtransferoperators`, lines 404–425) and the monodromy matrix $M = T P$ (lines 497–507).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2301_12110

/-! ### Section 2: Parameter sequences and double shifted powers -/

section Sequences

variable {R : Type*}

/-- The **dual sequence** $a'_i = -a_{-i+1}$ of a doubly infinite sequence $a : \mathbb{Z} \to R$.
-/
def dualSeq [Neg R] (a : ℤ → R) : ℤ → R :=
  fun i ↦ -a (-i + 1)

theorem dualSeq_def [Neg R] (a : ℤ → R) :
    dualSeq a = fun i ↦ -a (-i + 1) := by rfl

@[simp, grind =]
theorem dualSeq_apply [Neg R] (a : ℤ → R) (i : ℤ) :
    dualSeq a i = -a (-i + 1) := by rfl

/-- The dual sequence operation is an involution: $(a')' = a$. -/
@[simp, grind =]
theorem dualSeq_dualSeq [InvolutiveNeg R] (a : ℤ → R) :
    dualSeq (dualSeq a) = a := by
  funext i
  simp only [dualSeq_apply, neg_neg]
  congr 1
  omega

/-- The dual of the zero sequence is zero. -/
@[simp, grind =]
theorem dualSeq_zero [AddGroup R] :
    dualSeq (0 : ℤ → R) = 0 := by
  funext i
  simp [dualSeq_apply]

/-- The dual of `-a` is `-dualSeq a`. -/
@[simp, grind =]
theorem dualSeq_neg [AddGroup R] (a : ℤ → R) :
    dualSeq (-a) = -dualSeq a := by
  funext i
  simp [dualSeq_apply]

/-- The **shift operator** $(\tau^r a)_i = a_{i+r}$ on doubly infinite sequences. -/
def shiftSeq (r : ℤ) (a : ℤ → R) : ℤ → R :=
  fun i ↦ a (i + r)

theorem shiftSeq_def (r : ℤ) (a : ℤ → R) :
    shiftSeq r a = fun i ↦ a (i + r) := by rfl

@[simp, grind =]
theorem shiftSeq_apply (r : ℤ) (a : ℤ → R) (i : ℤ) :
    shiftSeq r a i = a (i + r) := by rfl

@[simp, grind =]
theorem shiftSeq_zero (a : ℤ → R) :
    shiftSeq 0 a = a := by
  funext i
  simp [shiftSeq_apply]

@[simp, grind =]
theorem shiftSeq_shiftSeq (r s : ℤ) (a : ℤ → R) :
    shiftSeq r (shiftSeq s a) = shiftSeq (r + s) a := by
  funext i
  simp only [shiftSeq_apply]
  congr 1
  omega

@[simp, grind =]
theorem shiftSeq_zero_seq [Zero R] (r : ℤ) :
    shiftSeq r (0 : ℤ → R) = 0 := by
  funext i
  simp [shiftSeq_apply]

@[simp, grind =]
theorem shiftSeq_neg [Neg R] (r : ℤ) (a : ℤ → R) :
    shiftSeq r (-a) = -shiftSeq r a := by
  funext i
  simp [shiftSeq_apply]

/-- Dualizing a shifted sequence reverses the shift: $(\tau^r a)' = \tau^{-r}(a')$. -/
theorem dualSeq_shiftSeq [Neg R] (r : ℤ) (a : ℤ → R) :
    dualSeq (shiftSeq r a) = shiftSeq (-r) (dualSeq a) := by
  funext i
  simp only [dualSeq_apply, shiftSeq_apply]
  congr 2
  omega

end Sequences

section ShiftedPowers

variable {R : Type*} [CommRing R]

/-- The non-negative **shifted power** $(x \mid a)^k = \prod_{i=1}^k (x - a_i)$. -/
def shiftedPowNat (x : R) (a : ℤ → R) (k : ℕ) : R :=
  ∏ i ∈ Finset.range k, (x - a ((i : ℤ) + 1))

theorem shiftedPowNat_def (x : R) (a : ℤ → R) (k : ℕ) :
    shiftedPowNat x a k = ∏ i ∈ Finset.range k, (x - a ((i : ℤ) + 1)) := by rfl

@[simp, grind =]
theorem shiftedPowNat_zero (x : R) (a : ℤ → R) :
    shiftedPowNat x a 0 = 1 := by
  simp [shiftedPowNat]

@[simp, grind =]
theorem shiftedPowNat_succ (x : R) (a : ℤ → R) (k : ℕ) :
    shiftedPowNat x a (k + 1) = shiftedPowNat x a k * (x - a ((k : ℤ) + 1)) := by
  simp [shiftedPowNat, Finset.prod_range_succ]

theorem shiftedPowNat_one (x : R) (a : ℤ → R) :
    shiftedPowNat x a 1 = x - a 1 := by
  simp

/-- The non-negative **dual shifted power** $(x; a)^k = \prod_{i=1}^k (1 - a_i x)$. -/
def dualShiftedPowNat (x : R) (a : ℤ → R) (k : ℕ) : R :=
  ∏ i ∈ Finset.range k, (1 - a ((i : ℤ) + 1) * x)

theorem dualShiftedPowNat_def (x : R) (a : ℤ → R) (k : ℕ) :
    dualShiftedPowNat x a k = ∏ i ∈ Finset.range k, (1 - a ((i : ℤ) + 1) * x) := by rfl

@[simp, grind =]
theorem dualShiftedPowNat_zero (x : R) (a : ℤ → R) :
    dualShiftedPowNat x a 0 = 1 := by
  simp [dualShiftedPowNat]

@[simp, grind =]
theorem dualShiftedPowNat_succ (x : R) (a : ℤ → R) (k : ℕ) :
    dualShiftedPowNat x a (k + 1) = dualShiftedPowNat x a k * (1 - a ((k : ℤ) + 1) * x) := by
  simp [dualShiftedPowNat, Finset.prod_range_succ]

theorem dualShiftedPowNat_one (x : R) (a : ℤ → R) :
    dualShiftedPowNat x a 1 = 1 - a 1 * x := by
  simp

/-- Shifting by $-1$ pulls out the factor $(x - a_0)$ in `shiftedPowNat`. -/
theorem shiftedPowNat_shiftSeq_neg_one (x : R) (a : ℤ → R) (k : ℕ) :
    shiftedPowNat x (shiftSeq (-1) a) (k + 1) = (x - a 0) * shiftedPowNat x a k := by
  rw [shiftedPowNat_def, Finset.prod_range_succ']
  simp only [Nat.cast_zero, zero_add, shiftSeq_apply, shiftedPowNat_def]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  omega

/-- Product of `1 + b_{-i+1} * y` over `i = 1, ..., n` equals `dualShiftedPowNat y (dualSeq b) n`.
-/
theorem dualShiftedPowNat_dualSeq (y : R) (b : ℤ → R) (n : ℕ) :
    dualShiftedPowNat y (dualSeq b) n = ∏ i ∈ Finset.range n, (1 + b (-(i : ℤ)) * y) := by
  rw [dualShiftedPowNat_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [dualSeq_apply, neg_mul, sub_neg_eq_add]
  congr 3
  omega

/-- Product of `y + a_{-i+1}` over `i = 1, ..., n` equals `shiftedPowNat y (dualSeq a) n`. -/
theorem shiftedPowNat_dualSeq (y : R) (a : ℤ → R) (n : ℕ) :
    shiftedPowNat y (dualSeq a) n = ∏ i ∈ Finset.range n, (y + a (-(i : ℤ))) := by
  rw [shiftedPowNat_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [dualSeq_apply, sub_neg_eq_add]
  congr 2
  omega

end ShiftedPowers

section IntegerShiftedPowers

variable {K : Type*} [Field K]

/-- The **shifted power** $(x \mid a)^k$ for $k \in \mathbb{Z}$:
$\prod_{i=1}^k (x - a_i)$ for $k \ge 0$ and $(\prod_{i=0}^{-k-1} (x - a_{-i}))^{-1}$ for $k < 0$.
-/
def shiftedPow (x : K) (a : ℤ → K) : ℤ → K
  | Int.ofNat k => shiftedPowNat x a k
  | Int.negSucc k => (∏ i ∈ Finset.range (k + 1), (x - a (-(i : ℤ))))⁻¹

@[simp, grind =]
theorem shiftedPow_ofNat (x : K) (a : ℤ → K) (k : ℕ) :
    shiftedPow x a (k : ℤ) = shiftedPowNat x a k := by rfl

@[simp, grind =]
theorem shiftedPow_zero (x : K) (a : ℤ → K) :
    shiftedPow x a 0 = 1 := by
  change shiftedPowNat x a 0 = 1
  simp

theorem shiftedPow_neg_ofNat (x : K) (a : ℤ → K) (k : ℕ) :
    shiftedPow x a (-(k : ℤ)) = (∏ i ∈ Finset.range k, (x - a (-(i : ℤ))))⁻¹ := by
  cases k with
  | zero => simp
  | succ m => rfl

/-- The **dual shifted power** $(x; a)^k$ for $k \in \mathbb{Z}$:
$\prod_{i=1}^k (1 - a_i x)$ for $k \ge 0$ and $(\prod_{i=0}^{-k-1} (1 - a_{-i} x))^{-1}$ for
$k < 0$. -/
def dualShiftedPow (x : K) (a : ℤ → K) : ℤ → K
  | Int.ofNat k => dualShiftedPowNat x a k
  | Int.negSucc k => (∏ i ∈ Finset.range (k + 1), (1 - a (-(i : ℤ)) * x))⁻¹

@[simp, grind =]
theorem dualShiftedPow_ofNat (x : K) (a : ℤ → K) (k : ℕ) :
    dualShiftedPow x a (k : ℤ) = dualShiftedPowNat x a k := by rfl

@[simp, grind =]
theorem dualShiftedPow_zero (x : K) (a : ℤ → K) :
    dualShiftedPow x a 0 = 1 := by
  change dualShiftedPowNat x a 0 = 1
  simp

theorem dualShiftedPow_neg_ofNat (x : K) (a : ℤ → K) (k : ℕ) :
    dualShiftedPow x a (-(k : ℤ)) = (∏ i ∈ Finset.range k, (1 - a (-(i : ℤ)) * x))⁻¹ := by
  cases k with
  | zero => simp
  | succ m => rfl

/-- The **double shifted power** $(x \mid a, b)^k = (x \mid a)^k / (x; b)^k$ for $k \in \mathbb{Z}$.
-/
def doubleShiftedPow (x : K) (a b : ℤ → K) (k : ℤ) : K :=
  shiftedPow x a k / dualShiftedPow x b k

theorem doubleShiftedPow_def (x : K) (a b : ℤ → K) (k : ℤ) :
    doubleShiftedPow x a b k = shiftedPow x a k / dualShiftedPow x b k := by rfl

@[simp, grind =]
theorem doubleShiftedPow_zero (x : K) (a b : ℤ → K) :
    doubleShiftedPow x a b 0 = 1 := by
  simp [doubleShiftedPow]

private theorem shiftedPow_neg_eq_inv_neg_dualSeq (x : K) (a : ℤ → K) (k : ℤ) :
    shiftedPow x a (-k) = (shiftedPow x (-dualSeq a) k)⁻¹ := by
  cases k with
  | ofNat n =>
    change shiftedPow x a (-(n : ℤ)) = (shiftedPow x (-dualSeq a) (n : ℤ))⁻¹
    rw [shiftedPow_neg_ofNat, shiftedPow_ofNat, shiftedPowNat_def]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, dualSeq_apply, neg_neg]
    congr 2
    omega
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg, shiftedPow_ofNat, shiftedPowNat_def, shiftedPow, inv_inv]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, dualSeq_apply, neg_neg]

private theorem dualShiftedPow_neg_eq_inv_neg_dualSeq (x : K) (a : ℤ → K) (k : ℤ) :
    dualShiftedPow x a (-k) = (dualShiftedPow x (-dualSeq a) k)⁻¹ := by
  cases k with
  | ofNat n =>
    change dualShiftedPow x a (-(n : ℤ)) = (dualShiftedPow x (-dualSeq a) (n : ℤ))⁻¹
    rw [dualShiftedPow_neg_ofNat, dualShiftedPow_ofNat, dualShiftedPowNat_def]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, dualSeq_apply, neg_neg]
    congr 3
    omega
  | negSucc n =>
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hneg, dualShiftedPow_ofNat, dualShiftedPowNat_def, dualShiftedPow, inv_inv]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Pi.neg_apply, dualSeq_apply, neg_neg]

/-- Inversion identity for double shifted powers (Section 2):
$(x \mid a, b)^{-k} = 1 / (x \mid -a', -b')^k$. -/
theorem doubleShiftedPow_neg (x : K) (a b : ℤ → K) (k : ℤ) :
    doubleShiftedPow x a b (-k) = (doubleShiftedPow x (-dualSeq a) (-dualSeq b) k)⁻¹ := by
  rw [doubleShiftedPow_def, doubleShiftedPow_def, shiftedPow_neg_eq_inv_neg_dualSeq,
    dualShiftedPow_neg_eq_inv_neg_dualSeq, inv_div, div_eq_mul_inv, inv_inv, mul_comm,
    ← div_eq_mul_inv]

/-- Reciprocal-argument identity for double shifted powers (Section 2):
$(x^{-1} \mid a, b)^k = (x \mid -b', -a')^{-k}$ for $x \ne 0$. -/
theorem doubleShiftedPow_inv {x : K} (hx : x ≠ 0) (a b : ℤ → K) (k : ℤ) :
    doubleShiftedPow x⁻¹ a b k = doubleShiftedPow x (-dualSeq b) (-dualSeq a) (-k) := by
  rw [doubleShiftedPow_neg, dualSeq_neg, neg_neg, dualSeq_dualSeq, dualSeq_neg, neg_neg,
    dualSeq_dualSeq]
  cases k with
  | ofNat n =>
    change doubleShiftedPow x⁻¹ a b (n : ℤ) = (doubleShiftedPow x b a (n : ℤ))⁻¹
    rw [doubleShiftedPow_def, doubleShiftedPow_def, shiftedPow_ofNat, dualShiftedPow_ofNat,
      shiftedPow_ofNat, dualShiftedPow_ofNat, inv_div]
    simp only [shiftedPowNat_def, dualShiftedPowNat_def]
    have hxpow : (x ^ n)⁻¹ = ∏ _i ∈ Finset.range n, x⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, inv_pow]
    have hnum : (∏ i ∈ Finset.range n, (x⁻¹ - a ((i : ℤ) + 1))) =
        (x ^ n)⁻¹ * ∏ i ∈ Finset.range n, (1 - a ((i : ℤ) + 1) * x) := by
      rw [hxpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp
    have hden : (∏ i ∈ Finset.range n, (1 - b ((i : ℤ) + 1) * x⁻¹)) =
        (x ^ n)⁻¹ * ∏ i ∈ Finset.range n, (x - b ((i : ℤ) + 1)) := by
      rw [hxpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp
    rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero n hx))]
  | negSucc n =>
    rw [doubleShiftedPow_def, doubleShiftedPow_def, shiftedPow, dualShiftedPow,
      shiftedPow, dualShiftedPow, inv_div]
    have hxpow : (x ^ (n + 1))⁻¹ = ∏ _i ∈ Finset.range (n + 1), x⁻¹ := by
      rw [Finset.prod_const, Finset.card_range, inv_pow]
    have hnum : (∏ i ∈ Finset.range (n + 1), (x⁻¹ - a (-(i : ℤ)))) =
        (x ^ (n + 1))⁻¹ * ∏ i ∈ Finset.range (n + 1), (1 - a (-(i : ℤ)) * x) := by
      rw [hxpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp
    have hden : (∏ i ∈ Finset.range (n + 1), (1 - b (-(i : ℤ)) * x⁻¹)) =
        (x ^ (n + 1))⁻¹ * ∏ i ∈ Finset.range (n + 1), (x - b (-(i : ℤ))) := by
      rw [hxpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp
    rw [hnum, hden, mul_inv, mul_inv, mul_div_mul_left _ _ (inv_ne_zero (inv_ne_zero
      (pow_ne_zero (n + 1) hx)))]

end IntegerShiftedPowers

/-! ### Section 3.1–3.2: Six-vertex weights, vertex operators, and $R$-matrices -/

section VertexWeights

/-- The six Boltzmann weights $(\mathrm{a}_1, \mathrm{a}_2, \mathrm{b}_1, \mathrm{b}_2,
\mathrm{c}_1, \mathrm{c}_2)$ of a single vertex in the six-vertex model. -/
@[ext]
structure VertexWeights (R : Type*) where
  /-- Weight of the empty vertex $\mathrm{a}_1$ (no incident paths). -/
  a1 : R
  /-- Weight of the crossing vertex $\mathrm{a}_2$ (all four incident edges occupied). -/
  a2 : R
  /-- Weight of the vertical vertex $\mathrm{b}_1$ (top and bottom edges occupied). -/
  b1 : R
  /-- Weight of the horizontal vertex $\mathrm{b}_2$ (left and right edges occupied). -/
  b2 : R
  /-- Weight of the top-to-right corner vertex $\mathrm{c}_1$ (top and right edges occupied). -/
  c1 : R
  /-- Weight of the left-to-bottom corner vertex $\mathrm{c}_2$ (left and bottom edges occupied). -/
  c2 : R

namespace VertexWeights

/-- The **free-fermionic condition** $\mathrm{a}_1 \mathrm{a}_2 + \mathrm{b}_1 \mathrm{b}_2 =
\mathrm{c}_1 \mathrm{c}_2$ for a six-vertex Boltzmann weight tuple. -/
def IsFreeFermionic {R : Type*} [Semiring R] (w : VertexWeights R) : Prop :=
  w.a1 * w.a2 + w.b1 * w.b2 = w.c1 * w.c2

theorem isFreeFermionic_iff {R : Type*} [Semiring R] (w : VertexWeights R) :
    w.IsFreeFermionic ↔ w.a1 * w.a2 + w.b1 * w.b2 = w.c1 * w.c2 := by rfl

/-- Evaluate a `VertexWeights` tuple on the four incident edge occupancies `(l, t, bt, r)`
(left, top, bottom, right), returning `0` on inadmissible configurations. -/
def eval {R : Type*} [Zero R] (w : VertexWeights R) : Bool → Bool → Bool → Bool → R
  | false, false, false, false => w.a1
  | true,  true,  true,  true  => w.a2
  | false, true,  true,  false => w.b1
  | true,  false, false, true  => w.b2
  | false, true,  false, true  => w.c1
  | true,  false, true,  false => w.c2
  | _,     _,     _,     _     => 0

@[simp, grind =] theorem eval_a1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval false false false false = w.a1 := by rfl
@[simp, grind =] theorem eval_a2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval true true true true = w.a2 := by rfl
@[simp, grind =] theorem eval_b1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval false true true false = w.b1 := by rfl
@[simp, grind =] theorem eval_b2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval true false false true = w.b2 := by rfl
@[simp, grind =] theorem eval_c1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval false true false true = w.c1 := by rfl
@[simp, grind =] theorem eval_c2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.eval true false true false = w.c2 := by rfl

/-- Path conservation at every admissible vertex: if `w.eval l t bt r ≠ 0`, then
`l.toNat + t.toNat = bt.toNat + r.toNat`. -/
theorem eval_eq_zero_of_ne_sum {R : Type*} [Zero R] (w : VertexWeights R)
    {l t bt r : Bool} (h : l.toNat + t.toNat ≠ bt.toNat + r.toNat) :
    w.eval l t bt r = 0 := by
  cases l <;> cases t <;> cases bt <;> cases r <;> simp_all [eval]

/-- Evaluate the dual six-vertex weights on `(l, t, bt, r)`, where corners are $\widehat{d}_1$
(left and top occupied) and $\widehat{d}_2$ (bottom and right occupied), reusing `c1 = d1` and
`c2 = d2`. -/
def evalDual {R : Type*} [Zero R] (w : VertexWeights R) : Bool → Bool → Bool → Bool → R
  | false, false, false, false => w.a1
  | true,  true,  true,  true  => w.a2
  | false, true,  true,  false => w.b1
  | true,  false, false, true  => w.b2
  | true,  true,  false, false => w.c1
  | false, false, true,  true  => w.c2
  | _,     _,     _,     _     => 0

@[simp, grind =] theorem evalDual_a1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual false false false false = w.a1 := by rfl
@[simp, grind =] theorem evalDual_a2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual true true true true = w.a2 := by rfl
@[simp, grind =] theorem evalDual_b1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual false true true false = w.b1 := by rfl
@[simp, grind =] theorem evalDual_b2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual true false false true = w.b2 := by rfl
@[simp, grind =] theorem evalDual_d1 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual true true false false = w.c1 := by rfl
@[simp, grind =] theorem evalDual_d2 {R : Type*} [Zero R] (w : VertexWeights R) :
    w.evalDual false false true true = w.c2 := by rfl

/-- Dual vertex evaluation equals standard evaluation with left and right edges swapped. -/
theorem evalDual_eq_eval_swap {R : Type*} [Zero R] (w : VertexWeights R) (l t bt r : Bool) :
    w.evalDual l t bt r = w.eval r t bt l := by
  cases l <;> cases t <;> cases bt <;> cases r <;> rfl

/-- Inadmissible dual six-vertex configurations (`r + t ≠ bt + l`) have weight zero. -/
theorem evalDual_eq_zero_of_ne_sum {R : Type*} [Zero R] (w : VertexWeights R)
    {l t bt r : Bool} (h : r.toNat + t.toNat ≠ bt.toNat + l.toNat) :
    w.evalDual l t bt r = 0 := by
  rw [evalDual_eq_eval_swap]
  exact w.eval_eq_zero_of_ne_sum h

end VertexWeights

variable {R : Type*} [CommRing R]

/-- The paper's free-fermionic six-vertex Boltzmann weights with row parameters `(x, y)` and
column parameters `(a, b)`:
$\mathrm{a}_1 = 1 - bx$, $\mathrm{a}_2 = y + a$, $\mathrm{b}_1 = 1 + by$, $\mathrm{b}_2 = x - a$,
$\mathrm{c}_1 = 1 - ab$, $\mathrm{c}_2 = x + y$. -/
def ffWeights (x y a b : R) : VertexWeights R where
  a1 := 1 - b * x
  a2 := y + a
  b1 := 1 + b * y
  b2 := x - a
  c1 := 1 - a * b
  c2 := x + y

@[simp, grind =] theorem ffWeights_a1 (x y a b : R) : (ffWeights x y a b).a1 = 1 - b * x := by rfl
@[simp, grind =] theorem ffWeights_a2 (x y a b : R) : (ffWeights x y a b).a2 = y + a := by rfl
@[simp, grind =] theorem ffWeights_b1 (x y a b : R) : (ffWeights x y a b).b1 = 1 + b * y := by rfl
@[simp, grind =] theorem ffWeights_b2 (x y a b : R) : (ffWeights x y a b).b2 = x - a := by rfl
@[simp, grind =] theorem ffWeights_c1 (x y a b : R) : (ffWeights x y a b).c1 = 1 - a * b := by rfl
@[simp, grind =] theorem ffWeights_c2 (x y a b : R) : (ffWeights x y a b).c2 = x + y := by rfl

/-- The standard free-fermionic weights satisfy $\mathrm{a}_1 \mathrm{a}_2 + \mathrm{b}_1
\mathrm{b}_2 = \mathrm{c}_1 \mathrm{c}_2$. -/
theorem ffWeights_isFreeFermionic (x y a b : R) :
    (ffWeights x y a b).IsFreeFermionic := by
  rw [VertexWeights.isFreeFermionic_iff]
  simp only [ffWeights_a1, ffWeights_a2, ffWeights_b1, ffWeights_b2, ffWeights_c1, ffWeights_c2]
  ring

/-- The dual free-fermionic six-vertex Boltzmann weights (obtained by swapping
$a \leftrightarrow b$). -/
def dualFFWeights (x y a b : R) : VertexWeights R :=
  ffWeights x y b a

theorem dualFFWeights_def (x y a b : R) :
    dualFFWeights x y a b = ffWeights x y b a := by rfl

@[simp, grind =] theorem dualFFWeights_a1 (x y a b : R) :
    (dualFFWeights x y a b).a1 = 1 - a * x := by rfl
@[simp, grind =] theorem dualFFWeights_a2 (x y a b : R) :
    (dualFFWeights x y a b).a2 = y + b := by rfl
@[simp, grind =] theorem dualFFWeights_b1 (x y a b : R) :
    (dualFFWeights x y a b).b1 = 1 + a * y := by rfl
@[simp, grind =] theorem dualFFWeights_b2 (x y a b : R) :
    (dualFFWeights x y a b).b2 = x - b := by rfl
@[simp, grind =] theorem dualFFWeights_c1 (x y a b : R) :
    (dualFFWeights x y a b).c1 = 1 - b * a := by rfl
@[simp, grind =] theorem dualFFWeights_c2 (x y a b : R) :
    (dualFFWeights x y a b).c2 = x + y := by rfl

/-- The dual free-fermionic weights satisfy the free-fermionic condition. -/
theorem dualFFWeights_isFreeFermionic (x y a b : R) :
    (dualFFWeights x y a b).IsFreeFermionic :=
  ffWeights_isFreeFermionic x y b a

/-- Standard six-vertex weight function on edge occupancies `(l, t, bt, r)`. -/
def vertexWeight (x y a b : R) (l t bt r : Bool) : R :=
  (ffWeights x y a b).eval l t bt r

theorem vertexWeight_def (x y a b : R) (l t bt r : Bool) :
    vertexWeight x y a b l t bt r = (ffWeights x y a b).eval l t bt r := by rfl

@[simp, grind =] theorem vertexWeight_ffff (x y a b : R) :
    vertexWeight x y a b false false false false = 1 - b * x := by rfl
@[simp, grind =] theorem vertexWeight_tttt (x y a b : R) :
    vertexWeight x y a b true true true true = y + a := by rfl
@[simp, grind =] theorem vertexWeight_fttf (x y a b : R) :
    vertexWeight x y a b false true true false = 1 + b * y := by rfl
@[simp, grind =] theorem vertexWeight_tfft (x y a b : R) :
    vertexWeight x y a b true false false true = x - a := by rfl
@[simp, grind =] theorem vertexWeight_ftft (x y a b : R) :
    vertexWeight x y a b false true false true = 1 - a * b := by rfl
@[simp, grind =] theorem vertexWeight_tftf (x y a b : R) :
    vertexWeight x y a b true false true false = x + y := by rfl

/-- Inadmissible standard six-vertex configurations (`l + t ≠ bt + r`) have weight zero. -/
theorem vertexWeight_eq_zero_of_ne_sum (x y a b : R) {l t bt r : Bool}
    (h : l.toNat + t.toNat ≠ bt.toNat + r.toNat) :
    vertexWeight x y a b l t bt r = 0 :=
  (ffWeights x y a b).eval_eq_zero_of_ne_sum h

/-- Dual six-vertex weight function on edge occupancies `(l, t, bt, r)`. -/
def dualVertexWeight (x y a b : R) (l t bt r : Bool) : R :=
  (dualFFWeights x y a b).evalDual l t bt r

theorem dualVertexWeight_def (x y a b : R) (l t bt r : Bool) :
    dualVertexWeight x y a b l t bt r = (dualFFWeights x y a b).evalDual l t bt r := by rfl

@[simp, grind =] theorem dualVertexWeight_ffff (x y a b : R) :
    dualVertexWeight x y a b false false false false = 1 - a * x := by rfl
@[simp, grind =] theorem dualVertexWeight_tttt (x y a b : R) :
    dualVertexWeight x y a b true true true true = y + b := by rfl
@[simp, grind =] theorem dualVertexWeight_fttf (x y a b : R) :
    dualVertexWeight x y a b false true true false = 1 + a * y := by rfl
@[simp, grind =] theorem dualVertexWeight_tfft (x y a b : R) :
    dualVertexWeight x y a b true false false true = x - b := by rfl
@[simp, grind =] theorem dualVertexWeight_ttff (x y a b : R) :
    dualVertexWeight x y a b true true false false = 1 - b * a := by rfl
@[simp, grind =] theorem dualVertexWeight_fftt (x y a b : R) :
    dualVertexWeight x y a b false false true true = x + y := by rfl

/-- Dual six-vertex weights equal standard weights with `(a, b)` and `(l, r)` swapped. -/
theorem dualVertexWeight_eq_vertexWeight_swap (x y a b : R) (l t bt r : Bool) :
    dualVertexWeight x y a b l t bt r = vertexWeight x y b a r t bt l :=
  (dualFFWeights x y a b).evalDual_eq_eval_swap l t bt r

/-- Inadmissible dual six-vertex configurations (`r + t ≠ bt + l`) have weight zero. -/
theorem dualVertexWeight_eq_zero_of_ne_sum (x y a b : R) {l t bt r : Bool}
    (h : r.toNat + t.toNat ≠ bt.toNat + l.toNat) :
    dualVertexWeight x y a b l t bt r = 0 :=
  (dualFFWeights x y a b).evalDual_eq_zero_of_ne_sum h

/-- Single-vertex operator $T(x, y; a, b) : V(x, y) \otimes W(a, b) \to W(a, b) \otimes V(x, y)$
represented as a $4 \times 4$ matrix indexed by $\mathrm{Bool} \times \mathrm{Bool}$. -/
def vertexT (x y a b : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ vertexWeight x y a b p.1 p.2 q.1 q.2

@[simp, grind =]
theorem vertexT_apply (x y a b : R) (p q : Bool × Bool) :
    vertexT x y a b p q = vertexWeight x y a b p.1 p.2 q.1 q.2 := by rfl

/-- Single-vertex dual operator $\widehat{T}(x, y; a, b)$ as a $4 \times 4$ matrix indexed by
$\mathrm{Bool} \times \mathrm{Bool}$. -/
def dualVertexT (x y a b : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ dualVertexWeight x y a b p.1 p.2 q.1 q.2

@[simp, grind =]
theorem dualVertexT_apply (x y a b : R) (p q : Bool × Bool) :
    dualVertexT x y a b p q = dualVertexWeight x y a b p.1 p.2 q.1 q.2 := by rfl

/-- The swap operator $P(v \otimes w) = w \otimes v$ on $\mathrm{Bool} \times \mathrm{Bool}$. -/
def swapMat (S : Type*) [Semiring S] : Matrix (Bool × Bool) (Bool × Bool) S :=
  Matrix.of fun p q ↦ if p = q.swap then 1 else 0

@[simp, grind =]
theorem swapMat_apply (S : Type*) [Semiring S] (p q : Bool × Bool) :
    swapMat S p q = if p = q.swap then 1 else 0 := by rfl

/-- The refined five-vertex $R$-matrix $R^1(x_1, y_1; x_2, y_2)$ exchanging $x_1$ and $x_2$. -/
def R1Mat (x₁ y₁ x₂ _y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, false), (false, false) => x₁ + y₁
    | (false, true),  (false, true)  => x₂ + y₁
    | (true,  false), (false, true)  => x₁ - x₂
    | (true,  false), (true,  false) => x₁ + y₁
    | (true,  true),  (true,  true)  => x₂ + y₁
    | _,              _              => 0

@[simp, grind =]
theorem R1Mat_apply (x₁ y₁ x₂ y₂ : R) (p q : Bool × Bool) :
    R1Mat x₁ y₁ x₂ y₂ p q = match p, q with
      | (false, false), (false, false) => x₁ + y₁
      | (false, true),  (false, true)  => x₂ + y₁
      | (true,  false), (false, true)  => x₁ - x₂
      | (true,  false), (true,  false) => x₁ + y₁
      | (true,  true),  (true,  true)  => x₂ + y₁
      | _,              _              => 0 := by rfl

/-- The refined five-vertex $R$-matrix $R^2(x_1, y_1; x_2, y_2)$ exchanging $y_1$ and $y_2$. -/
def R2Mat (_x₁ y₁ x₂ y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, false), (false, false) => x₂ + y₂
    | (false, true),  (false, true)  => x₂ + y₂
    | (false, true),  (true,  false) => y₂ - y₁
    | (true,  false), (true,  false) => x₂ + y₁
    | (true,  true),  (true,  true)  => x₂ + y₁
    | _,              _              => 0

@[simp, grind =]
theorem R2Mat_apply (x₁ y₁ x₂ y₂ : R) (p q : Bool × Bool) :
    R2Mat x₁ y₁ x₂ y₂ p q = match p, q with
      | (false, false), (false, false) => x₂ + y₂
      | (false, true),  (false, true)  => x₂ + y₂
      | (false, true),  (true,  false) => y₂ - y₁
      | (true,  false), (true,  false) => x₂ + y₁
      | (true,  true),  (true,  true)  => x₂ + y₁
      | _,              _              => 0 := by rfl

/-- The six-vertex $R$-matrix $R(x_1, y_1; x_2, y_2)$ exchanging $(x_1, y_1)$ and $(x_2, y_2)$. -/
def RMat (x₁ y₁ x₂ y₂ : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, false), (false, false) => x₁ + y₂
    | (false, true),  (false, true)  => x₂ + y₂
    | (false, true),  (true,  false) => y₂ - y₁
    | (true,  false), (false, true)  => x₁ - x₂
    | (true,  false), (true,  false) => x₁ + y₁
    | (true,  true),  (true,  true)  => x₂ + y₁
    | _,              _              => 0

@[simp, grind =]
theorem RMat_apply (x₁ y₁ x₂ y₂ : R) (p q : Bool × Bool) :
    RMat x₁ y₁ x₂ y₂ p q = match p, q with
      | (false, false), (false, false) => x₁ + y₂
      | (false, true),  (false, true)  => x₂ + y₂
      | (false, true),  (true,  false) => y₂ - y₁
      | (true,  false), (false, true)  => x₁ - x₂
      | (true,  false), (true,  false) => x₁ + y₁
      | (true,  true),  (true,  true)  => x₂ + y₁
      | _,              _              => 0 := by rfl

/-- The mixed-type $R$-matrix $\overline{R}(x, y; z, w)$ intertwining standard and dual vertices.
-/
def RBarMat (x y z w : R) : Matrix (Bool × Bool) (Bool × Bool) R :=
  Matrix.of fun p q ↦ match p, q with
    | (false, false), (false, false) => 1 - y * w
    | (false, false), (true,  true)  => z + w
    | (false, true),  (true,  false) => 1 + w * x
    | (true,  false), (false, true)  => 1 + y * z
    | (true,  true),  (false, false) => x + y
    | (true,  true),  (true,  true)  => -(1 - x * z)
    | _,              _              => 0

@[simp, grind =]
theorem RBarMat_apply (x y z w : R) (p q : Bool × Bool) :
    RBarMat x y z w p q = match p, q with
      | (false, false), (false, false) => 1 - y * w
      | (false, false), (true,  true)  => z + w
      | (false, true),  (true,  false) => 1 + w * x
      | (true,  false), (false, true)  => 1 + y * z
      | (true,  true),  (false, false) => x + y
      | (true,  true),  (true,  true)  => -(1 - x * z)
      | _,              _              => 0 := by rfl

end VertexWeights

/-! ### Multi-column row transfer operators and grid partition functions -/

section RowTransfer

variable {R : Type*} [CommRing R]

/-- A basis configuration of $m$ vertical column edges (`false` = unoccupied, `true` = occupied).
-/
abbrev ColState (m : ℕ) := Fin m → Bool

/-- General row transfer matrix for a single row of $m$ columns with site weights `wt`,
left horizontal boundary `l`, and right horizontal boundary `r`. The `(v, w)` matrix coefficient
sums over all internal horizontal edge assignments `h : Fin (m + 1) → Bool` with `h 0 = l` and
`h (Fin.last m) = r`. -/
def rowTransferOp {m : ℕ} (wt : Fin m → Bool → Bool → Bool → Bool → R) (l r : Bool) :
    Matrix (ColState m) (ColState m) R :=
  Matrix.of fun v w ↦
    ∑ h : {h : Fin (m + 1) → Bool // h 0 = l ∧ h (Fin.last m) = r},
      ∏ k : Fin m, wt k (h.1 k.castSucc) (v k) (w k) (h.1 k.succ)

theorem rowTransferOp_apply {m : ℕ} (wt : Fin m → Bool → Bool → Bool → Bool → R)
    (l r : Bool) (v w : ColState m) :
    rowTransferOp wt l r v w =
      ∑ h : {h : Fin (m + 1) → Bool // h 0 = l ∧ h (Fin.last m) = r},
        ∏ k : Fin m, wt k (h.1 k.castSucc) (v k) (w k) (h.1 k.succ) := by rfl

/-- On $m = 0$ columns, `rowTransferOp` is `1` if `l = r` and `0` otherwise. -/
@[simp]
theorem rowTransferOp_zero (wt : Fin 0 → Bool → Bool → Bool → Bool → R)
    (l r : Bool) (v w : ColState 0) :
    rowTransferOp wt l r v w = if l = r then 1 else 0 := by
  rw [rowTransferOp_apply]
  by_cases hlr : l = r
  · subst hlr
    rw [ite_eq_left rfl]
    let h₀ : {h : Fin 1 → Bool // h 0 = l ∧ h (Fin.last 0) = l} :=
      ⟨fun _ ↦ l, rfl, rfl⟩
    rw [Fintype.sum_eq_single h₀]
    · simp
    · intro h hne
      exfalso
      apply hne
      apply Subtype.ext
      funext i
      rw [Fin.eq_zero i]
      exact h.2.1
  · rw [ite_eq_right hlr]
    refine Fintype.sum_eq_zero _ fun h ↦ ?_
    exfalso
    exact hlr (h.2.1.symm.trans h.2.2)

/-- On $m = 1$ column, `rowTransferOp` evaluates the single vertex weight directly. -/
@[simp]
theorem rowTransferOp_one (wt : Fin 1 → Bool → Bool → Bool → Bool → R)
    (l r : Bool) (v w : ColState 1) :
    rowTransferOp wt l r v w = wt 0 l (v 0) (w 0) r := by
  rw [rowTransferOp_apply]
  let h₀ : {h : Fin 2 → Bool // h 0 = l ∧ h (Fin.last 1) = r} :=
    ⟨![l, r], rfl, rfl⟩
  rw [Fintype.sum_eq_single h₀]
  · simp [h₀]
  · intro h hne
    exfalso
    apply hne
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h.2.1
    · exact h.2.2

/-- Splitting an $(m + 1)$-column row transfer operator at the last column sums over the middle
horizontal edge `mid : Bool`. -/
theorem rowTransferOp_succ {m : ℕ} (wt : Fin (m + 1) → Bool → Bool → Bool → Bool → R)
    (l r : Bool) (v w : ColState (m + 1)) :
    rowTransferOp wt l r v w =
      ∑ mid : Bool,
        rowTransferOp (fun k ↦ wt k.castSucc) l mid (v ∘ Fin.castSucc) (w ∘ Fin.castSucc) *
          wt (Fin.last m) mid (v (Fin.last m)) (w (Fin.last m)) r := by
  simp only [rowTransferOp_apply, Finset.sum_mul]
  rw [← Fintype.sum_sigma']
  let e : {h : Fin (m + 2) → Bool // h 0 = l ∧ h (Fin.last (m + 1)) = r} ≃
      Σ mid : Bool, {h : Fin (m + 1) → Bool // h 0 = l ∧ h (Fin.last m) = mid} :=
    { toFun := fun h ↦ ⟨h.1 (Fin.last m).castSucc,
        ⟨fun i ↦ h.1 i.castSucc, h.2.1, rfl⟩⟩
      invFun := fun p ↦ ⟨Fin.snoc p.2.1 r,
        ⟨by simp [p.2.2.1], by simp⟩⟩
      left_inv := fun h ↦ by
        apply Subtype.ext
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [h.2.2]
        · simp
      right_inv := fun ⟨mid, ⟨h', h0, hm⟩⟩ ↦ by
        have hmid : (Fin.snoc h' r : Fin (m + 2) → Bool) (Fin.last m).castSucc = mid := by
          rw [Fin.snoc_castSucc]; exact hm
        refine Sigma.ext hmid ?_
        subst hmid
        simp only [heq_eq_eq]
        apply Subtype.ext
        funext i
        simp }
  refine Fintype.sum_equiv e _ _ fun h ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Fin.succ_last, Fin.succ_castSucc]
  rw [h.2.2]

/-- Splitting an $(m_1 + m_2)$-column row transfer operator at the boundary between the first $m_1$
columns and the last $m_2$ columns sums over the middle horizontal edge `mid : Bool`. -/
theorem rowTransferOp_add {m₁ m₂ : ℕ}
    (wt : Fin (m₁ + m₂) → Bool → Bool → Bool → Bool → R)
    (l r : Bool) (v w : ColState (m₁ + m₂)) :
    rowTransferOp wt l r v w =
      ∑ mid : Bool,
        rowTransferOp (fun k ↦ wt (Fin.castAdd m₂ k)) l mid
            (fun k ↦ v (Fin.castAdd m₂ k)) (fun k ↦ w (Fin.castAdd m₂ k)) *
          rowTransferOp (fun k ↦ wt (Fin.natAdd m₁ k)) mid r
            (fun k ↦ v (Fin.natAdd m₁ k)) (fun k ↦ w (Fin.natAdd m₁ k)) := by
  induction m₂ generalizing r with
  | zero =>
    simp only [rowTransferOp_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rfl
  | succ m₂ ih =>
    rw [rowTransferOp_succ]
    simp_rw [ih]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [rowTransferOp_succ (wt := fun k ↦ wt (Fin.natAdd m₁ k))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun mid' _ ↦ ?_
    rw [mul_assoc]
    rfl

/-- Entries of the standard monodromy matrix $M(x, y; a, b)$ indexed by left/right horizontal
boundary `(l, r) : Bool × Bool`: `(false,false) = A`, `(false,true) = B`, `(true,false) = C`,
`(true,true) = D`. -/
def opM {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) :
    Matrix (ColState m) (ColState m) R :=
  rowTransferOp (fun k ↦ vertexWeight x y (a k) (b k)) l r

theorem opM_def {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) :
    opM a b x y l r = rowTransferOp (fun k ↦ vertexWeight x y (a k) (b k)) l r := by rfl

/-- Row transfer operator $A(x, y; a, b)$ (left = 0, right = 0). -/
def opA {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  opM a b x y false false

/-- Row transfer operator $B(x, y; a, b)$ (left = 0, right = 1). -/
def opB {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  opM a b x y false true

/-- Row transfer operator $C(x, y; a, b)$ (left = 1, right = 0). -/
def opC {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  opM a b x y true false

/-- Row transfer operator $D(x, y; a, b)$ (left = 1, right = 1). -/
def opD {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  opM a b x y true true

theorem opA_def {m : ℕ} (a b : Fin m → R) (x y : R) : opA a b x y = opM a b x y false false := by
  rfl
theorem opB_def {m : ℕ} (a b : Fin m → R) (x y : R) : opB a b x y = opM a b x y false true := by
  rfl
theorem opC_def {m : ℕ} (a b : Fin m → R) (x y : R) : opC a b x y = opM a b x y true false := by
  rfl
theorem opD_def {m : ℕ} (a b : Fin m → R) (x y : R) : opD a b x y = opM a b x y true true := by
  rfl

/-- Entries of the dual monodromy matrix $\widehat{M}(x, y; a, b)$ indexed by `(l, r)`. -/
def dualOpM {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) :
    Matrix (ColState m) (ColState m) R :=
  rowTransferOp (fun k ↦ dualVertexWeight x y (a k) (b k)) l r

theorem dualOpM_def {m : ℕ} (a b : Fin m → R) (x y : R) (l r : Bool) :
    dualOpM a b x y l r = rowTransferOp (fun k ↦ dualVertexWeight x y (a k) (b k)) l r := by rfl

/-- Dual row transfer operator $\widehat{A}(x, y; a, b)$ (left = 0, right = 0). -/
def dualOpA {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  dualOpM a b x y false false

/-- Dual row transfer operator $\widehat{B}(x, y; a, b)$ (left = 0, right = 1). -/
def dualOpB {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  dualOpM a b x y false true

/-- Dual row transfer operator $\widehat{C}(x, y; a, b)$ (left = 1, right = 0). -/
def dualOpC {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  dualOpM a b x y true false

/-- Dual row transfer operator $\widehat{D}(x, y; a, b)$ (left = 1, right = 1). -/
def dualOpD {m : ℕ} (a b : Fin m → R) (x y : R) : Matrix (ColState m) (ColState m) R :=
  dualOpM a b x y true true

theorem dualOpA_def {m : ℕ} (a b : Fin m → R) (x y : R) :
    dualOpA a b x y = dualOpM a b x y false false := by rfl
theorem dualOpB_def {m : ℕ} (a b : Fin m → R) (x y : R) :
    dualOpB a b x y = dualOpM a b x y false true := by rfl
theorem dualOpC_def {m : ℕ} (a b : Fin m → R) (x y : R) :
    dualOpC a b x y = dualOpM a b x y true false := by rfl
theorem dualOpD_def {m : ℕ} (a b : Fin m → R) (x y : R) :
    dualOpD a b x y = dualOpM a b x y true true := by rfl

/-- Single-column `opM` matches the monodromy matrix $T(x, y; a, b) P$. -/
theorem opM_one_eq_vertexT_mul_swapMat (a b : Fin 1 → R) (x y : R) (l r : Bool)
    (v w : ColState 1) :
    opM a b x y l r v w = (vertexT x y (a 0) (b 0) * swapMat R) (l, v 0) (r, w 0) := by
  rw [opM_def, rowTransferOp_one, Matrix.mul_apply,
    Fintype.sum_eq_single (w 0, r)]
  · simp [vertexT_apply, swapMat_apply]
  · intro q hq
    rcases q with ⟨q1, q2⟩
    simp only [swapMat_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    split_ifs with h
    · exfalso; exact hq (Prod.ext h.1 h.2)
    · simp

/-- Single-column `dualOpM` matches $\widehat{T}(x, y; a, b) P$. -/
theorem dualOpM_one_eq_dualVertexT_mul_swapMat (a b : Fin 1 → R) (x y : R) (l r : Bool)
    (v w : ColState 1) :
    dualOpM a b x y l r v w = (dualVertexT x y (a 0) (b 0) * swapMat R) (l, v 0) (r, w 0) := by
  rw [dualOpM_def, rowTransferOp_one, Matrix.mul_apply,
    Fintype.sum_eq_single (w 0, r)]
  · simp [dualVertexT_apply, swapMat_apply]
  · intro q hq
    rcases q with ⟨q1, q2⟩
    simp only [swapMat_apply, Prod.swap_prod_mk, Prod.mk.injEq]
    split_ifs with h
    · exfalso; exact hq (Prod.ext h.1 h.2)
    · simp

/-- Combinatorial partition function of an $n \times m$ six-vertex grid with site weights `wt`,
left/right row boundary occupancies `leftB, rightB`, and top/bottom column boundary occupancies
`topB, botB`, defined as the sum over all assignments of internal horizontal and vertical edges of
the product of all $n m$ vertex weights. -/
def gridPartitionFn {n m : ℕ}
    (wt : Fin n → Fin m → Bool → Bool → Bool → Bool → R)
    (leftB rightB : Fin n → Bool) (topB botB : ColState m) : R :=
  ∑ s : {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = botB},
    ∏ i : Fin n,
      ∑ h : {h : Fin (m + 1) → Bool // h 0 = leftB i ∧ h (Fin.last m) = rightB i},
        ∏ k : Fin m, wt i k (h.1 k.castSucc) (s.1 i.castSucc k) (s.1 i.succ k) (h.1 k.succ)

theorem gridPartitionFn_def {n m : ℕ}
    (wt : Fin n → Fin m → Bool → Bool → Bool → Bool → R)
    (leftB rightB : Fin n → Bool) (topB botB : ColState m) :
    gridPartitionFn wt leftB rightB topB botB =
      ∑ s : {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = botB},
        ∏ i : Fin n, rowTransferOp (wt i) (leftB i) (rightB i)
          (s.1 i.castSucc) (s.1 i.succ) := by rfl

/-- On $n = 0$ rows, `gridPartitionFn` is `1` if `topB = botB` and `0` otherwise. -/
@[simp]
theorem gridPartitionFn_zero {m : ℕ}
    (wt : Fin 0 → Fin m → Bool → Bool → Bool → Bool → R)
    (leftB rightB : Fin 0 → Bool) (topB botB : ColState m) :
    gridPartitionFn wt leftB rightB topB botB = if topB = botB then 1 else 0 := by
  rw [gridPartitionFn_def]
  by_cases htb : topB = botB
  · subst htb
    rw [ite_eq_left rfl]
    let s₀ : {v : Fin 1 → ColState m // v 0 = topB ∧ v (Fin.last 0) = topB} :=
      ⟨fun _ ↦ topB, rfl, rfl⟩
    rw [Fintype.sum_eq_single s₀]
    · simp
    · intro s hs
      exfalso; apply hs; apply Subtype.ext; funext i
      rw [Fin.eq_zero i]; exact s.2.1
  · rw [ite_eq_right htb]
    refine Fintype.sum_eq_zero _ fun s ↦ ?_
    exfalso; exact htb (s.2.1.symm.trans s.2.2)

/-- Splitting off the last row of an $(n + 1) \times m$ grid partition function gives matrix
multiplication by the last row transfer operator. -/
theorem gridPartitionFn_succ {n m : ℕ}
    (wt : Fin (n + 1) → Fin m → Bool → Bool → Bool → Bool → R)
    (leftB rightB : Fin (n + 1) → Bool) (topB botB : ColState m) :
    gridPartitionFn wt leftB rightB topB botB =
      ∑ mid : ColState m,
        gridPartitionFn (fun i ↦ wt i.castSucc) (leftB ∘ Fin.castSucc)
          (rightB ∘ Fin.castSucc) topB mid *
        rowTransferOp (wt (Fin.last n)) (leftB (Fin.last n)) (rightB (Fin.last n)) mid botB := by
  simp only [gridPartitionFn_def, Finset.sum_mul]
  rw [← Fintype.sum_sigma']
  let e : {v : Fin (n + 2) → ColState m // v 0 = topB ∧ v (Fin.last (n + 1)) = botB} ≃
      Σ mid : ColState m,
        {v : Fin (n + 1) → ColState m // v 0 = topB ∧ v (Fin.last n) = mid} :=
    { toFun := fun s ↦ ⟨s.1 (Fin.last n).castSucc,
        ⟨fun i ↦ s.1 i.castSucc, s.2.1, rfl⟩⟩
      invFun := fun p ↦ ⟨Fin.snoc p.2.1 botB,
        ⟨by simp [p.2.2.1], by simp⟩⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [s.2.2]
        · simp
      right_inv := fun ⟨mid, ⟨s', h0, hn⟩⟩ ↦ by
        have hmid : (Fin.snoc s' botB : Fin (n + 2) → ColState m) (Fin.last n).castSucc = mid := by
          rw [Fin.snoc_castSucc]; exact hn
        refine Sigma.ext hmid ?_
        subst hmid
        simp only [heq_eq_eq]
        apply Subtype.ext; funext i; simp }
  refine Fintype.sum_equiv e _ _ fun s ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [e, Equiv.coe_fn_mk, Function.comp_apply, Fin.succ_last, Fin.succ_castSucc]
  rw [s.2.2]

/-- The combinatorial grid partition function equals the `(topB, botB)` matrix coefficient of the
ordered product of row transfer matrices. -/
theorem gridPartitionFn_eq_prod_rowTransferOp {n m : ℕ}
    (wt : Fin n → Fin m → Bool → Bool → Bool → Bool → R)
    (leftB rightB : Fin n → Bool) (topB botB : ColState m) :
    gridPartitionFn wt leftB rightB topB botB =
      (List.ofFn fun i : Fin n ↦ rowTransferOp (wt i) (leftB i) (rightB i)).prod topB botB := by
  induction n generalizing botB with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [gridPartitionFn_succ, List.ofFn_succ', List.prod_concat, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [ih]
    rfl

/-! ### Lemma `lem:vanishing` (Section 3.1): cancellation property at $y = -x$ -/

/-- **Lemma `lem:vanishing`** (Section 3.1): at $(x, y) = (t, -t)$, the matrix coefficient
$\langle v \mid A(t, -t) \mid w \rangle$ vanishes whenever $v \ne w$. -/
theorem opA_cancel_ne {m : ℕ} (a b : Fin m → R) (t : R) {v w : ColState m} (hvw : v ≠ w) :
    opA a b t (-t) v w = 0 := by
  induction m with
  | zero =>
    exact absurd (Subsingleton.elim v w) hvw
  | succ m ih =>
    rw [opA_def, opM_def, rowTransferOp_succ, Fintype.sum_bool]
    have htrue : vertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) true
        (v (Fin.last m)) (w (Fin.last m)) false = 0 := by
      cases v (Fin.last m) <;> cases w (Fin.last m) <;>
        simp [vertexWeight, ffWeights, VertexWeights.eval]
    rw [htrue, mul_zero, zero_add]
    by_cases hlast : v (Fin.last m) = w (Fin.last m)
    · have hpre : (v ∘ Fin.castSucc) ≠ (w ∘ Fin.castSucc) := by
        intro heq
        apply hvw
        funext i
        refine Fin.lastCases hlast (fun j ↦ congrFun heq j) i
      have h0 := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) hpre
      rw [opA_def, opM_def] at h0
      simp only [Function.comp_apply] at h0
      rw [h0, zero_mul]
    · have hf : vertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) false
          (v (Fin.last m)) (w (Fin.last m)) false = 0 := by
        cases hv : v (Fin.last m) <;> cases hw : w (Fin.last m) <;>
          simp_all [vertexWeight, VertexWeights.eval]
      rw [hf, mul_zero]

/-- Diagonal evaluation of $A(t, -t)$: every diagonal entry equals $\prod_k (1 - b_k t)$. -/
theorem opA_cancel_eq {m : ℕ} (a b : Fin m → R) (t : R) (v : ColState m) :
    opA a b t (-t) v v = ∏ k : Fin m, (1 - b k * t) := by
  induction m with
  | zero => simp [opA_def, opM_def]
  | succ m ih =>
    rw [opA_def, opM_def, rowTransferOp_succ, Fintype.sum_bool, Fin.prod_univ_castSucc]
    have htrue : vertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) true
        (v (Fin.last m)) (v (Fin.last m)) false = 0 := by
      cases v (Fin.last m) <;> simp [vertexWeight, VertexWeights.eval]
    have hfalse : vertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) false
        (v (Fin.last m)) (v (Fin.last m)) false = 1 - b (Fin.last m) * t := by
      cases v (Fin.last m) <;>
        simp [vertexWeight, ffWeights, VertexWeights.eval, mul_neg, sub_eq_add_neg]
    rw [htrue, mul_zero, zero_add, hfalse]
    have h0 := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (v ∘ Fin.castSucc)
    rw [opA_def, opM_def] at h0
    simp only [Function.comp_apply] at h0
    rw [h0]

/-- Dual cancellation property: $\langle v \mid \widehat{A}(t, -t) \mid w \rangle = 0$ for
$v \ne w$. -/
theorem dualOpA_cancel_ne {m : ℕ} (a b : Fin m → R) (t : R) {v w : ColState m} (hvw : v ≠ w) :
    dualOpA a b t (-t) v w = 0 := by
  induction m with
  | zero =>
    exact absurd (Subsingleton.elim v w) hvw
  | succ m ih =>
    rw [dualOpA_def, dualOpM_def, rowTransferOp_succ, Fintype.sum_bool]
    have htrue_left : ∀ (u₁ u₂ : ColState m),
        dualOpM (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) t (-t) false true u₁ u₂ = 0 := by
      clear ih hvw v w
      induction m with
      | zero => intro _ _; simp [dualOpM_def]
      | succ k ihk =>
        intro u₁ u₂
        rw [dualOpM_def, rowTransferOp_succ, Fintype.sum_bool]
        have hf : dualVertexWeight t (-t) (a (Fin.last k).castSucc) (b (Fin.last k).castSucc)
            false (u₁ (Fin.last k)) (u₂ (Fin.last k)) true = 0 := by
          cases u₁ (Fin.last k) <;> cases u₂ (Fin.last k) <;>
            simp [dualVertexWeight, dualFFWeights, ffWeights, VertexWeights.evalDual]
        have ht := ihk (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (u₁ ∘ Fin.castSucc) (u₂ ∘ Fin.castSucc)
        rw [dualOpM_def] at ht
        simp only [Function.comp_apply] at ht ⊢
        rw [hf, ht, mul_zero, zero_mul, add_zero]
    have h0 := htrue_left (v ∘ Fin.castSucc) (w ∘ Fin.castSucc)
    rw [dualOpM_def] at h0
    simp only [Function.comp_apply] at h0 ⊢
    rw [h0, zero_mul, zero_add]
    by_cases hlast : v (Fin.last m) = w (Fin.last m)
    · have hpre : (v ∘ Fin.castSucc) ≠ (w ∘ Fin.castSucc) := by
        intro heq; apply hvw; funext i
        refine Fin.lastCases hlast (fun j ↦ congrFun heq j) i
      have hp := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) hpre
      rw [dualOpA_def, dualOpM_def] at hp
      simp only [Function.comp_apply] at hp
      rw [hp, zero_mul]
    · have hf : dualVertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) false
          (v (Fin.last m)) (w (Fin.last m)) false = 0 := by
        cases hv : v (Fin.last m) <;> cases hw : w (Fin.last m) <;>
          simp_all [dualVertexWeight, VertexWeights.evalDual]
      rw [hf, mul_zero]

/-- Diagonal evaluation of $\widehat{A}(t, -t)$: every diagonal entry equals
$\prod_k (1 - a_k t)$. -/
theorem dualOpA_cancel_eq {m : ℕ} (a b : Fin m → R) (t : R) (v : ColState m) :
    dualOpA a b t (-t) v v = ∏ k : Fin m, (1 - a k * t) := by
  induction m with
  | zero => simp [dualOpA_def, dualOpM_def]
  | succ m ih =>
    rw [dualOpA_def, dualOpM_def, rowTransferOp_succ, Fintype.sum_bool, Fin.prod_univ_castSucc]
    have htrue : dualVertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) true
        (v (Fin.last m)) (v (Fin.last m)) false = 0 := by
      cases v (Fin.last m) <;>
        simp [dualVertexWeight, VertexWeights.evalDual]
    have hfalse : dualVertexWeight t (-t) (a (Fin.last m)) (b (Fin.last m)) false
        (v (Fin.last m)) (v (Fin.last m)) false = 1 - a (Fin.last m) * t := by
      cases v (Fin.last m) <;>
        simp [dualVertexWeight, dualFFWeights, ffWeights, VertexWeights.evalDual,
          mul_neg, sub_eq_add_neg]
    rw [htrue, mul_zero, zero_add, hfalse]
    have h0 := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) (v ∘ Fin.castSucc)
    rw [dualOpA_def, dualOpM_def] at h0
    simp only [Function.comp_apply] at h0
    rw [h0]

end RowTransfer

end Papers.arxiv_2301_12110
