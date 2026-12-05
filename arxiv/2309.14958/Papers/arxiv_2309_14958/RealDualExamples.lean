module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Einollahzadeh,
   "Minimum trace norm of real symmetric and Hermitian matrices with zero diagonal",
   arXiv:2309.14958 (v1), https://arxiv.org/abs/2309.14958v1. Original paper copyright (c) 2023
   Mostafa Einollahzadeh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2309_14958.Preliminaries

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Even-Order Half-Sign Construction and Off-Diagonal Block Counterexample

This module formalizes the even-order real symmetric extremal construction and off-diagonal block
analysis from Section 5, Remark 3 of Mostafa Einollahzadeh, *Minimum trace norm of real symmetric
and Hermitian matrices with zero diagonal* (`arXiv:2309.14958v1`), covering:

- **Even-order half-sign rank-two matrix**: for $n = 2m$ and $v \in \{\pm 1\}^{2m}$ with $v_i = 1$
  for $i < m$ and $v_i = -1$ for $i \ge m$, the zero-diagonal real symmetric matrix
  $B = \mathbf{1}\mathbf{1}^* - v v^*$ has off-diagonal $m \times m$ blocks equal to $2 J_m$,
  trace norm $\|B\|_1 = 4m$, entrywise $\ell^1$ norm $\|B\|_{(1)} = 4m^2$, and attains equality
  $\|B\|_{(1)} = \frac{2m}{2} \|B\|_1$.
- **Concrete $n = 4$ counterexample to the literal $I_{n/2}$ block display**: the $4 \times 4$
  real symmetric matrix $A = \begin{bmatrix} 0 & I_2 \\ I_2 & 0 \end{bmatrix}$ satisfies
  $\|A\|_{(\infty)} = 1$ and $\min_{D \in \mathcal{D}_4} \|A - D\|_\infty = 1 \neq 4 / 2$.
- **Repaired all-ones off-diagonal block lower bound and attainment**: every real symmetric
  $2m \times 2m$ matrix ($m \ge 1$) whose off-diagonal $m \times m$ blocks equal $J_m$ satisfies
  $\|A - D\|_\infty \ge m$ for all diagonal $D$, with equality attained at $D = 0$ by
  $\frac{1}{2} B = \begin{bmatrix} 0 & J_m \\ J_m & 0 \end{bmatrix}$.

## Main declarations

- `Papers.arxiv_2309_14958.halfSignVec`,
  `Papers.arxiv_2309_14958.evenHalfSignZeroDiag`,
  `Papers.arxiv_2309_14958.evenHalfSignZeroDiag_apply_eq_ite`,
  `Papers.arxiv_2309_14958.schattenNorm_one_evenHalfSignZeroDiag`,
  `Papers.arxiv_2309_14958.sum_abs_evenHalfSignZeroDiag`,
  `Papers.arxiv_2309_14958.sum_abs_evenHalfSignZeroDiag_eq_half_mul_schattenNorm_one`: even-order
  half-sign vector and rank-two zero-diagonal extremal matrix.
- `Papers.arxiv_2309_14958.antiDiagIdFour`,
  `Papers.arxiv_2309_14958.evenHalfSignZeroDiag_two_ne_two_smul_antiDiagIdFour`,
  `Papers.arxiv_2309_14958.opNorm_antiDiagIdFour`,
  `Papers.arxiv_2309_14958.isLeast_opNorm_antiDiagIdFour_sub_diagonal`,
  `Papers.arxiv_2309_14958.sInf_opNorm_antiDiagIdFour_sub_diagonal_le_one`,
  `Papers.arxiv_2309_14958.sInf_opNorm_antiDiagIdFour_sub_diagonal_ne_two`: $n = 4$
  counterexample to the literal $I_{n/2}$ off-diagonal block display.
- `Papers.arxiv_2309_14958.opNorm_sub_diagonal_ge_of_offDiagBlocks_eq_one`,
  `Papers.arxiv_2309_14958.offDiagMaxNorm_eq_one_of_offDiagBlocks_eq_one`,
  `Papers.arxiv_2309_14958.isLeast_opNorm_half_smul_evenHalfSignZeroDiag_sub_diagonal`: repaired
  all-ones off-diagonal block lower bound and attainment.

## Source correspondence

Source: Mostafa Einollahzadeh, *Minimum trace norm of real symmetric and Hermitian matrices with
zero diagonal*, `arXiv:2309.14958v1`.

- Section 5, Remark 3 (`\label{remrealdual}`, equation `\label{eqrem}`, lines 709–722):
  `Papers.arxiv_2309_14958.halfSignVec` through
  `Papers.arxiv_2309_14958.isLeast_opNorm_half_smul_evenHalfSignZeroDiag_sub_diagonal`.

## Formalization Notes

- **Section 5, Remark 3 (p. 9, lines 714–721 of `arXiv:2309.14958v1`) — statement discrepancy in
  the block form of $\mathbf{1}\mathbf{1}^* - v v^*$**: For even $n = 2m$ and $v_i = 1$ ($i \le m$),
  $v_i = -1$ ($i > m$), the text displays $B = \mathbf{1}\mathbf{1}^* - v v^*$ as
  $\begin{bmatrix} 0 & 2 I_{n/2} \\ 2 I_{n/2} & 0 \end{bmatrix}$ and states that every real
  symmetric matrix $A = \begin{bmatrix} * & I_{n/2} \\ I_{n/2} & * \end{bmatrix}$ satisfies
  $\min_{D \in \mathcal{D}_n} \|A - D\|_\infty = n / 2$. Since $1 - v_i v_j = 2$ on opposite
  halves, the off-diagonal blocks of $B$ are $2 J_{n/2}$ rather than $2 I_{n/2}$
  (`Papers.arxiv_2309_14958.evenHalfSignZeroDiag_apply_eq_ite`), and at $n = 4$ the matrix
  `Papers.arxiv_2309_14958.antiDiagIdFour` has $\min_{D \in \mathcal{D}_4} \|A - D\|_\infty =
  1 \neq 4 / 2$ (`Papers.arxiv_2309_14958.sInf_opNorm_antiDiagIdFour_sub_diagonal_ne_two`).
  Replacing $I_{n/2}$ by $J_{n/2}$ restores the lower bound $m \le \|A - D\|_\infty$
  (`Papers.arxiv_2309_14958.opNorm_sub_diagonal_ge_of_offDiagBlocks_eq_one`) and the exact
  minimum $\min_{D \in \mathcal{D}_{2m}} \|A - D\|_\infty = m$ when $|A_{ij}| \le 1$ off the
  diagonal (`Papers.arxiv_2309_14958.isLeast_opNorm_sub_diagonal_of_offDiagBlocks_eq_one`).
-/

public section

namespace Papers.arxiv_2309_14958

open Set Matrix
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace MatrixOrder

/-! ### Even-Order Half-Sign Construction and $n = 4$ Counterexample -/

section EvenHalfSign

/-- The half-sign vector on `Fin (2 * m)` taking the value `1` on the first `m` indices and `-1` on
the remaining `m` indices. -/
def halfSignVec (m : ℕ) : Fin (2 * m) → ℝ := fun i ↦ if (i : ℕ) < m then 1 else -1

/-- Definitional expansion of `halfSignVec`. -/
theorem halfSignVec_def (m : ℕ) :
    halfSignVec m = fun i : Fin (2 * m) ↦ if (i : ℕ) < m then (1 : ℝ) else -1 := (rfl)

@[simp, grind =] theorem halfSignVec_apply {m : ℕ} (i : Fin (2 * m)) :
    halfSignVec m i = if (i : ℕ) < m then 1 else -1 := (rfl)

private lemma sum_fin_two_mul_ite {α : Type*} [AddCommMonoid α] (m : ℕ) (a b : α) :
    (∑ i : Fin (2 * m), (if (i : ℕ) < m then a else b)) = m • a + m • b := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ if k < m then a else b) (2 * m),
    two_mul, Finset.sum_range_add,
    Finset.sum_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_range.mp hx),
    Finset.sum_congr rfl fun x _ ↦ ite_eq_right (by omega : ¬ m + x < m),
    Finset.sum_const, Finset.sum_const, Finset.card_range]

private lemma sum_halfSignVec (m : ℕ) : (∑ i : Fin (2 * m), halfSignVec m i) = 0 := by
  simp only [halfSignVec_apply, sum_fin_two_mul_ite, nsmul_eq_mul]; ring

private lemma halfSignVec_mul_self {m : ℕ} (i : Fin (2 * m)) :
    halfSignVec m i * halfSignVec m i = 1 := by rw [halfSignVec_apply]; split_ifs <;> norm_num

private lemma dotProduct_halfSignVec_self (m : ℕ) :
    halfSignVec m ⬝ᵥ halfSignVec m = 2 * (m : ℝ) := by
  simp only [dotProduct, halfSignVec_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]

/-- The rank-two zero-diagonal real symmetric matrix
$\mathbf{1}\mathbf{1}^* - v v^* \in M_{2m}(\mathbb{R})$ built from `halfSignVec m`. -/
def evenHalfSignZeroDiag (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  vecMulVec 1 1 - vecMulVec (halfSignVec m) (halfSignVec m)

/-- Definitional expansion of `evenHalfSignZeroDiag`. -/
theorem evenHalfSignZeroDiag_def (m : ℕ) :
    evenHalfSignZeroDiag m = vecMulVec 1 1 - vecMulVec (halfSignVec m) (halfSignVec m) := (rfl)

@[simp, grind =] theorem evenHalfSignZeroDiag_apply {m : ℕ} (i j : Fin (2 * m)) :
    evenHalfSignZeroDiag m i j = 1 - halfSignVec m i * halfSignVec m j := by
  simp [evenHalfSignZeroDiag, vecMulVec_apply]

/-- Block-entry evaluation of `evenHalfSignZeroDiag`: entries in the two $m \times m$ diagonal
blocks vanish, while entries in the two $m \times m$ off-diagonal blocks equal `2`. -/
theorem evenHalfSignZeroDiag_apply_eq_ite {m : ℕ} (i j : Fin (2 * m)) :
    evenHalfSignZeroDiag m i j = if ((i : ℕ) < m ↔ (j : ℕ) < m) then 0 else 2 := by
  rw [evenHalfSignZeroDiag_apply, halfSignVec_apply, halfSignVec_apply]
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m <;> simp [hi, hj] <;> norm_num

private lemma evenHalfSignZeroDiag_nonneg {m : ℕ} (i j : Fin (2 * m)) :
    0 ≤ evenHalfSignZeroDiag m i j := by
  rw [evenHalfSignZeroDiag_apply_eq_ite]; split_ifs <;> norm_num

/-- `evenHalfSignZeroDiag m` is symmetric for every `m : ℕ`. -/
theorem isSymm_evenHalfSignZeroDiag (m : ℕ) : (evenHalfSignZeroDiag m).IsSymm := by
  ext i j; simp [mul_comm]

@[simp] theorem diag_evenHalfSignZeroDiag (m : ℕ) : (evenHalfSignZeroDiag m).diag = 0 := by
  ext i; rw [diag_apply, evenHalfSignZeroDiag_apply_eq_ite]; simp

/-- For `1 ≤ m`, `evenHalfSignZeroDiag m` is nonzero. -/
theorem evenHalfSignZeroDiag_ne_zero {m : ℕ} (hm : 1 ≤ m) : evenHalfSignZeroDiag m ≠ 0 := by
  intro h0; have hval := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨m, by omega⟩
  rw [evenHalfSignZeroDiag_apply_eq_ite] at hval; simp [show (0 : ℕ) < m by omega] at hval

/-- The trace norm (`Matrix.schattenNorm 1`) of `evenHalfSignZeroDiag m` equals `4 * m`. -/
theorem schattenNorm_one_evenHalfSignZeroDiag (m : ℕ) :
    schattenNorm 1 (evenHalfSignZeroDiag m) = 4 * (m : ℝ) := by
  let u : Fin (2 * m) → ℝ := 1
  let v : Fin (2 * m) → ℝ := halfSignVec m
  let B₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := vecMulVec u (star u)
  let B₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := vecMulVec v (star v)
  have hdecomp : evenHalfSignZeroDiag m = B₁ - B₂ := by
    ext i j; simp [B₁, B₂, u, v, vecMulVec_apply]
  have horth : B₁ * B₂ = 0 := by
    ext i j; simp only [B₁, B₂, u, v, Matrix.mul_apply, vecMulVec_apply, star_trivial, Pi.one_apply,
      one_mul, Matrix.zero_apply]; rw [← Finset.sum_mul, sum_halfSignVec m, zero_mul]
  have hposPart : (evenHalfSignZeroDiag m)⁺ = B₁ := (CFC.posPart_negPart_unique hdecomp horth
    (posSemidef_vecMulVec_self_star u).nonneg (posSemidef_vecMulVec_self_star v).nonneg).1
  have hAh := isHermitian_iff_isSymm.mpr (isSymm_evenHalfSignZeroDiag m)
  rw [IsHermitian.schattenNorm_one_eq_two_mul_sum_re_diag_posPart hAh (diag_evenHalfSignZeroDiag m),
    hposPart]
  simp only [B₁, u, vecMulVec_apply, star_trivial, Pi.one_apply, mul_one, RCLike.re_to_real,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]; ring

private lemma sum_row_evenHalfSignZeroDiag {m : ℕ} (i : Fin (2 * m)) :
    (∑ j : Fin (2 * m), evenHalfSignZeroDiag m i j) = 2 * (m : ℝ) := by
  by_cases hi : (i : ℕ) < m
  · have hrow : ∀ j, evenHalfSignZeroDiag m i j = if (j : ℕ) < m then (0 : ℝ) else 2 := fun j ↦ by
      rw [evenHalfSignZeroDiag_apply_eq_ite]; by_cases hj : (j : ℕ) < m <;> simp [hi, hj]
    simp_rw [hrow]; rw [sum_fin_two_mul_ite]; simp only [nsmul_eq_mul]; ring
  · have hrow : ∀ j, evenHalfSignZeroDiag m i j = if (j : ℕ) < m then (2 : ℝ) else 0 := fun j ↦ by
      rw [evenHalfSignZeroDiag_apply_eq_ite]; by_cases hj : (j : ℕ) < m <;> simp [hi, hj]
    simp_rw [hrow]; rw [sum_fin_two_mul_ite]; simp only [nsmul_eq_mul]; ring

/-- The entrywise $\ell^1$ sum of `evenHalfSignZeroDiag m` equals `4 * m ^ 2`. -/
theorem sum_abs_evenHalfSignZeroDiag (m : ℕ) :
    (∑ i : Fin (2 * m), ∑ j : Fin (2 * m), |evenHalfSignZeroDiag m i j|) = 4 * (m : ℝ) ^ 2 := by
  simp_rw [fun i j ↦ abs_of_nonneg (evenHalfSignZeroDiag_nonneg (m := m) i j),
    sum_row_evenHalfSignZeroDiag]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat]; ring

/-- `evenHalfSignZeroDiag m` attains equality between its entrywise $\ell^1$ sum and half its
matrix order `(2 * m) / 2` times its trace norm. -/
theorem sum_abs_evenHalfSignZeroDiag_eq_half_mul_schattenNorm_one (m : ℕ) :
    (∑ i : Fin (2 * m), ∑ j : Fin (2 * m), |evenHalfSignZeroDiag m i j|) =
      (((2 * m : ℕ) : ℝ) / 2) * schattenNorm 1 (evenHalfSignZeroDiag m) := by
  rw [sum_abs_evenHalfSignZeroDiag m, schattenNorm_one_evenHalfSignZeroDiag m]; push_cast; ring

/-! #### Concrete $n = 4$ Disproof of the Literal $I_{n/2}$ Block Matrix -/

/-- The $4 \times 4$ real symmetric block matrix
$\begin{bmatrix} 0 & I_2 \\ I_2 & 0 \end{bmatrix}$ with off-diagonal $2 \times 2$ identity
blocks. -/
def antiDiagIdFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦ if (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ) then 1 else 0

/-- Definitional expansion of `antiDiagIdFour`. -/
theorem antiDiagIdFour_def : antiDiagIdFour = Matrix.of fun i j : Fin 4 ↦
    if (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ) then 1 else 0 := (rfl)

@[simp, grind =] theorem antiDiagIdFour_apply (i j : Fin 4) : antiDiagIdFour i j =
    if (i : ℕ) + 2 = (j : ℕ) ∨ (j : ℕ) + 2 = (i : ℕ) then 1 else 0 := (rfl)

/-- At $n = 4$ ($m = 2$), `evenHalfSignZeroDiag 2` does not equal `(2 : ℝ) • antiDiagIdFour`. -/
theorem evenHalfSignZeroDiag_two_ne_two_smul_antiDiagIdFour :
    evenHalfSignZeroDiag 2 ≠ (2 : ℝ) • antiDiagIdFour := by
  intro h; have hval := congr_fun (congr_fun h ⟨0, by omega⟩) ⟨3, by omega⟩
  rw [evenHalfSignZeroDiag_apply_eq_ite] at hval; norm_num at hval

/-- `antiDiagIdFour` is symmetric. -/
theorem isSymm_antiDiagIdFour : antiDiagIdFour.IsSymm := by ext i j; simp [or_comm]

@[simp] theorem diag_antiDiagIdFour : antiDiagIdFour.diag = 0 := by
  ext i; simp only [diag_apply, antiDiagIdFour_apply, Pi.zero_apply, ite_eq_right_iff]; omega

/-- The off-diagonal maximum norm of `antiDiagIdFour` equals `1`. -/
theorem offDiagMaxNorm_antiDiagIdFour : offDiagMaxNorm antiDiagIdFour = 1 := by
  refine le_antisymm ((offDiagMaxNorm_le_iff zero_le_one).mpr fun i j _ ↦ ?_) ?_
  · rw [antiDiagIdFour_apply]; split_ifs <;> norm_num
  · have hle := norm_le_offDiagMaxNorm_of_ne antiDiagIdFour (by decide : (0 : Fin 4) ≠ 2)
    norm_num [antiDiagIdFour_apply] at hle; exact hle

/-- `antiDiagIdFour` is involutive: `antiDiagIdFour ^ 2 = 1`. -/
theorem antiDiagIdFour_sq : antiDiagIdFour ^ 2 = 1 := by
  rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> simp

/-- The spectral norm of `antiDiagIdFour` equals `1`. -/
theorem opNorm_antiDiagIdFour : ‖antiDiagIdFour‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have hsq : ‖antiDiagIdFour‖ * ‖antiDiagIdFour‖ ≤ 1 := by
      rw [← l2_opNorm_conjTranspose_mul_self, conjTranspose_eq_transpose_of_trivial,
        isSymm_antiDiagIdFour.eq, ← sq, antiDiagIdFour_sq]; exact l2_opNorm_one_le
    nlinarith [norm_nonneg antiDiagIdFour]
  · have hle := norm_apply_le_l2_opNorm antiDiagIdFour 0 2
    norm_num [antiDiagIdFour_apply] at hle; exact hle

/-- The minimum spectral distance from `antiDiagIdFour` to the diagonal matrices is `1`. -/
theorem isLeast_opNorm_antiDiagIdFour_sub_diagonal :
    IsLeast {t : ℝ | ∃ d : Fin 4 → ℝ, t = ‖antiDiagIdFour - diagonal d‖} 1 := by
  refine ⟨⟨0, by simp [opNorm_antiDiagIdFour]⟩, fun _ ⟨d, hd⟩ ↦ hd ▸ ?_⟩
  have hle := norm_apply_le_l2_opNorm (antiDiagIdFour - diagonal d) 0 2
  rw [Matrix.sub_apply, diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 2), sub_zero] at hle
  norm_num [antiDiagIdFour_apply] at hle; exact hle

/-- The infimum of `‖antiDiagIdFour - diagonal d‖` over `d : Fin 4 → ℝ` is at most `1`. -/
theorem sInf_opNorm_antiDiagIdFour_sub_diagonal_le_one :
    sInf {t : ℝ | ∃ d : Fin 4 → ℝ, t = ‖antiDiagIdFour - diagonal d‖} ≤ 1 :=
  isLeast_opNorm_antiDiagIdFour_sub_diagonal.csInf_eq.le

/-- Disproof of the literal $I_{n/2}$ display at $n = 4$: the spectral distance from
`antiDiagIdFour` to the diagonal subspace does not equal `4 / 2`. -/
theorem sInf_opNorm_antiDiagIdFour_sub_diagonal_ne_two :
    sInf {t : ℝ | ∃ d : Fin 4 → ℝ, t = ‖antiDiagIdFour - diagonal d‖} ≠ (4 : ℝ) / 2 := by
  rw [isLeast_opNorm_antiDiagIdFour_sub_diagonal.csInf_eq]; norm_num

/-! #### Repaired All-Ones Off-Diagonal Block Lower Bound and Attainment -/

private lemma abs_trace_vecMulVec_mul_le {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℝ) {M : Matrix n n ℝ} (hM : M.IsSymm) :
    |(vecMulVec u u * M).trace| ≤ (u ⬝ᵥ u) * ‖M‖ := by
  have htr : (vecMulVec u u * M).trace = u ⬝ᵥ (M *ᵥ u) := by
    simp only [trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hM.apply i j]; ring
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 u
  have hx_sq : ‖x‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [x, Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun i _ ↦ abs_mul_abs_self (u i)
  rw [htr, ← inner_toEuclideanCLM M x x]
  exact (abs_real_inner_le_norm x _).trans ((mul_le_mul_of_nonneg_left
    ((toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x) (norm_nonneg x)).trans_eq
      (by rw [l2_opNorm_toEuclideanCLM, ← hx_sq]; ring))

/-- Repaired even-order block lower bound: for `1 ≤ m`, every real symmetric $2m \times 2m$ matrix
`A` whose off-diagonal $m \times m$ blocks are identically `1` satisfies
`(m : ℝ) ≤ ‖A - diagonal d‖` for every diagonal vector `d : Fin (2 * m) → ℝ`. -/
theorem opNorm_sub_diagonal_ge_of_offDiagBlocks_eq_one {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ} (hA : A.IsSymm)
    (hoff : ∀ i j : Fin (2 * m), ¬ ((i : ℕ) < m ↔ (j : ℕ) < m) → A i j = 1)
    (d : Fin (2 * m) → ℝ) : (m : ℝ) ≤ ‖A - diagonal d‖ := by
  set M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := A - diagonal d
  have hMs : M.IsSymm := hA.sub (isSymm_diagonal d)
  have htr_val : (evenHalfSignZeroDiag m * M).trace = 4 * (m : ℝ) ^ 2 := by
    have hentry : ∀ i j, evenHalfSignZeroDiag m i j * M j i = |evenHalfSignZeroDiag m i j| :=
        fun i j ↦ by
      rw [hMs.apply i j, abs_of_nonneg (evenHalfSignZeroDiag_nonneg i j),
        evenHalfSignZeroDiag_apply_eq_ite]
      by_cases hiff : (i : ℕ) < m ↔ (j : ℕ) < m
      · simp [hiff]
      · have hij : i ≠ j := fun heq ↦ hiff (by subst heq; rfl)
        simp [hiff, M, diagonal_apply_ne _ hij, hoff i j hiff]
    rw [trace]; simp_rw [diag_apply, Matrix.mul_apply, hentry]; exact sum_abs_evenHalfSignZeroDiag m
  have hb1 := (show (1 : Fin (2 * m) → ℝ) ⬝ᵥ 1 = 2 * (m : ℝ) by simp [dotProduct]) ▸
    abs_trace_vecMulVec_mul_le (1 : Fin (2 * m) → ℝ) hMs
  have hb2 := dotProduct_halfSignVec_self m ▸ abs_trace_vecMulVec_mul_le (halfSignVec m) hMs
  have hle_four : 4 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) * ‖M‖ := calc
    4 * (m : ℝ) ^ 2 = (evenHalfSignZeroDiag m * M).trace := htr_val.symm
    _ ≤ |(vecMulVec 1 1 * M).trace| + |(vecMulVec (halfSignVec m) (halfSignVec m) * M).trace| := by
        rw [evenHalfSignZeroDiag_def, sub_mul, trace_sub]; exact (le_abs_self _).trans (abs_sub _ _)
    _ ≤ 2 * (m : ℝ) * ‖M‖ + 2 * (m : ℝ) * ‖M‖ := add_le_add hb1 hb2
    _ = 4 * (m : ℝ) * ‖M‖ := by ring
  exact le_of_mul_le_mul_left (by simpa [sq, mul_assoc] using hle_four) (by positivity)

/-- If `1 ≤ m` and `A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ` equals `1` on the off-diagonal
$m \times m$ blocks and has off-diagonal entries bounded in magnitude by `1`, then
`offDiagMaxNorm A = 1`. -/
theorem offDiagMaxNorm_eq_one_of_offDiagBlocks_eq_one {m : ℕ} (hm : 1 ≤ m)
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ}
    (hoff : ∀ i j : Fin (2 * m), ¬ ((i : ℕ) < m ↔ (j : ℕ) < m) → A i j = 1)
    (hle : ∀ i j : Fin (2 * m), i ≠ j → |A i j| ≤ 1) : offDiagMaxNorm A = 1 := by
  refine le_antisymm ((offDiagMaxNorm_le_iff zero_le_one).mpr fun i j hij ↦
    by simpa only [Real.norm_eq_abs] using hle i j hij) ?_
  let i₀ : Fin (2 * m) := ⟨0, by omega⟩
  let j₀ : Fin (2 * m) := ⟨m, by omega⟩
  have hij : i₀ ≠ j₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, j₀] at hv; omega
  have hiff : ¬ ((i₀ : ℕ) < m ↔ (j₀ : ℕ) < m) := by simp [i₀, j₀, show (0 : ℕ) < m by omega]
  simpa [hoff i₀ j₀ hiff] using norm_le_offDiagMaxNorm_of_ne A hij

/-- Attainment of the repaired even-order block lower bound: for `1 ≤ m`, the scaled block matrix
`(1 / 2 : ℝ) • evenHalfSignZeroDiag m` ($\begin{bmatrix} 0 & J_m \\ J_m & 0 \end{bmatrix}$) has
minimum spectral distance `m` to the diagonal subspace, attained at `d = 0`. -/
theorem isLeast_opNorm_half_smul_evenHalfSignZeroDiag_sub_diagonal {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {t : ℝ | ∃ d : Fin (2 * m) → ℝ,
      t = ‖((1 / 2 : ℝ) • evenHalfSignZeroDiag m) - diagonal d‖} (m : ℝ) := by
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (1 / 2 : ℝ) • evenHalfSignZeroDiag m
  have hAs : A.IsSymm := (isSymm_evenHalfSignZeroDiag m).smul (1 / 2 : ℝ)
  have hoff : ∀ i j : Fin (2 * m), ¬ ((i : ℕ) < m ↔ (j : ℕ) < m) → A i j = 1 := fun i j hiff ↦ by
    dsimp [A]; rw [evenHalfSignZeroDiag_apply_eq_ite, ite_eq_right hiff]; norm_num
  have hlb := opNorm_sub_diagonal_ge_of_offDiagBlocks_eq_one hm hAs hoff
  refine ⟨⟨0, ?_⟩, fun _ ⟨d, hd⟩ ↦ hd ▸ hlb d⟩
  have hdiag0 : diagonal (0 : Fin (2 * m) → ℝ) = 0 := by ext i j; simp
  rw [hdiag0, sub_zero]
  refine (le_antisymm ?_ (by have h0 := hlb 0; rwa [hdiag0, sub_zero] at h0)).symm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  let B₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := vecMulVec 1 1
  let B₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := vecMulVec (halfSignVec m) (halfSignVec m)
  have hB₁_sq : B₁ * B₁ = (2 * (m : ℝ)) • B₁ := by ext i j; simp [B₁, Matrix.mul_apply]
  have hB₂_sq : B₂ * B₂ = (2 * (m : ℝ)) • B₂ := by
    ext i j; simp only [B₂, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    rw [show (∑ x, halfSignVec m i * halfSignVec m x * (halfSignVec m x * halfSignVec m j)) =
        halfSignVec m i * halfSignVec m j * ∑ x, halfSignVec m x * halfSignVec m x by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [halfSignVec_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]; ring
  have hB₁₂ : B₁ * B₂ = 0 := by
    ext i j; simp only [B₁, B₂, Matrix.mul_apply, vecMulVec_apply, Pi.one_apply, one_mul,
      Matrix.zero_apply]; rw [← Finset.sum_mul, sum_halfSignVec m, zero_mul]
  have hB₂₁ : B₂ * B₁ = 0 := by
    ext i j; simp only [B₁, B₂, Matrix.mul_apply, vecMulVec_apply, Pi.one_apply, mul_one,
      Matrix.zero_apply]; rw [← Finset.mul_sum, sum_halfSignVec m, mul_zero]
  let Q : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := (2 * (m : ℝ))⁻¹ • (B₁ + B₂)
  have hQ_symm : Q.IsSymm := by
    refine (IsSymm.add ?_ ?_).smul _ <;> (ext i j; simp [B₁, B₂, vecMulVec_apply, mul_comm])
  have hQ_sq : Qᴴ * Q = Q := by
    rw [conjTranspose_eq_transpose_of_trivial, hQ_symm.eq]; dsimp only [Q]
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, mul_add, hB₁_sq, hB₂_sq, hB₁₂, hB₂₁,
      add_zero, zero_add, ← smul_add, smul_smul, smul_smul]; congr 1; field_simp [hm_pos.ne']
  have hQ_norm : ‖Q‖ ≤ 1 := by
    have hsq : ‖Q‖ * ‖Q‖ = ‖Q‖ := by rw [← l2_opNorm_conjTranspose_mul_self, hQ_sq]
    nlinarith [norm_nonneg Q]
  have hA_sq : Aᴴ * A = ((m : ℝ) ^ 2) • Q := by
    rw [conjTranspose_eq_transpose_of_trivial, hAs.eq]; dsimp only [A, Q]
    rw [evenHalfSignZeroDiag_def]
    change ((1 / 2 : ℝ) • (B₁ - B₂)) * ((1 / 2 : ℝ) • (B₁ - B₂)) =
      ((m : ℝ) ^ 2) • ((2 * (m : ℝ))⁻¹ • (B₁ + B₂))
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub, hB₁_sq, hB₂_sq, hB₁₂, hB₂₁,
      sub_zero, zero_sub, sub_neg_eq_add, ← smul_add, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hm_pos.ne']
  have hnorm_sq : ‖A‖ ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hA_sq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_right (sq_nonneg _) hQ_norm
  nlinarith [norm_nonneg A]

end EvenHalfSign

end Papers.arxiv_2309_14958
