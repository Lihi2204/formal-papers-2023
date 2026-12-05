module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, John Urschel, "Some New
   Results on the Maximum Growth Factor in Gaussian Elimination", arXiv:2303.04892,
   https://arxiv.org/abs/2303.04892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Pivoting
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Wilkinson
public import PaperLib.NumericalAnalysis.LinearAlgebra.GaussianElimination.Conjectures
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2303_04892.CompletePivotingCert
public import Papers.arxiv_2303_04892.SmallDimCertsA
public import Papers.arxiv_2303_04892.SmallDimCertsB
public import Papers.arxiv_2303_04892.LargeCert

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete-Pivoting Extrapolation and Global Growth Factor Lower Bounds

Formalization of the complete-pivoting extrapolation theory and resulting unconditional global
growth-factor lower bounds from Alan Edelman and John Urschel, *Some New Results on the Maximum
Growth Factor in Gaussian Elimination* (`arXiv:2303.04892`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All results are proved unconditionally from first principles and kernel-verified integer LU
certificates:
* Monotonicity `cp_extrap_mono`: `g[CP_n(K)]` is non-decreasing for `K ∈ {ℝ, ℂ}` via
  pivot-normalized block-diagonal unit padding (`Matrix.geBlockDiagOne`).
* Kronecker doubling `cp_extrap_double`: `2 * g[CP_n(K)] ≤ g[CP_{2n}(K)]` via the Kronecker
  product `cpExtrapolateKronecker A = A ⊗ !![1, 1; 1, -1]`, whose exact Gaussian elimination
  pivots alternate between `geIter A k k k` and `-2 * geIter A k k k`.
* Infinite $q$-Pochhammer extrapolation `cp_extrap_qpochhammer`: any linear lower bound `C * m` on
  `m ∈ [k, 2k)` (`k ≥ 2`) extrapolates to
  `((1 / k; 1 / 2)_∞ / (1 - 1 / k)) * C * n ≤ g[CP_n(K)]` for all `n ≥ k`.
* Quantitative tail estimates `one_point_zero_eight_mul_qPochhammerInf_fourteen_gt` (`k = 14`,
  `C = 1.08`) and `one_point_zero_seven_mul_qPochhammerInf_sixteen_gt` (`k = 16`, `C = 1.07`),
  and the unconditional dimension-8 bound `eight_le_growthFactorSup_completePivotedSet_eight`.
* Global lower bounds `cp_growth` and `cp_growth_restate`: combining the kernel-verified
  small-dimension integer LU certificates (`n = 11..26` in `CompletePivotingCert`,
  `SmallDimCertsA`, `SmallDimCertsB`) with `cp_extrap_mono` and `cp_extrap_qpochhammer` at
  `k = 16, C = 1.07` yields
  `1.0045 * n ≤ g[CP_n(ℝ)]` for all `n > 10` (and hence `n < g[CP_n(ℝ)]` for all `n > 10`,
  `lt_growthFactorSup_of_ten_lt`); combining the kernel-verified `110 × 110` certificate
  `cp_lowerbound_110` (`365 < g[CP_110(ℝ)]`) with `cp_extrap_double_pow` yields
  `3.317 ≤ limsup (g[CP_n(ℝ)] / n)` (and hence `2.525 ≤ limsup`).

## Main declarations

* `Papers.arxiv_2303_04892.finMulTwoEquiv`,
  `Papers.arxiv_2303_04892.cpExtrapolateKronecker`,
  `Papers.arxiv_2303_04892.cpExtrapolateKronecker_mem_completePivotedSet`,
  `Papers.arxiv_2303_04892.growthFactor_cpExtrapolateKronecker`.
* `Papers.arxiv_2303_04892.cp_extrap_mono`,
  `Papers.arxiv_2303_04892.cp_extrap_double`,
  `Papers.arxiv_2303_04892.cp_extrap_qpochhammer`.
* `Papers.arxiv_2303_04892.one_point_zero_eight_mul_qPochhammerInf_fourteen_gt`,
  `Papers.arxiv_2303_04892.one_point_zero_seven_mul_qPochhammerInf_sixteen_gt`,
  `Papers.arxiv_2303_04892.cp_growth_linear`,
  `Papers.arxiv_2303_04892.cp_growth_frequently`,
  `Papers.arxiv_2303_04892.cp_growth_limsup`,
  `Papers.arxiv_2303_04892.cp_growth`,
  `Papers.arxiv_2303_04892.cp_growth_restate`.
* `Papers.arxiv_2303_04892.eight_le_growthFactorSup_completePivotedSet_eight`,
  `Papers.arxiv_2303_04892.lt_growthFactorSup_of_ten_lt`,
  `Papers.arxiv_2303_04892.not_cryerCompletePivotingConjecture_of_eleven_lt`.

## Source correspondence

Corresponds to `main.tex`:
* Section 5.2: `cp_extrap_mono` (part (i)), `cp_extrap_double` (part
  (ii)), and `cp_extrap_qpochhammer` (part (iii)).
* Section 1.3 and Section 5.2:
  unconditional `cp_growth` and `cp_growth_restate` (which states the weaker `2.525` asymptotic
  constant implied by `3.317`).
* Table `\label{tab:Hadamard}` (`n = 8`) and Section 1.3 (`\label{conj:cryer}` refutation for all
  `n > 10`): `eight_le_growthFactorSup_completePivotedSet_eight`, `lt_growthFactorSup_of_ten_lt`,
  and `not_cryerCompletePivotingConjecture_of_eleven_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04892

/-! ### Section 1: Kronecker Doubling Construction and Elimination Trace -/

section KroneckerDoubling

/-- Lexicographic equivalence `Fin n × Fin 2 ≃ Fin (2 * n)` sending `(i, a)` to `2 * i + a`. -/
def finMulTwoEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

/-- Definitional unfolding of `finMulTwoEquiv`. -/
theorem finMulTwoEquiv_def (n : ℕ) :
    finMulTwoEquiv n = finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2)) :=
  rfl

/-- Explicit index value of `finMulTwoEquiv n (i, a)`. -/
@[simp, grind =]
theorem finMulTwoEquiv_apply_val (n : ℕ) (i : Fin n) (a : Fin 2) :
    (finMulTwoEquiv n (i, a)).val = 2 * i.val + a.val := by
  simp [finMulTwoEquiv_def]
  omega

/-- Kronecker doubling `A ⊗ !![1, 1; 1, -1]` reindexed to `Fin (2 * n) × Fin (2 * n)` in
row-major block order `(i, a) ↦ 2 * i + a`. -/
def cpExtrapolateKronecker {n : ℕ} {K : Type*} [Ring K] (A : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) K :=
  Matrix.reindex (finMulTwoEquiv n) (finMulTwoEquiv n)
    (Matrix.kroneckerMap (· * ·) A !![(1 : K), 1; 1, -1])

/-- Definitional unfolding of `cpExtrapolateKronecker`. -/
theorem cpExtrapolateKronecker_def {n : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) :
    cpExtrapolateKronecker A =
      Matrix.reindex (finMulTwoEquiv n) (finMulTwoEquiv n)
        (Matrix.kroneckerMap (· * ·) A !![(1 : K), 1; 1, -1]) :=
  rfl

/-- Entrywise evaluation of `cpExtrapolateKronecker A` at `(x, y)`. -/
@[simp, grind =]
theorem cpExtrapolateKronecker_apply {n : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (x y : Fin (2 * n)) :
    cpExtrapolateKronecker A x y =
      A ((finMulTwoEquiv n).symm x).1 ((finMulTwoEquiv n).symm y).1 *
        !![(1 : K), 1; 1, -1] ((finMulTwoEquiv n).symm x).2 ((finMulTwoEquiv n).symm y).2 :=
  rfl

/-- Entrywise evaluation of `cpExtrapolateKronecker A` on paired coordinates. -/
theorem cpExtrapolateKronecker_apply_pair {n : ℕ} {K : Type*} [Ring K]
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) (a b : Fin 2) :
    cpExtrapolateKronecker A (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) =
      A i j * !![(1 : K), 1; 1, -1] a b := by
  simp

/-- Determinant of `cpExtrapolateKronecker A`: `det (A ⊗ H₁) = det(A)^2 * (-2)^n`. -/
theorem det_cpExtrapolateKronecker {n : ℕ} {K : Type*} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) :
    (cpExtrapolateKronecker A).det = A.det ^ 2 * (-2 : K) ^ n := by
  rw [cpExtrapolateKronecker_def, Matrix.det_reindex_self]
  have hdet := Matrix.det_kronecker A !![(1 : K), 1; 1, -1]
  simp only [Fintype.card_fin, Matrix.det_fin_two] at hdet
  have h2 : (!![(1 : K), 1; 1, -1] 0 0 * !![(1 : K), 1; 1, -1] 1 1 -
      !![(1 : K), 1; 1, -1] 0 1 * !![(1 : K), 1; 1, -1] 1 0) = (-2 : K) := by
    norm_num
  change (Matrix.kroneckerMap (· * ·) A !![(1 : K), 1; 1, -1]).det = A.det ^ 2 * (-2 : K) ^ n
  rw [hdet, h2]

private lemma fin_two_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

private lemma geStep_cpExtrapolateKronecker_even_step {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (B : Matrix (Fin (2 * n)) (Fin (2 * n)) K)
    {k : ℕ} (hk : k < n)
    (heven : ∀ (i j : Fin n) (a b : Fin 2), k ≤ i.val → k ≤ j.val →
      Matrix.geIter B (2 * k) (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) =
        Matrix.geIter A k i j * !![(1 : K), 1; 1, -1] a b)
    {i j : Fin n} {a b : Fin 2}
    (hia : 2 * k < (finMulTwoEquiv n (i, a)).val)
    (hjb : 2 * k < (finMulTwoEquiv n (j, b)).val) :
    Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) =
      Matrix.geIter A k i j * !![(1 : K), 1; 1, -1] a b -
        Matrix.geIter A k i ⟨k, hk⟩ * Matrix.geIter A k ⟨k, hk⟩ j /
          Matrix.geIter A k ⟨k, hk⟩ ⟨k, hk⟩ := by
  have hki : k ≤ i.val := by
    rw [finMulTwoEquiv_apply_val] at hia
    have ha := a.isLt
    omega
  have hkj : k ≤ j.val := by
    rw [finMulTwoEquiv_apply_val] at hjb
    have hb := b.isLt
    omega
  have hk2 : 2 * k < 2 * n := by omega
  have hk_idx : (⟨2 * k, hk2⟩ : Fin (2 * n)) = finMulTwoEquiv n (⟨k, hk⟩, 0) := by
    apply Fin.ext
    simp
  rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := hk2) _ hia hjb]
  change Matrix.geIter B (2 * k) (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) -
      Matrix.geIter B (2 * k) (finMulTwoEquiv n (i, a)) ⟨2 * k, hk2⟩ *
        Matrix.geIter B (2 * k) ⟨2 * k, hk2⟩ (finMulTwoEquiv n (j, b)) /
        Matrix.geIter B (2 * k) ⟨2 * k, hk2⟩ ⟨2 * k, hk2⟩ = _
  rw [hk_idx, heven i j a b hki hkj, heven i ⟨k, hk⟩ a 0 hki le_rfl,
    heven ⟨k, hk⟩ j 0 b le_rfl hkj, heven ⟨k, hk⟩ ⟨k, hk⟩ 0 0 le_rfl le_rfl]
  have ha0 : !![(1 : K), 1; 1, -1] a 0 = 1 := by fin_cases a <;> simp
  have h0b : !![(1 : K), 1; 1, -1] 0 b = 1 := by fin_cases b <;> simp
  have h00 : !![(1 : K), 1; 1, -1] 0 0 = 1 := by simp
  rw [ha0, h0b, h00, mul_one, mul_one, mul_one]

/-- Exact Gaussian elimination iterate of `cpExtrapolateKronecker A` at every even step `2 * k`
on active indices `i, j ≥ k`. -/
theorem geIter_cpExtrapolateKronecker_even {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) K} (hA : Matrix.HasNonzeroPivots A) :
    ∀ k : ℕ, k ≤ n → ∀ (i j : Fin n) (a b : Fin 2), k ≤ i.val → k ≤ j.val →
      Matrix.geIter (cpExtrapolateKronecker A) (2 * k) (finMulTwoEquiv n (i, a))
          (finMulTwoEquiv n (j, b)) =
        Matrix.geIter A k i j * !![(1 : K), 1; 1, -1] a b
  | 0, _, i, j, a, b, _, _ => by
      simp [Matrix.geIter_zero]
  | k + 1, hk1, i, j, a, b, hik, hjk => by
      have hk : k < n := by omega
      have hki : k < i.val := by omega
      have hkj : k < j.val := by omega
      have ih := geIter_cpExtrapolateKronecker_even hA k hk.le
      let kFin : Fin n := ⟨k, hk⟩
      let p : K := Matrix.geIter A k kFin kFin
      have hp : p ≠ 0 := hA kFin
      have hk21 : 2 * k + 1 < 2 * n := by omega
      have hk1_idx : (⟨2 * k + 1, hk21⟩ : Fin (2 * n)) = finMulTwoEquiv n (kFin, 1) := by
        apply Fin.ext
        simp [kFin]
      have hia1 : 2 * k + 1 < (finMulTwoEquiv n (i, a)).val := by
        simp only [finMulTwoEquiv_apply_val]
        omega
      have hjb1 : 2 * k + 1 < (finMulTwoEquiv n (j, b)).val := by
        simp only [finMulTwoEquiv_apply_val]
        omega
      have hia0 : 2 * k < (finMulTwoEquiv n (i, a)).val := by omega
      have hjb0 : 2 * k < (finMulTwoEquiv n (j, b)).val := by omega
      have hk_10 : 2 * k < (finMulTwoEquiv n (kFin, 1)).val := by
        simp [kFin]
      let B := cpExtrapolateKronecker A
      have h_ij := geStep_cpExtrapolateKronecker_even_step B hk ih hia0 hjb0
      have h_ik := geStep_cpExtrapolateKronecker_even_step B hk ih hia0 hk_10
      have h_kj := geStep_cpExtrapolateKronecker_even_step B hk ih hk_10 hjb0
      have h_kk := geStep_cpExtrapolateKronecker_even_step B hk ih hk_10 hk_10
      have h_piv : Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (kFin, 1))
          (finMulTwoEquiv n (kFin, 1)) = -2 * p := by
        rw [h_kk]
        change p * (-1) - p * p / p = -2 * p
        rw [mul_div_cancel_right₀ p hp]
        ring
      have h_col0 : Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (i, 0))
          (finMulTwoEquiv n (kFin, 1)) = 0 := by
        have hia0' : 2 * k < (finMulTwoEquiv n (i, 0)).val := by
          simp only [finMulTwoEquiv_apply_val]
          omega
        rw [geStep_cpExtrapolateKronecker_even_step B hk ih hia0' hk_10]
        change Matrix.geIter A k i kFin * 1 - Matrix.geIter A k i kFin * p / p = 0
        rw [mul_one, mul_div_cancel_right₀ _ hp, sub_self]
      have h_row0 : Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (kFin, 1))
          (finMulTwoEquiv n (j, 0)) = 0 := by
        have hjb0' : 2 * k < (finMulTwoEquiv n (j, 0)).val := by
          simp only [finMulTwoEquiv_apply_val]
          omega
        rw [geStep_cpExtrapolateKronecker_even_step B hk ih hk_10 hjb0']
        change Matrix.geIter A k kFin j * 1 - p * Matrix.geIter A k kFin j / p = 0
        rw [mul_one, mul_div_cancel_left₀ _ hp, sub_self]
      have h_col1 : Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (i, 1))
          (finMulTwoEquiv n (kFin, 1)) = -2 * Matrix.geIter A k i kFin := by
        have hia1' : 2 * k < (finMulTwoEquiv n (i, 1)).val := by
          simp only [finMulTwoEquiv_apply_val]
          omega
        rw [geStep_cpExtrapolateKronecker_even_step B hk ih hia1' hk_10]
        change Matrix.geIter A k i kFin * (-1) - Matrix.geIter A k i kFin * p / p = _
        rw [mul_div_cancel_right₀ _ hp]
        ring
      have h_row1 : Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (kFin, 1))
          (finMulTwoEquiv n (j, 1)) = -2 * Matrix.geIter A k kFin j := by
        have hjb1' : 2 * k < (finMulTwoEquiv n (j, 1)).val := by
          simp only [finMulTwoEquiv_apply_val]
          omega
        rw [geStep_cpExtrapolateKronecker_even_step B hk ih hk_10 hjb1']
        change Matrix.geIter A k kFin j * (-1) - p * Matrix.geIter A k kFin j / p = _
        rw [mul_div_cancel_left₀ _ hp]
        ring
      have hA_succ : Matrix.geIter A (k + 1) i j =
          Matrix.geIter A k i j - Matrix.geIter A k i kFin * Matrix.geIter A k kFin j / p := by
        rw [Matrix.geIter_succ, Matrix.geStep_apply_of_lt (hk := hk) _ hki hkj]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Matrix.geIter_succ,
        Matrix.geStep_apply_of_lt (hk := hk21) _ hia1 hjb1]
      change Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) -
          Matrix.geIter B (2 * k + 1) (finMulTwoEquiv n (i, a)) ⟨2 * k + 1, hk21⟩ *
            Matrix.geIter B (2 * k + 1) ⟨2 * k + 1, hk21⟩ (finMulTwoEquiv n (j, b)) /
            Matrix.geIter B (2 * k + 1) ⟨2 * k + 1, hk21⟩ ⟨2 * k + 1, hk21⟩ = _
      rw [hk1_idx, h_ij, h_piv, hA_succ]
      rcases fin_two_eq_zero_or_one a with rfl | rfl <;>
        rcases fin_two_eq_zero_or_one b with rfl | rfl
      · rw [h_col0, zero_mul, zero_div, sub_zero]
        simp; rfl
      · rw [h_col0, zero_mul, zero_div, sub_zero]
        simp; rfl
      · rw [h_row0, mul_zero, zero_div, sub_zero]
        simp; rfl
      · rw [h_col1, h_row1]
        have h2 : (2 : K) ≠ 0 := two_ne_zero
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change Matrix.geIter A k i j * (-1) -
              Matrix.geIter A k i kFin * Matrix.geIter A k kFin j / p -
            (-2 * Matrix.geIter A k i kFin) * (-2 * Matrix.geIter A k kFin j) / (-2 * p) =
          (Matrix.geIter A k i j -
            Matrix.geIter A k i kFin * Matrix.geIter A k kFin j / p) * (-1)
        field_simp [hp, h2]
        ring

/-- Exact Gaussian elimination iterate of `cpExtrapolateKronecker A` at odd step `2 * k + 1`
on entries strictly trailing index `2 * k`. -/
theorem geIter_cpExtrapolateKronecker_odd_apply {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) K} (hA : Matrix.HasNonzeroPivots A) {k : ℕ} (hk : k < n)
    {i j : Fin n} {a b : Fin 2}
    (hia : 2 * k < (finMulTwoEquiv n (i, a)).val)
    (hjb : 2 * k < (finMulTwoEquiv n (j, b)).val) :
    Matrix.geIter (cpExtrapolateKronecker A) (2 * k + 1)
        (finMulTwoEquiv n (i, a)) (finMulTwoEquiv n (j, b)) =
      Matrix.geIter A k i j * !![(1 : K), 1; 1, -1] a b -
        Matrix.geIter A k i ⟨k, hk⟩ * Matrix.geIter A k ⟨k, hk⟩ j /
          Matrix.geIter A k ⟨k, hk⟩ ⟨k, hk⟩ :=
  geStep_cpExtrapolateKronecker_even_step (cpExtrapolateKronecker A) hk
    (geIter_cpExtrapolateKronecker_even hA k hk.le) hia hjb

/-- Every pivot of `cpExtrapolateKronecker A` is nonzero when `HasNonzeroPivots A` (and
`CharZero K`). -/
theorem hasNonzeroPivots_cpExtrapolateKronecker {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin n) (Fin n) K} (hA : Matrix.HasNonzeroPivots A) :
    Matrix.HasNonzeroPivots (cpExtrapolateKronecker A) := by
  intro m
  obtain ⟨⟨k, c⟩, hm⟩ := (finMulTwoEquiv n).surjective m
  rw [← hm]
  rcases fin_two_eq_zero_or_one c with rfl | rfl
  · have hval : (finMulTwoEquiv n (k, 0)).val = 2 * k.val := by simp
    rw [hval, geIter_cpExtrapolateKronecker_even hA k.val k.isLt.le k k 0 0 le_rfl le_rfl]
    simpa using hA k
  · have hval : (finMulTwoEquiv n (k, 1)).val = 2 * k.val + 1 := by simp
    have hgt : 2 * k.val < (finMulTwoEquiv n (k, 1)).val := by simp
    rw [hval, geIter_cpExtrapolateKronecker_odd_apply hA k.isLt hgt hgt]
    change Matrix.geIter A k.val k k * (-1) -
        Matrix.geIter A k.val k k * Matrix.geIter A k.val k k / Matrix.geIter A k.val k k ≠ 0
    rw [mul_div_cancel_right₀ _ (hA k)]
    have heq : Matrix.geIter A k.val k k * (-1) - Matrix.geIter A k.val k k =
        (-2 : K) * Matrix.geIter A k.val k k := by ring
    rw [heq]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) (hA k)

/-- If `A ∈ completePivotedSet n Set.univ`, then `cpExtrapolateKronecker A` belongs to
`completePivotedSet (2 * n) Set.univ`. -/
theorem cpExtrapolateKronecker_mem_completePivotedSet {n : ℕ} {K : Type*} [RCLike K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ Matrix.completePivotedSet n (Set.univ : Set K)) :
    cpExtrapolateKronecker A ∈ Matrix.completePivotedSet (2 * n) (Set.univ : Set K) := by
  have hpivA : Matrix.HasNonzeroPivots A := Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA
  have hpivB : Matrix.HasNonzeroPivots (cpExtrapolateKronecker A) :=
    hasNonzeroPivots_cpExtrapolateKronecker hpivA
  refine ⟨(Matrix.isUnit_det_of_hasNonzeroPivots hpivB).ne_zero, fun _ _ ↦ Set.mem_univ _, ?_⟩
  intro m x y hmx hmy
  obtain ⟨⟨k, c⟩, rfl⟩ := (finMulTwoEquiv n).surjective m
  obtain ⟨⟨i, a⟩, rfl⟩ := (finMulTwoEquiv n).surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := (finMulTwoEquiv n).surjective y
  have hH1 : ∀ u v : Fin 2, ‖!![(1 : K), 1; 1, -1] u v‖ = 1 := fun u v ↦ by
    fin_cases u <;> fin_cases v <;> simp
  rcases fin_two_eq_zero_or_one c with rfl | rfl
  · have hval : (finMulTwoEquiv n (k, 0)).val = 2 * k.val := by simp
    have hki : k ≤ i := Fin.le_iff_val_le_val.mpr (by
      have := Fin.le_iff_val_le_val.mp hmx
      simp only [finMulTwoEquiv_apply_val] at this
      have := a.isLt
      omega)
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (by
      have := Fin.le_iff_val_le_val.mp hmy
      simp only [finMulTwoEquiv_apply_val] at this
      have := b.isLt
      omega)
    rw [hval, geIter_cpExtrapolateKronecker_even hpivA k.val k.isLt.le i j a b hki hkj,
      geIter_cpExtrapolateKronecker_even hpivA k.val k.isLt.le k k 0 0 le_rfl le_rfl,
      norm_mul, norm_mul, hH1 a b, hH1 0 0, mul_one, mul_one]
    exact hA.2.2 k i j hki hkj
  · have hval : (finMulTwoEquiv n (k, 1)).val = 2 * k.val + 1 := by simp
    have hk_pos_gt : 2 * k.val < (finMulTwoEquiv n (k, 1)).val := by simp
    have hia_gt : 2 * k.val < (finMulTwoEquiv n (i, a)).val := by
      have := Fin.le_iff_val_le_val.mp hmx
      simp only [finMulTwoEquiv_apply_val] at this ⊢
      omega
    have hjb_gt : 2 * k.val < (finMulTwoEquiv n (j, b)).val := by
      have := Fin.le_iff_val_le_val.mp hmy
      simp only [finMulTwoEquiv_apply_val] at this ⊢
      omega
    have hki : k ≤ i := Fin.le_iff_val_le_val.mpr (by
      rw [finMulTwoEquiv_apply_val] at hia_gt
      have := a.isLt
      omega)
    have hkj : k ≤ j := Fin.le_iff_val_le_val.mpr (by
      rw [finMulTwoEquiv_apply_val] at hjb_gt
      have := b.isLt
      omega)
    rw [hval, geIter_cpExtrapolateKronecker_odd_apply hpivA k.isLt hia_gt hjb_gt,
      geIter_cpExtrapolateKronecker_odd_apply hpivA k.isLt hk_pos_gt hk_pos_gt]
    let p : K := Matrix.geIter A k.val k k
    have hp_ne : p ≠ 0 := hpivA k
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp_ne
    have hrhs : ‖Matrix.geIter A k.val k k * !![(1 : K), 1; 1, -1] 1 1 -
          Matrix.geIter A k.val k k * Matrix.geIter A k.val k k / p‖ = 2 * ‖p‖ := by
      change ‖p * (-1) - p * p / p‖ = 2 * ‖p‖
      rw [mul_div_cancel_right₀ _ hp_ne, show p * (-1) - p = (-2 : K) * p by ring, norm_mul,
        norm_neg, RCLike.norm_two]
    rw [hrhs]
    rcases eq_or_lt_of_le hki with rfl | hki_lt <;> rcases eq_or_lt_of_le hkj with rfl | hkj_lt
    · rcases fin_two_eq_zero_or_one a with rfl | rfl
      · simp at hia_gt
      rcases fin_two_eq_zero_or_one b with rfl | rfl
      · simp at hjb_gt
      change ‖p * (-1) - p * p / p‖ ≤ 2 * ‖p‖
      rw [mul_div_cancel_right₀ _ hp_ne, show p * (-1) - p = (-2 : K) * p by ring, norm_mul,
        norm_neg, RCLike.norm_two]
    · rcases fin_two_eq_zero_or_one a with rfl | rfl
      · simp at hia_gt
      rcases fin_two_eq_zero_or_one b with rfl | rfl
      · change ‖Matrix.geIter A k.val k j * 1 - p * Matrix.geIter A k.val k j / p‖ ≤ 2 * ‖p‖
        rw [mul_one, mul_div_cancel_left₀ _ hp_ne, sub_self, norm_zero]
        positivity
      · change ‖Matrix.geIter A k.val k j * (-1) - p * Matrix.geIter A k.val k j / p‖ ≤ 2 * ‖p‖
        rw [mul_div_cancel_left₀ _ hp_ne,
          show Matrix.geIter A k.val k j * (-1) - Matrix.geIter A k.val k j =
            (-2 : K) * Matrix.geIter A k.val k j by ring,
          norm_mul, norm_neg, RCLike.norm_two]
        exact mul_le_mul_of_nonneg_left (hA.2.2 k k j le_rfl hkj_lt.le) zero_le_two
    · rcases fin_two_eq_zero_or_one b with rfl | rfl
      · simp at hjb_gt
      rcases fin_two_eq_zero_or_one a with rfl | rfl
      · change ‖Matrix.geIter A k.val i k * 1 - Matrix.geIter A k.val i k * p / p‖ ≤ 2 * ‖p‖
        rw [mul_one, mul_div_cancel_right₀ _ hp_ne, sub_self, norm_zero]
        positivity
      · change ‖Matrix.geIter A k.val i k * (-1) - Matrix.geIter A k.val i k * p / p‖ ≤ 2 * ‖p‖
        rw [mul_div_cancel_right₀ _ hp_ne,
          show Matrix.geIter A k.val i k * (-1) - Matrix.geIter A k.val i k =
            (-2 : K) * Matrix.geIter A k.val i k by ring,
          norm_mul, norm_neg, RCLike.norm_two]
        exact mul_le_mul_of_nonneg_left (hA.2.2 k i k hki_lt.le le_rfl) zero_le_two
    · have h1 : ‖Matrix.geIter A k.val i j * !![(1 : K), 1; 1, -1] a b‖ ≤ ‖p‖ := by
        rw [norm_mul, hH1 a b, mul_one]
        exact hA.2.2 k i j hki_lt.le hkj_lt.le
      have h2 : ‖Matrix.geIter A k.val i k * Matrix.geIter A k.val k j / p‖ ≤ ‖p‖ := by
        rw [norm_div, norm_mul, div_le_iff₀ hp_pos]
        simpa [sq] using mul_le_mul (hA.2.2 k i k hki_lt.le le_rfl)
          (hA.2.2 k k j le_rfl hkj_lt.le) (norm_nonneg _) hp_pos.le
      calc ‖Matrix.geIter A k.val i j * !![(1 : K), 1; 1, -1] a b -
              Matrix.geIter A k.val i ⟨k.val, k.isLt⟩ * Matrix.geIter A k.val ⟨k.val, k.isLt⟩ j /
                p‖
          ≤ ‖Matrix.geIter A k.val i j * !![(1 : K), 1; 1, -1] a b‖ +
              ‖Matrix.geIter A k.val i k * Matrix.geIter A k.val k j / p‖ :=
            norm_sub_le _ _
        _ ≤ ‖p‖ + ‖p‖ := add_le_add h1 h2
        _ = 2 * ‖p‖ := by ring

/-- Exact growth factor of the Kronecker doubling construction on a completely pivoted matrix:
`growthFactor (cpExtrapolateKronecker A) = 2 * growthFactor A`. -/
theorem growthFactor_cpExtrapolateKronecker {n : ℕ} {K : Type*} [RCLike K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∈ Matrix.completePivotedSet n (Set.univ : Set K)) :
    Matrix.growthFactor (cpExtrapolateKronecker A) = 2 * Matrix.growthFactor A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim _ _
    have hB0 : cpExtrapolateKronecker A = 0 := Matrix.ext fun i ↦ absurd i.isLt (by simp)
    rw [hB0, hA0, Matrix.growthFactor_zero, mul_zero]
  · have hn2 : 0 < 2 * n := by omega
    have hB : cpExtrapolateKronecker A ∈ Matrix.completePivotedSet (2 * n) (Set.univ : Set K) :=
      cpExtrapolateKronecker_mem_completePivotedSet hA
    have hpivA := Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA
    have h00 : cpExtrapolateKronecker A ⟨0, hn2⟩ ⟨0, hn2⟩ = A ⟨0, hn⟩ ⟨0, hn⟩ := by
      have hidx : (⟨0, hn2⟩ : Fin (2 * n)) = finMulTwoEquiv n (⟨0, hn⟩, 0) := by
        apply Fin.ext
        simp
      rw [hidx, cpExtrapolateKronecker_apply_pair]
      simp
    have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hne2 : Nonempty (Fin (2 * n)) := ⟨⟨0, hn2⟩⟩
    have hsup_eq :
        (⨆ m : Fin (2 * n), ‖Matrix.geIter (cpExtrapolateKronecker A) m.val m m‖) =
          2 * ⨆ k : Fin n, ‖Matrix.geIter A k.val k k‖ := by
      refine le_antisymm ?_ ?_
      · refine ciSup_le fun m ↦ ?_
        obtain ⟨⟨k, c⟩, rfl⟩ := (finMulTwoEquiv n).surjective m
        have hk_le : ‖Matrix.geIter A k.val k k‖ ≤ ⨆ r : Fin n, ‖Matrix.geIter A r.val r r‖ :=
          le_ciSup (Set.finite_range fun r : Fin n ↦ ‖Matrix.geIter A r.val r r‖).bddAbove k
        rcases fin_two_eq_zero_or_one c with rfl | rfl
        · have hval : (finMulTwoEquiv n (k, 0)).val = 2 * k.val := by simp
          rw [hval, geIter_cpExtrapolateKronecker_even hpivA k.val k.isLt.le k k 0 0 le_rfl le_rfl]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one]
          linarith [norm_nonneg (Matrix.geIter A k.val k k)]
        · have hval : (finMulTwoEquiv n (k, 1)).val = 2 * k.val + 1 := by simp
          have hgt : 2 * k.val < (finMulTwoEquiv n (k, 1)).val := by simp
          rw [hval, geIter_cpExtrapolateKronecker_odd_apply hpivA k.isLt hgt hgt]
          have hp_ne : Matrix.geIter A k.val k k ≠ 0 := hpivA k
          change ‖Matrix.geIter A k.val k k * (-1) -
              Matrix.geIter A k.val k k * Matrix.geIter A k.val k k /
                Matrix.geIter A k.val k k‖ ≤ _
          rw [mul_div_cancel_right₀ _ hp_ne,
            show Matrix.geIter A k.val k k * (-1) - Matrix.geIter A k.val k k =
              (-2 : K) * Matrix.geIter A k.val k k by ring,
            norm_mul, norm_neg, RCLike.norm_two]
          linarith
      · rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
        refine ciSup_le fun k ↦ ?_
        rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
        have hgt : 2 * k.val < (finMulTwoEquiv n (k, 1)).val := by simp
        have hval : (finMulTwoEquiv n (k, 1)).val = 2 * k.val + 1 := by simp
        have hp_ne : Matrix.geIter A k.val k k ≠ 0 := hpivA k
        have heq : 2 * ‖Matrix.geIter A k.val k k‖ =
            ‖Matrix.geIter (cpExtrapolateKronecker A) (finMulTwoEquiv n (k, 1)).val
              (finMulTwoEquiv n (k, 1)) (finMulTwoEquiv n (k, 1))‖ := by
          rw [hval, geIter_cpExtrapolateKronecker_odd_apply hpivA k.isLt hgt hgt]
          change 2 * ‖Matrix.geIter A k.val k k‖ =
            ‖Matrix.geIter A k.val k k * (-1) -
              Matrix.geIter A k.val k k * Matrix.geIter A k.val k k / Matrix.geIter A k.val k k‖
          rw [mul_div_cancel_right₀ _ hp_ne,
            show Matrix.geIter A k.val k k * (-1) - Matrix.geIter A k.val k k =
              (-2 : K) * Matrix.geIter A k.val k k by ring,
            norm_mul, norm_neg, RCLike.norm_two]
        rw [heq]
        exact le_ciSup
          (Set.finite_range fun m : Fin (2 * n) ↦
            ‖Matrix.geIter (cpExtrapolateKronecker A) m.val m m‖).bddAbove
          (finMulTwoEquiv n (k, 1))
    rw [Matrix.growthFactor_eq_sup_pivots_div hn2 hB,
      Matrix.growthFactor_eq_sup_pivots_div hn hA, h00, hsup_eq, mul_div_assoc]

end KroneckerDoubling

/-! ### Section 2: Complete-Pivoting Extrapolation Lemmas -/

section Extrapolation

private lemma bddAbove_growthFactor_completePivotedSet (n : ℕ) (K : Type*) [RCLike K] :
    BddAbove (Matrix.growthFactor '' Matrix.completePivotedSet n (Set.univ : Set K)) :=
  ⟨(2 : ℝ) ^ (n - 1), fun _ ⟨_, hA, hgf⟩ ↦
    hgf ▸ Matrix.growthFactor_le_two_pow_of_mem_partialPivotedSet
      (Matrix.completePivotedSet_subset_partialPivotedSet n Set.univ hA)⟩

/-- Monotonicity of the worst-case complete-pivoting growth factor `g[CP_n(K)]` with respect to
matrix dimension `n` over `K ∈ {ℝ, ℂ}`. -/
theorem cp_extrap_mono {K : Type*} [RCLike K] :
    Monotone (fun n : ℕ ↦
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K))) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  refine Matrix.growthFactorSup_le (Matrix.growthFactorSup_nonneg _) fun A hA ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim _ _
    subst hA0
    simpa using Matrix.growthFactorSup_nonneg
      (Matrix.completePivotedSet 1 (Set.univ : Set K))
  · have ha00 : A ⟨0, hn⟩ ⟨0, hn⟩ ≠ 0 :=
      Matrix.hasNonzeroPivots_of_mem_completePivotedSet hA ⟨0, hn⟩
    let B : Matrix (Fin n) (Fin n) K := (A ⟨0, hn⟩ ⟨0, hn⟩)⁻¹ • A
    have hB : B ∈ Matrix.completePivotedSet n (Set.univ : Set K) :=
      Matrix.smul_mem_completePivotedSet (inv_ne_zero ha00) (fun _ _ ↦ Set.mem_univ _) hA
    have hB00 : ‖B ⟨0, hn⟩ ⟨0, hn⟩‖ = 1 := by
      simp [B, ha00]
    have hBmax : Matrix.geMaxNorm B = 1 := by
      rw [Matrix.geMaxNorm_eq_norm_zero_zero hn hB, hB00]
    have hpad : Matrix.geBlockDiagOne B ∈ Matrix.completePivotedSet (n + 1) (Set.univ : Set K) :=
      Matrix.geBlockDiagOne_mem_completePivotedSet (Set.mem_univ _) (Set.mem_univ _) hB hBmax.le
    have hgf : Matrix.growthFactor (Matrix.geBlockDiagOne B) = Matrix.growthFactor A := by
      rw [Matrix.growthFactor_geBlockDiagOne hBmax.ge,
        Matrix.growthFactor_smul (inv_ne_zero ha00)]
    exact hgf ▸ Matrix.le_growthFactorSup (bddAbove_growthFactor_completePivotedSet (n + 1) K) hpad

/-- Doubling inequality `2 * g[CP_n(K)] ≤ g[CP_{2n}(K)]` for the worst-case complete-pivoting
growth factor over `K ∈ {ℝ, ℂ}`. -/
theorem cp_extrap_double {K : Type*} [RCLike K] (n : ℕ) :
    2 * Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet (2 * n) (Set.univ : Set K)) := by
  rw [← le_div_iff₀' (by norm_num : (0 : ℝ) < 2)]
  refine Matrix.growthFactorSup_le
    (div_nonneg (Matrix.growthFactorSup_nonneg _) (by norm_num)) fun A hA ↦ ?_
  rw [le_div_iff₀' (by norm_num : (0 : ℝ) < 2), ← growthFactor_cpExtrapolateKronecker hA]
  exact Matrix.le_growthFactorSup (bddAbove_growthFactor_completePivotedSet (2 * n) K)
    (cpExtrapolateKronecker_mem_completePivotedSet hA)

/-- Iterated Kronecker doubling: `2 ^ j * g[CP_m(K)] ≤ g[CP_{2^j * m}(K)]` for all `j, m : ℕ`
over `K ∈ {ℝ, ℂ}`. -/
theorem cp_extrap_double_pow {K : Type*} [RCLike K] (j m : ℕ) :
    (2 : ℝ) ^ j * Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set K)) ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet (2 ^ j * m) (Set.univ : Set K)) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ j ih =>
      rw [pow_succ', mul_assoc, show 2 ^ (j + 1) * m = 2 * (2 ^ j * m) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left ih (by norm_num)) (cp_extrap_double (2 ^ j * m))

private theorem qPochhammerInf_inv_two_bounds {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    0 < TauCeti.qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) ∧
      TauCeti.qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) =
        TauCeti.qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ∧
      TauCeti.qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ≤
        TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have ha0 : (0 : ℝ) ≤ 1 / (2 * (k : ℝ)) := by positivity
  have ha1 : 1 / (2 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1k1 : (1 / (k : ℝ)) ≠ 1 := by
    apply ne_of_lt; rw [div_lt_one hk_pos]; linarith
  have hmul : (1 / (k : ℝ)) * (1 / 2) = 1 / (2 * (k : ℝ)) := by ring
  have hqnorm : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hshift :
      TauCeti.qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ)) =
        TauCeti.qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hqnorm (1 / (k : ℝ)),
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr h1k1.symm), hmul]
  have hpos : 0 < TauCeti.qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) :=
    lt_of_lt_of_le (Real.exp_pos _)
      (NumericalAnalysis.qPochhammerInf_ge_exp_of_nonneg ha0 ha1 (by norm_num) (by norm_num))
  have hle :
      TauCeti.qPochhammerInf (1 / (2 * (k : ℝ))) (1 / 2) ≤
        TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) m := by
    refine le_of_tendsto (TauCeti.tendsto_qPochhammer hqnorm _) ?_
    refine Filter.eventually_atTop.mpr ⟨m, fun s hms ↦ ?_⟩
    induction s, hms using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih =>
        rw [TauCeti.qPochhammer_succ]
        have hqpos : 0 ≤ TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) s :=
          (TauCeti.qPochhammer_pos ha1 (by norm_num) (by norm_num) s).le
        have hfac : 1 - 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ s ≤ 1 := by
          have : 0 ≤ 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ s := by positivity
          linarith
        exact (mul_le_of_le_one_right hqpos hfac).trans ih
  exact ⟨hshift.symm ▸ hpos, hshift, hle⟩

/-- Global `q`-Pochhammer extrapolation bound: if `C * m ≤ g[CP_m(K)]` for all `m ∈ [k, 2 * k)`
with `2 ≤ k`, then `((1 / k; 1 / 2)_∞ / (1 - 1 / k)) * C * n ≤ g[CP_n(K)]` for all `n ≥ k`. -/
theorem cp_extrap_qpochhammer {K : Type*} [RCLike K] {k : ℕ} (hk : 2 ≤ k) {C : ℝ}
    (hbase : ∀ m, k ≤ m → m < 2 * k →
      C * m ≤ Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set K))) :
    ∀ n : ℕ, k ≤ n →
      (TauCeti.qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ))) * C * n ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) := by
  rcases le_total 0 C with hC | hC
  · have h_ind : ∀ j n : ℕ, k ≤ n → n < 2 ^ (j + 1) * k →
        TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j * C * n ≤
          Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) := by
      intro j
      induction j with
      | zero =>
          intro n hkn hnk
          simp only [TauCeti.qPochhammer_zero, one_mul] at hnk ⊢
          exact hbase n hkn hnk
      | succ j ih =>
          intro n hkn hnk
          rcases lt_or_ge n (2 ^ (j + 1) * k) with hlt | hge
          · have hq_nonneg : 0 ≤ TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j :=
              (TauCeti.qPochhammer_pos (by
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
                rw [div_lt_one (by linarith)]
                linarith) (by norm_num) (by norm_num) j).le
            have hfac_le : 1 - 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ j ≤ 1 := by
              have : 0 ≤ 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ j := by positivity
              linarith
            have hq_le : TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) (j + 1) ≤
                TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j := by
              rw [TauCeti.qPochhammer_succ]
              exact mul_le_of_le_one_right hq_nonneg hfac_le
            exact le_trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hq_le hC) (Nat.cast_nonneg n)) (ih n hkn hlt)
          · let m : ℕ := n / 2
            have hm_ge : k ≤ m := by
              have hpow : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              have : 2 * k ≤ 2 ^ (j + 1) * k := by
                rw [pow_succ', mul_assoc]
                exact Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left k hpow)
              omega
            have hm_lt : m < 2 ^ (j + 1) * k := by
              rw [pow_succ', mul_assoc] at hnk
              omega
            have hm2_le : 2 * m ≤ n := Nat.mul_div_le n 2
            have hq_nonneg : 0 ≤ TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j :=
              (TauCeti.qPochhammer_pos (by
                have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
                rw [div_lt_one (by linarith)]
                linarith) (by norm_num) (by norm_num) j).le
            let M : ℝ := ((2 ^ (j + 1) * k : ℕ) : ℝ)
            have hM_pos : 0 < M := by
              dsimp [M]
              positivity
            have hfac_eq : 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ j = 1 / M := by
              dsimp [M]
              rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ']
              simp only [one_div, inv_pow, mul_inv]
              ring
            have hlin_le : (1 - 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ j) * (n : ℝ) ≤ 2 * (m : ℝ) := by
              rw [hfac_eq]
              rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · have hm_eq : m = t := by omega
                have hle1 : 1 - 1 / M ≤ 1 := by
                  have : 0 ≤ 1 / M := by positivity
                  linarith
                calc (1 - 1 / M) * ((t + t : ℕ) : ℝ)
                    ≤ 1 * ((t + t : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
                  _ = 2 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
              · have hm_eq : m = t := by omega
                have hMn : M ≤ ((2 * t + 1 : ℕ) : ℝ) := by
                  dsimp [M]
                  exact_mod_cast hge
                have hdiv_ge : 1 ≤ ((2 * t + 1 : ℕ) : ℝ) / M := (one_le_div hM_pos).mpr hMn
                calc (1 - 1 / M) * ((2 * t + 1 : ℕ) : ℝ)
                    = ((2 * t + 1 : ℕ) : ℝ) - ((2 * t + 1 : ℕ) : ℝ) / M := by ring
                  _ ≤ ((2 * t + 1 : ℕ) : ℝ) - 1 := by linarith
                  _ = 2 * (m : ℝ) := by rw [hm_eq]; push_cast; ring
            calc TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) (j + 1) * C * n
                = (TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j * C) *
                    ((1 - 1 / (2 * (k : ℝ)) * (1 / 2 : ℝ) ^ j) * (n : ℝ)) := by
                  rw [TauCeti.qPochhammer_succ]
                  ring
              _ ≤ (TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j * C) * (2 * (m : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlin_le (mul_nonneg hq_nonneg hC)
              _ = 2 * (TauCeti.qPochhammer (1 / (2 * (k : ℝ))) (1 / 2) j * C * m) := by ring
              _ ≤ 2 * Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set K)) :=
                  mul_le_mul_of_nonneg_left (ih m hm_ge hm_lt) (by norm_num)
              _ ≤ Matrix.growthFactorSup
                    (Matrix.completePivotedSet (2 * m) (Set.univ : Set K)) := cp_extrap_double m
              _ ≤ Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set K)) :=
                  cp_extrap_mono hm2_le
    intro n hkn
    have hn_lt : n < 2 ^ (n + 1) * k := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      have h3 : 2 ^ (n + 1) ≤ 2 ^ (n + 1) * k := Nat.le_mul_of_pos_right _ (by omega)
      omega
    obtain ⟨_, hshift, hinf_le⟩ := qPochhammerInf_inv_two_bounds hk n
    rw [hshift]
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinf_le hC)
      (Nat.cast_nonneg n)) (h_ind n n hkn hn_lt)
  · intro n _
    obtain ⟨hpos, _⟩ := qPochhammerInf_inv_two_bounds hk 0
    have hnonpos : (TauCeti.qPochhammerInf (1 / (k : ℝ)) (1 / 2) / (1 - 1 / (k : ℝ))) * C * n ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hpos.le hC)
        (Nat.cast_nonneg n)
    exact le_trans hnonpos (Matrix.growthFactorSup_nonneg _)

end Extrapolation

/-! ### Section 3: Quantitative Lower Bounds and Unconditional Global Growth Theorems -/

section GrowthTheorems

/-- Quantitative tail estimate at `k = 14`:
`1.0045 < 1.08 * ((1 / 14; 1 / 2)_∞ / (1 - 1 / 14))`. -/
theorem one_point_zero_eight_mul_qPochhammerInf_fourteen_gt :
    (1.0045 : ℝ) <
      1.08 * (TauCeti.qPochhammerInf (1 / 14 : ℝ) (1 / 2) / (1 - 1 / 14 : ℝ)) := by
  obtain ⟨_, hshift, _⟩ := qPochhammerInf_inv_two_bounds (k := 14) (by decide) 0
  have h14 : (1 / (2 * ((14 : ℕ) : ℝ))) = (1 / 28 : ℝ) := by norm_num
  have hshift' : TauCeti.qPochhammerInf (1 / 14 : ℝ) (1 / 2) / (1 - 1 / 14 : ℝ) =
      TauCeti.qPochhammerInf (1 / 28 : ℝ) (1 / 2) := by
    rw [h14] at hshift
    norm_num at hshift ⊢
    exact hshift
  rw [hshift', TauCeti.qPochhammerInf_eq_qPochhammer_mul (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    (1 / 28 : ℝ) 3]
  have hfin : TauCeti.qPochhammer (1 / 28 : ℝ) (1 / 2) 3 =
      (27 / 28 : ℝ) * (55 / 56 : ℝ) * (111 / 112 : ℝ) := by
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    norm_num
  have hrem_arg : (1 / 28 : ℝ) * (1 / 2 : ℝ) ^ 3 = 1 / 224 := by norm_num
  have hexp_ge : (221 / 223 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 224 : ℝ) (1 / 2) := by
    have hexp := NumericalAnalysis.qPochhammerInf_ge_exp_of_nonneg (a := (1 / 224 : ℝ))
      (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hadd := Real.add_one_le_exp (-2 / 223 : ℝ)
    have hexp_eq : -(1 / 224 : ℝ) / ((1 - 1 / 224 : ℝ) * (1 - 1 / 2 : ℝ)) = -2 / 223 := by
      norm_num
    rw [hexp_eq] at hexp
    linarith
  rw [hfin, hrem_arg]
  have hprod_ge : 1.08 * ((27 / 28 : ℝ) * (55 / 56 : ℝ) * (111 / 112 : ℝ) * (221 / 223 : ℝ)) ≤
      1.08 * ((27 / 28 : ℝ) * (55 / 56 : ℝ) * (111 / 112 : ℝ) *
        TauCeti.qPochhammerInf (1 / 224 : ℝ) (1 / 2)) := by
    gcongr
  linarith

/-- Quantitative tail estimate at `k = 16`:
`1.0045 < 1.07 * ((1 / 16; 1 / 2)_∞ / (1 - 1 / 16))`. -/
theorem one_point_zero_seven_mul_qPochhammerInf_sixteen_gt :
    (1.0045 : ℝ) <
      1.07 * (TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) / (1 - 1 / 16 : ℝ)) := by
  obtain ⟨_, hshift, _⟩ := qPochhammerInf_inv_two_bounds (k := 16) (by decide) 0
  have h16 : (1 / (2 * ((16 : ℕ) : ℝ))) = (1 / 32 : ℝ) := by norm_num
  have hshift' : TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) / (1 - 1 / 16 : ℝ) =
      TauCeti.qPochhammerInf (1 / 32 : ℝ) (1 / 2) := by
    rw [h16] at hshift
    norm_num at hshift ⊢
    exact hshift
  rw [hshift', TauCeti.qPochhammerInf_eq_qPochhammer_mul (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    (1 / 32 : ℝ) 5]
  have hfin : TauCeti.qPochhammer (1 / 32 : ℝ) (1 / 2) 5 =
      (31 / 32 : ℝ) * (63 / 64 : ℝ) * (127 / 128 : ℝ) * (255 / 256 : ℝ) * (511 / 512 : ℝ) := by
    rw [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have hrem_arg : (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ 5 = 1 / 1024 := by norm_num
  have hexp_ge : (1021 / 1023 : ℝ) ≤ TauCeti.qPochhammerInf (1 / 1024 : ℝ) (1 / 2) := by
    have hexp := NumericalAnalysis.qPochhammerInf_ge_exp_of_nonneg (a := (1 / 1024 : ℝ))
      (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hadd := Real.add_one_le_exp (-2 / 1023 : ℝ)
    have hexp_eq : -(1 / 1024 : ℝ) / ((1 - 1 / 1024 : ℝ) * (1 - 1 / 2 : ℝ)) = -2 / 1023 := by
      norm_num
    rw [hexp_eq] at hexp
    linarith
  rw [hfin, hrem_arg]
  have hprod_ge :
      1.07 * ((31 / 32 : ℝ) * (63 / 64 : ℝ) * (127 / 128 : ℝ) * (255 / 256 : ℝ) *
        (511 / 512 : ℝ) * (1021 / 1023 : ℝ)) ≤
      1.07 * ((31 / 32 : ℝ) * (63 / 64 : ℝ) * (127 / 128 : ℝ) * (255 / 256 : ℝ) *
        (511 / 512 : ℝ) * TauCeti.qPochhammerInf (1 / 1024 : ℝ) (1 / 2)) := by
    gcongr
  linarith

private lemma cp_growth_base_16_31 :
    ∀ m : ℕ, 16 ≤ m → m < 2 * 16 →
      (1.07 : ℝ) * m ≤ Matrix.growthFactorSup (Matrix.completePivotedSet m (Set.univ : Set ℝ)) := by
  intro m hm1 hm2
  have hstep : ∀ {a b : ℕ} {c : ℝ}, a ≤ b →
      c < Matrix.growthFactorSup (Matrix.completePivotedSet a (Set.univ : Set ℝ)) →
      (1.07 : ℝ) * b ≤ c →
      (1.07 : ℝ) * b ≤ Matrix.growthFactorSup (Matrix.completePivotedSet b (Set.univ : Set ℝ)) :=
    fun hab hlt hle ↦ le_trans hle (le_trans hlt.le (cp_extrap_mono hab))
  interval_cases m
  · exact hstep (by decide) cp_lowerbound_16 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_17 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_18 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_18 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_20 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_20 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_20 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_23 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_23 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_23 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)
  · exact hstep (by decide) cp_lowerbound_26 (by norm_num)

/-- Unconditional linear lower bound `1.0045 * n ≤ g[CP_n(ℝ)]` for all `n > 10`, proved under
standard Lean axioms from the kernel-verified small-dimension certificates (`n = 11..26`) and
`q`-Pochhammer extrapolation at `k = 16, C = 1.07`. -/
theorem cp_growth_linear :
    ∀ n : ℕ, 10 < n →
      (1.0045 : ℝ) * n ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  intro n hn
  rcases lt_or_ge n 16 with hn16 | hn16
  · interval_cases n
    · linarith [cp_lowerbound_11]
    · linarith [cp_lowerbound_12]
    · linarith [cp_lowerbound_13]
    · linarith [cp_lowerbound_14]
    · linarith [cp_lowerbound_15]
  · have hq := cp_extrap_qpochhammer (K := ℝ) (k := 16) (by decide) cp_growth_base_16_31 n hn16
    have hgt := one_point_zero_seven_mul_qPochhammerInf_sixteen_gt
    have hmul : (1.0045 : ℝ) * n ≤
        (TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) / (1 - 1 / 16 : ℝ)) * (1.07 : ℝ) * n := by
      have hle : (1.0045 : ℝ) ≤
          (TauCeti.qPochhammerInf (1 / 16 : ℝ) (1 / 2) / (1 - 1 / 16 : ℝ)) * (1.07 : ℝ) := by
        linarith
      exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n)
    simpa using le_trans hmul hq

/-- Unconditional co-final lower bound `3.317 ≤ g[CP_n(ℝ)] / n` for arbitrarily large `n`, proved
by iterated Kronecker doubling of the kernel-verified `110 × 110` certificate (`365 < g[CP_110]`).
-/
theorem cp_growth_frequently :
    ∀ N : ℕ, ∃ n ≥ N,
      (3.317 : ℝ) ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) / n := by
  intro N
  let n : ℕ := 2 ^ N * 110
  have hnN : N ≤ n := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 2 ^ N * 110 := Nat.le_mul_of_pos_right _ (by decide)
    omega
  have hn_pos : (0 : ℝ) < n := by
    dsimp [n]
    positivity
  have hpow : (2 : ℝ) ^ N * 365 ≤
      Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) :=
    le_trans (mul_le_mul_of_nonneg_left cp_lowerbound_110.le (by positivity))
      (cp_extrap_double_pow (K := ℝ) N 110)
  refine ⟨n, hnN, (le_div_iff₀ hn_pos).mpr ?_⟩
  have hn_eq : (n : ℝ) = (2 : ℝ) ^ N * 110 := by
    dsimp [n]
    push_cast
    ring
  have h2pow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ N := by positivity
  calc (3.317 : ℝ) * n = (2 : ℝ) ^ N * (3.317 * 110) := by rw [hn_eq]; ring
    _ ≤ (2 : ℝ) ^ N * 365 := mul_le_mul_of_nonneg_left (by norm_num) h2pow_pos
    _ ≤ Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := hpow

/-- Unconditional extended-real limit superior bound `3.317 ≤ limsup_n (g[CP_n(ℝ)] / n)`. -/
theorem cp_growth_limsup :
    ((3.317 : ℝ) : EReal) ≤
      Filter.limsup (fun n : ℕ ↦
        ((Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) / (n : ℝ) : ℝ) :
          EReal)) Filter.atTop := by
  refine Filter.le_limsup_of_frequently_le ?_
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, hn_le⟩ := cp_growth_frequently N
  exact ⟨n, hnN, EReal.coe_le_coe_iff.mpr hn_le⟩

/-- Theorem 1.2: unconditional global complete-pivoting growth lower
bounds `1.0045 * n ≤ g[CP_n(ℝ)]` for all `n > 10` and `3.317 ≤ limsup_n (g[CP_n(ℝ)] / n)`, proved
under standard Lean axioms. -/
theorem cp_growth :
    (∀ n : ℕ, 10 < n →
      (1.0045 : ℝ) * n ≤ Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ))) ∧
      ((3.317 : ℝ) : EReal) ≤
        Filter.limsup (fun n : ℕ ↦
          ((Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) / (n : ℝ) :
            ℝ) : EReal)) Filter.atTop :=
  ⟨cp_growth_linear, cp_growth_limsup⟩

/-- Theorem 5.2: unconditional restatement of the global
complete-pivoting growth bounds with the asymptotic bound `2.525 ≤ limsup_n (g[CP_n(ℝ)] / n)`,
proved under standard Lean axioms. -/
theorem cp_growth_restate :
    (∀ n : ℕ, 10 < n →
      (1.0045 : ℝ) * n ≤ Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ))) ∧
      ((2.525 : ℝ) : EReal) ≤
        Filter.limsup (fun n : ℕ ↦
          ((Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) / (n : ℝ) :
            ℝ) : EReal)) Filter.atTop :=
  ⟨cp_growth.1, le_trans (EReal.coe_le_coe_iff.mpr (by norm_num)) cp_growth.2⟩

end GrowthTheorems

/-! ### Section 4: Dimension-8 Witness and Unconditional Refutation of Cryer's Bound -/

section WitnessesAndCryer

/-- The Kronecker doubling of the `4 × 4` Sylvester Hadamard matrix belongs to
`completePivotedSet 8 Set.univ`. -/
theorem cpExtrapolateKronecker_sylvesterHadamardFour_mem :
    cpExtrapolateKronecker Matrix.sylvesterHadamardFour ∈
      Matrix.completePivotedSet 8 (Set.univ : Set ℝ) :=
  cpExtrapolateKronecker_mem_completePivotedSet Matrix.sylvesterHadamardFour_mem_completePivotedSet

/-- Exact growth factor `8` of `cpExtrapolateKronecker Matrix.sylvesterHadamardFour`. -/
theorem growthFactor_cpExtrapolateKronecker_sylvesterHadamardFour :
    Matrix.growthFactor (cpExtrapolateKronecker Matrix.sylvesterHadamardFour) = 8 := by
  rw [growthFactor_cpExtrapolateKronecker Matrix.sylvesterHadamardFour_mem_completePivotedSet,
    Matrix.growthFactor_sylvesterHadamardFour]
  norm_num

/-- Unconditional dimension-8 complete-pivoting lower bound: `8 ≤ g[CP_8(ℝ)]`. -/
theorem eight_le_growthFactorSup_completePivotedSet_eight :
    (8 : ℝ) ≤ Matrix.growthFactorSup (Matrix.completePivotedSet 8 (Set.univ : Set ℝ)) := by
  have h4 := cp_extrap_double (K := ℝ) 4
  have h8 : (8 : ℝ) ≤ 2 * Matrix.growthFactorSup (Matrix.completePivotedSet 4 (Set.univ : Set ℝ)) :=
    by linarith [Matrix.four_le_growthFactorSup_completePivotedSet_four]
  exact le_trans h8 (by simpa using h4)

/-- Unconditional strict Cryer violation `n < g[CP_n(ℝ)]` for every `n > 10`. -/
theorem lt_growthFactorSup_of_ten_lt :
    ∀ n : ℕ, 10 < n →
      (n : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  intro n hn
  have hlin := cp_growth_linear n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlt : (n : ℝ) < (1.0045 : ℝ) * n := by linarith
  exact lt_of_lt_of_le hlt hlin

/-- Refutation of Cryer's complete-pivoting conjecture from `11 < g[CP_11(ℝ)]`. -/
theorem not_cryerCompletePivotingConjecture_of_eleven_lt
    (h11 : (11 : ℝ) < Matrix.growthFactorSup (Matrix.completePivotedSet 11 (Set.univ : Set ℝ))) :
    ¬ Matrix.CryerCompletePivotingConjecture := by
  intro hcryer
  have hle := hcryer 11 (by decide)
  norm_num at hle
  linarith

/-- Cryer's complete-pivoting conjecture: `g[CP_n(ℝ)] ≤ n` for all
`n ≥ 1`. -/
public abbrev cryerCompletePivotingConjecture : Prop :=
  Matrix.CryerCompletePivotingConjecture

/-- Threshold complete-pivoting conjecture: `g[CP_n(ℝ)] > n` if and
only if `n > 10`. -/
public abbrev completePivotingThresholdConjecture : Prop :=
  Matrix.CompletePivotingThresholdConjecture

/-- Superlinear complete-pivoting growth conjecture:
`g[CP_n(ℝ)] / n → ∞` as `n → ∞`. -/
public abbrev completePivotingSuperlinearConjecture : Prop :=
  Matrix.CompletePivotingSuperlinearConjecture

/-- Unconditional non-vacuity witness for `cp_extrap_qpochhammer` at `k = 2` and `C = 3 / 4` over
`ℝ`. -/
theorem cp_extrap_qpochhammer_witness :
    ∀ n : ℕ, 2 ≤ n →
      (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) / (1 - 1 / 2 : ℝ)) * (3 / 4 : ℝ) * n ≤
        Matrix.growthFactorSup (Matrix.completePivotedSet n (Set.univ : Set ℝ)) := by
  refine cp_extrap_qpochhammer (K := ℝ) (k := 2) le_rfl (C := 3 / 4) fun m hm2 hm4 ↦ ?_
  interval_cases m
  · rw [Matrix.growthFactorSup_completePivotedSet_two]
    norm_num
  · have h3 := Matrix.nine_div_four_le_growthFactorSup_completePivotedSet_three
    linarith

end WitnessesAndCryer

end Papers.arxiv_2303_04892
