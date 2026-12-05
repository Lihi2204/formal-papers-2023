module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wu, Guangwu Xu, "Qin's Algorithm,
   Continued Fractions and 2-dimensional Lattices", arXiv:2310.09103,
   https://arxiv.org/abs/2310.09103v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.ContinuedFractions.Computation.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Papers.arxiv_2310_09103.AlgorithmEuclidean

import Mathlib.Algebra.ContinuedFractions.Computation.CorrectnessTerminating
import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continued Fractions via Qin's Algorithm

Formalization of Section 3 of Han Wu and Guangwu Xu,
*Qin's Algorithm, Continued Fractions and 2-dimensional Lattices* (`arXiv:2310.09103v3`), together
with the exact bridge to Mathlib's regular continued fraction `GenContFract.of ((a : ℝ) / m)` and
`Real.convergent ((a : ℝ) / m)`. All results hold under standard Lean axioms.

## Main declarations

- **Convergents and extended quotients**: `qinExtQuot`, `qinConvNum`, `qinConvDen`,
  `qinConvergent`, `qinConvMatrix`, `one_le_qinConvDen`, `qinConvDen_lt_succ`,
  `qinConvDen_zero_lt_one_iff`, `qinConvDen_lt_add_two`.
- **Matrix factorization of s-states (Theorem 3.1)**: `qinSState_eq_convMatrix_mul_init`,
  `qinSState_eq_int_errorMatrix`, `qinSState_eq_rat_errorMatrix`, `qinState_row_eq_conv`,
  `qinConvDen_final_eq_qinInverse`, `qinConv_final`.
- **Product and determinant identities (Remark 1)**: `qinStepProd`, `qinConvMatrix_eq_stepProd`,
  `det_qinConvMatrix`, `qinConv_det_identity`, `qinConv_coprime`.
- **Alternating bounds and Diophantine approximations (Remark 2)**:
  `qinConvergent_lt_lambda_lt_of_odd`, `qinConvergent_even_lt_next`, `qinConvergent_odd_lt_prev`,
  `qinConvergent_even_strictMono`, `qinConvergent_odd_strictAnti`,
  `qinConvergent_abs_err_add_eq`, `qinConvergent_inv_mul_le_inv_sq`,
  `qinConvergent_inv_mul_lt_inv_sq`, `not_inv_mul_lt_inv_sq_two_three`,
  `qinConvergent_abs_err_lt_inv_sq`, `qinConvergent_inv_mul_le_half_inv_sq_add`,
  `qinConvergent_inv_mul_lt_half_inv_sq_add`, `not_inv_mul_lt_half_inv_sq_add_two_three`,
  `qinConvergent_abs_err_lt_half_inv_sq_or`.
- **Extended convergents and Remark 3**: `qinExtConvNum`, `qinExtConvDen`, `qinExtConvergent`,
  `qinExtConvNum_of_le`, `qinExtConvDen_of_le`, `qinExtConvergent_of_le`, `qinExtConvNum_final`,
  `qinExtConvDen_final`, `qinExtConvergent_final`, `qinConv_remark3`, `qinGCF`,
  `qinGCF_terminatedAt_succ`, `qinGCF_not_terminatedAt_of_le`,
  `qinGCF_convs_eq_qinExtConvergent`, `qinGCF_convs_final`.
- **Canonical continued-fraction bridge**: `intFractPair_stream_rat_eq_euclidPair`,
  `intFractPair_stream_rat_euclidSteps_succ`, `intFractPair_stream_rat_euclidSteps_add_two`,
  `realConvergent_eq_qinConvergent_of_le`, `realConvergent_eq_qinConv_of_le`,
  `realConvergent_terminatedAt_euclidSteps_succ`, `qinConv_odd_final_eq_sub`.

## Source correspondence

From `QinAlgoirthmAndConsequences.tex` (`arXiv:2310.09103v3`),
Section 3:
- **Continued fraction quotients and convergents**: `qinExtQuot`, `qinConvNum`, `qinConvDen`,
  `qinConvergent`, `qinConvMatrix`, `qinExtConvNum`, `qinExtConvDen`, `qinExtConvergent`,
  `qinGCF`.
- **Theorem 3.1**:
  `qinSState_eq_convMatrix_mul_init`, `qinSState_eq_int_errorMatrix`,
  `qinSState_eq_rat_errorMatrix`.
- **Remark 1**: `qinStepProd`,
  `qinConvMatrix_eq_stepProd`, `det_qinConvMatrix`, `qinConv_det_identity`.
- **Remark 2**: `qinConvergent_lt_lambda_lt_of_odd`, `qinConvergent_even_lt_next`,
  `qinConvergent_odd_lt_prev`, `qinConvergent_even_strictMono`, `qinConvergent_odd_strictAnti`,
  `qinConvergent_abs_err_add_eq`, `qinConvergent_inv_mul_le_inv_sq`,
  `qinConvergent_inv_mul_lt_inv_sq`, `not_inv_mul_lt_inv_sq_two_three`,
  `qinConvergent_abs_err_lt_inv_sq`, `qinConvergent_inv_mul_le_half_inv_sq_add`,
  `qinConvergent_inv_mul_lt_half_inv_sq_add`, `not_inv_mul_lt_half_inv_sq_add_two_three`,
  `qinConvergent_abs_err_lt_half_inv_sq_or`.
- **Remark 3**: `qinExtConvNum_final`, `qinExtConvDen_final`, `qinExtConvergent_final`,
  `qinConv_remark3`, `qinGCF_terminatedAt_succ`, `qinGCF_not_terminatedAt_of_le`,
  `qinGCF_convs_eq_qinExtConvergent`, `qinGCF_convs_final`.

## Formalization notes

In Remark 2 (item 2) of `QinAlgoirthmAndConsequences.tex`, two intermediate strict inequalities
fail at `a = 2, m = 3, k = 1`, where `β_0 = β_1 = 1` gives equality:
- `1 / (β_{k-1} β_k) < 1 / β_{k-1}^2` (lines 875–877; counterexample
  `not_inv_mul_lt_inv_sq_two_three`, non-strict `qinConvergent_inv_mul_le_inv_sq`, sharp strict
  condition `2 ≤ k ∨ 2 * a < m` in `qinConvergent_inv_mul_lt_inv_sq`);
- `1 / (2 β_{k-1}^2) + 1 / (2 β_k^2) > 1 / (β_{k-1} β_k)` (line 895; counterexample
  `not_inv_mul_lt_half_inv_sq_add_two_three`, non-strict
  `qinConvergent_inv_mul_le_half_inv_sq_add`, sharp strict condition `2 ≤ k ∨ 2 * a < m` in
  `qinConvergent_inv_mul_lt_half_inv_sq_add`).
Both resulting approximation bounds (`qinConvergent_abs_err_lt_inv_sq` and
`qinConvergent_abs_err_lt_half_inv_sq_or`) still hold strictly for all `1 ≤ k ≤ N`.
-/

public section

namespace Papers.arxiv_2310_09103

/-! ### 1. Extended quotients and convergent sequences -/

/-- Extended continued fraction quotients `[0, q_1, ..., q_N, q_{N+1}]` of `a / m`, where
`q_{N+1} = x₂₂^{(N)}` and terms beyond `N + 1` are `0`. -/
def qinExtQuot (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) (k : ℕ) : ℕ :=
  let N := qinSteps a m ha hm hcop
  if k ≤ N then qinQuot a m k
  else if k = N + 1 then qinState a m N 1 1
  else 0

/-- Definitional unfolding of `qinExtQuot`. -/
theorem qinExtQuot_def (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) (k : ℕ) :
    qinExtQuot a m ha hm hcop k =
      if k ≤ qinSteps a m ha hm hcop then qinQuot a m k
      else if k = qinSteps a m ha hm hcop + 1 then qinState a m (qinSteps a m ha hm hcop) 1 1
      else 0 := by rfl

@[simp]
theorem qinExtQuot_zero (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtQuot a m ha hm hcop 0 = 0 := by
  simp [qinExtQuot_def]

/-- For `k ≤ N`, `qinExtQuot` agrees with `qinQuot`. -/
theorem qinExtQuot_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    qinExtQuot a m ha hm hcop k = qinQuot a m k := by
  rw [qinExtQuot_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

@[simp]
theorem qinExtQuot_succ_final (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtQuot a m ha hm hcop (qinSteps a m ha hm hcop + 1) =
      qinState a m (qinSteps a m ha hm hcop) 1 1 := by
  rw [qinExtQuot_def]
  split_ifs <;> omega

/-- Beyond `N + 1`, `qinExtQuot` vanishes. -/
theorem qinExtQuot_of_gt_succ {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : qinSteps a m ha hm hcop + 1 < k) :
    qinExtQuot a m ha hm hcop k = 0 := by
  rw [qinExtQuot_def]
  split_ifs <;> omega

/-- Every active extended quotient (`1 ≤ k ≤ N + 1`) is at least `1`. -/
theorem one_le_qinExtQuot {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop + 1) :
    1 ≤ qinExtQuot a m ha hm hcop k := by
  rcases le_or_gt k (qinSteps a m ha hm hcop) with hle | hgt
  · rw [qinExtQuot_of_le ha hm hcop hle]
    exact one_le_qinQuot ha hm hcop hk1 hle
  · obtain rfl : k = qinSteps a m ha hm hcop + 1 := by omega
    rw [qinExtQuot_succ_final]
    exact (qinState_pos_entries ha hm hcop le_rfl).2.2.1

/-- Convergent numerator sequence $\alpha_k$ generated by Qin's quotients:
$\alpha_0 = 0$, $\alpha_1 = 1$, $\alpha_{k+2} = q_{k+2}\alpha_{k+1} + \alpha_k$. -/
def qinConvNum (a m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => qinQuot a m (k + 2) * qinConvNum a m (k + 1) + qinConvNum a m k

@[simp]
theorem qinConvNum_zero (a m : ℕ) : qinConvNum a m 0 = 0 := by rfl

@[simp]
theorem qinConvNum_one (a m : ℕ) : qinConvNum a m 1 = 1 := by rfl

/-- Recursive unfolding of `qinConvNum` at `k + 2`. -/
theorem qinConvNum_add_two (a m k : ℕ) :
    qinConvNum a m (k + 2) =
      qinQuot a m (k + 2) * qinConvNum a m (k + 1) + qinConvNum a m k := by rfl

/-- Convergent denominator sequence $\beta_k$ generated by Qin's quotients:
$\beta_0 = 1$, $\beta_1 = q_1$, $\beta_{k+2} = q_{k+2}\beta_{k+1} + \beta_k$. -/
def qinConvDen (a m : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => qinQuot a m 1
  | k + 2 => qinQuot a m (k + 2) * qinConvDen a m (k + 1) + qinConvDen a m k

@[simp]
theorem qinConvDen_zero (a m : ℕ) : qinConvDen a m 0 = 1 := by rfl

@[simp]
theorem qinConvDen_one (a m : ℕ) : qinConvDen a m 1 = qinQuot a m 1 := by rfl

/-- Recursive unfolding of `qinConvDen` at `k + 2`. -/
theorem qinConvDen_add_two (a m k : ℕ) :
    qinConvDen a m (k + 2) =
      qinQuot a m (k + 2) * qinConvDen a m (k + 1) + qinConvDen a m k := by rfl

/-- The `k`-th convergent $\alpha_k / \beta_k \in \mathbb{Q}$ from Qin's quotients. -/
def qinConvergent (a m k : ℕ) : ℚ := (qinConvNum a m k : ℚ) / (qinConvDen a m k : ℚ)

/-- Definitional unfolding of `qinConvergent`. -/
theorem qinConvergent_def (a m k : ℕ) :
    qinConvergent a m k = (qinConvNum a m k : ℚ) / (qinConvDen a m k : ℚ) := by rfl

@[simp]
theorem qinConvergent_zero (a m : ℕ) : qinConvergent a m 0 = 0 := by
  simp [qinConvergent_def]

/-- Parity-ordered `2 × 2` convergent matrix multiplying $\widehat{\mathcal{X}_0}$ to produce
$\widehat{\mathcal{X}_k}$. -/
def qinConvMatrix (a m k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if k % 2 = 1 then
    mat2 (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ)
      (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ)
  else
    mat2 (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ)
      (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ)

/-- Definitional unfolding of `qinConvMatrix`. -/
theorem qinConvMatrix_def (a m k : ℕ) :
    qinConvMatrix a m k =
      if k % 2 = 1 then
        mat2 (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ)
          (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ)
      else
        mat2 (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ)
          (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ) := by rfl

/-- Evaluation of `qinConvMatrix` at odd indices. -/
theorem qinConvMatrix_odd {a m k : ℕ} (hk : Odd k) :
    qinConvMatrix a m k =
      mat2 (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ)
        (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ) := by
  have hpar : k % 2 = 1 := Nat.odd_iff.mp hk
  simp [qinConvMatrix_def, hpar]

/-- Evaluation of `qinConvMatrix` at even indices. -/
theorem qinConvMatrix_even {a m k : ℕ} (hk : Even k) :
    qinConvMatrix a m k =
      mat2 (qinConvDen a m k : ℤ) (qinConvNum a m k : ℤ)
        (qinConvDen a m (k - 1) : ℤ) (qinConvNum a m (k - 1) : ℤ) := by
  have hpar : k % 2 ≠ 1 := by obtain ⟨t, rfl⟩ := hk; omega
  simp [qinConvMatrix_def, hpar]

/-- All convergent denominators up to step `N` are at least `1`. -/
theorem one_le_qinConvDen {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    1 ≤ qinConvDen a m k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp
    | 1 =>
      rw [qinConvDen_one]
      exact one_le_qinQuot ha hm hcop le_rfl hk
    | j + 2 =>
      rw [qinConvDen_add_two]
      have hq := one_le_qinQuot ha hm hcop (by omega) hk
      have h1 := ih (j + 1) (by omega) (by omega)
      have h0 := ih j (by omega) (by omega)
      nlinarith

/-- Positivity of convergent denominators for `k ≤ N`. -/
theorem qinConvDen_pos {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    0 < qinConvDen a m k :=
  one_le_qinConvDen ha hm hcop hk

/-- Strict monotonicity of convergent denominators for `1 ≤ k < N`. -/
theorem qinConvDen_lt_succ {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k < qinSteps a m ha hm hcop) :
    qinConvDen a m k < qinConvDen a m (k + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [qinConvDen_add_two]
  have hq := one_le_qinQuot ha hm hcop (by omega) hkN
  have h0 := one_le_qinConvDen ha hm hcop (by omega : j ≤ qinSteps a m ha hm hcop)
  nlinarith

/-- Weak monotonicity `β_0 ≤ β_1`. -/
theorem qinConvDen_zero_le_one {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinConvDen a m 0 ≤ qinConvDen a m 1 := by
  rw [qinConvDen_zero, qinConvDen_one]
  exact one_le_qinQuot ha hm hcop le_rfl (by linarith [two_le_qinSteps ha hm hcop])

/-- Exact criterion for strict inequality `β_0 < β_1`: it holds if and only if `2 * a < m`. -/
theorem qinConvDen_zero_lt_one_iff {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinConvDen a m 0 < qinConvDen a m 1 ↔ 2 * a < m := by
  have hq1 : qinQuot a m 1 = m / a := by
    have hn1 : 1 ≤ euclidSteps a m ha hcop := euclidSteps_pos ha hcop
    rw [(qinQuot_eq_euclidQuot ha hm hcop).1 1 le_rfl hn1, euclidQuot_succ, euclidPair_zero]
  rw [qinConvDen_zero, qinConvDen_one, hq1]
  have hne : m ≠ 2 * a := fun h ↦ by
    have hd : a ∣ Nat.gcd a m := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
    rw [hcop] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  constructor
  · intro hlt
    have hle : 2 * a ≤ m := by
      have := Nat.div_mul_le_self m a
      nlinarith
    omega
  · intro hlt
    have h2 : 2 ≤ m / a := (Nat.le_div_iff_mul_le (by omega : 0 < a)).mpr (by omega)
    omega

/-- Weak monotonicity `β_k ≤ β_{k+1}` for all `k < N`. -/
theorem qinConvDen_le_succ {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hkN : k < qinSteps a m ha hm hcop) :
    qinConvDen a m k ≤ qinConvDen a m (k + 1) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · exact qinConvDen_zero_le_one ha hm hcop
  · exact (qinConvDen_lt_succ ha hm hcop (by omega) hkN).le

/-- Strict two-step growth `β_k < β_{k+2}` for `k + 2 ≤ N`. -/
theorem qinConvDen_lt_add_two {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k + 2 ≤ qinSteps a m ha hm hcop) :
    qinConvDen a m k < qinConvDen a m (k + 2) := by
  rw [qinConvDen_add_two]
  have hq := one_le_qinQuot ha hm hcop (by omega) hk
  have h1 := one_le_qinConvDen ha hm hcop (by omega : k + 1 ≤ qinSteps a m ha hm hcop)
  nlinarith

/-- Nondecreasing monotonicity `β_j ≤ β_k` across `j ≤ k ≤ N`. -/
theorem qinConvDen_mono {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinConvDen a m j ≤ qinConvDen a m k := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (qinConvDen_le_succ ha hm hcop hkN)

/-! ### 2. Product factorization and matrix form of s-states -/

/-- Left product of elementary step matrices
`stepMatrix k q_k * stepMatrix (k - 1) q_{k - 1} * ... * stepMatrix 1 q_1`. -/
def qinStepProd (a m : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => stepMatrix (k + 1) (qinQuot a m (k + 1)) * qinStepProd a m k

@[simp]
theorem qinStepProd_zero (a m : ℕ) : qinStepProd a m 0 = 1 := by rfl

/-- Recursive unfolding of `qinStepProd` at `k + 1`. -/
theorem qinStepProd_succ (a m k : ℕ) :
    qinStepProd a m (k + 1) = stepMatrix (k + 1) (qinQuot a m (k + 1)) * qinStepProd a m k := by
  rfl

private theorem qinConvMatrix_step (a m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    qinConvMatrix a m (k + 1) =
      stepMatrix (k + 1) (qinQuot a m (k + 1)) * qinConvMatrix a m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  have h2 : j + 1 + 1 = j + 2 := rfl
  rcases Nat.even_or_odd (j + 1) with he | ho
  · rw [qinConvMatrix_odd he.add_one, stepMatrix_odd he.add_one, qinConvMatrix_even he, mat2_mul,
      Nat.add_sub_cancel, h2, qinConvDen_add_two, qinConvNum_add_two]
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  · rw [qinConvMatrix_even ho.add_one, stepMatrix_even ho.add_one, qinConvMatrix_odd ho, mat2_mul,
      Nat.add_sub_cancel, h2, qinConvDen_add_two, qinConvNum_add_two]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [add_comm]

/-- For every `1 ≤ k`, the convergent matrix equals the step-matrix product `qinStepProd`. -/
theorem qinConvMatrix_eq_stepProd {a m k : ℕ} (hk : 1 ≤ k) :
    qinConvMatrix a m k = qinStepProd a m k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  clear hk
  induction j with
  | zero =>
    rw [qinStepProd_succ, qinStepProd_zero, mul_one]
    simp only [zero_add]
    rw [qinConvMatrix_odd odd_one, stepMatrix_odd odd_one]
    simp
  | succ j ih =>
    rw [qinConvMatrix_step a m (Nat.succ_pos j), qinStepProd_succ, ih]

/-- Unimodularity: every convergent matrix (`1 ≤ k`) has determinant `1`. -/
theorem det_qinConvMatrix {a m k : ℕ} (hk : 1 ≤ k) :
    (qinConvMatrix a m k).det = 1 := by
  rw [qinConvMatrix_eq_stepProd hk]
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qinStepProd_succ, Matrix.det_mul, det_stepMatrix, ih, one_mul]

/-- Classic convergent determinant identity
$\alpha_k \beta_{k-1} - \alpha_{k-1} \beta_k = (-1)^{k-1}$ for all `1 ≤ k`. -/
theorem qinConv_det_identity {a m k : ℕ} (hk : 1 ≤ k) :
    (qinConvNum a m k : ℤ) * qinConvDen a m (k - 1) -
      (qinConvNum a m (k - 1) : ℤ) * qinConvDen a m k = (-1 : ℤ) ^ (k - 1) := by
  have hdet := det_qinConvMatrix (a := a) (m := m) hk
  rcases Nat.even_or_odd k with he | ho
  · rw [qinConvMatrix_even he, det_mat2] at hdet
    have hodd : Odd (k - 1) := by
      obtain ⟨t, ht⟩ := he
      refine ⟨t - 1, ?_⟩
      omega
    rw [hodd.neg_one_pow]
    linarith
  · rw [qinConvMatrix_odd ho, det_mat2] at hdet
    have heven : Even (k - 1) := by
      obtain ⟨t, ht⟩ := ho
      exact ⟨t, by omega⟩
    rw [heven.neg_one_pow]
    linarith

/-- Consecutive convergent numerators and denominators are coprime. -/
theorem qinConv_coprime (a m k : ℕ) : Nat.Coprime (qinConvNum a m k) (qinConvDen a m k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hid := qinConv_det_identity (a := a) (m := m) (by omega : 1 ≤ k)
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd (qinConvNum a m k) (qinConvDen a m k)
    have hd1 : (d : ℤ) ∣ (qinConvNum a m k : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd2 : (d : ℤ) ∣ (qinConvDen a m k : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
    have hdpow : (d : ℤ) ∣ (-1 : ℤ) ^ (k - 1) := by
      rw [← hid]
      exact dvd_sub (dvd_mul_of_dvd_left hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hd1_int : (d : ℤ) ∣ 1 := by
      rcases Nat.even_or_odd (k - 1) with he | ho
      · rwa [he.neg_one_pow] at hdpow
      · rw [ho.neg_one_pow] at hdpow
        exact dvd_neg.mp hdpow
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hd1_int)

private theorem qinSState_eq_stepProd_mul_init {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinSState a m k = qinStepProd a m k * qinSState a m 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qinSState_step_eq ha hm hcop (by omega : 1 ≤ k + 1) hkN, Nat.add_sub_cancel,
      ih (Nat.le_of_succ_le hkN), qinStepProd_succ, Matrix.mul_assoc]

/-- Factorization of s-states by convergent matrices:
$\widehat{\mathcal{X}_k} = M_k \widehat{\mathcal{X}_0}$ for all `1 ≤ k ≤ N`. -/
theorem qinSState_eq_convMatrix_mul_init {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    qinSState a m k = qinConvMatrix a m k * qinSState a m 0 := by
  rw [qinSState_eq_stepProd_mul_init ha hm hcop hkN, qinConvMatrix_eq_stepProd hk1]

/-- Exact integer error-matrix representation of $\widehat{\mathcal{X}_k}$ for `1 ≤ k ≤ N`. -/
theorem qinSState_eq_int_errorMatrix {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    (Odd k →
      qinSState a m k =
        mat2 (qinConvDen a m (k - 1) : ℤ)
          ((m : ℤ) * qinConvNum a m (k - 1) - (a : ℤ) * qinConvDen a m (k - 1))
          (qinConvDen a m k : ℤ)
          ((m : ℤ) * qinConvNum a m k - (a : ℤ) * qinConvDen a m k)) ∧
    (Even k →
      qinSState a m k =
        mat2 (qinConvDen a m k : ℤ)
          ((m : ℤ) * qinConvNum a m k - (a : ℤ) * qinConvDen a m k)
          (qinConvDen a m (k - 1) : ℤ)
          ((m : ℤ) * qinConvNum a m (k - 1) - (a : ℤ) * qinConvDen a m (k - 1))) := by
  have hmul := qinSState_eq_convMatrix_mul_init ha hm hcop hk1 hkN
  rw [qinSState_zero] at hmul
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · rw [hmul, qinConvMatrix_odd ho, mat2_mul]
    ext r c
    fin_cases r <;> fin_cases c <;> simp <;> ring
  · rw [hmul, qinConvMatrix_even he, mat2_mul]
    ext r c
    fin_cases r <;> fin_cases c <;> simp <;> ring

private theorem rat_error_entry {a m k : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (hk : k ≤ qinSteps a m ha hm hcop) :
    (m : ℚ) * (qinConvDen a m k : ℚ) * (qinConvergent a m k - (a : ℚ) / m) =
      (m : ℚ) * (qinConvNum a m k : ℚ) - (a : ℚ) * (qinConvDen a m k : ℚ) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (qinConvDen a m k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (qinConvDen_pos ha hm hcop hk).ne'
  rw [qinConvergent_def]
  field_simp

/-- Rational error-matrix representation of $\widehat{\mathcal{X}_k}$ in terms of
$m \beta_j (\alpha_j / \beta_j - a / m)$ for `1 ≤ k ≤ N`. -/
theorem qinSState_eq_rat_errorMatrix {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    let lam : ℚ := (a : ℚ) / m
    (Odd k →
      (qinSState a m k).map (Int.cast : ℤ → ℚ) =
        mat2 (qinConvDen a m (k - 1) : ℚ)
          ((m : ℚ) * qinConvDen a m (k - 1) * (qinConvergent a m (k - 1) - lam))
          (qinConvDen a m k : ℚ)
          ((m : ℚ) * qinConvDen a m k * (qinConvergent a m k - lam))) ∧
    (Even k →
      (qinSState a m k).map (Int.cast : ℤ → ℚ) =
        mat2 (qinConvDen a m k : ℚ)
          ((m : ℚ) * qinConvDen a m k * (qinConvergent a m k - lam))
          (qinConvDen a m (k - 1) : ℚ)
          ((m : ℚ) * qinConvDen a m (k - 1) * (qinConvergent a m (k - 1) - lam))) := by
  dsimp only
  obtain ⟨ho_int, he_int⟩ := qinSState_eq_int_errorMatrix ha hm hcop hk1 hkN
  have h1 := rat_error_entry ha hm hcop (by omega : k - 1 ≤ qinSteps a m ha hm hcop)
  have h2 := rat_error_entry ha hm hcop hkN
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · rw [ho_int ho]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h1, h2]
  · rw [he_int he]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [h1, h2]

/-- Entrywise identification of `qinState a m k` with the convergent pairs
`(β_k, m α_k - a β_k)` and `(β_{k-1}, m α_{k-1} - a β_{k-1})` for `1 ≤ k ≤ N`. -/
theorem qinState_row_eq_conv {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    (Odd k →
      qinState a m k 0 0 = qinConvDen a m (k - 1) ∧
      -(qinState a m k 0 1 : ℤ) =
        (m : ℤ) * qinConvNum a m (k - 1) - (a : ℤ) * qinConvDen a m (k - 1) ∧
      qinState a m k 1 0 = qinConvDen a m k ∧
      (qinState a m k 1 1 : ℤ) =
        (m : ℤ) * qinConvNum a m k - (a : ℤ) * qinConvDen a m k) ∧
    (Even k →
      qinState a m k 0 0 = qinConvDen a m k ∧
      -(qinState a m k 0 1 : ℤ) =
        (m : ℤ) * qinConvNum a m k - (a : ℤ) * qinConvDen a m k ∧
      qinState a m k 1 0 = qinConvDen a m (k - 1) ∧
      (qinState a m k 1 1 : ℤ) =
        (m : ℤ) * qinConvNum a m (k - 1) - (a : ℤ) * qinConvDen a m (k - 1)) := by
  obtain ⟨ho_int, he_int⟩ := qinSState_eq_int_errorMatrix ha hm hcop hk1 hkN
  refine ⟨fun ho ↦ ?_, fun he ↦ ?_⟩
  · have h := ho_int ho
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [qinSState_00, qinSState_01, qinSState_10, qinSState_11,
      mat2_00, mat2_01, mat2_10, mat2_11] at h00 h01 h10 h11
    exact ⟨Int.ofNat.inj h00, h01, Int.ofNat.inj h10, h11⟩
  · have h := he_int he
    have h00 := congr_fun (congr_fun h 0) 0
    have h01 := congr_fun (congr_fun h 0) 1
    have h10 := congr_fun (congr_fun h 1) 0
    have h11 := congr_fun (congr_fun h 1) 1
    simp only [qinSState_00, qinSState_01, qinSState_10, qinSState_11,
      mat2_00, mat2_01, mat2_10, mat2_11] at h00 h01 h10 h11
    exact ⟨Int.ofNat.inj h00, h01, Int.ofNat.inj h10, h11⟩

/-- The final convergent denominator $\beta_N$ equals the modular inverse $a^{-1} \bmod m$. -/
theorem qinConvDen_final_eq_qinInverse {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    qinConvDen a m (qinSteps a m ha hm hcop) = qinInverse a m ha hm hcop := by
  have hrow := (qinState_row_eq_conv ha hm hcop (qinSteps_pos ha hm hcop) le_rfl).2
    (qinSteps_even ha hm hcop)
  rw [qinInverse_def, hrow.1]

/-- Final extended-quotient identities:
$x_{22}^{(N)} \alpha_N + \alpha_{N-1} = a$ and $x_{22}^{(N)} \beta_N + \beta_{N-1} = m$. -/
theorem qinConv_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    let N := qinSteps a m ha hm hcop
    qinState a m N 1 1 * qinConvNum a m N + qinConvNum a m (N - 1) = a ∧
      qinState a m N 1 1 * qinConvDen a m N + qinConvDen a m (N - 1) = m := by
  dsimp only
  set N := qinSteps a m ha hm hcop
  have hdual := duality_mul_qinSState_final ha hm hcop
  dsimp only at hdual
  have hmat := qinSState_eq_convMatrix_mul_init ha hm hcop (qinSteps_pos ha hm hcop) le_rfl
  rw [hmat, qinConvMatrix_even (qinSteps_even ha hm hcop), qinSState_zero,
    ← Matrix.mul_assoc, mat2_mul, mat2_mul] at hdual
  have h10 := congr_fun (congr_fun hdual 1) 0
  have h11 := congr_fun (congr_fun hdual 1) 1
  simp only [mat2_10, mat2_11, mul_one, mul_zero, add_zero, one_mul] at h10 h11
  have hden_z : (qinState a m N 1 1 : ℤ) * qinConvDen a m N + qinConvDen a m (N - 1) = m := by
    linarith
  have hden : qinState a m N 1 1 * qinConvDen a m N + qinConvDen a m (N - 1) = m := by
    exact_mod_cast hden_z
  have hnum_z : (qinState a m N 1 1 : ℤ) * qinConvNum a m N + qinConvNum a m (N - 1) = a := by
    have hm_pos : (0 : ℤ) < m := by omega
    have hcomb : (m : ℤ) * ((qinState a m N 1 1 : ℤ) * qinConvNum a m N +
        qinConvNum a m (N - 1) - a) = 0 := by
      have h11' : (qinState a m N 1 1 * (qinConvDen a m N : ℤ) + qinConvDen a m (N - 1)) * -(a : ℤ)
          + (qinState a m N 1 1 * (qinConvNum a m N : ℤ) + qinConvNum a m (N - 1)) * (m : ℤ) =
          0 := by linarith
      rw [hden_z] at h11'
      linarith
    have hzero := (mul_eq_zero.mp hcomb).resolve_left hm_pos.ne'
    linarith
  have hnum : qinState a m N 1 1 * qinConvNum a m N + qinConvNum a m (N - 1) = a := by
    exact_mod_cast hnum_z
  exact ⟨hnum, hden⟩

/-! ### 3. Alternating inequalities and approximation bounds -/

/-- For odd `k` (`1 ≤ k ≤ N`), $\alpha_{k-1} / \beta_{k-1} < a / m < \alpha_k / \beta_k$. -/
theorem qinConvergent_lt_lambda_lt_of_odd {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop)
    (ho : Odd k) :
    qinConvergent a m (k - 1) < (a : ℚ) / m ∧ (a : ℚ) / m < qinConvergent a m k := by
  have hmat := (qinSState_eq_rat_errorMatrix ha hm hcop hk1 hkN).1 ho
  have hpos := qinState_pos_entries ha hm hcop hkN
  have h01 := congr_fun (congr_fun hmat 0) 1
  have h11 := congr_fun (congr_fun hmat 1) 1
  simp only [Matrix.map_apply, qinSState_01, qinSState_11, Int.cast_neg, Int.cast_natCast,
    mat2_01, mat2_11] at h01 h11
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hb1_pos : (0 : ℚ) < qinConvDen a m k :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop hkN)
  have hx12_pos : (0 : ℚ) < qinState a m k 0 1 := Nat.cast_pos.mpr hpos.2.1
  have hx22_pos : (0 : ℚ) < qinState a m k 1 1 := Nat.cast_pos.mpr hpos.2.2.1
  have hlt1 : (m : ℚ) * qinConvDen a m (k - 1) * (qinConvergent a m (k - 1) - (a : ℚ) / m) < 0 := by
    linarith
  have hlt2 : 0 < (m : ℚ) * qinConvDen a m k * (qinConvergent a m k - (a : ℚ) / m) := by
    linarith
  have hprod1 : (0 : ℚ) < (m : ℚ) * qinConvDen a m (k - 1) := mul_pos hm_pos hb0_pos
  have hprod2 : (0 : ℚ) < (m : ℚ) * qinConvDen a m k := mul_pos hm_pos hb1_pos
  exact ⟨by nlinarith, by nlinarith⟩

/-- Even convergents lie strictly below `a / m`. -/
theorem qinConvergent_lt_lambda_of_even {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hkN : k ≤ qinSteps a m ha hm hcop) (he : Even k) :
    qinConvergent a m k < (a : ℚ) / m := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [qinConvergent_zero]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  · have hmat := (qinSState_eq_rat_errorMatrix ha hm hcop (by omega) hkN).2 he
    have hpos := qinState_pos_entries ha hm hcop hkN
    have h01 := congr_fun (congr_fun hmat 0) 1
    simp only [Matrix.map_apply, qinSState_01, Int.cast_neg, Int.cast_natCast, mat2_01] at h01
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    have hb_pos : (0 : ℚ) < qinConvDen a m k := Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop hkN)
    have hx12_pos : (0 : ℚ) < qinState a m k 0 1 := Nat.cast_pos.mpr hpos.2.1
    have hprod : (0 : ℚ) < (m : ℚ) * qinConvDen a m k := mul_pos hm_pos hb_pos
    nlinarith

/-- Odd convergents lie strictly above `a / m`. -/
theorem lambda_lt_qinConvergent_of_odd {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hkN : k ≤ qinSteps a m ha hm hcop) (ho : Odd k) :
    (a : ℚ) / m < qinConvergent a m k :=
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero ho
  (qinConvergent_lt_lambda_lt_of_odd ha hm hcop hk1 hkN ho).2

private theorem det_qinSState_rat {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hkN : k ≤ qinSteps a m ha hm hcop) :
    ((qinSState a m k).map (Int.cast : ℤ → ℚ)).det = (m : ℚ) := by
  have h1 : ((qinSState a m k).map (Int.cast : ℤ → ℚ)).det =
      ((Int.castRingHom ℚ).mapMatrix (qinSState a m k)).det := rfl
  rw [h1, ← RingHom.map_det, det_qinSState ha hm hcop hkN]
  simp

/-- For odd `k` with `k + 1 ≤ N`, consecutive even convergents strictly increase:
$\alpha_{k-1} / \beta_{k-1} < \alpha_{k+1} / \beta_{k+1}$. -/
theorem qinConvergent_even_lt_next {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k + 1 ≤ qinSteps a m ha hm hcop)
    (ho : Odd k) :
    qinConvergent a m (k - 1) < qinConvergent a m (k + 1) := by
  have hd1 := det_qinSState_rat ha hm hcop (by omega : k ≤ qinSteps a m ha hm hcop)
  have hd2 := det_qinSState_rat ha hm hcop hkN
  rw [(qinSState_eq_rat_errorMatrix ha hm hcop hk1 (by omega)).1 ho, det_mat2] at hd1
  rw [(qinSState_eq_rat_errorMatrix ha hm hcop (by omega) hkN).2 ho.add_one,
    Nat.add_sub_cancel, det_mat2] at hd2
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hbk_pos : (0 : ℚ) < qinConvDen a m k :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hden_lt : (qinConvDen a m (k - 1) : ℚ) < qinConvDen a m (k + 1) := by
    have hk2 : k - 1 + 2 = k + 1 := by omega
    exact_mod_cast hk2 ▸ qinConvDen_lt_add_two ha hm hcop (by omega : k - 1 + 2 ≤ _)
  have hdiff_pos : 0 < qinConvergent a m k - qinConvergent a m (k + 1) := by
    have h1 := qinConvergent_lt_lambda_of_even ha hm hcop hkN ho.add_one
    have h2 := lambda_lt_qinConvergent_of_odd ha hm hcop (by omega) ho
    linarith
  have heq : (m : ℚ) * qinConvDen a m k *
      ((qinConvDen a m (k - 1) : ℚ) * (qinConvergent a m k - qinConvergent a m (k - 1))) =
      (m : ℚ) * qinConvDen a m k *
      ((qinConvDen a m (k + 1) : ℚ) * (qinConvergent a m k - qinConvergent a m (k + 1))) := by
    linarith
  have hcancel : (qinConvDen a m (k - 1) : ℚ) * (qinConvergent a m k - qinConvergent a m (k - 1)) =
      (qinConvDen a m (k + 1) : ℚ) * (qinConvergent a m k - qinConvergent a m (k + 1)) :=
    mul_left_cancel₀ (mul_pos hm_pos hbk_pos).ne' heq
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  nlinarith

/-- For even `k` (`2 ≤ k`, `k + 1 ≤ N`), consecutive odd convergents strictly decrease:
$\alpha_{k+1} / \beta_{k+1} < \alpha_{k-1} / \beta_{k-1}$. -/
theorem qinConvergent_odd_lt_prev {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk2 : 2 ≤ k) (hkN : k + 1 ≤ qinSteps a m ha hm hcop)
    (he : Even k) :
    qinConvergent a m (k + 1) < qinConvergent a m (k - 1) := by
  have hd1 := det_qinSState_rat ha hm hcop (by omega : k ≤ qinSteps a m ha hm hcop)
  have hd2 := det_qinSState_rat ha hm hcop hkN
  rw [(qinSState_eq_rat_errorMatrix ha hm hcop (by omega) (by omega)).2 he, det_mat2] at hd1
  rw [(qinSState_eq_rat_errorMatrix ha hm hcop (by omega) hkN).1 he.add_one,
    Nat.add_sub_cancel, det_mat2] at hd2
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hbk_pos : (0 : ℚ) < qinConvDen a m k :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hden_lt : (qinConvDen a m (k - 1) : ℚ) < qinConvDen a m (k + 1) := by
    have hk2' : k - 1 + 2 = k + 1 := by omega
    exact_mod_cast hk2' ▸ qinConvDen_lt_add_two ha hm hcop (by omega : k - 1 + 2 ≤ _)
  have hdiff_pos : 0 < qinConvergent a m (k + 1) - qinConvergent a m k := by
    have h1 := qinConvergent_lt_lambda_of_even ha hm hcop (by omega) he
    have h2 := lambda_lt_qinConvergent_of_odd ha hm hcop hkN he.add_one
    linarith
  have heq : (m : ℚ) * qinConvDen a m k *
      ((qinConvDen a m (k - 1) : ℚ) * (qinConvergent a m (k - 1) - qinConvergent a m k)) =
      (m : ℚ) * qinConvDen a m k *
      ((qinConvDen a m (k + 1) : ℚ) * (qinConvergent a m (k + 1) - qinConvergent a m k)) := by
    linarith
  have hcancel : (qinConvDen a m (k - 1) : ℚ) * (qinConvergent a m (k - 1) - qinConvergent a m k) =
      (qinConvDen a m (k + 1) : ℚ) * (qinConvergent a m (k + 1) - qinConvergent a m k) :=
    mul_left_cancel₀ (mul_pos hm_pos hbk_pos).ne' heq
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  nlinarith

/-- Even-index convergents are strictly increasing up to `N`. -/
theorem qinConvergent_even_strictMono {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {i j : ℕ} (hi : Even i) (hj : Even j) (hij : i < j)
    (hjN : j ≤ qinSteps a m ha hm hcop) :
    qinConvergent a m i < qinConvergent a m j := by
  obtain ⟨r, rfl⟩ := hi
  obtain ⟨s, rfl⟩ := hj
  have hrs : r < s := by omega
  clear hij
  induction s with
  | zero => omega
  | succ s ih =>
    have hstep : qinConvergent a m (s + s) < qinConvergent a m (s + 1 + (s + 1)) := by
      have hodd : Odd (s + s + 1) := ⟨s, by omega⟩
      have h := qinConvergent_even_lt_next ha hm hcop (by omega) (by omega) hodd
      simpa [show s + s + 1 - 1 = s + s by omega,
        show s + s + 1 + 1 = s + 1 + (s + 1) by omega] using h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrs) with rfl | hlt
    · exact hstep
    · exact (ih (by omega) hlt).trans hstep

/-- Odd-index convergents are strictly decreasing up to `N`. -/
theorem qinConvergent_odd_strictAnti {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {i j : ℕ} (hi : Odd i) (hj : Odd j) (hij : i < j)
    (hjN : j ≤ qinSteps a m ha hm hcop) :
    qinConvergent a m j < qinConvergent a m i := by
  obtain ⟨r, rfl⟩ := hi
  obtain ⟨s, rfl⟩ := hj
  have hrs : r < s := by omega
  clear hij
  induction s with
  | zero => omega
  | succ s ih =>
    have hstep : qinConvergent a m (2 * (s + 1) + 1) < qinConvergent a m (2 * s + 1) := by
      have heven : Even (2 * s + 2) := ⟨s + 1, by omega⟩
      have h := qinConvergent_odd_lt_prev ha hm hcop (by omega) (by omega) heven
      simpa [show 2 * s + 2 - 1 = 2 * s + 1 by omega,
        show 2 * s + 2 + 1 = 2 * (s + 1) + 1 by omega] using h
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hrs) with rfl | hlt
    · exact hstep
    · exact hstep.trans (ih (by omega) hlt)

/-- Sum of consecutive convergent approximation errors equals `1 / (β_{k-1} β_k)`. -/
theorem qinConvergent_abs_err_add_eq {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    |qinConvergent a m (k - 1) - (a : ℚ) / m| + |qinConvergent a m k - (a : ℚ) / m| =
      1 / ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) := by
  have hd := det_qinSState_rat ha hm hcop hkN
  have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hb1_pos : (0 : ℚ) < qinConvDen a m k :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop hkN)
  have hsum : (m : ℚ) * (qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k *
      (|qinConvergent a m (k - 1) - (a : ℚ) / m| + |qinConvergent a m k - (a : ℚ) / m|) = m := by
    rcases Nat.even_or_odd k with he | ho
    · rw [(qinSState_eq_rat_errorMatrix ha hm hcop hk1 hkN).2 he, det_mat2] at hd
      have hodd : Odd (k - 1) := by obtain ⟨t, ht⟩ := he; exact ⟨t - 1, by omega⟩
      have hlt_k := qinConvergent_lt_lambda_of_even ha hm hcop hkN he
      have hgt_prev := lambda_lt_qinConvergent_of_odd ha hm hcop (by omega) hodd
      rw [abs_of_pos (sub_pos.mpr hgt_prev), abs_of_neg (sub_neg.mpr hlt_k)]
      linarith
    · rw [(qinSState_eq_rat_errorMatrix ha hm hcop hk1 hkN).1 ho, det_mat2] at hd
      obtain ⟨hlt_prev, hgt_k⟩ := qinConvergent_lt_lambda_lt_of_odd ha hm hcop hk1 hkN ho
      rw [abs_of_neg (sub_neg.mpr hlt_prev), abs_of_pos (sub_pos.mpr hgt_k)]
      linarith
  have hprod_ne : ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) ≠ 0 :=
    (mul_pos hb0_pos hb1_pos).ne'
  rw [eq_div_iff hprod_ne]
  apply mul_left_cancel₀ hm_pos.ne'
  linarith

/-- Non-strict comparison `1 / (β_{k-1} β_k) ≤ 1 / β_{k-1}^2` for all `1 ≤ k ≤ N`. -/
theorem qinConvergent_inv_mul_le_inv_sq {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    1 / ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) ≤
      1 / (qinConvDen a m (k - 1) : ℚ) ^ 2 := by
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hle : (qinConvDen a m (k - 1) : ℚ) ≤ qinConvDen a m k := by
    have hk_eq : k - 1 + 1 = k := by omega
    exact_mod_cast hk_eq ▸ qinConvDen_le_succ ha hm hcop (by omega : k - 1 < _)
  rw [one_div_le_one_div (mul_pos hb0_pos (hb0_pos.trans_le hle)) (pow_pos hb0_pos 2), sq]
  exact mul_le_mul_of_nonneg_left hle hb0_pos.le

/-- Strict comparison `1 / (β_{k-1} β_k) < 1 / β_{k-1}^2` holds whenever `2 ≤ k` or `2 * a < m`. -/
theorem qinConvergent_inv_mul_lt_inv_sq {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop)
    (hcond : 2 ≤ k ∨ 2 * a < m) :
    1 / ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) <
      1 / (qinConvDen a m (k - 1) : ℚ) ^ 2 := by
  have hb0_pos : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hlt : (qinConvDen a m (k - 1) : ℚ) < qinConvDen a m k := by
    rcases hcond with hk2 | h2a
    · have hk_eq : k - 1 + 1 = k := by omega
      exact_mod_cast hk_eq ▸ qinConvDen_lt_succ ha hm hcop (by omega) (by omega)
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact_mod_cast (qinConvDen_zero_lt_one_iff ha hm hcop).mpr h2a
      · have hk_eq : k - 1 + 1 = k := by omega
        exact_mod_cast hk_eq ▸ qinConvDen_lt_succ ha hm hcop (by omega) (by omega)
  rw [one_div_lt_one_div (mul_pos hb0_pos (hb0_pos.trans hlt)) (pow_pos hb0_pos 2), sq]
  exact mul_lt_mul_of_pos_left hlt hb0_pos

/-- Counterexample to the strict inequality `1 / (β_{k-1} β_k) < 1 / β_{k-1}^2` at `a = 2, m = 3,
k = 1`, where `β_0 = β_1 = 1` gives equality. -/
theorem not_inv_mul_lt_inv_sq_two_three :
    1 / ((qinConvDen 2 3 0 : ℚ) * qinConvDen 2 3 1) = 1 / (qinConvDen 2 3 0 : ℚ) ^ 2 ∧
      ¬ (1 / ((qinConvDen 2 3 0 : ℚ) * qinConvDen 2 3 1) <
        1 / (qinConvDen 2 3 0 : ℚ) ^ 2) := by
  have hb1 : qinConvDen 2 3 1 = 1 := by
    rw [qinConvDen_one, qinQuot_succ, qinState_zero, stepQuot_of_gt (by simp : qinInit 2 3 0 1 < _),
      qinInit_01, qinInit_11, leastPosQuot_def]
  rw [qinConvDen_zero, hb1]
  norm_num

/-- Quadratic approximation bound $|\alpha_{k-1} / \beta_{k-1} - a / m| < 1 / \beta_{k-1}^2$ for
all `1 ≤ k ≤ N`. -/
theorem qinConvergent_abs_err_lt_inv_sq {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    |qinConvergent a m (k - 1) - (a : ℚ) / m| < 1 / (qinConvDen a m (k - 1) : ℚ) ^ 2 := by
  have hadd := qinConvergent_abs_err_add_eq ha hm hcop hk1 hkN
  have hle := qinConvergent_inv_mul_le_inv_sq ha hm hcop hk1 hkN
  have herr_pos : 0 < |qinConvergent a m k - (a : ℚ) / m| := by
    rcases Nat.even_or_odd k with he | ho
    · exact abs_pos.mpr (sub_ne_zero.mpr (qinConvergent_lt_lambda_of_even ha hm hcop hkN he).ne)
    · exact abs_pos.mpr (sub_ne_zero.mpr (lambda_lt_qinConvergent_of_odd ha hm hcop hkN ho).ne')
  linarith

private theorem inv_sq_am_gm_diff {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    1 / (2 * x ^ 2) + 1 / (2 * y ^ 2) - 1 / (x * y) = (y - x) ^ 2 / (2 * x ^ 2 * y ^ 2) := by
  field_simp
  ring

/-- Non-strict AM-GM comparison
`1 / (β_{k-1} β_k) ≤ 1 / (2 β_{k-1}^2) + 1 / (2 β_k^2)` for all `1 ≤ k ≤ N`. -/
theorem qinConvergent_inv_mul_le_half_inv_sq_add {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    1 / ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) ≤
      1 / (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2) + 1 / (2 * (qinConvDen a m k : ℚ) ^ 2) := by
  have hb0 : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hle : (qinConvDen a m (k - 1) : ℚ) ≤ qinConvDen a m k := by
    have hk_eq : k - 1 + 1 = k := by omega
    exact_mod_cast hk_eq ▸ qinConvDen_le_succ ha hm hcop (by omega : k - 1 < _)
  have hb1 : (0 : ℚ) < qinConvDen a m k := hb0.trans_le hle
  have hdiff := inv_sq_am_gm_diff hb0.ne' hb1.ne'
  have hnonneg :
      0 ≤ ((qinConvDen a m k : ℚ) - qinConvDen a m (k - 1)) ^ 2 /
        (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2 * (qinConvDen a m k : ℚ) ^ 2) := by
    positivity
  linarith

/-- Strict AM-GM comparison
`1 / (β_{k-1} β_k) < 1 / (2 β_{k-1}^2) + 1 / (2 β_k^2)` holds whenever `2 ≤ k` or `2 * a < m`. -/
theorem qinConvergent_inv_mul_lt_half_inv_sq_add {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop)
    (hcond : 2 ≤ k ∨ 2 * a < m) :
    1 / ((qinConvDen a m (k - 1) : ℚ) * qinConvDen a m k) <
      1 / (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2) + 1 / (2 * (qinConvDen a m k : ℚ) ^ 2) := by
  have hb0 : (0 : ℚ) < qinConvDen a m (k - 1) :=
    Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
  have hlt : (qinConvDen a m (k - 1) : ℚ) < qinConvDen a m k := by
    rcases hcond with hk2 | h2a
    · have hk_eq : k - 1 + 1 = k := by omega
      exact_mod_cast hk_eq ▸ qinConvDen_lt_succ ha hm hcop (by omega) (by omega)
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exact_mod_cast (qinConvDen_zero_lt_one_iff ha hm hcop).mpr h2a
      · have hk_eq : k - 1 + 1 = k := by omega
        exact_mod_cast hk_eq ▸ qinConvDen_lt_succ ha hm hcop (by omega) (by omega)
  have hb1 : (0 : ℚ) < qinConvDen a m k := hb0.trans hlt
  have hdiff := inv_sq_am_gm_diff hb0.ne' hb1.ne'
  have hpos : 0 < ((qinConvDen a m k : ℚ) - qinConvDen a m (k - 1)) ^ 2 /
      (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2 * (qinConvDen a m k : ℚ) ^ 2) :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hlt)) (by positivity)
  linarith

/-- Counterexample to the strict AM-GM inequality
`1 / (β_{k-1} β_k) < 1 / (2 β_{k-1}^2) + 1 / (2 β_k^2)` at `a = 2, m = 3, k = 1`, where
`β_0 = β_1 = 1` gives equality. -/
theorem not_inv_mul_lt_half_inv_sq_add_two_three :
    1 / ((qinConvDen 2 3 0 : ℚ) * qinConvDen 2 3 1) =
        1 / (2 * (qinConvDen 2 3 0 : ℚ) ^ 2) + 1 / (2 * (qinConvDen 2 3 1 : ℚ) ^ 2) ∧
      ¬ (1 / ((qinConvDen 2 3 0 : ℚ) * qinConvDen 2 3 1) <
        1 / (2 * (qinConvDen 2 3 0 : ℚ) ^ 2) + 1 / (2 * (qinConvDen 2 3 1 : ℚ) ^ 2)) := by
  have hb1 : qinConvDen 2 3 1 = 1 := by
    rw [qinConvDen_one, qinQuot_succ, qinState_zero, stepQuot_of_gt (by simp : qinInit 2 3 0 1 < _),
      qinInit_01, qinInit_11, leastPosQuot_def]
  rw [qinConvDen_zero, hb1]
  norm_num

/-- Of any two consecutive convergents (`1 ≤ k ≤ N`), at least one approximates `a / m` to within
`1 / (2 β^2)`. -/
theorem qinConvergent_abs_err_lt_half_inv_sq_or {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ qinSteps a m ha hm hcop) :
    |qinConvergent a m (k - 1) - (a : ℚ) / m| < 1 / (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2) ∨
      |qinConvergent a m k - (a : ℚ) / m| < 1 / (2 * (qinConvDen a m k : ℚ) ^ 2) := by
  have hadd := qinConvergent_abs_err_add_eq ha hm hcop hk1 hkN
  by_cases hlt : qinConvDen a m (k - 1) < qinConvDen a m k
  · have hb0 : (0 : ℚ) < qinConvDen a m (k - 1) :=
      Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop (by omega))
    have hb1 : (0 : ℚ) < qinConvDen a m k :=
      Nat.cast_pos.mpr (qinConvDen_pos ha hm hcop hkN)
    have hltq : (qinConvDen a m (k - 1) : ℚ) < qinConvDen a m k := by exact_mod_cast hlt
    have hdiff := inv_sq_am_gm_diff hb0.ne' hb1.ne'
    have hpos : 0 < ((qinConvDen a m k : ℚ) - qinConvDen a m (k - 1)) ^ 2 /
        (2 * (qinConvDen a m (k - 1) : ℚ) ^ 2 * (qinConvDen a m k : ℚ) ^ 2) :=
      div_pos (sq_pos_of_pos (sub_pos.mpr hltq)) (by positivity)
    by_contra hnot
    push Not at hnot
    linarith
  · right
    have hk_eq1 : k = 1 := by
      by_contra hne1
      exact hlt (by
        have h := qinConvDen_lt_succ ha hm hcop (by omega : 1 ≤ k - 1) (by omega)
        rwa [show k - 1 + 1 = k by omega] at h)
    subst hk_eq1
    have hnot2a : ¬ (2 * a < m) := mt (qinConvDen_zero_lt_one_iff ha hm hcop).mpr hlt
    have hne2a : m ≠ 2 * a := fun h ↦ by
      have hd : a ∣ Nat.gcd a m := Nat.dvd_gcd dvd_rfl ⟨2, by omega⟩
      rw [hcop] at hd
      have := Nat.eq_one_of_dvd_one hd
      omega
    have hm_lt : m < 2 * a := by omega
    have hb1_eq : qinConvDen a m 1 = 1 := by
      have hle1 := qinConvDen_zero_le_one ha hm hcop
      rw [qinConvDen_zero] at hle1 hlt
      omega
    have hconv1 : qinConvergent a m 1 = 1 := by
      rw [qinConvergent_def, qinConvNum_one, hb1_eq]
      norm_num
    rw [hconv1, hb1_eq]
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
    have ha_lt_m : (a : ℚ) < m := by exact_mod_cast hm
    have hm_lt_2a : (m : ℚ) < 2 * a := by exact_mod_cast hm_lt
    have hpos_sub : 0 < 1 - (a : ℚ) / m := by
      rw [sub_pos, div_lt_one hm_pos]
      exact ha_lt_m
    rw [abs_of_pos hpos_sub]
    have hhalf : (1 : ℚ) / 2 < (a : ℚ) / m := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 2) hm_pos]
      linarith
    norm_num
    linarith

/-! ### 4. Exact bridge to Mathlib's `GenContFract.of` and `Real.convergent` -/

private theorem euclidPair_bounds {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ euclidSteps a m ha hcop) :
    0 < (euclidPair a m k).2 ∧ (euclidPair a m k).2 < (euclidPair a m k).1 := by
  obtain ⟨hrn, hr_lt⟩ := euclidSteps_spec ha hcop
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [euclidPair_zero]
    exact ⟨by omega, hm⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk0
    have hj : 1 < euclidRem a m j := hr_lt j (by omega)
    rw [euclidPair_eq_of_one_lt_prev hj]
    have hpos_rem : 0 < (euclidPair a m j).1 % (euclidPair a m j).2 := by
      rcases eq_or_lt_of_le hk with heq | hlt
      · have h1 : euclidRem a m (j + 1) = 1 := heq ▸ hrn
        rw [euclidRem_def, euclidPair_eq_of_one_lt_prev hj] at h1
        omega
      · have h1 : 1 < euclidRem a m (j + 1) := hr_lt (j + 1) hlt
        rw [euclidRem_def, euclidPair_eq_of_one_lt_prev hj] at h1
        omega
    exact ⟨hpos_rem, Nat.mod_lt _ (by rw [euclidRem_def] at hj; omega)⟩

private theorem floor_nat_div_real {p q : ℕ} (hq : 0 < q) :
    ⌊(p : ℝ) / q⌋ = ((p / q : ℕ) : ℤ) ∧
      Int.fract ((p : ℝ) / q) = ((p % q : ℕ) : ℝ) / q := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hdiv : (p : ℝ) / q = ((p / q : ℕ) : ℝ) + ((p % q : ℕ) : ℝ) / q := by
    have hnat : (p : ℝ) = ((p / q : ℕ) : ℝ) * q + ((p % q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod' p q).symm
    rw [hnat, add_div, mul_div_cancel_right₀ _ hqR.ne']
  have hr_nonneg : 0 ≤ ((p % q : ℕ) : ℝ) / q := by positivity
  have hr_lt : ((p % q : ℕ) : ℝ) / q < 1 := by
    rw [div_lt_one hqR]
    exact_mod_cast Nat.mod_lt p hq
  have hcast : ((((p / q : ℕ) : ℤ) : ℝ)) = ((p / q : ℕ) : ℝ) := Int.cast_natCast (p / q)
  have hfl : ⌊(p : ℝ) / q⌋ = ((p / q : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, hdiv, hcast]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hfl, ?_⟩
  rw [Int.fract, hfl, hdiv, hcast]
  ring

/-- Exact correspondence between Mathlib's `IntFractPair.stream ((a : ℝ) / m)` and Euclidean
division pairs for all `k ≤ euclidSteps a m ha hcop`. -/
theorem intFractPair_stream_rat_eq_euclidPair {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk : k ≤ euclidSteps a m ha hcop) :
    GenContFract.IntFractPair.stream ((a : ℝ) / m) k =
      some ⟨(euclidQuot a m k : ℤ),
        ((euclidPair a m k).2 : ℝ) / (euclidPair a m k).1⟩ := by
  induction k with
  | zero =>
    rw [GenContFract.IntFractPair.stream_zero, euclidQuot_zero, euclidPair_zero]
    have h := floor_nat_div_real (p := a) (q := m) (by omega)
    have hdiv0 : a / m = 0 := Nat.div_eq_of_lt hm
    have hmod0 : a % m = a := Nat.mod_eq_of_lt hm
    rw [hdiv0, hmod0] at h
    exact congrArg some (by
      change GenContFract.IntFractPair.mk ⌊(a : ℝ) / m⌋ (Int.fract ((a : ℝ) / m)) = _
      rw [h.1, h.2])
  | succ k ih =>
    have hk_lt : k < euclidSteps a m ha hcop := hk
    have ih' := ih hk_lt.le
    obtain ⟨hpos2, hlt12⟩ := euclidPair_bounds ha hm hcop hk_lt.le
    have hfr_ne : ((euclidPair a m k).2 : ℝ) / (euclidPair a m k).1 ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr hpos2.ne') (Nat.cast_ne_zero.mpr (by omega))
    rw [GenContFract.IntFractPair.stream_succ_of_some ih' hfr_ne, inv_div]
    have hfl := floor_nat_div_real (p := (euclidPair a m k).1) (q := (euclidPair a m k).2) hpos2
    have hrem_gt1 : 1 < euclidRem a m k := (euclidSteps_spec ha hcop).2 k hk_lt
    rw [euclidQuot_succ, euclidPair_eq_of_one_lt_prev hrem_gt1]
    exact congrArg some (by
      change GenContFract.IntFractPair.mk
        ⌊((euclidPair a m k).1 : ℝ) / (euclidPair a m k).2⌋
        (Int.fract (((euclidPair a m k).1 : ℝ) / (euclidPair a m k).2)) = _
      rw [hfl.1, hfl.2])

/-- At step `n + 1` (`n = euclidSteps a m ha hcop`), the integer-fraction stream hits the final
integer quotient `(euclidPair a m n).1` with zero fractional part. -/
theorem intFractPair_stream_rat_euclidSteps_succ {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    let n := euclidSteps a m ha hcop
    GenContFract.IntFractPair.stream ((a : ℝ) / m) (n + 1) =
      some ⟨((euclidPair a m n).1 : ℤ), 0⟩ := by
  dsimp only
  set n := euclidSteps a m ha hcop
  have hst := intFractPair_stream_rat_eq_euclidPair ha hm hcop (k := n) le_rfl
  have hrn : (euclidPair a m n).2 = 1 := by
    rw [← euclidRem_def]
    exact (euclidSteps_spec ha hcop).1
  obtain ⟨_, hlt⟩ := euclidPair_bounds ha hm hcop (k := n) le_rfl
  have hpos1 : (0 : ℝ) < (euclidPair a m n).1 := Nat.cast_pos.mpr (by omega)
  have hfr_ne : ((euclidPair a m n).2 : ℝ) / (euclidPair a m n).1 ≠ 0 := by
    rw [hrn, Nat.cast_one]
    exact div_ne_zero one_ne_zero hpos1.ne'
  rw [GenContFract.IntFractPair.stream_succ_of_some hst hfr_ne, hrn, Nat.cast_one, inv_div, div_one]
  exact congrArg some (by
    change GenContFract.IntFractPair.mk ⌊((euclidPair a m n).1 : ℝ)⌋
      (Int.fract ((euclidPair a m n).1 : ℝ)) = _
    rw [show ((euclidPair a m n).1 : ℝ) = (((euclidPair a m n).1 : ℤ) : ℝ) by norm_cast,
      Int.floor_intCast, Int.fract_intCast])

/-- At step `n + 2`, the integer-fraction stream terminates (`none`). -/
theorem intFractPair_stream_rat_euclidSteps_add_two {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    GenContFract.IntFractPair.stream ((a : ℝ) / m) (euclidSteps a m ha hcop + 2) = none :=
  GenContFract.IntFractPair.stream_eq_none_of_fr_eq_zero
    (intFractPair_stream_rat_euclidSteps_succ ha hm hcop) rfl

private theorem gcf_nums_dens_eq_qinConv {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk : k ≤ euclidSteps a m ha hcop) :
    (GenContFract.of ((a : ℝ) / m)).nums k = (qinConvNum a m k : ℝ) ∧
      (GenContFract.of ((a : ℝ) / m)).dens k = (qinConvDen a m k : ℝ) := by
  have hq_eq := (qinQuot_eq_euclidQuot ha hm hcop).1
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      rw [GenContFract.zeroth_num_eq_h, GenContFract.of_h_eq_floor,
        GenContFract.zeroth_den_eq_one, qinConvNum_zero, qinConvDen_zero]
      have hfl := (floor_nat_div_real (p := a) (q := m) (by omega)).1
      rw [Nat.div_eq_of_lt hm] at hfl
      simp [hfl]
    | 1 =>
      have hs0 : (GenContFract.of ((a : ℝ) / m)).s.get? 0 =
          some ⟨1, (qinQuot a m 1 : ℝ)⟩ := by
        have h := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream
          (intFractPair_stream_rat_eq_euclidPair ha hm hcop hk)
        rw [← hq_eq 1 le_rfl hk] at h
        simpa using h
      have hfl := (floor_nat_div_real (p := a) (q := m) (by omega)).1
      rw [Nat.div_eq_of_lt hm] at hfl
      rw [GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0,
        GenContFract.of_h_eq_floor, hfl, qinConvNum_one, qinConvDen_one]
      simp
    | j + 2 =>
      have hsj : (GenContFract.of ((a : ℝ) / m)).s.get? (j + 1) =
          some ⟨1, (qinQuot a m (j + 2) : ℝ)⟩ := by
        have h := GenContFract.get?_of_eq_some_of_succ_get?_intFractPair_stream
          (intFractPair_stream_rat_eq_euclidPair ha hm hcop hk)
        rw [← hq_eq (j + 2) (by omega) hk] at h
        simpa using h
      obtain ⟨hnum0, hden0⟩ := ih j (by omega) (by omega)
      obtain ⟨hnum1, hden1⟩ := ih (j + 1) (by omega) (by omega)
      rw [GenContFract.nums_recurrence hsj hnum0 hnum1,
        GenContFract.dens_recurrence hsj hden0 hden1,
        qinConvNum_add_two, qinConvDen_add_two]
      constructor <;> push_cast <;> ring

private theorem rat_num_den_of_coprime {p q : ℕ} (hq : 0 < q) (hcop : Nat.Coprime p q) :
    (((p : ℚ) / q).num = (p : ℤ)) ∧ (((p : ℚ) / q).den = q) := by
  have hqZ : (0 : ℤ) < q := Nat.cast_pos.mpr hq
  have hcop' : (p : ℤ).natAbs.Coprime q := by simpa using hcop
  refine ⟨?_, ?_⟩
  · simpa using Rat.num_div_eq_of_coprime hqZ hcop'
  · simpa using Rat.den_div_eq_of_coprime hqZ hcop'

/-- Equality of rational convergents: `Real.convergent ((a : ℝ) / m) k = qinConvergent a m k`
for all `k ≤ euclidSteps a m ha hcop`. -/
theorem realConvergent_eq_qinConvergent_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk : k ≤ euclidSteps a m ha hcop) :
    Real.convergent ((a : ℝ) / m) k = qinConvergent a m k := by
  obtain ⟨hnum, hden⟩ := gcf_nums_dens_eq_qinConv ha hm hcop hk
  apply Rat.cast_injective (α := ℝ)
  rw [← Real.convs_eq_convergent, GenContFract.conv_eq_num_div_den, hnum, hden, qinConvergent_def]
  push_cast
  rfl

/-- Numerator and denominator of `Real.convergent ((a : ℝ) / m) k` coincide with
`qinConvNum a m k` and `qinConvDen a m k` for all `k ≤ euclidSteps a m ha hcop`. -/
theorem realConvergent_eq_qinConv_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk : k ≤ euclidSteps a m ha hcop) :
    (Real.convergent ((a : ℝ) / m) k).num = (qinConvNum a m k : ℤ) ∧
      (Real.convergent ((a : ℝ) / m) k).den = qinConvDen a m k := by
  rw [realConvergent_eq_qinConvergent_of_le ha hm hcop hk, qinConvergent_def]
  have hnN : euclidSteps a m ha hcop ≤ qinSteps a m ha hm hcop := by
    obtain ⟨_, he, ho⟩ := qinQuot_eq_euclidQuot ha hm hcop
    rcases Nat.even_or_odd (euclidSteps a m ha hcop) with h | h
    · rw [(he h).1]
    · rw [(ho h).1]; omega
  exact rat_num_den_of_coprime (qinConvDen_pos ha hm hcop (hk.trans hnN)) (qinConv_coprime a m k)

/-- Exact termination and final convergent characterization for `GenContFract.of ((a : ℝ) / m)`
and `Real.convergent ((a : ℝ) / m)` at `n + 1` (`n = euclidSteps a m ha hcop`). -/
theorem realConvergent_terminatedAt_euclidSteps_succ {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    let n := euclidSteps a m ha hcop
    (GenContFract.of ((a : ℝ) / m)).TerminatedAt (n + 1) ∧
      (∀ k ≤ n, ¬ (GenContFract.of ((a : ℝ) / m)).TerminatedAt k) ∧
      Real.convergent ((a : ℝ) / m) (n + 1) = (a : ℚ) / m ∧
      (Real.convergent ((a : ℝ) / m) (n + 1)).num = (a : ℤ) ∧
      (Real.convergent ((a : ℝ) / m) (n + 1)).den = m := by
  dsimp only
  set n := euclidSteps a m ha hcop
  have hterm : (GenContFract.of ((a : ℝ) / m)).TerminatedAt (n + 1) := by
    rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none]
    exact intFractPair_stream_rat_euclidSteps_add_two ha hm hcop
  have hnot : ∀ k ≤ n, ¬ (GenContFract.of ((a : ℝ) / m)).TerminatedAt k := by
    intro k hk htk
    rw [GenContFract.of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none] at htk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [intFractPair_stream_rat_euclidSteps_succ ha hm hcop] at htk
      cases htk
    · rw [intFractPair_stream_rat_eq_euclidPair ha hm hcop (by omega : k + 1 ≤ n)] at htk
      cases htk
  have hconv : Real.convergent ((a : ℝ) / m) (n + 1) = (a : ℚ) / m := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, ← GenContFract.of_correctness_of_terminatedAt hterm]
    push_cast
    rfl
  obtain ⟨hnum, hden⟩ := rat_num_den_of_coprime (by omega : 0 < m) hcop
  exact ⟨hterm, hnot, hconv, hconv ▸ hnum, hconv ▸ hden⟩

/-- When `euclidSteps a m ha hcop` is odd (so `N = n + 1` and `x₂₂^{(N)} = 1`), the final
convergent satisfies $\alpha_N = a - \alpha_{N-1}$ and $\beta_N = m - \beta_{N-1}$. -/
theorem qinConv_odd_final_eq_sub {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (hodd : Odd (euclidSteps a m ha hcop)) :
    let N := qinSteps a m ha hm hcop
    (qinConvNum a m N : ℤ) = (a : ℤ) - qinConvNum a m (N - 1) ∧
      qinConvDen a m N = m - qinConvDen a m (N - 1) := by
  dsimp only
  obtain ⟨hN_eq, _, hx22, _, _⟩ := (qinQuot_eq_euclidQuot ha hm hcop).2.2 hodd
  have hx22_N : qinState a m (qinSteps a m ha hm hcop) 1 1 = 1 := by
    rw [hN_eq]
    exact hx22
  obtain ⟨hnum, hden⟩ := qinConv_final ha hm hcop
  rw [hx22_N, one_mul] at hnum hden
  exact ⟨by omega, by omega⟩

/-! ### 5. Extended convergents, finite continued fraction, and Remark 3 -/

/-- Extended convergent numerator sequence $\alpha_k$ generated by `qinExtQuot`:
$\alpha_0 = 0$, $\alpha_1 = 1$, $\alpha_{k+2} = q_{k+2}\alpha_{k+1} + \alpha_k$. -/
def qinExtConvNum (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 =>
    qinExtQuot a m ha hm hcop (k + 2) * qinExtConvNum a m ha hm hcop (k + 1) +
      qinExtConvNum a m ha hm hcop k

@[simp]
theorem qinExtConvNum_zero (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvNum a m ha hm hcop 0 = 0 := by rfl

@[simp]
theorem qinExtConvNum_one (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvNum a m ha hm hcop 1 = 1 := by rfl

/-- Recursive unfolding of `qinExtConvNum` at `k + 2`. -/
theorem qinExtConvNum_add_two (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) :
    qinExtConvNum a m ha hm hcop (k + 2) =
      qinExtQuot a m ha hm hcop (k + 2) * qinExtConvNum a m ha hm hcop (k + 1) +
        qinExtConvNum a m ha hm hcop k := by rfl

/-- Extended convergent denominator sequence $\beta_k$ generated by `qinExtQuot`:
$\beta_0 = 1$, $\beta_1 = q_1$, $\beta_{k+2} = q_{k+2}\beta_{k+1} + \beta_k$. -/
def qinExtConvDen (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) : ℕ → ℕ
  | 0 => 1
  | 1 => qinExtQuot a m ha hm hcop 1
  | k + 2 =>
    qinExtQuot a m ha hm hcop (k + 2) * qinExtConvDen a m ha hm hcop (k + 1) +
      qinExtConvDen a m ha hm hcop k

@[simp]
theorem qinExtConvDen_zero (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvDen a m ha hm hcop 0 = 1 := by rfl

@[simp]
theorem qinExtConvDen_one (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvDen a m ha hm hcop 1 = qinExtQuot a m ha hm hcop 1 := by rfl

/-- Recursive unfolding of `qinExtConvDen` at `k + 2`. -/
theorem qinExtConvDen_add_two (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) :
    qinExtConvDen a m ha hm hcop (k + 2) =
      qinExtQuot a m ha hm hcop (k + 2) * qinExtConvDen a m ha hm hcop (k + 1) +
        qinExtConvDen a m ha hm hcop k := by rfl

/-- The `k`-th extended convergent $\alpha_k / \beta_k \in \mathbb{Q}$ from `qinExtQuot`. -/
def qinExtConvergent (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) (k : ℕ) : ℚ :=
  (qinExtConvNum a m ha hm hcop k : ℚ) / (qinExtConvDen a m ha hm hcop k : ℚ)

/-- Definitional unfolding of `qinExtConvergent`. -/
theorem qinExtConvergent_def (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    (k : ℕ) :
    qinExtConvergent a m ha hm hcop k =
      (qinExtConvNum a m ha hm hcop k : ℚ) / (qinExtConvDen a m ha hm hcop k : ℚ) := by rfl

@[simp]
theorem qinExtConvergent_zero (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvergent a m ha hm hcop 0 = 0 := by
  simp [qinExtConvergent_def]

/-- For `k ≤ N`, `qinExtConvNum` agrees with `qinConvNum`. -/
theorem qinExtConvNum_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    qinExtConvNum a m ha hm hcop k = qinConvNum a m k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | j + 2 =>
      rw [qinExtConvNum_add_two, qinConvNum_add_two, qinExtQuot_of_le ha hm hcop hk,
        ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]

/-- For `k ≤ N`, `qinExtConvDen` agrees with `qinConvDen`. -/
theorem qinExtConvDen_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    qinExtConvDen a m ha hm hcop k = qinConvDen a m k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => rfl
    | 1 =>
      rw [qinExtConvDen_one, qinConvDen_one, qinExtQuot_of_le ha hm hcop hk]
    | j + 2 =>
      rw [qinExtConvDen_add_two, qinConvDen_add_two, qinExtQuot_of_le ha hm hcop hk,
        ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega)]

/-- For `k ≤ N`, `qinExtConvergent` agrees with `qinConvergent`. -/
theorem qinExtConvergent_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    qinExtConvergent a m ha hm hcop k = qinConvergent a m k := by
  rw [qinExtConvergent_def, qinConvergent_def, qinExtConvNum_of_le ha hm hcop hk,
    qinExtConvDen_of_le ha hm hcop hk]

/-- The final extended convergent numerator $\alpha_{N+1}$ equals $a$. -/
theorem qinExtConvNum_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvNum a m ha hm hcop (qinSteps a m ha hm hcop + 1) = a := by
  set N := qinSteps a m ha hm hcop
  have hN : 1 ≤ N := qinSteps_pos ha hm hcop
  have hN1 : N + 1 = (N - 1) + 2 := by omega
  have hN2 : N - 1 + 1 = N := by omega
  rw [hN1, qinExtConvNum_add_two, ← hN1, hN2, qinExtQuot_succ_final,
    qinExtConvNum_of_le ha hm hcop le_rfl,
    qinExtConvNum_of_le ha hm hcop (by omega : N - 1 ≤ N)]
  exact (qinConv_final ha hm hcop).1

/-- The final extended convergent denominator $\beta_{N+1}$ equals $m$. -/
theorem qinExtConvDen_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvDen a m ha hm hcop (qinSteps a m ha hm hcop + 1) = m := by
  set N := qinSteps a m ha hm hcop
  have hN : 1 ≤ N := qinSteps_pos ha hm hcop
  have hN1 : N + 1 = (N - 1) + 2 := by omega
  have hN2 : N - 1 + 1 = N := by omega
  rw [hN1, qinExtConvDen_add_two, ← hN1, hN2, qinExtQuot_succ_final,
    qinExtConvDen_of_le ha hm hcop le_rfl,
    qinExtConvDen_of_le ha hm hcop (by omega : N - 1 ≤ N)]
  exact (qinConv_final ha hm hcop).2

/-- The final extended convergent $\alpha_{N+1} / \beta_{N+1}$ equals $a / m$. -/
theorem qinExtConvergent_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinExtConvergent a m ha hm hcop (qinSteps a m ha hm hcop + 1) = (a : ℚ) / m := by
  rw [qinExtConvergent_def, qinExtConvNum_final, qinExtConvDen_final]

/-- Penultimate and final convergent identities for `[0; q_1, ..., q_N, q_{N+1}]`:
$\beta_N = a^{-1} \bmod m$, $\beta_{N+1} = m$, and $\alpha_{N+1} / \beta_{N+1} = a / m$. -/
theorem qinConv_remark3 {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    let N := qinSteps a m ha hm hcop
    qinExtConvDen a m ha hm hcop N = qinInverse a m ha hm hcop ∧
      qinExtConvDen a m ha hm hcop (N + 1) = m ∧
      qinExtConvergent a m ha hm hcop (N + 1) = (a : ℚ) / m := by
  dsimp only
  refine ⟨?_, qinExtConvDen_final ha hm hcop, qinExtConvergent_final ha hm hcop⟩
  rw [qinExtConvDen_of_le ha hm hcop le_rfl, qinConvDen_final_eq_qinInverse ha hm hcop]

/-- Finite regular continued fraction `[0; q_1, ..., q_N, q_{N+1}]` over `ℚ` formed from Qin's
extended quotients `qinExtQuot`. -/
def qinGCF (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) : GenContFract ℚ :=
  ⟨0, Stream'.Seq.ofList ((List.range (qinSteps a m ha hm hcop + 1)).map fun j ↦
    ⟨1, (qinExtQuot a m ha hm hcop (j + 1) : ℚ)⟩)⟩

/-- Definitional unfolding of `qinGCF`. -/
theorem qinGCF_def (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    qinGCF a m ha hm hcop =
      ⟨0, Stream'.Seq.ofList ((List.range (qinSteps a m ha hm hcop + 1)).map fun j ↦
        ⟨1, (qinExtQuot a m ha hm hcop (j + 1) : ℚ)⟩)⟩ := by rfl

@[simp]
theorem qinGCF_h (a m : ℕ) (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (qinGCF a m ha hm hcop).h = 0 := by rfl

/-- For `k ≤ N`, the `k`-th partial quotient pair of `qinGCF` is `⟨1, q_{k+1}⟩`. -/
theorem qinGCF_s_get?_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m)
    {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop) :
    (qinGCF a m ha hm hcop).s.get? k =
      some ⟨1, (qinExtQuot a m ha hm hcop (k + 1) : ℚ)⟩ := by
  rw [qinGCF_def]
  change (Stream'.Seq.ofList _).get? k = _
  rw [Stream'.Seq.ofList_get?, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- `qinGCF` terminates at step `N + 1`. -/
theorem qinGCF_terminatedAt_succ {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (qinGCF a m ha hm hcop).TerminatedAt (qinSteps a m ha hm hcop + 1) := by
  rw [GenContFract.terminatedAt_iff_s_none, qinGCF_def]
  change (Stream'.Seq.ofList _).get? (qinSteps a m ha hm hcop + 1) = none
  rw [Stream'.Seq.ofList_get?, List.getElem?_eq_none]
  simp

/-- `qinGCF` does not terminate at any step `k ≤ N`. -/
theorem qinGCF_not_terminatedAt_of_le {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    ∀ k ≤ qinSteps a m ha hm hcop, ¬ (qinGCF a m ha hm hcop).TerminatedAt k := by
  intro k hk hterm
  rw [GenContFract.terminatedAt_iff_s_none, qinGCF_s_get?_of_le ha hm hcop hk] at hterm
  cases hterm

private theorem qinGCF_nums_dens_eq_qinExtConv {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) {k : ℕ} (hk : k ≤ qinSteps a m ha hm hcop + 1) :
    (qinGCF a m ha hm hcop).nums k = (qinExtConvNum a m ha hm hcop k : ℚ) ∧
      (qinGCF a m ha hm hcop).dens k = (qinExtConvDen a m ha hm hcop k : ℚ) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 =>
      rw [GenContFract.zeroth_num_eq_h, qinGCF_h, GenContFract.zeroth_den_eq_one,
        qinExtConvNum_zero, qinExtConvDen_zero]
      simp
    | 1 =>
      have hs0 := qinGCF_s_get?_of_le ha hm hcop (k := 0) (Nat.zero_le _)
      rw [GenContFract.first_num_eq hs0, GenContFract.first_den_eq hs0, qinGCF_h,
        qinExtConvNum_one, qinExtConvDen_one]
      simp
    | j + 2 =>
      have hsj := qinGCF_s_get?_of_le ha hm hcop (k := j + 1) (by omega)
      obtain ⟨hnum0, hden0⟩ := ih j (by omega) (by omega)
      obtain ⟨hnum1, hden1⟩ := ih (j + 1) (by omega) (by omega)
      rw [GenContFract.nums_recurrence hsj hnum0 hnum1,
        GenContFract.dens_recurrence hsj hden0 hden1,
        qinExtConvNum_add_two, qinExtConvDen_add_two]
      constructor <;> push_cast <;> ring

/-- The `k`-th convergent of `qinGCF` equals `qinExtConvergent` for all `k ≤ N + 1`. -/
theorem qinGCF_convs_eq_qinExtConvergent {a m : ℕ} (ha : 1 < a) (hm : a < m)
    (hcop : Nat.Coprime a m) :
    ∀ k ≤ qinSteps a m ha hm hcop + 1,
      (qinGCF a m ha hm hcop).convs k = qinExtConvergent a m ha hm hcop k := by
  intro k hk
  obtain ⟨hnum, hden⟩ := qinGCF_nums_dens_eq_qinExtConv ha hm hcop hk
  rw [GenContFract.conv_eq_num_div_den, hnum, hden, qinExtConvergent_def]

/-- The final convergent of `qinGCF` at step `N + 1` equals `a / m`. -/
theorem qinGCF_convs_final {a m : ℕ} (ha : 1 < a) (hm : a < m) (hcop : Nat.Coprime a m) :
    (qinGCF a m ha hm hcop).convs (qinSteps a m ha hm hcop + 1) = (a : ℚ) / m := by
  rw [qinGCF_convs_eq_qinExtConvergent ha hm hcop _ le_rfl, qinExtConvergent_final]

end Papers.arxiv_2310_09103
