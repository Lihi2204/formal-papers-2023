module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Factorial Moments of the
   Geometric Distribution of Order k", arXiv:2312.15886, https://arxiv.org/abs/2312.15886.
   Original paper copyright (c) 2023 S. R. Mane, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Papers.arxiv_2312_15886.Distribution

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Auxiliary Polynomial and Sum-over-Roots PMF Formula

This module formalizes the auxiliary polynomial $\mathscr{A}(z)$ of the geometric distribution of
order $k$ (`geomOrderAuxPoly` and its complexification `geomOrderAuxPolyC`) and its root theory
from S. R. Mane, *Factorial Moments of the Geometric Distribution of Order $k$* (`arXiv:2312.15886`,
`\eqref{eq:auxpoly}` and `\eqref{eq:fkn_sum_coeffs}`): the root relation $\lambda^k (1 - \lambda) =
(1 - p) p^k$, strict containment of all complex roots inside the open unit disk, the AM-GM bound
$(1 - p) p^k \le k^k / (k + 1)^{k + 1}$ with unique equality at $p = k / (k + 1)$, separability of
$\mathscr{A}$, existence and uniqueness of the positive real principal root $\lambda_0$, indexed
root factorizations, and the Binet/Lagrange sum-over-roots expansion of `geomOrderPMFReal k p n`
for all $n \ge 1$.

## Main declarations

- **Auxiliary polynomial (`\eqref{eq:auxpoly}`)**:
  - `ProbabilityTheory.geomOrderAuxPoly`, `ProbabilityTheory.geomOrderAuxPoly_def`,
    `ProbabilityTheory.geomOrderAuxPoly_monic`, `ProbabilityTheory.geomOrderAuxPoly_natDegree`,
    `ProbabilityTheory.geomOrderAuxPoly_ne_zero`, `ProbabilityTheory.geomOrderAuxPoly_eval_zero`,
    `ProbabilityTheory.geomOrderAuxPoly_eval_one`, `ProbabilityTheory.X_sub_C_mul_geomOrderAuxPoly`.
  - `ProbabilityTheory.geomOrderAuxPolyC`, `ProbabilityTheory.geomOrderAuxPolyC_def`,
    `ProbabilityTheory.geomOrderAuxPolyC_monic`, `ProbabilityTheory.geomOrderAuxPolyC_natDegree`,
    `ProbabilityTheory.geomOrderAuxPolyC_ne_zero`,
    `ProbabilityTheory.X_sub_C_mul_geomOrderAuxPolyC`.
- **Root properties and principal root**:
  - `ProbabilityTheory.isRoot_geomOrderAuxPolyC_pow_mul_one_sub`,
    `ProbabilityTheory.norm_lt_one_of_isRoot_geomOrderAuxPolyC`,
    `ProbabilityTheory.one_sub_mul_pow_le_div`, `ProbabilityTheory.one_sub_mul_pow_eq_div_iff`,
    `ProbabilityTheory.separable_geomOrderAuxPolyC`, `ProbabilityTheory.separable_geomOrderAuxPoly`,
    `ProbabilityTheory.existsUnique_pos_isRoot_geomOrderAuxPoly`.
  - `ProbabilityTheory.geomOrderPrincipalRoot`, `ProbabilityTheory.geomOrderPrincipalRoot_def`,
    `ProbabilityTheory.geomOrderPrincipalRoot_eq_zero_of_not`,
    `ProbabilityTheory.geomOrderPrincipalRoot_mem_Ioo`,
    `ProbabilityTheory.isRoot_geomOrderPrincipalRoot`,
    `ProbabilityTheory.eq_geomOrderPrincipalRoot_of_pos`,
    `ProbabilityTheory.geomOrderPrincipalRoot_eq_div_of_eq`.
- **Indexed roots and sum-over-roots PMF (`\eqref{eq:fkn_sum_coeffs}`)**:
  - `ProbabilityTheory.exists_geomOrderAuxRoot`, `ProbabilityTheory.geomOrderAuxRoot`,
    `ProbabilityTheory.geomOrderAuxRoot_def`, `ProbabilityTheory.geomOrderAuxRoot_eq_zero_of_not`,
    `ProbabilityTheory.geomOrderAuxRoot_zero`, `ProbabilityTheory.injective_geomOrderAuxRoot`,
    `ProbabilityTheory.isRoot_geomOrderAuxRoot`, `ProbabilityTheory.geomOrderAuxRoot_ne_zero`,
    `ProbabilityTheory.norm_geomOrderAuxRoot_lt_one`,
    `ProbabilityTheory.geomOrderAuxRoot_pow_mul_one_sub`,
    `ProbabilityTheory.geomOrderAuxPolyC_eq_prod`,
    `ProbabilityTheory.geomOrderAuxRoot_ne_div_of_ne`.
  - `ProbabilityTheory.geomOrderRootCoeff`, `ProbabilityTheory.geomOrderRootCoeff_def`,
    `ProbabilityTheory.geomOrderRootCoeff_ne`, `ProbabilityTheory.geomOrderRootCoeff_eq_zero`,
    `ProbabilityTheory.geomOrderRootCoeff_eq_of_ne_zero`.
  - `ProbabilityTheory.geomOrderPMFReal_eq_sum_roots`,
    `ProbabilityTheory.geomOrderPMFReal_eq_sum_roots_of_ne`,
    `ProbabilityTheory.geomOrderPMFReal_eq_sum_roots_of_eq`.

## Source correspondence

- `main.tex`:
  - `\label{eq:auxpoly}` (lines 178–182): `geomOrderAuxPoly`, `geomOrderAuxPolyC`,
    `X_sub_C_mul_geomOrderAuxPoly`, `X_sub_C_mul_geomOrderAuxPolyC`,
    `isRoot_geomOrderAuxPolyC_pow_mul_one_sub`.
  - Distinctness, principal root, and unit-disk bound (lines 185–188):
    `separable_geomOrderAuxPoly`, `separable_geomOrderAuxPolyC`,
    `existsUnique_pos_isRoot_geomOrderAuxPoly`, `geomOrderPrincipalRoot`,
    `norm_lt_one_of_isRoot_geomOrderAuxPolyC`, `geomOrderAuxRoot`.
  - `\label{eq:fkn_sum_coeffs}` (lines 191–205): `geomOrderRootCoeff`,
    `geomOrderPMFReal_eq_sum_roots`, `geomOrderPMFReal_eq_sum_roots_of_ne`,
    `geomOrderPMFReal_eq_sum_roots_of_eq`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ProbabilityTheory

/-! ### 1. Auxiliary polynomial -/

section AuxPoly

/-- Auxiliary polynomial $\mathscr{A}(z) = z^k - \sum_{j=0}^{k-1} (1 - p) p^{k-1-j} z^j$
associated with the recurrence of the geometric distribution of order `k`. -/
noncomputable def geomOrderAuxPoly (k : ℕ) (p : ℝ) : ℝ[X] :=
  X ^ k - ∑ j ∈ Finset.range k, Polynomial.C ((1 - p) * p ^ (k - 1 - j)) * X ^ j

/-- Defining equation for `ProbabilityTheory.geomOrderAuxPoly`. -/
theorem geomOrderAuxPoly_def (k : ℕ) (p : ℝ) :
    geomOrderAuxPoly k p =
      X ^ k - ∑ j ∈ Finset.range k, Polynomial.C ((1 - p) * p ^ (k - 1 - j)) * X ^ j :=
  rfl

private lemma auxPoly_tail_degree_lt (k : ℕ) (p : ℝ) :
    (∑ j ∈ Finset.range k, C ((1 - p) * p ^ (k - 1 - j)) * X ^ j).degree < (k : WithBot ℕ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine (degree_sum_le _ _).trans_lt ?_
    refine lt_of_le_of_lt (Finset.sup_le fun j hj ↦ ?_)
      (WithBot.coe_lt_coe.2 (Nat.sub_lt hk Nat.one_pos))
    have hjk : j < k := Finset.mem_range.1 hj
    calc (C ((1 - p) * p ^ (k - 1 - j)) * X ^ j).degree
        ≤ (C ((1 - p) * p ^ (k - 1 - j))).degree + (X ^ j).degree := degree_mul_le _ _
      _ ≤ 0 + (j : WithBot ℕ) := by
          gcongr
          · exact degree_C_le
          · exact degree_X_pow_le j
      _ ≤ (k - 1 : ℕ) := by
          rw [zero_add]
          exact WithBot.coe_le_coe.2 (show j ≤ k - 1 by omega)

private lemma geomOrderAuxPoly_succ (k : ℕ) (p : ℝ) :
    geomOrderAuxPoly (k + 1) p = X * geomOrderAuxPoly k p - C ((1 - p) * p ^ k) := by
  rw [geomOrderAuxPoly_def, geomOrderAuxPoly_def, mul_sub, ← pow_succ', Finset.mul_sum,
    Finset.sum_range_succ']
  have hsum : ∑ j ∈ Finset.range k, X * (C ((1 - p) * p ^ (k - 1 - j)) * X ^ j) =
      ∑ j ∈ Finset.range k, C ((1 - p) * p ^ (k + 1 - 1 - (j + 1))) * X ^ (j + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show k + 1 - 1 - (j + 1) = k - 1 - j by omega, mul_left_comm, ← pow_succ']
  rw [← hsum]
  simp only [Nat.sub_zero, Nat.add_sub_cancel, pow_zero, mul_one]
  ring

/-- `geomOrderAuxPoly k p` is monic for every `k` and `p`. -/
theorem geomOrderAuxPoly_monic (k : ℕ) (p : ℝ) : (geomOrderAuxPoly k p).Monic := by
  rw [geomOrderAuxPoly_def]
  exact (monic_X_pow k).sub_of_left
    ((auxPoly_tail_degree_lt k p).trans_eq (degree_X_pow k).symm)

/-- The natural degree of `geomOrderAuxPoly k p` is `k`. -/
@[simp, grind =]
theorem geomOrderAuxPoly_natDegree (k : ℕ) (p : ℝ) : (geomOrderAuxPoly k p).natDegree = k := by
  rw [geomOrderAuxPoly_def]
  have hdeg : (X ^ k - ∑ j ∈ Finset.range k, C ((1 - p) * p ^ (k - 1 - j)) * X ^ j).degree =
      (k : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt
      ((auxPoly_tail_degree_lt k p).trans_eq (degree_X_pow k).symm), degree_X_pow]
  exact natDegree_eq_of_degree_eq_some hdeg

/-- `geomOrderAuxPoly k p` is nonzero for every `k` and `p`. -/
theorem geomOrderAuxPoly_ne_zero (k : ℕ) (p : ℝ) : geomOrderAuxPoly k p ≠ 0 :=
  (geomOrderAuxPoly_monic k p).ne_zero

/-- For `1 ≤ k`, `(geomOrderAuxPoly k p).eval 0 = -((1 - p) * p ^ (k - 1))`. -/
theorem geomOrderAuxPoly_eval_zero {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    (geomOrderAuxPoly k p).eval 0 = -((1 - p) * p ^ (k - 1)) := by
  rw [geomOrderAuxPoly_def, eval_sub, eval_pow, eval_X, zero_pow (by omega), zero_sub,
    eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    simp [hj0]
  · intro h0
    exact absurd (Finset.mem_range.2 hk) h0

/-- For `1 ≤ k`, `(geomOrderAuxPoly k p).eval 1 = p ^ k`. -/
theorem geomOrderAuxPoly_eval_one {k : ℕ} (hk : 1 ≤ k) (p : ℝ) :
    (geomOrderAuxPoly k p).eval 1 = p ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [geomOrderAuxPoly_def]
  | succ k _ ih =>
    rw [geomOrderAuxPoly_succ, eval_sub, eval_mul, eval_X, eval_C, ih, one_mul, pow_succ]
    ring

/-- Fundamental algebraic identity `(X - C p) * geomOrderAuxPoly k p = X ^ (k + 1) - X ^ k +
C ((1 - p) * p ^ k)`. -/
theorem X_sub_C_mul_geomOrderAuxPoly (k : ℕ) (p : ℝ) :
    (X - C p) * geomOrderAuxPoly k p = X ^ (k + 1) - X ^ k + C ((1 - p) * p ^ k) := by
  induction k with
  | zero =>
    simp only [geomOrderAuxPoly_def, pow_zero, Finset.range_zero, Finset.sum_empty, sub_zero,
      mul_one, zero_add, pow_one, C_sub, C_1]
    ring
  | succ k ih =>
    rw [geomOrderAuxPoly_succ, mul_sub, mul_left_comm, ih, pow_succ (X : ℝ[X]) (k + 1),
      pow_succ (X : ℝ[X]) k, pow_succ p k]
    simp only [C_mul]
    ring

/-- Complexified auxiliary polynomial `(geomOrderAuxPoly k p).map Complex.ofRealHom`. -/
noncomputable def geomOrderAuxPolyC (k : ℕ) (p : ℝ) : ℂ[X] :=
  (geomOrderAuxPoly k p).map Complex.ofRealHom

/-- Defining equation for `ProbabilityTheory.geomOrderAuxPolyC`. -/
theorem geomOrderAuxPolyC_def (k : ℕ) (p : ℝ) :
    geomOrderAuxPolyC k p = (geomOrderAuxPoly k p).map Complex.ofRealHom :=
  rfl

/-- `geomOrderAuxPolyC k p` is monic for every `k` and `p`. -/
theorem geomOrderAuxPolyC_monic (k : ℕ) (p : ℝ) : (geomOrderAuxPolyC k p).Monic :=
  (geomOrderAuxPoly_monic k p).map Complex.ofRealHom

/-- The natural degree of `geomOrderAuxPolyC k p` is `k`. -/
@[simp, grind =]
theorem geomOrderAuxPolyC_natDegree (k : ℕ) (p : ℝ) : (geomOrderAuxPolyC k p).natDegree = k := by
  rw [geomOrderAuxPolyC_def, (geomOrderAuxPoly_monic k p).natDegree_map,
    geomOrderAuxPoly_natDegree]

/-- `geomOrderAuxPolyC k p` is nonzero for every `k` and `p`. -/
theorem geomOrderAuxPolyC_ne_zero (k : ℕ) (p : ℝ) : geomOrderAuxPolyC k p ≠ 0 :=
  (geomOrderAuxPolyC_monic k p).ne_zero

/-- Complexified identity `(X - C (p : ℂ)) * geomOrderAuxPolyC k p = X ^ (k + 1) - X ^ k +
C (((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k)`. -/
theorem X_sub_C_mul_geomOrderAuxPolyC (k : ℕ) (p : ℝ) :
    (X - C (p : ℂ)) * geomOrderAuxPolyC k p =
      X ^ (k + 1) - X ^ k + C (((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k) := by
  have h := congrArg (Polynomial.map Complex.ofRealHom) (X_sub_C_mul_geomOrderAuxPoly k p)
  simpa [geomOrderAuxPolyC_def] using h

end AuxPoly

/-! ### 2. Root properties and principal root -/

section RootProperties

private lemma eval_geomOrderAuxPolyC_eq (k : ℕ) (p : ℝ) (z : ℂ) :
    (geomOrderAuxPolyC k p).eval z =
      z ^ k - ∑ j ∈ Finset.range k, ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ (k - 1 - j) * z ^ j := by
  rw [geomOrderAuxPolyC_def, geomOrderAuxPoly_def, eval_map]
  simp only [eval₂_sub, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_pow]

/-- Any complex root `z` of `geomOrderAuxPolyC k p` (for `1 ≤ k`, `0 < p < 1`) satisfies
`z ^ k * (1 - z) = ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k` and `z ≠ 0`. -/
theorem isRoot_geomOrderAuxPolyC_pow_mul_one_sub {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {z : ℂ} (hz : (geomOrderAuxPolyC k p).IsRoot z) :
    z ^ k * (1 - z) = ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k ∧ z ≠ 0 := by
  have heval := congrArg (Polynomial.eval z) (X_sub_C_mul_geomOrderAuxPolyC k p)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_add, eval_pow, hz.eq_zero, mul_zero] at heval
  have hpow : z ^ k * (1 - z) = ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k := by
    linear_combination heval
  refine ⟨hpow, ?_⟩
  intro hz0
  rw [hz0, zero_pow (by omega), zero_mul] at hpow
  have hq : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp1.ne')
  have hp : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  exact absurd hpow.symm (mul_ne_zero hq (pow_ne_zero k hp))

/-- Every complex root of `geomOrderAuxPolyC k p` (for `1 ≤ k`, `0 < p < 1`) has norm `< 1`. -/
theorem norm_lt_one_of_isRoot_geomOrderAuxPolyC {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {z : ℂ} (hz : (geomOrderAuxPolyC k p).IsRoot z) :
    ‖z‖ < 1 := by
  by_contra hge
  have h1 : 1 ≤ ‖z‖ := not_lt.1 hge
  have heq : z ^ k =
      ∑ j ∈ Finset.range k, ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ (k - 1 - j) * z ^ j := by
    have h0 := hz.eq_zero
    rw [eval_geomOrderAuxPolyC_eq] at h0
    exact sub_eq_zero.1 h0
  have hsum_coeff : ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) = 1 - p ^ k := by
    have h1eval := geomOrderAuxPoly_eval_one hk p
    rw [geomOrderAuxPoly_def, eval_sub, eval_pow, eval_X, one_pow, eval_finsetSum] at h1eval
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at h1eval
    linarith
  have htri : ‖z‖ ^ k ≤ ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * ‖z‖ ^ j := by
    calc ‖z‖ ^ k = ‖z ^ k‖ := (norm_pow z k).symm
      _ = ‖∑ j ∈ Finset.range k, ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ (k - 1 - j) * z ^ j‖ := by
          rw [heq]
      _ ≤ ∑ j ∈ Finset.range k, ‖((1 - p : ℝ) : ℂ) * (p : ℂ) ^ (k - 1 - j) * z ^ j‖ :=
          norm_sum_le _ _
      _ = ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * ‖z‖ ^ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 hp1.le),
            norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0.le, norm_pow]
  have hle : ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * ‖z‖ ^ j ≤
      (1 - p ^ k) * ‖z‖ ^ k := by
    calc ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * ‖z‖ ^ j
        ≤ ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * ‖z‖ ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hw : 0 ≤ (1 - p) * p ^ (k - 1 - j) :=
            mul_nonneg (sub_nonneg.2 hp1.le) (pow_nonneg hp0.le _)
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1 (Finset.mem_range.1 hj).le) hw
      _ = (∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j)) * ‖z‖ ^ k :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - p ^ k) * ‖z‖ ^ k := by rw [hsum_coeff]
  have hlt : (1 - p ^ k) * ‖z‖ ^ k < 1 * ‖z‖ ^ k :=
    mul_lt_mul_of_pos_right (sub_lt_self 1 (pow_pos hp0 k)) (pow_pos (zero_lt_one.trans_le h1) k)
  linarith

/-- AM-GM bound `(1 - p) * p ^ k ≤ k ^ k / (k + 1) ^ (k + 1)` for `1 ≤ k` and `0 < p < 1`. -/
theorem one_sub_mul_pow_le_div {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * p ^ k ≤ (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hw1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hw2 : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have hw : 1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by
    field_simp
    ring
  have h1p : 0 ≤ (k : ℝ) * (1 - p) := mul_nonneg hk_pos.le (sub_nonneg.2 hp1.le)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le h1p hp0.le hw
  have hmean : 1 / ((k : ℝ) + 1) * ((k : ℝ) * (1 - p)) + (k : ℝ) / ((k : ℝ) + 1) * p =
      (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  rw [hmean] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm (k + 1)
  have hlhs :
      (((k : ℝ) * (1 - p)) ^ (1 / ((k : ℝ) + 1)) * p ^ ((k : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) =
        (k : ℝ) * ((1 - p) * p ^ k) := by
    rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) * (1 - p)) ^ _),
      ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul h1p, ← Real.rpow_mul hp0.le]
    have hexp1 : 1 / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    have hexp2 : (k : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      push_cast
      field_simp
    rw [hexp1, hexp2, Real.rpow_one, Real.rpow_natCast]
    ring
  rw [hlhs, div_pow] at hpow
  have hdiv := div_le_div_of_nonneg_right hpow hk_pos.le
  have hdiv_lhs : (k : ℝ) * ((1 - p) * p ^ k) / (k : ℝ) = (1 - p) * p ^ k := by
    field_simp [hk_pos.ne']
  have hdiv_rhs : (k : ℝ) ^ (k + 1) / ((k : ℝ) + 1) ^ (k + 1) / (k : ℝ) =
      (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) := by
    rw [pow_succ]
    field_simp [hk_pos.ne']
  rw [hdiv_lhs, hdiv_rhs] at hdiv
  exact hdiv

/-- Equality in `one_sub_mul_pow_le_div` holds if and only if `p = k / (k + 1)`. -/
theorem one_sub_mul_pow_eq_div_iff {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 - p) * p ^ k = (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) ↔ p = (k : ℝ) / (k + 1 : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hw1 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hw2 : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  have hw : 1 / ((k : ℝ) + 1) + (k : ℝ) / ((k : ℝ) + 1) = 1 := by
    field_simp
    ring
  have h1p : 0 ≤ (k : ℝ) * (1 - p) := mul_nonneg hk_pos.le (sub_nonneg.2 hp1.le)
  have hmean : 1 / ((k : ℝ) + 1) * ((k : ℝ) * (1 - p)) + (k : ℝ) / ((k : ℝ) + 1) * p =
      (k : ℝ) / ((k : ℝ) + 1) := by
    field_simp
    ring
  have heq_iff := Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2 h1p hp0.le hw
  rw [hmean] at heq_iff
  have hlhs :
      (((k : ℝ) * (1 - p)) ^ (1 / ((k : ℝ) + 1)) * p ^ ((k : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) =
        (k : ℝ) * ((1 - p) * p ^ k) := by
    rw [mul_pow, ← Real.rpow_natCast (((k : ℝ) * (1 - p)) ^ _),
      ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul h1p, ← Real.rpow_mul hp0.le]
    have hexp1 : 1 / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    have hexp2 : (k : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      push_cast
      field_simp
    rw [hexp1, hexp2, Real.rpow_one, Real.rpow_natCast]
    ring
  have hpow_inj :
      ((k : ℝ) * (1 - p)) ^ (1 / ((k : ℝ) + 1)) * p ^ ((k : ℝ) / ((k : ℝ) + 1)) =
          (k : ℝ) / ((k : ℝ) + 1) ↔
        (k : ℝ) * ((1 - p) * p ^ k) = ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
    constructor
    · intro h
      calc (k : ℝ) * ((1 - p) * p ^ k)
          = (((k : ℝ) * (1 - p)) ^ (1 / ((k : ℝ) + 1)) *
              p ^ ((k : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) := hlhs.symm
        _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by rw [h]
    · intro h
      have h' : (((k : ℝ) * (1 - p)) ^ (1 / ((k : ℝ) + 1)) *
          p ^ ((k : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) = ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
        rw [hlhs, h]
      exact (pow_left_inj₀ (by positivity) (by positivity) (Nat.succ_ne_zero k)).1 h'
  have hmul_iff :
      (1 - p) * p ^ k = (k : ℝ) ^ k / (k + 1 : ℝ) ^ (k + 1) ↔
        (k : ℝ) * ((1 - p) * p ^ k) = ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) := by
    rw [div_pow, pow_succ (k : ℝ)]
    constructor
    · intro h
      rw [h]
      field_simp [hk_pos.ne']
    · intro h
      have := congrArg (· / (k : ℝ)) h
      field_simp [hk_pos.ne'] at this ⊢
      linarith
  have hparam : (k : ℝ) * (1 - p) = p ↔ p = (k : ℝ) / (k + 1 : ℝ) := by
    constructor
    · intro h
      have h1 : p * ((k : ℝ) + 1) = k := by linarith
      exact eq_div_of_mul_eq (by positivity) h1
    · intro h
      rw [h]
      field_simp
      ring
  exact hmul_iff.trans (hpow_inj.symm.trans (heq_iff.trans hparam))

private lemma derivative_X_pow_sub_X_pow (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    (X ^ (k + 1) - X ^ k + C c).derivative =
      X ^ (k - 1) * (C ((k : ℂ) + 1) * X - C (k : ℂ)) := by
  rw [derivative_add, derivative_sub, derivative_C, add_zero, derivative_X_pow, derivative_X_pow,
    Nat.add_sub_cancel]
  rw [show (X : ℂ[X]) ^ k = X * X ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
  push_cast
  simp only [C_add, C_1]
  ring

private lemma X_mul_second_derivative_X_pow_sub_X_pow (k : ℕ) (hk : 1 ≤ k) (c : ℂ) :
    X * (X ^ (k + 1) - X ^ k + C c).derivative.derivative =
      C (k : ℂ) * X ^ (k - 1) * (C ((k : ℂ) + 1) * X - C ((k : ℂ) - 1)) := by
  rw [derivative_X_pow_sub_X_pow k hk c]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
    ring
  · rw [derivative_mul, derivative_X_pow, derivative_sub, derivative_C_mul, derivative_X,
      mul_one, derivative_C, sub_zero, mul_add]
    have hpow : X * (C ((k - 1 : ℕ) : ℂ) * X ^ (k - 1 - 1) * (C ((k : ℂ) + 1) * X - C (k : ℂ))) =
        C ((k - 1 : ℕ) : ℂ) * X ^ (k - 1) * (C ((k : ℂ) + 1) * X - C (k : ℂ)) := by
      rw [show (X : ℂ[X]) ^ (k - 1) = X * X ^ (k - 1 - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      ring
    rw [hpow, Nat.cast_sub hk, Nat.cast_one]
    simp only [C_add, C_sub, C_1]
    ring

private lemma eval_derivative_geomOrderAuxPolyC_mul_sub {k : ℕ} (hk : 1 ≤ k) (p : ℝ)
    {z : ℂ} (hz : (geomOrderAuxPolyC k p).IsRoot z) :
    (z - (p : ℂ)) * (geomOrderAuxPolyC k p).derivative.eval z =
      ((k : ℂ) + 1) * z ^ (k - 1) * (z - (k : ℂ) / ((k : ℂ) + 1)) := by
  have hder := congrArg Polynomial.derivative (X_sub_C_mul_geomOrderAuxPolyC k p)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    derivative_X_pow_sub_X_pow k hk] at hder
  have hev := congrArg (Polynomial.eval z) hder
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_pow, hz.eq_zero, zero_add] at hev
  rw [hev]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp [hk1]

private lemma eval_derivative_geomOrderAuxPolyC_at_p_of_eq {k : ℕ} (hk : 1 ≤ k) {p : ℝ}
    (hp : p = (k : ℝ) / (k + 1 : ℝ)) :
    (geomOrderAuxPolyC k p).derivative.eval (p : ℂ) =
      (((k : ℂ) + 1) / 2) * (p : ℂ) ^ (k - 1) := by
  have h1 := congrArg Polynomial.derivative (X_sub_C_mul_geomOrderAuxPolyC k p)
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at h1
  have h2 := congrArg Polynomial.derivative h1
  rw [derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul] at h2
  have hmulX := congrArg (X * ·) h2
  rw [X_mul_second_derivative_X_pow_sub_X_pow k hk] at hmulX
  have hev := congrArg (Polynomial.eval (p : ℂ)) hmulX
  simp only [eval_mul, eval_X, eval_add, eval_sub, eval_C, eval_pow, sub_self, zero_mul,
    add_zero] at hev
  have hp_c : (p : ℂ) = (k : ℂ) / ((k : ℂ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using congrArg Complex.ofRealHom hp
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hp_ne : (p : ℂ) ≠ 0 := by
    rw [hp_c]
    exact div_ne_zero hk0 hk1
  have hk_eq : (k : ℂ) = ((k : ℂ) + 1) * (p : ℂ) := by
    rw [hp_c]
    field_simp [hk1]
  have hlin : ((k : ℂ) + 1) * (p : ℂ) - ((k : ℂ) - 1) = 1 := by
    rw [← hk_eq]
    ring
  rw [hlin, mul_one, ← two_mul, hk_eq] at hev
  have h2p : (2 : ℂ) * (p : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hp_ne
  apply mul_left_cancel₀ h2p
  calc 2 * (p : ℂ) * (geomOrderAuxPolyC k p).derivative.eval (p : ℂ)
      = (p : ℂ) * (2 * (geomOrderAuxPolyC k p).derivative.eval (p : ℂ)) := by ring
    _ = ((k : ℂ) + 1) * (p : ℂ) * (p : ℂ) ^ (k - 1) := hev
    _ = 2 * (p : ℂ) * ((((k : ℂ) + 1) / 2) * (p : ℂ) ^ (k - 1)) := by ring

private lemma eval_derivative_geomOrderAuxPolyC_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {z : ℂ} (hz : (geomOrderAuxPolyC k p).IsRoot z) :
    (geomOrderAuxPolyC k p).derivative.eval z ≠ 0 := by
  intro hder
  obtain ⟨hpow, hz0⟩ := isRoot_geomOrderAuxPolyC_pow_mul_one_sub hk hp0 hp1 hz
  have hmul := eval_derivative_geomOrderAuxPolyC_mul_sub hk p hz
  rw [hder, mul_zero] at hmul
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hzk : z ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hz0
  have hzp : z = (k : ℂ) / ((k : ℂ) + 1) := by
    have hmul' : z - (k : ℂ) / ((k : ℂ) + 1) = 0 := by
      rcases mul_eq_zero.1 hmul.symm with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hk1
        · exact absurd h' hzk
      · exact h
    exact sub_eq_zero.1 hmul'
  have hp_eq : p = (k : ℝ) / (k + 1 : ℝ) := by
    rw [← one_sub_mul_pow_eq_div_iff hk hp0 hp1]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hpow, hzp]
    push_cast
    rw [pow_succ ((k : ℂ) + 1) k, div_pow]
    field_simp [hk1]
    ring
  have hp_c : (p : ℂ) = (k : ℂ) / ((k : ℂ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using congrArg Complex.ofRealHom hp_eq
  have hz_eq_p : z = (p : ℂ) := hzp.trans hp_c.symm
  rw [hz_eq_p, eval_derivative_geomOrderAuxPolyC_at_p_of_eq hk hp_eq] at hder
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hp_ne : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0.ne'
  exact absurd hder (mul_ne_zero (div_ne_zero hk1 h2) (pow_ne_zero (k - 1) hp_ne))

/-- For `1 ≤ k` and `0 < p < 1`, the complexified auxiliary polynomial `geomOrderAuxPolyC k p` is
separable (all its complex roots are simple). -/
theorem separable_geomOrderAuxPolyC {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (geomOrderAuxPolyC k p).Separable := by
  have hne : geomOrderAuxPolyC k p ≠ 0 := geomOrderAuxPolyC_ne_zero k p
  have hsplits : (geomOrderAuxPolyC k p).Splits := IsAlgClosed.splits _
  rw [← nodup_roots_iff_of_splits hne hsplits, Multiset.nodup_iff_count_le_one]
  intro z
  by_contra hlt
  have h1 : 1 < (geomOrderAuxPolyC k p).rootMultiplicity z := by
    simpa [count_roots] using not_le.1 hlt
  have hroots := (one_lt_rootMultiplicity_iff_isRoot hne).1 h1
  exact eval_derivative_geomOrderAuxPolyC_ne_zero hk hp0 hp1 hroots.1 hroots.2.eq_zero

/-- For `1 ≤ k` and `0 < p < 1`, the real auxiliary polynomial `geomOrderAuxPoly k p` is
separable. -/
theorem separable_geomOrderAuxPoly {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (geomOrderAuxPoly k p).Separable := by
  rw [← separable_map (S := ℂ) Complex.ofRealHom]
  exact separable_geomOrderAuxPolyC hk hp0 hp1

/-- For `1 ≤ k` and `0 < p < 1`, `geomOrderAuxPoly k p` has a unique positive real root. -/
theorem existsUnique_pos_isRoot_geomOrderAuxPoly {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    ∃! x : ℝ, 0 < x ∧ (geomOrderAuxPoly k p).IsRoot x := by
  have heval0 : (geomOrderAuxPoly k p).eval 0 < 0 := by
    rw [geomOrderAuxPoly_eval_zero hk p]
    have hq : 0 < 1 - p := sub_pos.2 hp1
    have hpow : 0 < p ^ (k - 1) := pow_pos hp0 (k - 1)
    linarith [mul_pos hq hpow]
  have heval1 : 0 < (geomOrderAuxPoly k p).eval 1 := by
    rw [geomOrderAuxPoly_eval_one hk p]
    exact pow_pos hp0 k
  have hivt : (0 : ℝ) ∈ Set.Ioo ((geomOrderAuxPoly k p).eval 0)
      ((geomOrderAuxPoly k p).eval 1) := ⟨heval0, heval1⟩
  obtain ⟨x, hxIoo, hxroot⟩ :=
    intermediate_value_Ioo (zero_le_one : (0 : ℝ) ≤ 1) (geomOrderAuxPoly k p).continuousOn hivt
  refine ⟨x, ⟨hxIoo.1, hxroot⟩, fun y ⟨hy0, hyroot⟩ ↦ ?_⟩
  have hsum_eq (t : ℝ) (ht0 : 0 < t) (ht : (geomOrderAuxPoly k p).IsRoot t) :
      ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) / t ^ (k - j) = 1 := by
    have heval : t ^ k - ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * t ^ j = 0 := by
      simpa [geomOrderAuxPoly_def, eval_sub, eval_finsetSum] using ht.eq_zero
    have hpow_ne : t ^ k ≠ 0 := pow_ne_zero k ht0.ne'
    have hsum_t : ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * t ^ j = t ^ k :=
      (sub_eq_zero.1 heval).symm
    calc ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) / t ^ (k - j)
        = ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * t ^ j / t ^ k := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.1 hj
          have hexp : t ^ k = t ^ j * t ^ (k - j) := by
            rw [← pow_add, Nat.add_sub_cancel' hjk.le]
          rw [hexp]
          have ht_ne : t ^ j ≠ 0 := pow_ne_zero j ht0.ne'
          have htkj_ne : t ^ (k - j) ≠ 0 := pow_ne_zero (k - j) ht0.ne'
          field_simp [ht_ne, htkj_ne]
      _ = (∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) * t ^ j) / t ^ k :=
          (Finset.sum_div _ _ _).symm
      _ = t ^ k / t ^ k := by rw [hsum_t]
      _ = 1 := div_self hpow_ne
  have hstrict : ∀ {a b : ℝ}, 0 < a → a < b →
      ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) / b ^ (k - j) <
        ∑ j ∈ Finset.range k, (1 - p) * p ^ (k - 1 - j) / a ^ (k - j) := by
    intro a b ha0 hab
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hk⟩ fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.1 hj
    have hw : 0 < (1 - p) * p ^ (k - 1 - j) := mul_pos (sub_pos.2 hp1) (pow_pos hp0 _)
    have hpow_lt : a ^ (k - j) < b ^ (k - j) := pow_lt_pow_left₀ hab ha0.le (by omega)
    exact div_lt_div_of_pos_left hw (pow_pos ha0 _) hpow_lt
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := hstrict hy0 hlt
    rw [hsum_eq y hy0 hyroot, hsum_eq x hxIoo.1 hxroot] at h1
    exact lt_irrefl 1 h1
  · have h1 := hstrict hxIoo.1 hlt
    rw [hsum_eq x hxIoo.1 hxroot, hsum_eq y hy0 hyroot] at h1
    exact lt_irrefl 1 h1

/-- Principal root $\lambda_0$ of `geomOrderAuxPoly k p`: the unique positive real root when
`1 ≤ k ∧ 0 < p ∧ p < 1`, totalized to `0` otherwise. -/
noncomputable def geomOrderPrincipalRoot (k : ℕ) (p : ℝ) : ℝ :=
  @dite ℝ (1 ≤ k ∧ 0 < p ∧ p < 1) (Classical.propDecidable _)
    (fun h ↦ (existsUnique_pos_isRoot_geomOrderAuxPoly h.1 h.2.1 h.2.2).exists.choose)
    (fun _ ↦ 0)

/-- Defining equation for `ProbabilityTheory.geomOrderPrincipalRoot`. -/
theorem geomOrderPrincipalRoot_def (k : ℕ) (p : ℝ) :
    geomOrderPrincipalRoot k p =
      @dite ℝ (1 ≤ k ∧ 0 < p ∧ p < 1) (Classical.propDecidable _)
        (fun h ↦ (existsUnique_pos_isRoot_geomOrderAuxPoly h.1 h.2.1 h.2.2).exists.choose)
        (fun _ ↦ 0) :=
  rfl

/-- Outside `1 ≤ k ∧ 0 < p ∧ p < 1`, `geomOrderPrincipalRoot k p` vanishes. -/
theorem geomOrderPrincipalRoot_eq_zero_of_not {k : ℕ} {p : ℝ} (h : ¬ (1 ≤ k ∧ 0 < p ∧ p < 1)) :
    geomOrderPrincipalRoot k p = 0 := by
  rw [geomOrderPrincipalRoot_def]
  split_ifs
  rfl

/-- For `1 ≤ k` and `0 < p < 1`, `geomOrderPrincipalRoot k p` is a root of
`geomOrderAuxPoly k p`. -/
theorem isRoot_geomOrderPrincipalRoot {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (geomOrderAuxPoly k p).IsRoot (geomOrderPrincipalRoot k p) := by
  rw [geomOrderPrincipalRoot_def]
  split_ifs with h
  · exact (existsUnique_pos_isRoot_geomOrderAuxPoly h.1 h.2.1 h.2.2).exists.choose_spec.2
  · exact absurd ⟨hk, hp0, hp1⟩ h

/-- For `1 ≤ k` and `0 < p < 1`, `geomOrderPrincipalRoot k p ∈ Set.Ioo 0 1`. -/
theorem geomOrderPrincipalRoot_mem_Ioo {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomOrderPrincipalRoot k p ∈ Set.Ioo 0 1 := by
  have hpos : 0 < geomOrderPrincipalRoot k p := by
    rw [geomOrderPrincipalRoot_def]
    split_ifs with h
    · exact (existsUnique_pos_isRoot_geomOrderAuxPoly h.1 h.2.1 h.2.2).exists.choose_spec.1
    · exact absurd ⟨hk, hp0, hp1⟩ h
  have hrootC : (geomOrderAuxPolyC k p).IsRoot (geomOrderPrincipalRoot k p : ℂ) := by
    rw [IsRoot.def, geomOrderAuxPolyC_def,
      show Complex.ofRealHom = algebraMap ℝ ℂ from RingHom.ext (fun _ ↦ rfl),
      eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply, aeval_def,
      Algebra.algebraMap_self, eval₂_id, (isRoot_geomOrderPrincipalRoot hk hp0 hp1).eq_zero,
      map_zero]
  have hnorm := norm_lt_one_of_isRoot_geomOrderAuxPolyC hk hp0 hp1 hrootC
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le] at hnorm
  exact ⟨hpos, hnorm⟩

/-- Any positive real root of `geomOrderAuxPoly k p` (for `1 ≤ k`, `0 < p < 1`) equals
`geomOrderPrincipalRoot k p`. -/
theorem eq_geomOrderPrincipalRoot_of_pos {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : ℝ} (hx0 : 0 < x) (hx : (geomOrderAuxPoly k p).IsRoot x) :
    x = geomOrderPrincipalRoot k p := by
  have hu := existsUnique_pos_isRoot_geomOrderAuxPoly hk hp0 hp1
  have hmem := geomOrderPrincipalRoot_mem_Ioo hk hp0 hp1
  have hroot := isRoot_geomOrderPrincipalRoot hk hp0 hp1
  exact hu.unique ⟨hx0, hx⟩ ⟨hmem.1, hroot⟩

/-- When `p = k / (k + 1)`, the principal root equals `k / (k + 1)`. -/
theorem geomOrderPrincipalRoot_eq_div_of_eq {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (hp : p = (k : ℝ) / (k + 1 : ℝ)) :
    geomOrderPrincipalRoot k p = (k : ℝ) / (k + 1 : ℝ) := by
  have hroot : (geomOrderAuxPoly k p).IsRoot p := by
    have hmul := congrArg Polynomial.derivative (X_sub_C_mul_geomOrderAuxPoly k p)
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      derivative_add, derivative_sub, derivative_C, add_zero, derivative_X_pow,
      derivative_X_pow, Nat.add_sub_cancel] at hmul
    have hev := congrArg (Polynomial.eval p) hmul
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      eval_pow] at hev
    rw [IsRoot.def, hev]
    have heq1 : ((k + 1 : ℕ) : ℝ) * p ^ k - (k : ℝ) * p ^ (k - 1) =
        p ^ (k - 1) * (((k : ℝ) + 1) * p - k) := by
      rw [show p ^ k = p * p ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
      push_cast
      ring
    rw [heq1, hp]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    ring
  exact (eq_geomOrderPrincipalRoot_of_pos hk hp0 hp1 hp0 hroot).symm.trans hp

end RootProperties

/-! ### 3. Indexed roots and sum-over-roots PMF -/

section IndexedRootsAndPMF

/-- Existence of an injective indexing `Fin k → ℂ` of all roots of `geomOrderAuxPolyC k p` with
index `0` mapped to the principal root `geomOrderPrincipalRoot k p`. -/
theorem exists_geomOrderAuxRoot {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ f : Fin k → ℂ,
      f ⟨0, hk⟩ = (geomOrderPrincipalRoot k p : ℂ) ∧
        Function.Injective f ∧
        geomOrderAuxPolyC k p = ∏ j : Fin k, (X - C (f j)) := by
  classical
  set P : ℂ[X] := geomOrderAuxPolyC k p
  have hmonic : P.Monic := geomOrderAuxPolyC_monic k p
  have hne : P ≠ 0 := geomOrderAuxPolyC_ne_zero k p
  have hdeg : P.natDegree = k := geomOrderAuxPolyC_natDegree k p
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hsep : P.Separable := separable_geomOrderAuxPolyC hk hp0 hp1
  have hnodup : P.roots.Nodup := nodup_roots hsep
  have hcard : P.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplits.natDegree_eq_card_roots, hdeg]
  let r₀ : ℂ := (geomOrderPrincipalRoot k p : ℂ)
  have hr₀_root : P.IsRoot r₀ := by
    change (geomOrderAuxPolyC k p).IsRoot (geomOrderPrincipalRoot k p : ℂ)
    rw [IsRoot.def, geomOrderAuxPolyC_def,
      show Complex.ofRealHom = algebraMap ℝ ℂ from RingHom.ext (fun _ ↦ rfl),
      eval_map_algebraMap, ← Complex.coe_algebraMap, aeval_algebraMap_apply, aeval_def,
      Algebra.algebraMap_self, eval₂_id, (isRoot_geomOrderPrincipalRoot hk hp0 hp1).eq_zero,
      map_zero]
  have hr₀_mem : r₀ ∈ P.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hne).2 hr₀_root)
  let S : Finset ℂ := P.roots.toFinset.erase r₀
  have hS_card : S.card = k - 1 := by
    rw [Finset.card_erase_of_mem hr₀_mem, hcard]
  let e : S ≃ Fin (k - 1) := Fintype.equivFinOfCardEq (by simp [hS_card])
  let f : Fin k → ℂ := fun j ↦
    if hj : j.val = 0 then r₀ else (e.symm ⟨j.val - 1, by omega⟩).1
  have hf0 : f ⟨0, hk⟩ = r₀ := by simp [f]
  have hfinj : Function.Injective f := by
    intro i j hij
    dsimp only [f] at hij
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      have hmem : r₀ ∈ S := hij ▸ (e.symm ⟨j.val - 1, by omega⟩).2
      exact absurd hmem (Finset.notMem_erase r₀ _)
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      have hmem : r₀ ∈ S := hij.symm ▸ (e.symm ⟨i.val - 1, by omega⟩).2
      exact absurd hmem (Finset.notMem_erase r₀ _)
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have heq := e.symm.injective (Subtype.ext hij)
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
  have hsub : Finset.univ.image f ⊆ P.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨j, _, rfl⟩
    dsimp only [f]
    split_ifs with hj
    · exact hr₀_mem
    · exact Finset.erase_subset r₀ _ (e.symm ⟨j.val - 1, by omega⟩).2
  have himg_eq : Finset.univ.image f = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hcard])
  have hprod : P = ∏ j : Fin k, (X - C (f j)) := by
    calc P = (P.roots.map (X - C ·)).prod := hsplits.eq_prod_roots_of_monic hmonic
      _ = ∏ z ∈ P.roots.toFinset, (X - C z) := by
          symm
          rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup]
      _ = ∏ z ∈ Finset.univ.image f, (X - C z) := by rw [himg_eq]
      _ = ∏ j : Fin k, (X - C (f j)) :=
          Finset.prod_image (fun a _ b _ hab ↦ hfinj hab)
  exact ⟨f, hf0, hfinj, hprod⟩

/-- Indexed complex roots $\lambda_0, \dots, \lambda_{k-1}$ of `geomOrderAuxPolyC k p` (with
$\lambda_0$ the principal root `geomOrderPrincipalRoot k p`) when `1 ≤ k ∧ 0 < p ∧ p < 1`,
totalized to `0` otherwise. -/
noncomputable def geomOrderAuxRoot (k : ℕ) (p : ℝ) : Fin k → ℂ :=
  @dite (Fin k → ℂ) (1 ≤ k ∧ 0 < p ∧ p < 1) (Classical.propDecidable _)
    (fun h ↦ (exists_geomOrderAuxRoot h.1 h.2.1 h.2.2).choose)
    (fun _ _ ↦ 0)

/-- Defining equation for `ProbabilityTheory.geomOrderAuxRoot`. -/
theorem geomOrderAuxRoot_def (k : ℕ) (p : ℝ) :
    geomOrderAuxRoot k p =
      @dite (Fin k → ℂ) (1 ≤ k ∧ 0 < p ∧ p < 1) (Classical.propDecidable _)
        (fun h ↦ (exists_geomOrderAuxRoot h.1 h.2.1 h.2.2).choose)
        (fun _ _ ↦ 0) :=
  rfl

/-- Outside `1 ≤ k ∧ 0 < p ∧ p < 1`, `geomOrderAuxRoot k p` vanishes identically. -/
theorem geomOrderAuxRoot_eq_zero_of_not {k : ℕ} {p : ℝ} (h : ¬ (1 ≤ k ∧ 0 < p ∧ p < 1))
    (j : Fin k) :
    geomOrderAuxRoot k p j = 0 := by
  rw [geomOrderAuxRoot_def]
  split_ifs
  rfl

/-- For `1 ≤ k` (`[NeZero k]`) and `0 < p < 1`, root index `0` is the principal root
`geomOrderPrincipalRoot k p`. -/
theorem geomOrderAuxRoot_zero {k : ℕ} [NeZero k] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomOrderAuxRoot k p 0 = (geomOrderPrincipalRoot k p : ℂ) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  rw [geomOrderAuxRoot_def]
  split_ifs with h
  · exact (exists_geomOrderAuxRoot h.1 h.2.1 h.2.2).choose_spec.1
  · exact absurd ⟨hk, hp0, hp1⟩ h

/-- The indexed roots `geomOrderAuxRoot k p` are pairwise distinct for `1 ≤ k`, `0 < p < 1`. -/
theorem injective_geomOrderAuxRoot {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Function.Injective (geomOrderAuxRoot k p) := by
  rw [geomOrderAuxRoot_def]
  split_ifs with h
  · exact (exists_geomOrderAuxRoot h.1 h.2.1 h.2.2).choose_spec.2.1
  · exact absurd ⟨hk, hp0, hp1⟩ h

/-- Factorization of `geomOrderAuxPolyC k p` over its indexed roots `geomOrderAuxRoot k p` for
`1 ≤ k` and `0 < p < 1`. -/
theorem geomOrderAuxPolyC_eq_prod {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    geomOrderAuxPolyC k p = ∏ j : Fin k, (X - C (geomOrderAuxRoot k p j)) := by
  rw [geomOrderAuxRoot_def]
  split_ifs with h
  · exact (exists_geomOrderAuxRoot h.1 h.2.1 h.2.2).choose_spec.2.2
  · exact absurd ⟨hk, hp0, hp1⟩ h

/-- For `1 ≤ k` and `0 < p < 1`, every indexed root `geomOrderAuxRoot k p j` is a root of
`geomOrderAuxPolyC k p`. -/
theorem isRoot_geomOrderAuxRoot {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin k) :
    (geomOrderAuxPolyC k p).IsRoot (geomOrderAuxRoot k p j) := by
  rw [IsRoot.def, geomOrderAuxPolyC_eq_prod hk hp0 hp1, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- For `1 ≤ k` and `0 < p < 1`, every indexed root `geomOrderAuxRoot k p j` is nonzero. -/
theorem geomOrderAuxRoot_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin k) :
    geomOrderAuxRoot k p j ≠ 0 :=
  (isRoot_geomOrderAuxPolyC_pow_mul_one_sub hk hp0 hp1
    (isRoot_geomOrderAuxRoot hk hp0 hp1 j)).2

/-- For `1 ≤ k` and `0 < p < 1`, every indexed root `geomOrderAuxRoot k p j` satisfies
`‖geomOrderAuxRoot k p j‖ < 1`. -/
theorem norm_geomOrderAuxRoot_lt_one {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin k) :
    ‖geomOrderAuxRoot k p j‖ < 1 :=
  norm_lt_one_of_isRoot_geomOrderAuxPolyC hk hp0 hp1 (isRoot_geomOrderAuxRoot hk hp0 hp1 j)

/-- For `1 ≤ k` and `0 < p < 1`, every indexed root satisfies
`λ_j ^ k * (1 - λ_j) = (1 - p) * p ^ k`. -/
theorem geomOrderAuxRoot_pow_mul_one_sub {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (j : Fin k) :
    geomOrderAuxRoot k p j ^ k * (1 - geomOrderAuxRoot k p j) =
      ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ k :=
  (isRoot_geomOrderAuxPolyC_pow_mul_one_sub hk hp0 hp1
    (isRoot_geomOrderAuxRoot hk hp0 hp1 j)).1

/-- For `1 ≤ k` and `0 < p < 1`, when `p ≠ k / (k + 1)`, no root `geomOrderAuxRoot k p j`
equals `k / (k + 1)`. -/
theorem geomOrderAuxRoot_ne_div_of_ne {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp : p ≠ (k : ℝ) / (k + 1 : ℝ)) (j : Fin k) :
    geomOrderAuxRoot k p j ≠ (k : ℂ) / (k + 1 : ℂ) := by
  intro heq
  apply hp
  rw [← one_sub_mul_pow_eq_div_iff hk hp0 hp1]
  apply Complex.ofReal_injective
  have hpow := geomOrderAuxRoot_pow_mul_one_sub hk hp0 hp1 j
  rw [heq] at hpow
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← hpow]
  push_cast
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [pow_succ ((k : ℂ) + 1) k, div_pow]
  field_simp [hk1]
  ring

/-- Coefficient of `λ_j ^ (n - k)` in the sum-over-roots expansion `\eqref{eq:fkn_sum_coeffs}` of
the geometric distribution of order `k`. -/
noncomputable def geomOrderRootCoeff (k : ℕ) (p : ℝ) (j : Fin k) : ℂ :=
  @dite ℂ (p = (k : ℝ) / (k + 1 : ℝ)) (Classical.propDecidable _)
    (fun _ ↦ if j.val = 0 then 2 * (p : ℂ) ^ k / ((k : ℂ) + 1) else (p : ℂ) ^ k / ((k : ℂ) + 1))
    (fun _ ↦ ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
      ((geomOrderAuxRoot k p j - p) / (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))))

/-- Defining equation for `ProbabilityTheory.geomOrderRootCoeff`. -/
theorem geomOrderRootCoeff_def (k : ℕ) (p : ℝ) (j : Fin k) :
    geomOrderRootCoeff k p j =
      @dite ℂ (p = (k : ℝ) / (k + 1 : ℝ)) (Classical.propDecidable _)
        (fun _ ↦ if j.val = 0 then 2 * (p : ℂ) ^ k / ((k : ℂ) + 1)
          else (p : ℂ) ^ k / ((k : ℂ) + 1))
        (fun _ ↦ ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
          ((geomOrderAuxRoot k p j - p) / (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1)))) :=
  rfl

/-- Evaluation of `geomOrderRootCoeff k p j` when `p ≠ k / (k + 1)`. -/
theorem geomOrderRootCoeff_ne {k : ℕ} {p : ℝ} (hp : p ≠ (k : ℝ) / (k + 1 : ℝ)) (j : Fin k) :
    geomOrderRootCoeff k p j =
      ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
        ((geomOrderAuxRoot k p j - p) / (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))) := by
  rw [geomOrderRootCoeff_def]
  exact dite_eq_right hp

/-- Evaluation of `geomOrderRootCoeff k p 0` when `p = k / (k + 1)`. -/
theorem geomOrderRootCoeff_eq_zero {k : ℕ} [NeZero k] {p : ℝ} (hp : p = (k : ℝ) / (k + 1 : ℝ)) :
    geomOrderRootCoeff k p 0 = 2 * (p : ℂ) ^ k / ((k : ℂ) + 1) := by
  rw [geomOrderRootCoeff_def, dite_eq_left hp]
  simp

/-- Evaluation of `geomOrderRootCoeff k p j` for `j ≠ 0` when `p = k / (k + 1)`. -/
theorem geomOrderRootCoeff_eq_of_ne_zero {k : ℕ} [NeZero k] {p : ℝ}
    (hp : p = (k : ℝ) / (k + 1 : ℝ)) {j : Fin k} (hj : j ≠ 0) :
    geomOrderRootCoeff k p j = (p : ℂ) ^ k / ((k : ℂ) + 1) := by
  rw [geomOrderRootCoeff_def, dite_eq_left hp]
  have hjval : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp [hjval]

private lemma sum_pow_div_eval_derivative {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {m : ℕ} (hm : m < k) :
    ∑ j : Fin k, geomOrderAuxRoot k p j ^ m /
        (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) =
      if m = k - 1 then 1 else 0 := by
  have hinj : Set.InjOn (geomOrderAuxRoot k p) ↑(Finset.univ : Finset (Fin k)) :=
    (injective_geomOrderAuxRoot hk hp0 hp1).injOn
  have hdeg : (X ^ m : ℂ[X]).degree < ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin, degree_X_pow]
    exact WithBot.coe_lt_coe.2 hm
  have hcoeff := Lagrange.coeff_eq_sum hinj hdeg
  rw [Finset.card_univ, Fintype.card_fin, coeff_X_pow] at hcoeff
  simp only [eval_pow, eval_X, eq_comm] at hcoeff
  calc ∑ j : Fin k, geomOrderAuxRoot k p j ^ m /
          (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)
      = ∑ x : Fin k, geomOrderAuxRoot k p x ^ m /
          ∏ j ∈ Finset.univ.erase x, (geomOrderAuxRoot k p x - geomOrderAuxRoot k p j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hnodal :
            geomOrderAuxPolyC k p = Lagrange.nodal Finset.univ (geomOrderAuxRoot k p) := by
          rw [geomOrderAuxPolyC_eq_prod hk hp0 hp1, Lagrange.nodal_eq]
        rw [hnodal, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
          Lagrange.eval_nodal]
    _ = if m = k - 1 then 1 else 0 := hcoeff.symm

private lemma eval_derivative_mul_geomOrderRootCoeff {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (j : Fin k) :
    (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) * geomOrderRootCoeff k p j =
      (p : ℂ) ^ k * geomOrderAuxRoot k p j ^ (k - 1) := by
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  by_cases hp : p = (k : ℝ) / (k + 1 : ℝ)
  · let _ : NeZero k := ⟨Nat.ne_of_gt hk⟩
    have hp_c : (p : ℂ) = (k : ℂ) / ((k : ℂ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using congrArg Complex.ofRealHom hp
    by_cases hj : j = 0
    · subst hj
      have hroot0 : geomOrderAuxRoot k p 0 = (p : ℂ) := by
        rw [geomOrderAuxRoot_zero hp0 hp1, geomOrderPrincipalRoot_eq_div_of_eq hk hp0 hp1 hp]
        push_cast
        exact hp_c.symm
      rw [geomOrderRootCoeff_eq_zero hp, hroot0,
        eval_derivative_geomOrderAuxPolyC_at_p_of_eq hk hp]
      field_simp [hk1]
    · have hne_p : geomOrderAuxRoot k p j ≠ (p : ℂ) := by
        intro hjp
        apply hj
        apply injective_geomOrderAuxRoot hk hp0 hp1
        rw [hjp, geomOrderAuxRoot_zero hp0 hp1,
          geomOrderPrincipalRoot_eq_div_of_eq hk hp0 hp1 hp]
        push_cast
        exact hp_c
      have hmul :=
        eval_derivative_geomOrderAuxPolyC_mul_sub hk p (isRoot_geomOrderAuxRoot hk hp0 hp1 j)
      rw [← hp_c] at hmul
      have hsub : geomOrderAuxRoot k p j - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hne_p
      have hder : (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) =
          ((k : ℂ) + 1) * geomOrderAuxRoot k p j ^ (k - 1) := by
        apply mul_left_cancel₀ hsub
        calc (geomOrderAuxRoot k p j - (p : ℂ)) *
              (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)
            = ((k : ℂ) + 1) * geomOrderAuxRoot k p j ^ (k - 1) *
                (geomOrderAuxRoot k p j - (p : ℂ)) := hmul
          _ = (geomOrderAuxRoot k p j - (p : ℂ)) *
                (((k : ℂ) + 1) * geomOrderAuxRoot k p j ^ (k - 1)) := by ring
      rw [hder, geomOrderRootCoeff_eq_of_ne_zero hp hj]
      field_simp [hk1]
  · rw [geomOrderRootCoeff_ne hp j]
    have hmul :=
      eval_derivative_geomOrderAuxPolyC_mul_sub hk p (isRoot_geomOrderAuxRoot hk hp0 hp1 j)
    have hne_div : geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1) ≠ 0 :=
      sub_ne_zero.mpr (geomOrderAuxRoot_ne_div_of_ne hk hp0 hp1 hp j)
    calc (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) *
          (((p : ℂ) ^ k / ((k : ℂ) + 1)) *
            ((geomOrderAuxRoot k p j - (p : ℂ)) /
              (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))))
        = ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
            (((geomOrderAuxRoot k p j - (p : ℂ)) *
              (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)) /
              (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))) := by ring
      _ = ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
            ((((k : ℂ) + 1) * geomOrderAuxRoot k p j ^ (k - 1) *
              (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))) /
              (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))) := by rw [hmul]
      _ = (p : ℂ) ^ k * geomOrderAuxRoot k p j ^ (k - 1) := by
          rw [mul_div_cancel_right₀ _ hne_div]
          field_simp [hk1]

private lemma geomOrderRootCoeff_eq_div {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (j : Fin k) :
    geomOrderRootCoeff k p j =
      (p : ℂ) ^ k * geomOrderAuxRoot k p j ^ (k - 1) /
        (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) := by
  have hder_ne : (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j) ≠ 0 :=
    eval_derivative_geomOrderAuxPolyC_ne_zero hk hp0 hp1 (isRoot_geomOrderAuxRoot hk hp0 hp1 j)
  exact eq_div_of_mul_eq hder_ne (by
    rw [mul_comm]
    exact eval_derivative_mul_geomOrderRootCoeff hk hp0 hp1 j)

private lemma geomOrderPMFReal_eq_sum_roots_base {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    (geomOrderPMFReal k p n : ℂ) =
      ∑ j : Fin k, geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) := by
  have hterm (j : Fin k) :
      geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) =
        (p : ℂ) ^ k * (geomOrderAuxRoot k p j ^ (n - 1) /
          (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)) := by
    have hj_ne : geomOrderAuxRoot k p j ≠ 0 := geomOrderAuxRoot_ne_zero hk hp0 hp1 j
    rw [geomOrderRootCoeff_eq_div hk hp0 hp1 j]
    have hpow_eq : geomOrderAuxRoot k p j ^ (k - 1) * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) =
        geomOrderAuxRoot k p j ^ (n - 1) := by
      rw [← zpow_natCast (geomOrderAuxRoot k p j) (k - 1), ← zpow_add₀ hj_ne]
      have hexp : ((k - 1 : ℕ) : ℤ) + ((n : ℤ) - k) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hexp, zpow_natCast]
    calc ((p : ℂ) ^ k * geomOrderAuxRoot k p j ^ (k - 1) /
          (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)) *
          geomOrderAuxRoot k p j ^ ((n : ℤ) - k)
        = (p : ℂ) ^ k * ((geomOrderAuxRoot k p j ^ (k - 1) *
            geomOrderAuxRoot k p j ^ ((n : ℤ) - k)) /
            (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)) := by ring
      _ = (p : ℂ) ^ k * (geomOrderAuxRoot k p j ^ (n - 1) /
            (geomOrderAuxPolyC k p).derivative.eval (geomOrderAuxRoot k p j)) := by rw [hpow_eq]
  simp_rw [hterm, ← Finset.mul_sum]
  have hm_lt : n - 1 < k := by omega
  rw [sum_pow_div_eval_derivative hk hp0 hp1 hm_lt]
  rcases eq_or_lt_of_le hnk with rfl | hlt
  · simp [geomOrderPMFReal_self hk hp0.le hp1.le]
  · have hm_ne : n - 1 ≠ k - 1 := by omega
    simp [hm_ne, geomOrderPMFReal_eq_zero_of_pos_of_lt hn1 hlt p]

/-- Sum-over-roots formula `\eqref{eq:fkn_sum_coeffs}` for the PMF `geomOrderPMFReal k p n` for
all `1 ≤ k`, `0 < p < 1`, and `n ≥ 1`. -/
theorem geomOrderPMFReal_eq_sum_roots {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (geomOrderPMFReal k p n : ℂ) =
      ∑ j : Fin k, geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  by_cases hnk : n ≤ k
  · exact geomOrderPMFReal_eq_sum_roots_base hk hp0 hp1 hn hnk
  · have hkn1 : k + 1 ≤ n := by omega
    have hrec := geomOrderPMFReal_recurrence hp0.le hp1.le hkn1
    have hrec_c : (geomOrderPMFReal k p n : ℂ) =
        ∑ m ∈ Finset.range k, (p : ℂ) ^ m * (1 - (p : ℂ)) *
          (geomOrderPMFReal k p (n - (m + 1)) : ℂ) := by
      exact_mod_cast hrec
    rw [hrec_c]
    have hih (m : ℕ) (hm : m ∈ Finset.range k) :
        (geomOrderPMFReal k p (n - (m + 1)) : ℂ) =
          ∑ j : Fin k, geomOrderRootCoeff k p j *
            geomOrderAuxRoot k p j ^ ((n - (m + 1) : ℕ) - k : ℤ) := by
      have hmk : m < k := Finset.mem_range.1 hm
      exact ih (n - (m + 1)) (by omega) (by omega)
    calc ∑ m ∈ Finset.range k, (p : ℂ) ^ m * (1 - (p : ℂ)) *
          (geomOrderPMFReal k p (n - (m + 1)) : ℂ)
        = ∑ m ∈ Finset.range k, (p : ℂ) ^ m * (1 - (p : ℂ)) *
            ∑ j : Fin k, geomOrderRootCoeff k p j *
              geomOrderAuxRoot k p j ^ ((n - (m + 1) : ℕ) - k : ℤ) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [hih m hm]
      _ = ∑ m ∈ Finset.range k, ∑ j : Fin k,
            geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - 2 * k) *
              (((1 - p : ℝ) : ℂ) * (p : ℂ) ^ m * geomOrderAuxRoot k p j ^ (k - 1 - m)) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmk : m < k := Finset.mem_range.1 hm
          have hj_ne : geomOrderAuxRoot k p j ≠ 0 := geomOrderAuxRoot_ne_zero hk hp0 hp1 j
          have hexp :
              ((n - (m + 1) : ℕ) : ℤ) - k = ((n : ℤ) - 2 * k) + ((k - 1 - m : ℕ) : ℤ) := by
            omega
          rw [hexp, zpow_add₀ hj_ne, zpow_natCast]
          push_cast
          ring
      _ = ∑ j : Fin k, geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - 2 * k) *
            ∑ m ∈ Finset.range k,
              ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ m * geomOrderAuxRoot k p j ^ (k - 1 - m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = ∑ j : Fin k, geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - 2 * k) *
            geomOrderAuxRoot k p j ^ k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          have hroot := (isRoot_geomOrderAuxRoot hk hp0 hp1 j).eq_zero
          rw [eval_geomOrderAuxPolyC_eq] at hroot
          have hpow : geomOrderAuxRoot k p j ^ k =
              ∑ r ∈ Finset.range k,
                ((1 - p : ℝ) : ℂ) * (p : ℂ) ^ (k - 1 - r) * geomOrderAuxRoot k p j ^ r :=
            sub_eq_zero.1 hroot
          rw [hpow, ← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmk : m < k := Finset.mem_range.1 hm
          rw [show k - 1 - (k - 1 - m) = m by omega]
      _ = ∑ j : Fin k, geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj_ne : geomOrderAuxRoot k p j ≠ 0 := geomOrderAuxRoot_ne_zero hk hp0 hp1 j
          rw [mul_assoc, ← zpow_natCast (geomOrderAuxRoot k p j) k, ← zpow_add₀ hj_ne]
          congr 2
          omega

/-- Explicit non-degenerate (`p ≠ k / (k + 1)`) form of `\eqref{eq:fkn_sum_coeffs}` for all
`1 ≤ k`, `0 < p < 1`, and `n ≥ 1`. -/
theorem geomOrderPMFReal_eq_sum_roots_of_ne {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) (hp : p ≠ (k : ℝ) / (k + 1 : ℝ)) :
    (geomOrderPMFReal k p n : ℂ) =
      ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
        ∑ j : Fin k, geomOrderAuxRoot k p j ^ ((n : ℤ) - k) *
          ((geomOrderAuxRoot k p j - p) / (geomOrderAuxRoot k p j - (k : ℂ) / ((k : ℂ) + 1))) := by
  rw [geomOrderPMFReal_eq_sum_roots hk hp0 hp1 hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [geomOrderRootCoeff_ne hp j]
  ring

/-- Explicit degenerate (`p = k / (k + 1)`) form of `\eqref{eq:fkn_sum_coeffs}` for all
`1 ≤ k` (`[NeZero k]`), `0 < p < 1`, and `n ≥ 1`. -/
theorem geomOrderPMFReal_eq_sum_roots_of_eq {k : ℕ} [NeZero k] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) (hp : p = (k : ℝ) / (k + 1 : ℝ)) :
    (geomOrderPMFReal k p n : ℂ) =
      ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
        (2 * geomOrderAuxRoot k p 0 ^ ((n : ℤ) - k) +
          ∑ j ∈ Finset.univ.erase 0, geomOrderAuxRoot k p j ^ ((n : ℤ) - k)) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  rw [geomOrderPMFReal_eq_sum_roots hk hp0 hp1 hn,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin k)), geomOrderRootCoeff_eq_zero hp]
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin k),
        geomOrderRootCoeff k p j * geomOrderAuxRoot k p j ^ ((n : ℤ) - k) =
      ((p : ℂ) ^ k / ((k : ℂ) + 1)) *
        ∑ j ∈ Finset.univ.erase (0 : Fin k), geomOrderAuxRoot k p j ^ ((n : ℤ) - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [geomOrderRootCoeff_eq_of_ne_zero hp (Finset.ne_of_mem_erase hj)]
  rw [hrest]
  ring

end IndexedRootsAndPMF

end ProbabilityTheory
