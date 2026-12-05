module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.GreedyIterations

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Scaling, Acceleration Schemes, and Refactored Implementations

Formalizes the cumulative polynomial scaling and $(m - 1)$-multiply acceleration schemes of
Section 8.2 (together with the 2-iteration signed-monic scaling of Section 10.5), the refactored
floating-point operation orderings and swapped-shift magic constant of Section 9.2, and the
shift-by-$b$ dyadic coefficient scaling of Section 9.3 from Mike Day, *Generalising the Fast
Reciprocal Square Root Algorithm* (`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.scalePolyVal`, `Papers.arxiv_2307_15600.compensatePolyArg`,
  `Papers.arxiv_2307_15600.cumScale`, `Papers.arxiv_2307_15600.scaleIterPolys`,
  `Papers.arxiv_2307_15600.iterApprox_scaleIterPolys_of_prod_eq_one`,
  `Papers.arxiv_2307_15600.exists_scaleIterPolys_monic_init`,
  `Papers.arxiv_2307_15600.exists_scaleIterPolys_unit_leadingCoeff_tail`,
  `Papers.arxiv_2307_15600.frsr_two_iter_signedMonic_scale`,
  `Papers.arxiv_2307_15600.exists_scaleIterPolys_shared_factor`,
  `Papers.arxiv_2307_15600.eval_shared_factor_reduction`: cumulative polynomial scaling,
  invariance under unit product scaling, monic/signed-monic acceleration, and shared-$u x^a$
  acceleration saving $m - 1$ multiplications.
- `Papers.arxiv_2307_15600.frsr_mul_reordering_equiv`,
  `Papers.arxiv_2307_15600.frsr_kadlec_formA`,
  `Papers.arxiv_2307_15600.frsr_kadlec_formB`, `Papers.arxiv_2307_15600.frsr_kadlec_formC`,
  `Papers.arxiv_2307_15600.bitInterpFloat_frsr_shift_swap`: algebraic equivalence of the 9
  reordered products, 7 Kadlec factorizations, and swapped right-shift magic constant.
- `Papers.arxiv_2307_15600.shiftBPoly`,
  `Papers.arxiv_2307_15600.refinedApprox_add_int_mul_b`,
  `Papers.arxiv_2307_15600.relError_add_int_mul_b`,
  `Papers.arxiv_2307_15600.refinedApprox_add_b`,
  `Papers.arxiv_2307_15600.relError_add_b`: dyadic coefficient scaling under shifting $c$ by
  multiples of $b$.

## Source correspondence

- Section 8.2 (`multiple_iterations.tex`, `\eqref{eq:scale-p_i}`,
  `\eqref{eq:scale-p_i+1}`, lines 44–76) and Section 10.5 (`results.tex`, lines 174–207):
  `scalePolyVal`, `compensatePolyArg`,
  `coeff_compensatePolyArg`, `cumScale`, `scaleIterPolys`, `iterApprox_scaleIterPolys`,
  `iterAuxZ_scaleIterPolys`, `iterApprox_scaleIterPolys_of_prod_eq_one`,
  `exists_scaleIterPolys_monic_init`, `exists_scaleIterPolys_unit_leadingCoeff_tail`,
  `frsr_two_iter_signedMonic_scale`, `exists_scaleIterPolys_shared_factor`,
  `eval_shared_factor_reduction`.
- Section 9.2 (`implementation.tex`, lines 28–48): `frsr_mul_reordering_equiv`,
  `frsr_kadlec_formA`, `frsr_kadlec_formB`, `frsr_kadlec_formC`, `sub_half_eq_half_sub`,
  `bitInterpFloat_frsr_shift_swap`.
- Section 9.3 (`implementation.tex`, lines 51–56): `coarseApprox_add_int_mul_b`,
  `auxZ_add_int_mul_b`, `shiftBPoly`, `coeff_shiftBPoly`, `refinedApprox_add_int_mul_b`,
  `relError_add_int_mul_b`, `refinedApprox_add_b`, `relError_add_b`.

## Formalization Notes

None.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

private lemma rpow_inv_nat_pow_eq {b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ (1 / (b : ℝ))) ^ b = z := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, one_div_mul_cancel hb_ne, Real.rpow_one]

private lemma coeff_comp_C_mul_X (p : ℝ[X]) (a : ℝ) (r : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff r = p.coeff r * a ^ r := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-! ### Polynomial Scaling and Multi-Iteration Acceleration Schemes -/

/-- Value scaling $p'(z) = k p(z)$ of a refinement polynomial by a scalar factor $k$. -/
noncomputable def scalePolyVal (k : ℝ) (p : ℝ[X]) : ℝ[X] := k • p

/-- Argument compensation $p'(z) = p(k^{-b} z)$ counteracting a prior scale factor $k$ on $y_i$.
-/
noncomputable def compensatePolyArg (b : ℕ) (k : ℝ) (p : ℝ[X]) : ℝ[X] :=
  p.comp (Polynomial.C ((k ^ b)⁻¹) * Polynomial.X)

/-- Cumulative scaling factor $K_i = \prod_{j < i} k_j$ applied to iterate $y_i$. -/
def cumScale (k : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ Finset.range i, k j

/-- Simultaneously scaled polynomial sequence $p_i'(z) = k_i p_i(K_i^{-b} z)$. -/
noncomputable def scaleIterPolys (b : ℕ) (k : ℕ → ℝ) (p : ℕ → ℝ[X]) (i : ℕ) : ℝ[X] :=
  scalePolyVal (k i) (compensatePolyArg b (cumScale k i) (p i))

/-- Definitional unfolding of `scalePolyVal`. -/
theorem scalePolyVal_def (k : ℝ) (p : ℝ[X]) : scalePolyVal k p = k • p := rfl

/-- Definitional unfolding of `compensatePolyArg`. -/
theorem compensatePolyArg_def (b : ℕ) (k : ℝ) (p : ℝ[X]) :
    compensatePolyArg b k p = p.comp (Polynomial.C ((k ^ b)⁻¹) * Polynomial.X) := rfl

/-- Definitional unfolding of `cumScale`. -/
theorem cumScale_def (k : ℕ → ℝ) (i : ℕ) : cumScale k i = ∏ j ∈ Finset.range i, k j := rfl

/-- Definitional unfolding of `scaleIterPolys`. -/
theorem scaleIterPolys_def (b : ℕ) (k : ℕ → ℝ) (p : ℕ → ℝ[X]) (i : ℕ) :
    scaleIterPolys b k p i = scalePolyVal (k i) (compensatePolyArg b (cumScale k i) (p i)) := rfl

/-- Pointwise evaluation of `scalePolyVal`. -/
@[simp, grind =]
theorem scalePolyVal_eval (k : ℝ) (p : ℝ[X]) (z : ℝ) :
    (scalePolyVal k p).eval z = k * p.eval z := by
  rw [scalePolyVal_def, Polynomial.eval_smul, smul_eq_mul]

/-- Coefficients of `scalePolyVal`. -/
@[simp, grind =]
theorem coeff_scalePolyVal (k : ℝ) (p : ℝ[X]) (r : ℕ) :
    (scalePolyVal k p).coeff r = k * p.coeff r := by
  rw [scalePolyVal_def, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]

/-- Degree preservation under nonzero value scaling. -/
theorem degree_scalePolyVal {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) :
    (scalePolyVal k p).degree = p.degree := by
  rw [scalePolyVal_def, Polynomial.smul_eq_C_mul, Polynomial.degree_C_mul hk]

/-- Natural degree preservation under nonzero value scaling. -/
theorem natDegree_scalePolyVal {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) :
    (scalePolyVal k p).natDegree = p.natDegree := by
  rw [scalePolyVal_def, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul hk]

/-- Leading coefficient under value scaling. -/
theorem leadingCoeff_scalePolyVal (k : ℝ) (p : ℝ[X]) :
    (scalePolyVal k p).leadingCoeff = k * p.leadingCoeff := by
  by_cases hk : k = 0
  · subst hk; simp [scalePolyVal_def]
  · rw [Polynomial.leadingCoeff, natDegree_scalePolyVal hk p, coeff_scalePolyVal,
      ← Polynomial.leadingCoeff]

/-- Evaluation cancellation $p'(k^b z) = p(z)$ for `compensatePolyArg` when $k \ne 0$. -/
theorem compensatePolyArg_eval (b : ℕ) {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) (z : ℝ) :
    (compensatePolyArg b k p).eval (k ^ b * z) = p.eval z := by
  rw [compensatePolyArg_def, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero b hk), one_mul]

/-- Coefficient scaling formula for argument compensation: degree-$r$ coefficient equals
`p.coeff r / k ^ (r * b)`. -/
theorem coeff_compensatePolyArg (b : ℕ) (k : ℝ) (p : ℝ[X]) (r : ℕ) :
    (compensatePolyArg b k p).coeff r = p.coeff r / k ^ (r * b) := by
  rw [compensatePolyArg_def, coeff_comp_C_mul_X, inv_pow, ← pow_mul, mul_comm b r, div_eq_mul_inv]

/-- Degree preservation under argument compensation for $k \ne 0$. -/
theorem degree_compensatePolyArg (b : ℕ) {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) :
    (compensatePolyArg b k p).degree = p.degree := by
  have hne : (k ^ b)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero b hk)
  rw [compensatePolyArg_def]
  by_cases hp : p = 0
  · simp [hp]
  · have hnat : (p.comp (Polynomial.C ((k ^ b)⁻¹) * Polynomial.X)).natDegree = p.natDegree := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul hne, Polynomial.natDegree_X,
        mul_one]
    have hcomp_ne : p.comp (Polynomial.C ((k ^ b)⁻¹) * Polynomial.X) ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff p.natDegree) h0
      rw [Polynomial.coeff_zero, ← compensatePolyArg_def, coeff_compensatePolyArg,
        div_eq_zero_iff] at hc
      rcases hc with hlead | hpow
      · exact (Polynomial.leadingCoeff_ne_zero.mpr hp) hlead
      · exact pow_ne_zero _ hk hpow
    rw [Polynomial.degree_eq_natDegree hcomp_ne, Polynomial.degree_eq_natDegree hp, hnat]

/-- Natural degree preservation under argument compensation for $k \ne 0$. -/
theorem natDegree_compensatePolyArg (b : ℕ) {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) :
    (compensatePolyArg b k p).natDegree = p.natDegree := by
  rw [compensatePolyArg_def, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul (inv_ne_zero (pow_ne_zero b hk)), Polynomial.natDegree_X, mul_one]

/-- Leading coefficient formula under argument compensation for $k \ne 0$. -/
theorem leadingCoeff_compensatePolyArg (b : ℕ) {k : ℝ} (hk : k ≠ 0) (p : ℝ[X]) :
    (compensatePolyArg b k p).leadingCoeff = p.leadingCoeff / k ^ (p.natDegree * b) := by
  rw [Polynomial.leadingCoeff, natDegree_compensatePolyArg b hk p, coeff_compensatePolyArg,
    ← Polynomial.leadingCoeff]

/-- Base value of `cumScale`. -/
@[simp, grind =]
theorem cumScale_zero (k : ℕ → ℝ) : cumScale k 0 = 1 := by simp [cumScale_def]

/-- Recursive step of `cumScale`. -/
@[simp, grind =]
theorem cumScale_succ (k : ℕ → ℝ) (i : ℕ) : cumScale k (i + 1) = cumScale k i * k i := by
  rw [cumScale_def, cumScale_def, Finset.prod_range_succ]

/-- `cumScale k i` is nonzero whenever `k j ≠ 0` for all $j < i$. -/
theorem cumScale_ne_zero {k : ℕ → ℝ} {i : ℕ} (hk : ∀ j < i, k j ≠ 0) : cumScale k i ≠ 0 := by
  rw [cumScale_def]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ hk j (Finset.mem_range.mp hj)

/-- `cumScale k i` is positive whenever `0 < k j` for all $j < i$. -/
theorem cumScale_pos {k : ℕ → ℝ} {i : ℕ} (hk : ∀ j < i, 0 < k j) : 0 < cumScale k i := by
  rw [cumScale_def]
  exact Finset.prod_pos fun j hj ↦ hk j (Finset.mem_range.mp hj)

/-- Degree preservation for `scaleIterPolys`. -/
theorem degree_scaleIterPolys (b : ℕ) {k : ℕ → ℝ} (p : ℕ → ℝ[X]) {i : ℕ}
    (hk : ∀ j ≤ i, k j ≠ 0) : (scaleIterPolys b k p i).degree = (p i).degree := by
  rw [scaleIterPolys_def, degree_scalePolyVal (hk i le_rfl),
    degree_compensatePolyArg b (cumScale_ne_zero fun j hj ↦ hk j hj.le)]

/-- Natural degree preservation for `scaleIterPolys`. -/
theorem natDegree_scaleIterPolys (b : ℕ) {k : ℕ → ℝ} (p : ℕ → ℝ[X]) {i : ℕ}
    (hk : ∀ j ≤ i, k j ≠ 0) : (scaleIterPolys b k p i).natDegree = (p i).natDegree := by
  rw [scaleIterPolys_def, natDegree_scalePolyVal (hk i le_rfl),
    natDegree_compensatePolyArg b (cumScale_ne_zero fun j hj ↦ hk j hj.le)]

/-- Leading coefficient formula for `scaleIterPolys`. -/
theorem leadingCoeff_scaleIterPolys (b : ℕ) {k : ℕ → ℝ} (p : ℕ → ℝ[X]) {i : ℕ}
    (hk : ∀ j < i, k j ≠ 0) :
    (scaleIterPolys b k p i).leadingCoeff =
      k i * (p i).leadingCoeff / (cumScale k i) ^ ((p i).natDegree * b) := by
  rw [scaleIterPolys_def, leadingCoeff_scalePolyVal,
    leadingCoeff_compensatePolyArg b (cumScale_ne_zero hk), mul_div_assoc]

/-- Under nonzero polynomial scaling `scaleIterPolys b k p`, intermediate iterates scale by
`cumScale k i`. -/
theorem iterApprox_scaleIterPolys (a b : ℕ) (c : ℝ) {k : ℕ → ℝ} (p : ℕ → ℝ[X]) {m : ℕ}
    (hk : ∀ j < m, k j ≠ 0) (x : ℝ) :
    ∀ i ≤ m,
      iterApprox a b c (scaleIterPolys b k p) i x = cumScale k i * iterApprox a b c p i x := by
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have hi_lt : i < m := Nat.lt_of_succ_le hi
    have hK_ne : cumScale k i ≠ 0 := cumScale_ne_zero fun j hj ↦ hk j (hj.trans hi_lt)
    have hz_eq :
        iterAuxZ a b c (scaleIterPolys b k p) i x = (cumScale k i) ^ b * iterAuxZ a b c p i x := by
      rw [iterAuxZ_def, ih hi_lt.le, mul_pow, iterAuxZ_def]; ring
    rw [iterApprox_succ, ih hi_lt.le, hz_eq, scaleIterPolys_def, scalePolyVal_eval,
      compensatePolyArg_eval b hK_ne, cumScale_succ, iterApprox_succ]; ring

/-- Under nonzero polynomial scaling, intermediate auxiliary variables scale by `(cumScale k i)^b`.
-/
theorem iterAuxZ_scaleIterPolys (a b : ℕ) (c : ℝ) {k : ℕ → ℝ} (p : ℕ → ℝ[X]) {m : ℕ}
    (hk : ∀ j < m, k j ≠ 0) (x : ℝ) {i : ℕ} (hi : i ≤ m) :
    iterAuxZ a b c (scaleIterPolys b k p) i x = (cumScale k i) ^ b * iterAuxZ a b c p i x := by
  rw [iterAuxZ_def, iterApprox_scaleIterPolys a b c p hk x i hi, mul_pow, iterAuxZ_def]; ring

/-- **Scaling invariance of the final FRGR iterate**: if $\prod_{j=0}^{m-1} k_j = 1$ with all
$k_j \ne 0$, then `scaleIterPolys b k p` produces the exact same $m$-th iterate as `p`. -/
theorem iterApprox_scaleIterPolys_of_prod_eq_one (a b : ℕ) (c : ℝ) {k : ℕ → ℝ} (p : ℕ → ℝ[X])
    {m : ℕ} (hk : ∀ j < m, k j ≠ 0) (hprod : ∏ j ∈ Finset.range m, k j = 1) (x : ℝ) :
    iterApprox a b c (scaleIterPolys b k p) m x = iterApprox a b c p m x := by
  rw [iterApprox_scaleIterPolys a b c p hk x m le_rfl, cumScale_def, hprod, one_mul]

/-- **Scaling invariance of the final FRGR relative error**: if $\prod_{j=0}^{m-1} k_j = 1$ with
all $k_j \ne 0$, then `scaleIterPolys b k p` produces the exact same $m$-th relative error as `p`.
-/
theorem iterRelError_scaleIterPolys_of_prod_eq_one (a b : ℕ) (c : ℝ) {k : ℕ → ℝ} (p : ℕ → ℝ[X])
    {m : ℕ} (hk : ∀ j < m, k j ≠ 0) (hprod : ∏ j ∈ Finset.range m, k j = 1) (x : ℝ) :
    iterRelError a b c (scaleIterPolys b k p) m x = iterRelError a b c p m x := by
  rw [iterRelError_def, iterRelError_def,
    iterApprox_scaleIterPolys_of_prod_eq_one a b c p hk hprod x]

private noncomputable def forwardCumScale (b : ℕ) (p : ℕ → ℝ[X]) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 =>
    let K := forwardCumScale b p s i
    K * (s i * K ^ ((p i).natDegree * b) / (p i).leadingCoeff)

private lemma forwardCumScale_ne_zero (b : ℕ) (p : ℕ → ℝ[X]) (s : ℕ → ℝ) {n : ℕ}
    (hp : ∀ i < n, p i ≠ 0) (hs : ∀ i < n, s i ≠ 0) :
    ∀ i ≤ n, forwardCumScale b p s i ≠ 0 := by
  intro i hi
  induction i with
  | zero => exact one_ne_zero
  | succ i ih =>
    have hi_lt : i < n := Nat.lt_of_succ_le hi
    have hK := ih hi_lt.le
    exact mul_ne_zero hK (div_ne_zero (mul_ne_zero (hs i hi_lt) (pow_ne_zero _ hK))
      (Polynomial.leadingCoeff_ne_zero.mpr (hp i hi_lt)))

/-- **Acceleration Scheme 1 (forward prescription of $m - 1$ leading coefficients)**: for any
$m \ge 1$ and nonzero targets $s_0, \dots, s_{m-2}$, there exists a unit-product scaling leaving
$y_m$ unchanged and setting the leading coefficient of $p_i'$ ($i < m - 1$) to $s_i$. -/
theorem exists_scaleIterPolys_leadingCoeff_init (b : ℕ) {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℝ[X]}
    (hp : ∀ i < m, p i ≠ 0) {s : ℕ → ℝ} (hs : ∀ i < m - 1, s i ≠ 0) :
    ∃ k : ℕ → ℝ,
      (∀ i < m, k i ≠ 0) ∧ (∏ i ∈ Finset.range m, k i = 1) ∧
      (∀ i < m - 1, (scaleIterPolys b k p i).degree = (p i).degree ∧
        (scaleIterPolys b k p i).leadingCoeff = s i) := by
  let K := forwardCumScale b p s
  let k : ℕ → ℝ := fun i ↦
    if i < m - 1 then s i * (K i) ^ ((p i).natDegree * b) / (p i).leadingCoeff
    else (K (m - 1))⁻¹
  have hK_ne : ∀ i ≤ m - 1, K i ≠ 0 :=
    forwardCumScale_ne_zero b p s (fun i hi ↦ hp i (by omega)) hs
  have hcum : ∀ i ≤ m - 1, cumScale k i = K i := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi_lt : i < m - 1 := Nat.lt_of_succ_le hi
      rw [cumScale_succ, ih hi_lt.le]
      dsimp only [k]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi_lt h)]; rfl
  have hk_ne : ∀ i < m, k i ≠ 0 := fun i hi ↦ by
    dsimp only [k]; split_ifs with hlt
    · exact div_ne_zero (mul_ne_zero (hs i hlt) (pow_ne_zero _ (hK_ne i hlt.le)))
        (Polynomial.leadingCoeff_ne_zero.mpr (hp i hi))
    · exact inv_ne_zero (hK_ne (m - 1) le_rfl)
  refine ⟨k, hk_ne, ?_, ?_⟩
  · have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    rw [hm_eq, Finset.prod_range_succ, ← cumScale_def, hcum (m - 1) le_rfl]
    dsimp only [k]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl _)),
      mul_inv_cancel₀ (hK_ne (m - 1) le_rfl)]
  · intro i hi
    have hdeg := degree_scaleIterPolys b p (i := i) (fun j hj ↦ hk_ne j (by omega))
    have hlead := leadingCoeff_scaleIterPolys b p (i := i) (fun j hj ↦ hk_ne j (by omega))
    rw [hcum i hi.le] at hlead
    dsimp only [k] at hlead
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)] at hlead
    have hL : (p i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hp i (by omega))
    have hKp : (K i) ^ ((p i).natDegree * b) ≠ 0 := pow_ne_zero _ (hK_ne i hi.le)
    refine ⟨hdeg, ?_⟩; rw [hlead]; field_simp [hL, hKp]

/-- Corollary of Acceleration Scheme 1: the first $m - 1$ refinement polynomials can simultaneously
be made monic (`Polynomial.Monic`) without changing $y_m$. -/
theorem exists_scaleIterPolys_monic_init (b : ℕ) {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℝ[X]}
    (hp : ∀ i < m, p i ≠ 0) :
    ∃ k : ℕ → ℝ,
      (∀ i < m, k i ≠ 0) ∧ (∏ i ∈ Finset.range m, k i = 1) ∧
      (∀ i < m - 1, (scaleIterPolys b k p i).Monic) := by
  obtain ⟨k, hk_ne, hprod, hlead⟩ := exists_scaleIterPolys_leadingCoeff_init b hm hp
    (s := fun _ ↦ 1) (fun _ _ ↦ one_ne_zero)
  exact ⟨k, hk_ne, hprod, fun i hi ↦ (hlead i hi).2⟩

/-- Corollary of Acceleration Scheme 1: the first $m - 1$ refinement polynomials can simultaneously
be made signed monic (`IsSignedMonic ((p i).natDegree)`) without changing $y_m$. -/
theorem exists_scaleIterPolys_signedMonic_init (b : ℕ) {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℝ[X]}
    (hp : ∀ i < m, p i ≠ 0) :
    ∃ k : ℕ → ℝ,
      (∀ i < m, k i ≠ 0) ∧ (∏ i ∈ Finset.range m, k i = 1) ∧
      (∀ i < m - 1, IsSignedMonic (p i).natDegree (scaleIterPolys b k p i)) := by
  obtain ⟨k, hk_ne, hprod, hlead⟩ := exists_scaleIterPolys_leadingCoeff_init b hm hp
    (s := fun i ↦ (-1 : ℝ) ^ (p i).natDegree) (fun i _ ↦ pow_ne_zero _ (by norm_num))
  refine ⟨k, hk_ne, hprod, fun i hi ↦ ?_⟩
  rw [isSignedMonic_iff, (hlead i hi).1, (hlead i hi).2,
    Polynomial.degree_eq_natDegree (hp i (by omega))]
  exact ⟨rfl, rfl⟩

private def tailExp (b : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | i + 2 => (1 + n (i + 1) * b) * tailExp b n (i + 1)

private noncomputable def tailBase (b : ℕ) (p : ℕ → ℝ[X]) (s : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | i + 2 =>
    (tailBase b p s (i + 1)) ^ (1 + (p (i + 1)).natDegree * b) *
      (s (i + 1) / (p (i + 1)).leadingCoeff)

private lemma tailExp_pos (b : ℕ) (n : ℕ → ℕ) : ∀ i, 1 ≤ i → 0 < tailExp b n i := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    induction i with
    | zero => exact zero_lt_one
    | succ i ih =>
      have h1 : 0 < 1 + n (i + 1) * b := by omega
      exact mul_pos h1 (ih (by omega))

private lemma tailBase_pos (b : ℕ) (p : ℕ → ℝ[X]) (s : ℕ → ℝ) {m : ℕ}
    (hs : ∀ i, 1 ≤ i → i < m → 0 < s i / (p i).leadingCoeff) :
    ∀ i ≤ m, 0 < tailBase b p s i := by
  intro i hi
  cases i with
  | zero => exact zero_lt_one
  | succ i =>
    induction i with
    | zero => exact zero_lt_one
    | succ i ih =>
      exact mul_pos (pow_pos (ih (by omega)) _) (hs (i + 1) (by omega) (by omega))

/-- **Acceleration Scheme 1 (tail prescription of $m - 1$ leading coefficients)**: for any $m \ge 1$
and target signs $s_1, \dots, s_{m-1}$ matching the signs of the leading coefficients of
$p_1, \dots, p_{m-1}$, there exists a positive unit-product scaling leaving $y_m$ unchanged while
setting the leading coefficient of each tail polynomial $p_i'$ ($1 \le i < m$) to $s_i$. -/
theorem exists_scaleIterPolys_unit_leadingCoeff_tail (b : ℕ) {m : ℕ} (hm : 1 ≤ m) {p : ℕ → ℝ[X]}
    (hp : ∀ i < m, p i ≠ 0) {s : ℕ → ℝ}
    (hs : ∀ i, 1 ≤ i → i < m → 0 < s i * (p i).leadingCoeff) :
    ∃ k : ℕ → ℝ,
      (∀ i < m, 0 < k i) ∧ (∏ i ∈ Finset.range m, k i = 1) ∧
      (∀ i, 1 ≤ i → i < m →
        (scaleIterPolys b k p i).degree = (p i).degree ∧
        (scaleIterPolys b k p i).leadingCoeff = s i) := by
  have hs_div : ∀ i, 1 ≤ i → i < m → 0 < s i / (p i).leadingCoeff := by
    intro i hi1 him
    have hL := Polynomial.leadingCoeff_ne_zero.mpr (hp i him)
    have heq : s i / (p i).leadingCoeff =
        (s i * (p i).leadingCoeff) / ((p i).leadingCoeff) ^ 2 := by field_simp [hL]
    rw [heq]
    exact div_pos (hs i hi1 him) (sq_pos_of_ne_zero hL)
  let E := tailExp b (fun j ↦ (p j).natDegree)
  let B := tailBase b p s
  have hEm_pos : 0 < E m := tailExp_pos b _ m hm
  have hB_pos : ∀ i ≤ m, 0 < B i := tailBase_pos b p s hs_div
  have hBm_pos : 0 < B m := hB_pos m le_rfl
  let t : ℝ := (B m) ^ (-(1 / (E m : ℝ)))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hBm_pos _
  let k : ℕ → ℝ := fun i ↦
    if i = 0 then t
    else s i * (t ^ E i * B i) ^ ((p i).natDegree * b) / (p i).leadingCoeff
  have hcum : ∀ i, 1 ≤ i → i ≤ m → cumScale k i = t ^ E i * B i := by
    intro i hi1 him
    cases i with
    | zero => omega
    | succ i =>
      induction i with
      | zero =>
        simp only [cumScale_succ, cumScale_zero, one_mul, k, ↓reduceIte, E, B, tailExp, tailBase,
          pow_one, mul_one]
      | succ i ih =>
        rw [cumScale_succ, ih (by omega) (by omega)]
        dsimp only [k]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero i))]
        have hE_eq : E (i + 2) = (1 + (p (i + 1)).natDegree * b) * E (i + 1) := rfl
        have hB_eq : B (i + 2) =
            B (i + 1) ^ (1 + (p (i + 1)).natDegree * b) *
              (s (i + 1) / (p (i + 1)).leadingCoeff) := rfl
        rw [hE_eq, hB_eq, mul_pow, ← pow_mul, one_add_mul, pow_add, pow_add, pow_one]
        ring
  have hk_pos : ∀ i < m, 0 < k i := fun i hi ↦ by
    dsimp only [k]; split_ifs with h0
    · exact ht_pos
    · have heq : s i * (t ^ E i * B i) ^ ((p i).natDegree * b) / (p i).leadingCoeff =
          (s i / (p i).leadingCoeff) * (t ^ E i * B i) ^ ((p i).natDegree * b) := by ring
      rw [heq]
      exact mul_pos (hs_div i (Nat.pos_of_ne_zero h0) hi)
        (pow_pos (mul_pos (pow_pos ht_pos _) (hB_pos i hi.le)) _)
  refine ⟨k, hk_pos, ?_, ?_⟩
  · rw [← cumScale_def, hcum m hm le_rfl]
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBm_pos.le]
    have hexp : -(1 / (E m : ℝ)) * (E m : ℝ) = -1 := by
      have hne : (E m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEm_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hBm_pos.ne']
  · intro i hi1 him
    have hdeg := degree_scaleIterPolys b p (i := i) (fun j hj ↦ (hk_pos j (by omega)).ne')
    have hlead :=
      leadingCoeff_scaleIterPolys b p (i := i) (fun j hj ↦ (hk_pos j (by omega)).ne')
    rw [hcum i hi1 him.le] at hlead
    dsimp only [k] at hlead
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))] at hlead
    have hL : (p i).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hp i him)
    have hKp : (t ^ E i * B i) ^ ((p i).natDegree * b) ≠ 0 :=
      (pow_pos (mul_pos (pow_pos ht_pos _) (hB_pos i him.le)) _).ne'
    refine ⟨hdeg, ?_⟩; rw [hlead]; field_simp [hL, hKp]

/-- **Explicit 2-iteration signed-monic scaling** (generalizing `FRSR_IterFast`): for
$p_1(z) = d_0 + d_1 z$ ($d_1 < 0$), choosing $k_0 = (-d_1)^{1/(b+1)}$ and $k_1 = k_0^{-1}$
preserves $y_2(x)$ while turning $p_1$ into $d_0 / k_0 - z$. -/
theorem frsr_two_iter_signedMonic_scale (a b : ℕ) (c d₀ : ℝ) {d₁ : ℝ} (hd₁ : d₁ < 0)
    (p : ℕ → ℝ[X]) (hp₁ : p 1 = Polynomial.C d₀ + Polynomial.C d₁ * Polynomial.X) :
    let k₀ : ℝ := (-d₁) ^ (1 / ((b + 1 : ℕ) : ℝ))
    let k : ℕ → ℝ := fun i ↦ if i = 0 then k₀ else k₀⁻¹
    0 < k₀ ∧
      scaleIterPolys b k p 1 = Polynomial.C (d₀ / k₀) - Polynomial.X ∧
      IsSignedMonic 1 (scaleIterPolys b k p 1) ∧
      ∀ x, iterApprox a b c (scaleIterPolys b k p) 2 x = iterApprox a b c p 2 x := by
  intro k₀ k
  have hd₁_pos : 0 < -d₁ := by linarith
  have hk₀_pos : 0 < k₀ := Real.rpow_pos_of_pos hd₁_pos _
  have hk₀_pow : k₀ ^ (b + 1) = -d₁ := rpow_inv_nat_pow_eq (Nat.succ_pos b) hd₁_pos.le
  have hk_ne : ∀ j < 2, k j ≠ 0 := fun j _ ↦ by
    dsimp only [k]; split_ifs; exacts [hk₀_pos.ne', inv_ne_zero hk₀_pos.ne']
  have hprod : ∏ j ∈ Finset.range 2, k j = 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    dsimp only [k]; simp [mul_inv_cancel₀ hk₀_pos.ne']
  have hpoly1 : scaleIterPolys b k p 1 = Polynomial.C (d₀ / k₀) - Polynomial.X := by
    have hK1 : cumScale k 1 = k₀ := by rw [cumScale_def, Finset.prod_range_one]; simp [k]
    have hk1 : k 1 = k₀⁻¹ := by simp [k]
    rw [scaleIterPolys_def, scalePolyVal_def, compensatePolyArg_def, hK1, hk1, hp₁,
      Polynomial.smul_eq_C_mul, Polynomial.add_comp, Polynomial.C_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_comp, mul_add, ← mul_assoc, ← map_mul, ← mul_assoc,
      ← map_mul, ← map_mul]
    have hc0 : k₀⁻¹ * d₀ = d₀ / k₀ := by rw [div_eq_inv_mul]
    have hc1 : k₀⁻¹ * d₁ * (k₀ ^ b)⁻¹ = -1 := by
      have hpow : k₀ * k₀ ^ b = -d₁ := by rw [← pow_succ', hk₀_pow]
      have hne : k₀ ^ b ≠ 0 := pow_ne_zero b hk₀_pos.ne'
      field_simp [hk₀_pos.ne', hne]; linarith
    rw [hc0, hc1, map_neg, map_one, neg_one_mul, sub_eq_add_neg]
  have hsm : IsSignedMonic 1 (scaleIterPolys b k p 1) := by
    rw [hpoly1, isSignedMonic_iff_exists_sub le_rfl]
    exact ⟨Polynomial.C (d₀ / k₀), Polynomial.mem_degreeLE.mpr Polynomial.degree_C_le,
      by simp [sub_eq_add_neg, add_comm]⟩
  exact ⟨hk₀_pos, hpoly1, hsm,
    fun x ↦ iterApprox_scaleIterPolys_of_prod_eq_one a b c p hk_ne hprod x⟩

private def sharedExp (b : ℕ) (n : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (1 + n i * b) * sharedExp b n i + n i

private noncomputable def sharedBase (b : ℕ) (p : ℕ → ℝ[X]) : ℕ → ℝ
  | 0 => 1
  | i + 1 => (sharedBase b p i) ^ (1 + (p i).natDegree * b) / |(p i).leadingCoeff|

private lemma sharedExp_pos (b : ℕ) (n : ℕ → ℕ) {m : ℕ} (hpos : ∃ i < m, 0 < n i) :
    0 < sharedExp b n m := by
  induction m with
  | zero => obtain ⟨i, hi, _⟩ := hpos; omega
  | succ m ih =>
    obtain ⟨i, hi, hni⟩ := hpos
    have hstep : sharedExp b n (m + 1) = (1 + n m * b) * sharedExp b n m + n m := rfl
    rw [hstep]
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlt
    · omega
    · have h1 : 0 < 1 + n m * b := by omega
      exact Nat.add_pos_left (Nat.mul_pos h1 (ih ⟨i, hlt, hni⟩)) _

private lemma sharedBase_pos (b : ℕ) (p : ℕ → ℝ[X]) {m : ℕ} (hp : ∀ i < m, p i ≠ 0) :
    ∀ i ≤ m, 0 < sharedBase b p i := by
  intro i hi
  induction i with
  | zero => exact zero_lt_one
  | succ i ih =>
    have hi_lt : i < m := Nat.lt_of_succ_le hi
    exact div_pos (pow_pos (ih hi_lt.le) _)
      (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hp i hi_lt)))

/-- **Acceleration Scheme 2 (shared $u x^a$ leading-factor scaling)**: for any $m \ge 1$ and
nonzero polynomials with at least one nonconstant polynomial, there exist $u > 0$ and a positive
unit-product scaling leaving $y_m$ unchanged such that every $p_i'$ ($i < m$) satisfies
$|{\mathrm{lc}}(p_i')| = u^{\deg p_i}$. -/
theorem exists_scaleIterPolys_shared_factor (b : ℕ) {m : ℕ} {p : ℕ → ℝ[X]}
    (hp : ∀ i < m, p i ≠ 0) (hdeg : ∃ i < m, 0 < (p i).natDegree) :
    ∃ u : ℝ, 0 < u ∧
      ∃ k : ℕ → ℝ,
        (∀ i < m, 0 < k i) ∧ (∏ i ∈ Finset.range m, k i = 1) ∧
        (∀ i < m,
          (scaleIterPolys b k p i).natDegree = (p i).natDegree ∧
          |(scaleIterPolys b k p i).leadingCoeff| = u ^ (p i).natDegree) := by
  let E := sharedExp b (fun j ↦ (p j).natDegree)
  let B := sharedBase b p
  have hEm_pos : 0 < E m := sharedExp_pos b _ hdeg
  have hB_pos : ∀ i ≤ m, 0 < B i := sharedBase_pos b p hp
  have hBm_pos : 0 < B m := hB_pos m le_rfl
  let u : ℝ := (B m) ^ (-(1 / (E m : ℝ)))
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hBm_pos _
  let k : ℕ → ℝ := fun i ↦
    u ^ (p i).natDegree * (u ^ E i * B i) ^ ((p i).natDegree * b) / |(p i).leadingCoeff|
  have hcum : ∀ i ≤ m, cumScale k i = u ^ E i * B i := by
    intro i hi
    induction i with
    | zero => simp [E, B, sharedExp, sharedBase]
    | succ i ih =>
      have hi_lt : i < m := Nat.lt_of_succ_le hi
      rw [cumScale_succ, ih hi_lt.le]
      dsimp only [k]
      have hE_eq : E (i + 1) = (1 + (p i).natDegree * b) * E i + (p i).natDegree := rfl
      have hB_eq : B (i + 1) = B i ^ (1 + (p i).natDegree * b) / |(p i).leadingCoeff| := rfl
      rw [hE_eq, hB_eq, mul_pow, ← pow_mul, pow_add, one_add_mul, pow_add, pow_add, pow_one]
      ring
  have hk_pos : ∀ i < m, 0 < k i := fun i hi ↦ by
    dsimp only [k]
    exact div_pos (mul_pos (pow_pos hu_pos _)
      (pow_pos (mul_pos (pow_pos hu_pos _) (hB_pos i hi.le)) _))
      (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hp i hi)))
  refine ⟨u, hu_pos, k, hk_pos, ?_, ?_⟩
  · rw [← cumScale_def, hcum m le_rfl]
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBm_pos.le]
    have hexp : -(1 / (E m : ℝ)) * (E m : ℝ) = -1 := by
      have hne : (E m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hEm_pos.ne'
      field_simp [hne]
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hBm_pos.ne']
  · intro i hi
    have hnat := natDegree_scaleIterPolys b p (i := i) (fun j hj ↦ (hk_pos j (by omega)).ne')
    have hlead :=
      leadingCoeff_scaleIterPolys b p (i := i) (fun j hj ↦ (hk_pos j (by omega)).ne')
    rw [hcum i hi.le] at hlead
    refine ⟨hnat, ?_⟩
    rw [hlead, abs_div, abs_mul, abs_of_pos (hk_pos i hi),
      abs_of_pos (pow_pos (mul_pos (pow_pos hu_pos _) (hB_pos i hi.le)) _)]
    dsimp only [k]
    have hL : |(p i).leadingCoeff| ≠ 0 :=
      (abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hp i hi))).ne'
    have hKp : (u ^ E i * B i) ^ ((p i).natDegree * b) ≠ 0 :=
      (pow_pos (mul_pos (pow_pos hu_pos _) (hB_pos i hi.le)) _).ne'
    field_simp [hL, hKp]

/-- Rewriting a polynomial $q$ with $|{\mathrm{lc}}(q)| = u^{\deg q}$ ($u > 0$) in terms of
$v = (u x^a) y^b$ gives $\widetilde{q}(v) = q(u^{-1} v)$ with unit leading-coefficient magnitude
$|{\mathrm{lc}}(\widetilde{q})| = 1$ and $\widetilde{q}((u x^a) y^b) = q(x^a y^b)$. -/
theorem eval_shared_factor_reduction {q : ℝ[X]} {u : ℝ} (hu : 0 < u)
    (hlead : |q.leadingCoeff| = u ^ q.natDegree) (a b : ℕ) (x y : ℝ) :
    let qScaled : ℝ[X] := q.comp (Polynomial.C u⁻¹ * Polynomial.X)
    qScaled.natDegree = q.natDegree ∧
      |qScaled.leadingCoeff| = 1 ∧
      qScaled.eval ((u * x ^ a) * y ^ b) = q.eval (x ^ a * y ^ b) := by
  intro qScaled
  have hcomp : qScaled = compensatePolyArg 1 u q := by rw [compensatePolyArg_def, pow_one]
  refine ⟨by rw [hcomp, natDegree_compensatePolyArg 1 hu.ne' q], ?_, ?_⟩
  · rw [hcomp, leadingCoeff_compensatePolyArg 1 hu.ne' q, mul_one, abs_div, hlead,
      abs_of_pos (pow_pos hu _), div_self (pow_pos hu _).ne']
  · have harg : (u * x ^ a) * y ^ b = u ^ 1 * (x ^ a * y ^ b) := by ring
    rw [hcomp, harg, compensatePolyArg_eval 1 hu.ne' q]

/-! ### Refactored FRSR Implementations and Shift-by-$b$ Dyadic Scaling -/

/-- Algebraic equivalence of all 9 floating-point parenthesizations of $c_1 x y^2$. -/
theorem frsr_mul_reordering_equiv (c₁ x y : ℝ) :
    ((c₁ * x) * y) * y = c₁ * (x * y ^ 2) ∧ ((c₁ * y) * x) * y = c₁ * (x * y ^ 2) ∧
      ((c₁ * y) * y) * x = c₁ * (x * y ^ 2) ∧ ((x * y) * c₁) * y = c₁ * (x * y ^ 2) ∧
      ((x * y) * y) * c₁ = c₁ * (x * y ^ 2) ∧ ((y * y) * c₁) * x = c₁ * (x * y ^ 2) ∧
      ((y * y) * x) * c₁ = c₁ * (x * y ^ 2) ∧ (c₁ * x) * (y * y) = c₁ * (x * y ^ 2) ∧
      (c₁ * y) * (x * y) = c₁ * (x * y ^ 2) :=
  ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Algebraic equivalence of the 2 Kadlec Form A refactorings (`w = c₁' * y` with $c_1' = -c_1$
and $c_0' = -c_0 / c_1$) with $y (c_0 + c_1 x y^2)$. -/
theorem frsr_kadlec_formA (c₀ : ℝ) {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (x y : ℝ) :
    let c₁' := -c₁
    let c₀' := -c₀ / c₁
    let w := c₁' * y
    w * (c₀' - x * y * y) = y * (c₀ + c₁ * (x * y ^ 2)) ∧
      w * (c₀' - y * y * x) = y * (c₀ + c₁ * (x * y ^ 2)) := by
  intro c₁' c₀' w
  dsimp only [w, c₀', c₁']
  constructor <;> (field_simp [hc₁]; ring)

/-- Algebraic equivalence of the 3 Kadlec Form B refactorings (`w = c₁' * y` with
$c_1' = \sqrt{-c_1}$ and $c_0' = c_0 / c_1'$) with $y (c_0 + c_1 x y^2)$ for $c_1 < 0$. -/
theorem frsr_kadlec_formB (c₀ : ℝ) {c₁ : ℝ} (hc₁ : c₁ < 0) (x y : ℝ) :
    let c₁' := Real.sqrt (-c₁)
    let c₀' := c₀ / c₁'
    let w := c₁' * y
    w * (c₀' - x * y * w) = y * (c₀ + c₁ * (x * y ^ 2)) ∧
      w * (c₀' - x * w * y) = y * (c₀ + c₁ * (x * y ^ 2)) ∧
      w * (c₀' - y * w * x) = y * (c₀ + c₁ * (x * y ^ 2)) := by
  intro c₁' c₀' w
  have hc₁'_pos : 0 < c₁' := Real.sqrt_pos.mpr (by linarith)
  have hsq : c₁' ^ 2 = -c₁ := Real.sq_sqrt (by linarith)
  dsimp only [w, c₀']
  refine ⟨?_, ?_, ?_⟩ <;>
    (field_simp [hc₁'_pos.ne']
     calc
       y * (c₀ - c₁' ^ 2 * y ^ 2 * x) = y * (c₀ - (-c₁) * y ^ 2 * x) := by rw [hsq]
       _ = y * (c₀ + y ^ 2 * x * c₁) := by ring)

/-- Algebraic equivalence of the 2 Kadlec Form C refactorings (`w = c₁' * y` with
$c_1' = (-c_1)^{1/3}$ and $c_0' = c_0 / c_1'$) with $y (c_0 + c_1 x y^2)$ for $c_1 < 0$. -/
theorem frsr_kadlec_formC (c₀ : ℝ) {c₁ : ℝ} (hc₁ : c₁ < 0) (x y : ℝ) :
    let c₁' := (-c₁) ^ (1 / (3 : ℝ))
    let c₀' := c₀ / c₁'
    let w := c₁' * y
    w * (c₀' - x * w * w) = y * (c₀ + c₁ * (x * y ^ 2)) ∧
      w * (c₀' - w * w * x) = y * (c₀ + c₁ * (x * y ^ 2)) := by
  intro c₁' c₀' w
  have hc₁'_pos : 0 < c₁' := Real.rpow_pos_of_pos (by linarith) _
  have hcube : c₁' ^ 3 = -c₁ := rpow_inv_nat_pow_eq (by norm_num) (by linarith)
  dsimp only [w, c₀']
  constructor <;>
    (field_simp [hc₁'_pos.ne']
     calc
       y * (c₀ - c₁' ^ 3 * y ^ 2 * x) = y * (c₀ - (-c₁) * y ^ 2 * x) := by rw [hcube]
       _ = y * (c₀ + y ^ 2 * x * c₁) := by ring)

/-- Algebraic identity $(2 C - X') / 2 = C - X' / 2$. -/
theorem sub_half_eq_half_sub (C X' : ℝ) : (2 * C - X') / 2 = C - X' / 2 := by ring

/-- Swapping the right shift and subtraction with doubled magic constant $2 C$ reproduces the
exact FRSR coarse approximation. -/
theorem bitInterpFloat_frsr_shift_swap (kMant kBias : ℕ) (c x : ℝ) :
    bitInterpFloat kMant kBias
        ((2 * magicConstant 1 2 kMant kBias c - bitInterpInt kMant kBias x) / 2) =
      coarseApprox 1 2 c x := by
  have harg :
      (2 * magicConstant 1 2 kMant kBias c - bitInterpInt kMant kBias x) / 2 =
        magicConstant 1 2 kMant kBias c -
          ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) * bitInterpInt kMant kBias x := by norm_num; ring
  rw [harg]
  exact bitInterpFloat_magicConstant_eq_coarseApprox (by norm_num : (2 : ℕ) ≠ 0) c x

/-- Shifting $c$ by $m b$ ($m \in \mathbb{Z}$) scales `coarseApprox` by $2^m$. -/
theorem coarseApprox_add_int_mul_b {a b : ℕ} (hb : b ≠ 0) (c x : ℝ) (m : ℤ) :
    coarseApprox a b (c + (m : ℝ) * (b : ℝ)) x = (2 : ℝ) ^ m * coarseApprox a b c x := by
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  rw [coarseApprox_def, coarseApprox_def, pseudologY_def, pseudologY_def]
  have harg :
      (c + (m : ℝ) * (b : ℝ) - (a : ℝ) * pseudolog x) / (b : ℝ) =
        (c - (a : ℝ) * pseudolog x) / (b : ℝ) + (m : ℝ) := by field_simp [hb']; ring
  rw [harg, pseudologInv_add_int]

/-- Shifting $c$ by $m b$ ($m \in \mathbb{Z}$) scales `auxZ` by $2^{m b}$. -/
theorem auxZ_add_int_mul_b {a b : ℕ} (hb : b ≠ 0) (c x : ℝ) (m : ℤ) :
    auxZ a b (c + (m : ℝ) * (b : ℝ)) x = (2 : ℝ) ^ (m * (b : ℤ)) * auxZ a b c x := by
  rw [auxZ_def, auxZ_def, coarseApprox_add_int_mul_b hb, mul_pow, ← zpow_natCast ((2 : ℝ) ^ m),
    ← zpow_mul]
  ring

/-- Dyadically rescaled polynomial $p'(z) = 2^{-m} p(2^{-m b} z)$ compensating a shift of $c$ by
$m b$ via exact power-of-two coefficient scaling. -/
noncomputable def shiftBPoly (m : ℤ) (b : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ((2 : ℝ) ^ (-m)) • p.comp (Polynomial.C ((2 : ℝ) ^ (-(m * (b : ℤ)))) * Polynomial.X)

/-- Definitional unfolding of `shiftBPoly`. -/
theorem shiftBPoly_def (m : ℤ) (b : ℕ) (p : ℝ[X]) :
    shiftBPoly m b p =
      ((2 : ℝ) ^ (-m)) • p.comp (Polynomial.C ((2 : ℝ) ^ (-(m * (b : ℤ)))) * Polynomial.X) := rfl

/-- Exact power-of-two coefficient formula for `shiftBPoly`: each degree-$r$ coefficient of $p$ is
multiplied by $2^{-(1 + r b) m}$. -/
theorem coeff_shiftBPoly (m : ℤ) (b : ℕ) (p : ℝ[X]) (r : ℕ) :
    (shiftBPoly m b p).coeff r = (2 : ℝ) ^ (-(1 + (r : ℤ) * (b : ℤ)) * m) * p.coeff r := by
  rw [shiftBPoly_def, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, coeff_comp_C_mul_X,
    ← zpow_natCast ((2 : ℝ) ^ (-(m * (b : ℤ)))), ← zpow_mul, mul_left_comm,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm (p.coeff r)]
  have hexp : -m + -(m * (b : ℤ)) * (r : ℤ) = -(1 + (r : ℤ) * (b : ℤ)) * m := by ring
  rw [hexp]

/-- Evaluation cancellation for `shiftBPoly` at $2^{m b} z$. -/
theorem shiftBPoly_eval (m : ℤ) (b : ℕ) (p : ℝ[X]) (z : ℝ) :
    (shiftBPoly m b p).eval ((2 : ℝ) ^ (m * (b : ℤ)) * z) = (2 : ℝ) ^ (-m) * p.eval z := by
  rw [shiftBPoly_def, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    neg_add_cancel, zpow_zero, one_mul]

/-- Shifting $c$ by $m b$ ($m \in \mathbb{Z}$) and applying `shiftBPoly m b p` leaves
`refinedApprox` identically unchanged. -/
theorem refinedApprox_add_int_mul_b {a b : ℕ} (hb : b ≠ 0) (c : ℝ) (m : ℤ) (p : ℝ[X]) (x : ℝ) :
    refinedApprox a b (c + (m : ℝ) * (b : ℝ)) (shiftBPoly m b p) x = refinedApprox a b c p x := by
  rw [refinedApprox_def, refinedApprox_def, coarseApprox_add_int_mul_b hb,
    auxZ_add_int_mul_b hb, shiftBPoly_eval]
  have hcancel : (2 : ℝ) ^ m * (2 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  calc (2 : ℝ) ^ m * coarseApprox a b c x * ((2 : ℝ) ^ (-m) * p.eval (auxZ a b c x))
      = ((2 : ℝ) ^ m * (2 : ℝ) ^ (-m)) * (coarseApprox a b c x * p.eval (auxZ a b c x)) := by ring
    _ = coarseApprox a b c x * p.eval (auxZ a b c x) := by rw [hcancel, one_mul]

/-- Shifting $c$ by $m b$ ($m \in \mathbb{Z}$) and applying `shiftBPoly m b p` leaves `relError`
identically unchanged. -/
theorem relError_add_int_mul_b {a b : ℕ} (hb : b ≠ 0) (c : ℝ) (m : ℤ) (p : ℝ[X]) (x : ℝ) :
    relError a b (c + (m : ℝ) * (b : ℝ)) (shiftBPoly m b p) x = relError a b c p x := by
  rw [relError_def, relError_def, refinedApprox_add_int_mul_b hb]

/-- Increasing $c$ by $b$ with `shiftBPoly 1 b p` leaves `refinedApprox` identically unchanged. -/
theorem refinedApprox_add_b {a b : ℕ} (hb : b ≠ 0) (c : ℝ) (p : ℝ[X]) (x : ℝ) :
    refinedApprox a b (c + (b : ℝ)) (shiftBPoly 1 b p) x = refinedApprox a b c p x := by
  simpa using refinedApprox_add_int_mul_b (a := a) hb c 1 p x

/-- Increasing $c$ by $b$ with `shiftBPoly 1 b p` leaves `relError` identically unchanged. -/
theorem relError_add_b {a b : ℕ} (hb : b ≠ 0) (c : ℝ) (p : ℝ[X]) (x : ℝ) :
    relError a b (c + (b : ℝ)) (shiftBPoly 1 b p) x = relError a b c p x := by
  simpa using relError_add_int_mul_b (a := a) hb c 1 p x

end

end Papers.arxiv_2307_15600
