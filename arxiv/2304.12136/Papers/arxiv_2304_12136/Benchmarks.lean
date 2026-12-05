module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.Estimators
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Experimental Benchmark Objectives: Rastrigin and Hermite Polynomial Objectives

This module formalizes the mathematical properties of the two concrete benchmark objectives used
in Raanes, Stordal, and Lorentzen (*Review of ensemble gradients for robust optimisation*,
`arXiv:2304.12136v1`):

1. **Rastrigin objective** (Figure 1, `fig:rastrigin`):
   - `rastriginObjective`: $\mathcal{L}(u) = 20 + \sum_{i=1, 2} [v_i^2 - 10 \cos(2 \pi v_i)]$
     with $v_1 = 2 u_1$, $v_2 = u_2$.
   - `rastriginObjective_nonneg` and `rastriginObjective_zero`: global minimum $\mathcal{L}(0) = 0$
     attained uniquely at $u = 0$ (`rastriginObjective_eq_zero_iff`).
2. **Hermite polynomial test objectives** (Section 7, `sec:experiments`):
   - `hermiteTestLoss`: $\ell_k(x, u) = \sum_{i : \mathrm{Fin}\,5} H_k(u_i + x_i)$ using
     Mathlib's probabilists' Hermite polynomials `Polynomial.hermite k`.
   - `hermiteTestLoss_zero`: for $k = 0$, $\ell_0(x, u) = 5$ is constant, so all ensemble
     gradient estimators (`plainEnOptGrad`, `pairedGrad`, `stosagGrad`) vanish identically
     (`stosagGrad_hermiteTestLoss_zero`, `pairedGrad_hermiteTestLoss_zero`,
     `plainEnOptGrad_hermiteTestLoss_zero`), matching Section 7.2.
   - `hermiteTestLoss_one`: for $k = 1$, $\ell_1(x, u) = \sum_i (u_i + x_i)$ has constant
     gradient $\mathbf{1}^{\mathsf{T}}$; for any full-rank $\tilde{U}$, `fragileGrad` and
     `stosagGrad` achieve zero error, whereas `pairedGrad` retains the cross-correlation error
     $\mathbf{1}^{\mathsf{T}} X \tilde{U}^+$ (`stosagGrad_hermiteTestLoss_one_fullRank`,
     `fragileGrad_hermiteTestLoss_one_fullRank`, `pairedGrad_hermiteTestLoss_one_fullRank`).
   - `hermiteTestLoss_two`: for $k = 2$, $H_2(z) = z^2 - 1$, so the gradient is linear in
     $(x, u)$: $\partial_{u_i} \ell_2(x, u) = 2 (u_i + x_i)$. Consequently, the robust objective
     $\mathcal{L}_2(u) = \frac{1}{M} \sum_m \ell_2(x_m, u)$ differs from the mean-model
     (fragile) objective $\ell_2(\bar{x}, u)$ only by a constant independent of $u$
     (`robustObjective_hermiteTestLoss_two_eq_fragile_add_const`), rigorously explaining
     Section 7.2's observation that for degree $2$ the fragile gradient equals the plain LLS
     gradient for every ensemble `U` (`fragileGrad_hermiteTestLoss_two_eq_plainEnOptGrad`).

## Main declarations

- `Papers.arxiv_2304_12136.rastriginObjective`,
  `Papers.arxiv_2304_12136.rastriginObjective_nonneg`,
  `Papers.arxiv_2304_12136.rastriginObjective_zero`,
  `Papers.arxiv_2304_12136.rastriginObjective_eq_zero_iff`.
- `Papers.arxiv_2304_12136.hermiteTestLoss`, `Papers.arxiv_2304_12136.hermiteTestLoss_zero`,
  `Papers.arxiv_2304_12136.hermiteTestLoss_one`, `Papers.arxiv_2304_12136.hermiteTestLoss_two`.
- `Papers.arxiv_2304_12136.plainEnOptGrad_hermiteTestLoss_zero`,
  `Papers.arxiv_2304_12136.pairedGrad_hermiteTestLoss_zero`,
  `Papers.arxiv_2304_12136.stosagGrad_hermiteTestLoss_zero`.
- `Papers.arxiv_2304_12136.fragileGrad_hermiteTestLoss_one_fullRank`,
  `Papers.arxiv_2304_12136.stosagGrad_hermiteTestLoss_one_fullRank`,
  `Papers.arxiv_2304_12136.pairedGrad_hermiteTestLoss_one_fullRank`.
- `Papers.arxiv_2304_12136.robustObjective_hermiteTestLoss_two_eq_fragile_add_const`,
  `Papers.arxiv_2304_12136.fragileGrad_hermiteTestLoss_two_eq_plainEnOptGrad`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{fig:rastrigin}` (Section 2.4): `rastriginObjective`, `rastriginObjective_nonneg`,
  `rastriginObjective_zero`, `rastriginObjective_eq_zero_iff`.
- `\label{sec:experiments}`,
  `\label{sub:experiment_results}` (Section 7): `hermiteTestLoss`,
  `plainEnOptGrad_hermiteTestLoss_zero`, `pairedGrad_hermiteTestLoss_zero`,
  `stosagGrad_hermiteTestLoss_zero`, `fragileGrad_hermiteTestLoss_one_fullRank`,
  `stosagGrad_hermiteTestLoss_one_fullRank`, `pairedGrad_hermiteTestLoss_one_fullRank`,
  `robustObjective_hermiteTestLoss_two_eq_fragile_add_const`,
  `fragileGrad_hermiteTestLoss_two_eq_plainEnOptGrad`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open Matrix Finset Polynomial
open scoped Matrix

/-! ### Rastrigin objective (Figure 1, `fig:rastrigin`) -/

section Rastrigin

/-- The anisotropic 2D Rastrigin objective from Figure 1 (`fig:rastrigin`):
$\mathcal{L}(u) = 20 + \sum_{i=1, 2} [v_i^2 - 10 \cos(2 \pi v_i)]$ with
$v_1 = 2 u_1$, $v_2 = u_2$. -/
noncomputable def rastriginObjective (u : Fin 2 → ℝ) : ℝ :=
  let v₁ : ℝ := 2 * u 0
  let v₂ : ℝ := u 1
  20 + (v₁ ^ 2 - 10 * Real.cos (2 * Real.pi * v₁)) + (v₂ ^ 2 - 10 * Real.cos (2 * Real.pi * v₂))

theorem rastriginObjective_def (u : Fin 2 → ℝ) :
    rastriginObjective u =
      20 + ((2 * u 0) ^ 2 - 10 * Real.cos (2 * Real.pi * (2 * u 0))) +
        ((u 1) ^ 2 - 10 * Real.cos (2 * Real.pi * u 1)) := rfl

/-- The Rastrigin objective is globally nonnegative. -/
theorem rastriginObjective_nonneg (u : Fin 2 → ℝ) : 0 ≤ rastriginObjective u := by
  rw [rastriginObjective_def]
  have h1 : Real.cos (2 * Real.pi * (2 * u 0)) ≤ 1 := Real.cos_le_one _
  have h2 : Real.cos (2 * Real.pi * u 1) ≤ 1 := Real.cos_le_one _
  nlinarith [sq_nonneg (2 * u 0), sq_nonneg (u 1)]

/-- At $u = 0$, the Rastrigin objective attains its global minimum value $0$. -/
@[simp, grind =]
theorem rastriginObjective_zero : rastriginObjective 0 = 0 := by
  simp [rastriginObjective_def]
  norm_num

/-- The unique global minimizer of `rastriginObjective` is $u = 0$. -/
theorem rastriginObjective_eq_zero_iff (u : Fin 2 → ℝ) :
    rastriginObjective u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [rastriginObjective_def] at h
    have h1 : Real.cos (2 * Real.pi * (2 * u 0)) ≤ 1 := Real.cos_le_one _
    have h2 : Real.cos (2 * Real.pi * u 1) ≤ 1 := Real.cos_le_one _
    have hu0_sq : (2 * u 0) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * u 0), sq_nonneg (u 1)]
    have hu1_sq : (u 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * u 0), sq_nonneg (u 1)]
    have hu0 : u 0 = 0 := by nlinarith
    have hu1 : u 1 = 0 := by nlinarith
    ext i
    fin_cases i
    · exact hu0
    · exact hu1
  · intro h
    subst h
    exact rastriginObjective_zero

end Rastrigin

/-! ### Hermite polynomial test objectives (Section 7, `sec:experiments`) -/

section HermiteBenchmark

variable {d M N : Type*} [Fintype d]

/-- The $k$-th Hermite test conditional objective from Section 7.1:
$\ell_k(x, u) = \sum_i H_k(u_i + x_i)$, where $H_k$ is the $k$-th probabilists' Hermite
polynomial (`Polynomial.hermite k`). (Section 7 takes $d = \mathrm{Fin}\,5$ and
$k \in \{0, \dots, 6\}$.) -/
noncomputable def hermiteTestLoss (k : ℕ) (x u : d → ℝ) : ℝ :=
  ∑ i : d, Polynomial.aeval (u i + x i) (Polynomial.hermite k)

theorem hermiteTestLoss_def (k : ℕ) (x u : d → ℝ) :
    hermiteTestLoss k x u = ∑ i : d, Polynomial.aeval (u i + x i) (Polynomial.hermite k) := rfl

/-- Degree-0 Hermite objective is constant: $\ell_0(x, u) = |d|$. -/
theorem hermiteTestLoss_zero (x u : d → ℝ) :
    hermiteTestLoss 0 x u = (Fintype.card d : ℝ) := by
  simp [hermiteTestLoss_def, Polynomial.hermite_zero]

/-- Degree-1 Hermite objective is linear: $\ell_1(x, u) = \sum_i (u_i + x_i)$. -/
theorem hermiteTestLoss_one (x u : d → ℝ) :
    hermiteTestLoss 1 x u = ∑ i : d, (u i + x i) := by
  simp [hermiteTestLoss_def]

/-- Degree-2 Hermite objective is quadratic: $\ell_2(x, u) = \sum_i ((u_i + x_i)^2 - 1)$. -/
theorem hermiteTestLoss_two (x u : d → ℝ) :
    hermiteTestLoss 2 x u = ∑ i : d, ((u i + x i) ^ 2 - 1) := by
  simp [hermiteTestLoss_def, sq]

section EstimatorsOnHermite

variable [Fintype M] [Fintype N]

/-- **Degree-0 Hermite benchmark (Section 7.2)**: `plainEnOptGrad` achieves exact zero gradient
on the constant objective $\ell_0$. -/
theorem plainEnOptGrad_hermiteTestLoss_zero [Nonempty M] [Nonempty N]
    (X : Matrix d M ℝ) (U : Matrix d N ℝ) :
    plainEnOptGrad (hermiteTestLoss 0) X U = 0 := by
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hconst : scalarRow (robustObjective (hermiteTestLoss 0) X) U =
      Matrix.of fun (_ : Unit) (_ : N) ↦ (Fintype.card d : ℝ) := by
    ext _ n
    simp only [scalarRow_apply, robustObjective_apply, hermiteTestLoss_zero, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard]
  rw [plainEnOptGrad_def, scalarEnsembleGrad_def, hconst]
  exact constCols_mul_pinv_centered U (fun _ ↦ (Fintype.card d : ℝ))

/-- **Degree-0 Hermite benchmark (Section 7.2)**: `pairedGrad` achieves exact zero gradient on
$\ell_0$. -/
theorem pairedGrad_hermiteTestLoss_zero [Nonempty M] (X U : Matrix d M ℝ) :
    pairedGrad (hermiteTestLoss 0) X U = 0 := by
  have hconst : pairedRow (hermiteTestLoss 0) X U =
      Matrix.of fun (_ : Unit) (_ : M) ↦ (Fintype.card d : ℝ) := by
    ext _ m
    simp [pairedRow_apply, hermiteTestLoss_zero]
  rw [pairedGrad_def, hconst]
  exact constCols_mul_pinv_centered U (fun _ ↦ (Fintype.card d : ℝ))

/-- **Degree-0 Hermite benchmark (Section 7.2)**: `stosagGrad` achieves exact zero gradient on
$\ell_0$. -/
theorem stosagGrad_hermiteTestLoss_zero (X U : Matrix d M ℝ) (μ : d → ℝ) :
    stosagGrad (hermiteTestLoss 0) X U μ = 0 := by
  have hzero : pairedRow (hermiteTestLoss 0) X U - baseRow (hermiteTestLoss 0) X μ = 0 := by
    ext _ m
    simp [pairedRow_apply, baseRow_apply, hermiteTestLoss_zero]
  rw [stosagGrad_def, hzero, Matrix.zero_mul]

/-- **Degree-1 Hermite benchmark (Section 7.2)**: for full-rank $\tilde{U}$, `stosagGrad`
recovers the exact constant gradient $\mathbf{1}^{\mathsf{T}}$ with zero error. -/
theorem stosagGrad_hermiteTestLoss_one_fullRank [Nonempty M]
    (X : Matrix d M ℝ) {U : Matrix d M ℝ} (μ : d → ℝ)
    (hU : Function.Injective (centeredMatrix U).vecMul) :
    stosagGrad (hermiteTestLoss 1) X U μ = Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ) := by
  classical
  have hdiff : pairedRow (hermiteTestLoss 1) X U - baseRow (hermiteTestLoss 1) X μ =
      (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) * U -
        Matrix.of fun (_ : Unit) (_ : M) ↦ ∑ i : d, μ i := by
    ext _ m
    simp only [Matrix.sub_apply, pairedRow_apply, baseRow_apply, hermiteTestLoss_one,
      Matrix.mul_apply, Matrix.of_apply, one_mul, Finset.sum_add_distrib]
    ring
  rw [stosagGrad_def, hdiff, Matrix.sub_mul, constCols_mul_pinv_centered, sub_zero,
    Matrix.mul_assoc, mul_pinv_centered_eq_centered_mul_pinv,
    mul_pinv_of_vecMul_injective hU, Matrix.mul_one]

/-- **Degree-1 Hermite benchmark (Section 7.2)**: for full-rank $\tilde{U}$, `fragileGrad` also
recovers the exact constant gradient $\mathbf{1}^{\mathsf{T}}$ with zero error. -/
theorem fragileGrad_hermiteTestLoss_one_fullRank [Nonempty N]
    (X : Matrix d M ℝ) {U : Matrix d N ℝ}
    (hU : Function.Injective (centeredMatrix U).vecMul) :
    fragileGrad (hermiteTestLoss 1) X U = Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ) := by
  classical
  have hrow : scalarRow (fun u ↦ hermiteTestLoss 1 (ensembleMean X) u) U =
      (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) * U +
        Matrix.of fun (_ : Unit) (_ : N) ↦ ∑ i : d, ensembleMean X i := by
    ext _ n
    simp [scalarRow_apply, hermiteTestLoss_one, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [fragileGrad_def, hrow, Matrix.add_mul, constCols_mul_pinv_centered, add_zero,
    Matrix.mul_assoc, mul_pinv_centered_eq_centered_mul_pinv,
    mul_pinv_of_vecMul_injective hU, Matrix.mul_one]

/-- **Degree-1 Hermite benchmark (Section 7.2)**: for full-rank $\tilde{U}$, `pairedGrad` equals
$\mathbf{1}^{\mathsf{T}} + \mathbf{1}^{\mathsf{T}} X \tilde{U}^+$, exhibiting the spurious
cross-correlation error absent from the other methods. -/
theorem pairedGrad_hermiteTestLoss_one_fullRank [Nonempty M]
    (X : Matrix d M ℝ) {U : Matrix d M ℝ}
    (hU : Function.Injective (centeredMatrix U).vecMul) :
    pairedGrad (hermiteTestLoss 1) X U =
      (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) +
        (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) * X * (centeredMatrix U).pinv := by
  classical
  have hrow : pairedRow (hermiteTestLoss 1) X U =
      (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) * U +
        (Matrix.of fun (_ : Unit) (_ : d) ↦ (1 : ℝ)) * X := by
    ext _ m
    simp [pairedRow_apply, hermiteTestLoss_one, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [pairedGrad_def, hrow, Matrix.add_mul, Matrix.mul_assoc,
    mul_pinv_centered_eq_centered_mul_pinv, mul_pinv_of_vecMul_injective hU,
    Matrix.mul_one]

/-- **Degree-2 Hermite difference identity (Section 7.2)**:
for the quadratic objective $\ell_2(x, u) = \sum_i ((u_i + x_i)^2 - 1)$, the robust objective
$\mathcal{L}_2(u) = \frac{1}{M} \sum_m \ell_2(x_m, u)$ differs from the mean-model objective
$\ell_2(\bar{x}, u)$ by a constant independent of $u$:
$\mathcal{L}_2(u) = \ell_2(\bar{x}, u) +
\frac{1}{M} \sum_m \sum_i (x_{i, m}^2 - \bar{x}_i^2)$. -/
theorem robustObjective_hermiteTestLoss_two_eq_fragile_add_const [Nonempty M]
    (X : Matrix d M ℝ) (u : d → ℝ) :
    robustObjective (hermiteTestLoss 2) X u =
      hermiteTestLoss 2 (ensembleMean X) u +
        (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∑ i : d, (X i m ^ 2 - ensembleMean X i ^ 2) := by
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [robustObjective_apply, hermiteTestLoss_two]
  have hinner : ∀ i : d,
      (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ((u i + X i m) ^ 2 - 1) =
        ((u i + ensembleMean X i) ^ 2 - 1) +
          (Fintype.card M : ℝ)⁻¹ * ∑ m : M, (X i m ^ 2 - ensembleMean X i ^ 2) := fun i ↦ by
    have hexp : ∀ m : M, (u i + X i m) ^ 2 - 1 = (u i ^ 2 - 1) + 2 * u i * X i m + X i m ^ 2 :=
      fun m ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ensembleMean_apply]
    field_simp [hcard]
    ring
  calc
    (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∑ i : d, ((u i + X i m) ^ 2 - 1)
        = (Fintype.card M : ℝ)⁻¹ * ∑ i : d, ∑ m : M, ((u i + X i m) ^ 2 - 1) := by
          rw [Finset.sum_comm]
    _ = ∑ i : d, (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ((u i + X i m) ^ 2 - 1) :=
          Finset.mul_sum ..
    _ = ∑ i : d, (((u i + ensembleMean X i) ^ 2 - 1) +
          (Fintype.card M : ℝ)⁻¹ * ∑ m : M, (X i m ^ 2 - ensembleMean X i ^ 2)) :=
          Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = (∑ i : d, ((u i + ensembleMean X i) ^ 2 - 1)) +
          (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∑ i : d, (X i m ^ 2 - ensembleMean X i ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]

/-- **Exact equivalence of fragile and plain LLS gradients for the degree-2 Hermite objective**
(Section 7.2, lines 1446–1448): because $\mathcal{L}_2(u) - \ell_2(\bar{x}, u)$ is independent
of $u$, for every nonempty $M, N$ and every ensemble matrix $U$,
$\bar{\nabla} \ell_{2, |\bar{x}}(U) = \bar{\nabla} \mathcal{L}_2(U)$. -/
theorem fragileGrad_hermiteTestLoss_two_eq_plainEnOptGrad [Nonempty M] [Nonempty N]
    (X : Matrix d M ℝ) (U : Matrix d N ℝ) :
    fragileGrad (hermiteTestLoss 2) X U = plainEnOptGrad (hermiteTestLoss 2) X U := by
  let c : ℝ := (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∑ i : d, (X i m ^ 2 - ensembleMean X i ^ 2)
  have hrow : scalarRow (robustObjective (hermiteTestLoss 2) X) U =
      scalarRow (fun u ↦ hermiteTestLoss 2 (ensembleMean X) u) U +
        Matrix.of fun (_ : Unit) (_ : N) ↦ c := by
    ext _ n
    simp only [scalarRow_apply, Matrix.add_apply, Matrix.of_apply]
    exact robustObjective_hermiteTestLoss_two_eq_fragile_add_const X (fun i ↦ U i n)
  rw [plainEnOptGrad_def, fragileGrad_def, scalarEnsembleGrad_def, hrow, Matrix.add_mul,
    constCols_mul_pinv_centered, add_zero]

end EstimatorsOnHermite

end HermiteBenchmark

end Papers.arxiv_2304_12136
