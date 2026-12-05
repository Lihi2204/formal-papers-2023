module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibekananda Maji, Tithi Sarkar,
   "Zeros of Ramanujan-type Polynomials", arXiv:2306.10283 (v1),
   https://arxiv.org/abs/2306.10283. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10283.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds

/-!
# Generalized Ramanujan Polynomials, Signed Reciprocity, and Root Conjecture

This module formalizes Section 4 (*Concluding Remarks*) of Bibekananda Maji and Tithi Sarkar,
*"Zeros of Ramanujan-type Polynomials"*, `arXiv:2306.10283v1`: the Dixit–Gupta and Banerjee–Sahani
finite Bernoulli-power sums, the one-variable generalized Ramanujan polynomials
$R_{2k+1}^{(\ell)}(z)$ and $R_{2k+1}^{(\ell)}(Z)$, their specialization to the classical Ramanujan
polynomial $R_{2k+1}(z)$ at $\ell = 1$, their exact signed reversal law and unconditional complex
self-inversiveness (together with the $(k, \ell) = (2, 2)$ counterexample to unconditional real
self-reciprocity), the open root-location and simplicity conjecture for $R_{2k+1}^{(\ell)}(Z)$,
the unconditional $k = 1$ theorem for all $\ell \ge 1$, and a concrete non-real unit-circle root
witness at $(k, \ell) = (3, 1)$.

## Main declarations

- `Papers.«arxiv-2306.10283».dixitGuptaSum`,
  `Papers.«arxiv-2306.10283».dixitGuptaSum_def`,
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum`,
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum_def`,
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum_two_eq_dixitGuptaSum`: the Dixit–Gupta and
  Banerjee–Sahani finite sums involving powers of even Bernoulli numbers and their coincidence at
  $\ell = 2$.
- `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_def`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPolyVar`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_def`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_eq_comp`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPolyVar_eq`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_one_eq_ramanujanPoly`: the one-variable
  generalized Ramanujan polynomials $R_{2k+1}^{(\ell)}(z)$ and $R_{2k+1}^{(\ell)}(Z)$, the
  substitution $Z = z^{2\ell}$, and coincidence with `Papers.«arxiv-2306.10283».ramanujanPoly` at
  $\ell = 1$.
- `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly_zero`,
  `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly_top`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_generalizedRamanujanPoly`: endpoint coefficients,
  nonvanishing, and exact degree $k + 1$ of $R_{2k+1}^{(\ell)}(Z)$.
- `Papers.«arxiv-2306.10283».reverse_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_iff`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_of_odd`,
  `Papers.«arxiv-2306.10283».erratum_sec4_generalizedRamanujanPoly_not_reciprocal`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_not_always_selfReciprocal`,
  `Papers.«arxiv-2306.10283».isSelfInversive_map_generalizedRamanujanPoly`: exact
  $(-1)^{(\ell+1)(k+1)}$ signed reversal law, parity characterization of
  `Polynomial.IsSelfReciprocal`, skew-reciprocal counterexample at $(k, \ell) = (2, 2)$, explicit
  refutation of unconditional self-reciprocity, and unconditional `Polynomial.IsSelfInversive`
  structure over $\mathbb{C}$.
- `Papers.«arxiv-2306.10283».GeneralizedRamanujanRootsConjecture`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanRootsConjecture_def`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_one_roots_real`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_one_conjecture_holds`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_three_one_nonreal_root_witness`: the
  Section 4 open conjecture as a `Prop`, unconditional proof that all roots of $R_3^{(\ell)}(Z)$
  ($\ell \ge 1$) are real so the conjecture conclusion holds at $k = 1$, and a concrete simple
  non-real unit-circle root witness for $R_7^{(1)}(Z)$.

## Source correspondence

- `main.tex`, Section 4, eq. `\label{Dixit-Gupta-sum}`:
  `Papers.«arxiv-2306.10283».dixitGuptaSum`, `Papers.«arxiv-2306.10283».dixitGuptaSum_def`.
- `main.tex`, Section 4, eq. `\label{Banerjee-Sahani-sum}`:
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum`,
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum_def`,
  `Papers.«arxiv-2306.10283».banerjeeSahaniSum_two_eq_dixitGuptaSum`.
- `main.tex`, Section 4, definitions of $R_{2k+1}^{(\ell)}(z)$ and
  $R_{2k+1}^{(\ell)}(Z)$ and comparison with eq. `\label{Rama_poly}`:
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_def`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPolyVar`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_def`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_eq_comp`,
  `Papers.«arxiv-2306.10283».aeval_generalizedRamanujanPolyVar_eq`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar_one_eq_ramanujanPoly`,
  `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly_zero`,
  `Papers.«arxiv-2306.10283».coeff_generalizedRamanujanPoly_top`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_ne_zero`,
  `Papers.«arxiv-2306.10283».natDegree_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».reverse_generalizedRamanujanPoly`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_iff`,
  `Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_of_odd`,
  `Papers.«arxiv-2306.10283».erratum_sec4_generalizedRamanujanPoly_not_reciprocal`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_not_always_selfReciprocal`,
  `Papers.«arxiv-2306.10283».isSelfInversive_map_generalizedRamanujanPoly`.
- `main.tex`, Section 4, Conjecture 4.1 (`\label{conjecture1}`):
  `Papers.«arxiv-2306.10283».GeneralizedRamanujanRootsConjecture`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanRootsConjecture_def`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_one_roots_real`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_one_conjecture_holds`,
  `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_three_one_nonreal_root_witness`.

## Formalization notes

1. **Section 4, reciprocity remark preceding Conjecture 4.1 (`\label{conjecture1}`)**: After
   defining
   $R_{2k+1}^{(\ell)}(Z) = \sum_{j=0}^{k+1} (-1)^{(\ell+1)j} \frac{B_{2j}^\ell}{(2j)!^\ell}
   \frac{B_{2k+2-2j}^\ell}{(2k+2-2j)!^\ell} Z^j$, Section 4 states unconditionally that
   $R_{2k+1}^{(\ell)}(Z)$ is a reciprocal polynomial. Under index reflection $j \mapsto k + 1 - j$,
   the Bernoulli-factorial factor is symmetric while
   $(-1)^{(\ell+1)(k+1-j)} = (-1)^{(\ell+1)(k+1)} (-1)^{(\ell+1)j}$, yielding the exact signed
   reversal law `(generalizedRamanujanPoly k ℓ).reverse = (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) •
   generalizedRamanujanPoly k ℓ`
   (`Papers.«arxiv-2306.10283».reverse_generalizedRamanujanPoly`). Thus $R_{2k+1}^{(\ell)}(Z)$ is
   self-reciprocal (`Polynomial.IsSelfReciprocal`) if and only if $(\ell + 1)(k + 1)$ is even,
   equivalently $\ell$ is odd or $k$ is odd
   (`Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_iff`,
   `Papers.«arxiv-2306.10283».isSelfReciprocal_generalizedRamanujanPoly_of_odd`). When both $k$ and
   $\ell$ are even, $R_{2k+1}^{(\ell)}(Z)$ is skew-reciprocal (`p.reverse = -p`) rather than
   self-reciprocal, as witnessed at $(k, \ell) = (2, 2)$ by
   `Papers.«arxiv-2306.10283».erratum_sec4_generalizedRamanujanPoly_not_reciprocal` and refuted
   globally by `Papers.«arxiv-2306.10283».generalizedRamanujanPoly_not_always_selfReciprocal`.
   Over $\mathbb{C}$, however, $R_{2k+1}^{(\ell)}(Z)$ is unconditionally self-inversive
   (`Polynomial.IsSelfInversive`) with unimodular phase $\omega = (-1)^{(\ell+1)(k+1)}$ for all
   $k, \ell \in \mathbb{N}$
   (`Papers.«arxiv-2306.10283».isSelfInversive_map_generalizedRamanujanPoly`), preserving
   inverse-root symmetry $Z \mapsto (\overline{Z})^{-1}$.
-/

public section

open Polynomial
open scoped Nat

namespace Papers.arxiv_2306_10283

section FiniteBernoulliPowerSums

/-- The Dixit–Gupta finite sum involving squares of even Bernoulli numbers:
$\sum_{j=0}^{k+1} (-1)^j \frac{B_{2j}^2}{(2j)!^2} \frac{B_{2k+2-2j}^2}{(2k+2-2j)!^2}
\alpha^{2j} \beta^{2k+2-2j}$. -/
@[expose] noncomputable def dixitGuptaSum (k : ℕ) (α β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 2),
    (-1 : ℝ) ^ j * ((_root_.bernoulli (2 * j) : ℝ) ^ 2 / (((2 * j)! : ℝ) ^ 2)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ 2 / (((2 * k + 2 - 2 * j)! : ℝ) ^ 2)) *
      α ^ (2 * j) * β ^ (2 * k + 2 - 2 * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».dixitGuptaSum`. -/
theorem dixitGuptaSum_def (k : ℕ) (α β : ℝ) :
    dixitGuptaSum k α β =
      ∑ j ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ j * ((_root_.bernoulli (2 * j) : ℝ) ^ 2 / (((2 * j)! : ℝ) ^ 2)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ 2 / (((2 * k + 2 - 2 * j)! : ℝ) ^ 2)) *
          α ^ (2 * j) * β ^ (2 * k + 2 - 2 * j) :=
  rfl

/-- The Banerjee–Sahani finite sum involving $\ell$-th powers of even Bernoulli numbers:
$\sum_{j=0}^{k+1} (-1)^j \frac{B_{2j}^\ell}{(2j)!^\ell} \frac{B_{2k+2-2j}^\ell}{(2k+2-2j)!^\ell}
\alpha^{\ell j} \beta^{\ell(k+1-j)}$. -/
@[expose] noncomputable def banerjeeSahaniSum (k ℓ : ℕ) (α β : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 2),
    (-1 : ℝ) ^ j * ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ)) *
      α ^ (ℓ * j) * β ^ (ℓ * (k + 1 - j))

/-- Definitional formula for `Papers.«arxiv-2306.10283».banerjeeSahaniSum`. -/
theorem banerjeeSahaniSum_def (k ℓ : ℕ) (α β : ℝ) :
    banerjeeSahaniSum k ℓ α β =
      ∑ j ∈ Finset.range (k + 2),
        (-1 : ℝ) ^ j * ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ)) *
          α ^ (ℓ * j) * β ^ (ℓ * (k + 1 - j)) :=
  rfl

/-- At $\ell = 2$, `Papers.«arxiv-2306.10283».banerjeeSahaniSum` specializes to
`Papers.«arxiv-2306.10283».dixitGuptaSum`. -/
@[simp]
theorem banerjeeSahaniSum_two_eq_dixitGuptaSum (k : ℕ) (α β : ℝ) :
    banerjeeSahaniSum k 2 α β = dixitGuptaSum k α β := by
  rw [banerjeeSahaniSum_def, dixitGuptaSum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show 2 * (k + 1 - j) = 2 * k + 2 - 2 * j by omega]

end FiniteBernoulliPowerSums

section GeneralizedRamanujanPolynomials

/-- The unreduced one-variable generalized Ramanujan polynomial
$R_{2k+1}^{(\ell)}(z) = \sum_{j=0}^{k+1} (-1)^{(\ell+1)j} \frac{B_{2j}^\ell}{(2j)!^\ell}
\frac{B_{2k+2-2j}^\ell}{(2k+2-2j)!^\ell} z^{2\ell j} \in \mathbb{R}[z]$. -/
@[expose] noncomputable def generalizedRamanujanPolyVar (k ℓ : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
      ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ))) *
    X ^ (2 * ℓ * j)

/-- Definitional formula for `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar`. -/
theorem generalizedRamanujanPolyVar_def (k ℓ : ℕ) :
    generalizedRamanujanPolyVar k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
          ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ))) *
        X ^ (2 * ℓ * j) :=
  rfl

/-- Complex evaluation of `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar k ℓ` at
$z \in \mathbb{C}$. -/
theorem aeval_generalizedRamanujanPolyVar (k ℓ : ℕ) (z : ℂ) :
    (generalizedRamanujanPolyVar k ℓ).aeval z =
      ∑ j ∈ Finset.range (k + 2),
        (-1 : ℂ) ^ ((ℓ + 1) * j) *
          ((_root_.bernoulli (2 * j) : ℂ) ^ ℓ / (((2 * j)! : ℂ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℂ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℂ) ^ ℓ)) *
          z ^ (2 * ℓ * j) := by
  rw [generalizedRamanujanPolyVar_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]
  change ((((-1 : ℝ) ^ ((ℓ + 1) * j) *
      ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ /
        (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ)) : ℝ) : ℂ)) * z ^ (2 * ℓ * j) = _
  push_cast
  rfl

/-- The reduced-variable generalized Ramanujan polynomial
$R_{2k+1}^{(\ell)}(Z) = \sum_{j=0}^{k+1} (-1)^{(\ell+1)j} \frac{B_{2j}^\ell}{(2j)!^\ell}
\frac{B_{2k+2-2j}^\ell}{(2k+2-2j)!^\ell} Z^j \in \mathbb{R}[Z]$ obtained via $Z = z^{2\ell}$. -/
@[expose] noncomputable def generalizedRamanujanPoly (k ℓ : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (k + 2),
    C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
      ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ))) *
    X ^ j

/-- Definitional formula for `Papers.«arxiv-2306.10283».generalizedRamanujanPoly`. -/
theorem generalizedRamanujanPoly_def (k ℓ : ℕ) :
    generalizedRamanujanPoly k ℓ =
      ∑ j ∈ Finset.range (k + 2),
        C ((-1 : ℝ) ^ ((ℓ + 1) * j) *
          ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ))) *
        X ^ j :=
  rfl

/-- Complex evaluation of `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` at
$Z \in \mathbb{C}$. -/
theorem aeval_generalizedRamanujanPoly (k ℓ : ℕ) (Z : ℂ) :
    (generalizedRamanujanPoly k ℓ).aeval Z =
      ∑ j ∈ Finset.range (k + 2),
        (-1 : ℂ) ^ ((ℓ + 1) * j) *
          ((_root_.bernoulli (2 * j) : ℂ) ^ ℓ / (((2 * j)! : ℂ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℂ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℂ) ^ ℓ)) *
          Z ^ j := by
  rw [generalizedRamanujanPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]
  change ((((-1 : ℝ) ^ ((ℓ + 1) * j) *
      ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
      ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ /
        (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ)) : ℝ) : ℂ)) * Z ^ j = _
  push_cast
  rfl

/-- Coefficient formula for `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` at any index
$j \in \mathbb{N}$. -/
theorem coeff_generalizedRamanujanPoly (k ℓ j : ℕ) :
    (generalizedRamanujanPoly k ℓ).coeff j =
      if j ≤ k + 1 then
        (-1 : ℝ) ^ ((ℓ + 1) * j) *
          ((_root_.bernoulli (2 * j) : ℝ) ^ ℓ / (((2 * j)! : ℝ) ^ ℓ)) *
          ((_root_.bernoulli (2 * k + 2 - 2 * j) : ℝ) ^ ℓ / (((2 * k + 2 - 2 * j)! : ℝ) ^ ℓ))
      else 0 := by
  rw [generalizedRamanujanPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ k + 1
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · exact ite_eq_left rfl
    · intro i _ hne
      exact ite_eq_right hne.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right hj]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    exact ite_eq_right (by omega)

/-- Polynomial composition identity $R_{2k+1}^{(\ell)}(z) = R_{2k+1}^{(\ell)}(z^{2\ell})$. -/
theorem generalizedRamanujanPolyVar_eq_comp (k ℓ : ℕ) :
    generalizedRamanujanPolyVar k ℓ = (generalizedRamanujanPoly k ℓ).comp (X ^ (2 * ℓ)) := by
  rw [generalizedRamanujanPolyVar_def, generalizedRamanujanPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul]

/-- Complex evaluation form of the substitution $Z = z^{2\ell}$ relating
`Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar` and
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly`. -/
theorem aeval_generalizedRamanujanPolyVar_eq (k ℓ : ℕ) (z : ℂ) :
    (generalizedRamanujanPolyVar k ℓ).aeval z =
      (generalizedRamanujanPoly k ℓ).aeval (z ^ (2 * ℓ)) := by
  rw [generalizedRamanujanPolyVar_eq_comp, aeval_comp, map_pow, aeval_X]

/-- At $\ell = 1$, `Papers.«arxiv-2306.10283».generalizedRamanujanPolyVar k 1` coincides with the
classical Ramanujan polynomial `Papers.«arxiv-2306.10283».ramanujanPoly k`. -/
theorem generalizedRamanujanPolyVar_one_eq_ramanujanPoly (k : ℕ) :
    generalizedRamanujanPolyVar k 1 = ramanujanPoly k := by
  rw [generalizedRamanujanPolyVar_def, ramanujanPoly_def, ← Finset.sum_range_reflect _ (k + 2)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k + 2 := Finset.mem_range.mp hj
  have hsub : k + 2 - 1 - j = k + 1 - j := by omega
  have hexp1 : 2 * 1 * (k + 1 - j) = 2 * k + 2 - 2 * j := by omega
  have hexp2 : 2 * k + 2 - (2 * k + 2 - 2 * j) = 2 * j := by omega
  rw [hsub, show (1 + 1) * (k + 1 - j) = 2 * (k + 1 - j) by omega, pow_mul, neg_one_sq, one_pow,
    one_mul, pow_one, pow_one, pow_one, pow_one, hexp1, hexp2]
  congr 1
  rw [mul_comm]

/-- Constant coefficient of `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ`:
`(generalizedRamanujanPoly k ℓ).coeff 0 = (B_{2k+2} / (2k + 2)!) ^ ℓ`. -/
theorem coeff_generalizedRamanujanPoly_zero (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).coeff 0 =
      ((_root_.bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2)! : ℝ)) ^ ℓ := by
  rw [coeff_generalizedRamanujanPoly, ite_eq_left (Nat.zero_le _), mul_zero, pow_zero, Nat.sub_zero,
    _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, one_pow, div_one,
    mul_one, one_mul, div_pow]

/-- Leading-index coefficient of `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ`:
`(generalizedRamanujanPoly k ℓ).coeff (k + 1) =
  (-1) ^ ((ℓ + 1) * (k + 1)) * (B_{2k+2} / (2k + 2)!) ^ ℓ`. -/
theorem coeff_generalizedRamanujanPoly_top (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).coeff (k + 1) =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) *
        ((_root_.bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2)! : ℝ)) ^ ℓ := by
  rw [coeff_generalizedRamanujanPoly, ite_eq_left le_rfl, show 2 * (k + 1) = 2 * k + 2 by omega,
    Nat.sub_self, _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one, one_pow,
    div_one, mul_one, div_pow]

private lemma bernoulli_div_factorial_pow_ne_zero (k ℓ : ℕ) :
    ((_root_.bernoulli (2 * k + 2) : ℝ) / ((2 * k + 2)! : ℝ)) ^ ℓ ≠ 0 := by
  rw [show 2 * k + 2 = 2 * (k + 1) by omega]
  have hpos := Bernoulli.mul_bernoulli_two_mul_pos (n := k + 1) (by omega)
  have hb_ne : (_root_.bernoulli (2 * (k + 1)) : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  exact pow_ne_zero ℓ (div_ne_zero hb_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

private lemma coeff_generalizedRamanujanPoly_zero_ne_zero (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).coeff 0 ≠ 0 := by
  rw [coeff_generalizedRamanujanPoly_zero]
  exact bernoulli_div_factorial_pow_ne_zero k ℓ

private lemma coeff_generalizedRamanujanPoly_top_ne_zero (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).coeff (k + 1) ≠ 0 := by
  rw [coeff_generalizedRamanujanPoly_top]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (bernoulli_div_factorial_pow_ne_zero k ℓ)

/-- For all $k, \ell \in \mathbb{N}$, `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` is
nonzero. -/
theorem generalizedRamanujanPoly_ne_zero (k ℓ : ℕ) : generalizedRamanujanPoly k ℓ ≠ 0 :=
  fun h0 ↦ coeff_generalizedRamanujanPoly_top_ne_zero k ℓ (by simp [h0])

/-- For all $k, \ell \in \mathbb{N}$, `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` has
exact degree `k + 1`. -/
theorem natDegree_generalizedRamanujanPoly (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).natDegree = k + 1 := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)
    (le_natDegree_of_ne_zero (coeff_generalizedRamanujanPoly_top_ne_zero k ℓ))
  rw [coeff_generalizedRamanujanPoly, ite_eq_right (by omega)]

end GeneralizedRamanujanPolynomials

section SignedReciprocityAndSelfInversiveness

private lemma coeff_neg_one_pow_smul (n : ℕ) (p : ℝ[X]) (m : ℕ) :
    ((-1 : ℝ) ^ n • p).coeff m = (-1 : ℝ) ^ n * p.coeff m := by
  rcases Nat.even_or_odd n with he | ho
  · rw [he.neg_one_pow, one_smul, one_mul]
  · rw [ho.neg_one_pow, neg_one_smul, coeff_neg, neg_one_mul]

/-- Exact signed polynomial reversal identity for
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ`:
`(generalizedRamanujanPoly k ℓ).reverse =
  (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) • generalizedRamanujanPoly k ℓ`. -/
theorem reverse_generalizedRamanujanPoly (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).reverse =
      (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) • generalizedRamanujanPoly k ℓ := by
  ext m
  rw [coeff_reverse, coeff_neg_one_pow_smul, natDegree_generalizedRamanujanPoly]
  by_cases hm : m ≤ k + 1
  · rw [revAt_le hm, coeff_generalizedRamanujanPoly, coeff_generalizedRamanujanPoly,
      ite_eq_left (Nat.sub_le _ _), ite_eq_left hm,
      show 2 * (k + 1 - m) = 2 * k + 2 - 2 * m by omega,
      show 2 * k + 2 - (2 * k + 2 - 2 * m) = 2 * m by omega]
    have hsign :
        (-1 : ℝ) ^ ((ℓ + 1) * (k + 1 - m)) =
          (-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (-1 : ℝ) ^ ((ℓ + 1) * m) := by
      have hadd : (ℓ + 1) * (k + 1) = (ℓ + 1) * (k + 1 - m) + (ℓ + 1) * m := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hm]
      have hsq : (-1 : ℝ) ^ ((ℓ + 1) * m) * (-1 : ℝ) ^ ((ℓ + 1) * m) = 1 := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
      rw [hadd, pow_add, mul_assoc, hsq, mul_one]
    rw [hsign]
    ring
  · rw [revAt_eq_self_of_lt (not_le.mp hm), coeff_generalizedRamanujanPoly, ite_eq_right hm,
      mul_zero]

/-- `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` is self-reciprocal if and only if
`(ℓ + 1) * (k + 1)` is even. -/
theorem isSelfReciprocal_generalizedRamanujanPoly_iff (k ℓ : ℕ) :
    (generalizedRamanujanPoly k ℓ).IsSelfReciprocal ↔ Even ((ℓ + 1) * (k + 1)) := by
  rw [isSelfReciprocal_iff, reverse_generalizedRamanujanPoly]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.neg_one_pow, one_smul]⟩
  by_contra hnot
  have hodd : Odd ((ℓ + 1) * (k + 1)) := Nat.not_even_iff_odd.mp hnot
  rw [hodd.neg_one_pow, neg_one_smul] at h
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h
  rw [coeff_neg] at hc0
  exact coeff_generalizedRamanujanPoly_zero_ne_zero k ℓ (by linarith)

/-- Whenever $\ell$ is odd or $k$ is odd, `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ`
is self-reciprocal. -/
theorem isSelfReciprocal_generalizedRamanujanPoly_of_odd {k ℓ : ℕ} (h : Odd ℓ ∨ Odd k) :
    (generalizedRamanujanPoly k ℓ).IsSelfReciprocal := by
  rw [isSelfReciprocal_generalizedRamanujanPoly_iff]
  rcases h with hℓ | hk
  · exact (hℓ.add_odd odd_one).mul_right (k + 1)
  · exact (hk.add_odd odd_one).mul_left (ℓ + 1)

/-- Counterexample at $(k, \ell) = (2, 2)$ showing that
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` need not be self-reciprocal when $k$ and
$\ell$ are both even: `generalizedRamanujanPoly 2 2` is skew-reciprocal (`reverse = -p`) and not
self-reciprocal. -/
theorem erratum_sec4_generalizedRamanujanPoly_not_reciprocal :
    ¬ (generalizedRamanujanPoly 2 2).IsSelfReciprocal ∧
      (generalizedRamanujanPoly 2 2).reverse = -generalizedRamanujanPoly 2 2 := by
  refine ⟨?_, ?_⟩
  · rw [isSelfReciprocal_generalizedRamanujanPoly_iff]
    decide
  · rw [reverse_generalizedRamanujanPoly, show (-1 : ℝ) ^ ((2 + 1) * (2 + 1)) = -1 by norm_num,
      neg_one_smul]

/-- Explicit refutation of the unconditional Section 4 statement that
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` is always self-reciprocal for all
$k, \ell \ge 1$. -/
theorem generalizedRamanujanPoly_not_always_selfReciprocal :
    ¬ ∀ k ℓ : ℕ, 1 ≤ k → 1 ≤ ℓ → (generalizedRamanujanPoly k ℓ).IsSelfReciprocal :=
  fun h ↦ erratum_sec4_generalizedRamanujanPoly_not_reciprocal.1 (h 2 2 (by decide) (by decide))

/-- Over $\mathbb{C}$, `Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ` is unconditionally
self-inversive for all $k, \ell \in \mathbb{N}$ (with unimodular phase
$\omega = (-1)^{(\ell+1)(k+1)}$). -/
theorem isSelfInversive_map_generalizedRamanujanPoly (k ℓ : ℕ) :
    ((generalizedRamanujanPoly k ℓ).map (algebraMap ℝ ℂ)).IsSelfInversive := by
  rw [isSelfInversive_iff_coeff]
  refine ⟨(-1 : ℂ) ^ ((ℓ + 1) * (k + 1)), by rw [norm_pow, norm_neg, norm_one, one_pow],
    fun j hj ↦ ?_⟩
  rw [natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective,
    natDegree_generalizedRamanujanPoly] at hj ⊢
  have hrev := congrArg (fun p : ℝ[X] ↦ p.coeff j) (reverse_generalizedRamanujanPoly k ℓ)
  rw [coeff_reverse, natDegree_generalizedRamanujanPoly, revAt_le hj,
    coeff_neg_one_pow_smul] at hrev
  rw [coeff_map, coeff_map, hrev]
  change starRingEnd ℂ
      (((-1 : ℝ) ^ ((ℓ + 1) * (k + 1)) * (generalizedRamanujanPoly k ℓ).coeff j : ℝ) : ℂ) =
    (-1 : ℂ) ^ ((ℓ + 1) * (k + 1)) * (((generalizedRamanujanPoly k ℓ).coeff j : ℝ) : ℂ)
  rw [Complex.conj_ofReal]
  push_cast
  rfl

end SignedReciprocityAndSelfInversiveness

section GeneralizedRootsConjectureAndWitnesses

/-- Open conjecture on the non-real roots of
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly k ℓ`: for all $1 \le k$ and $1 \le \ell$, every
non-real complex root $Z \in \mathbb{C}$ of $R_{2k+1}^{(\ell)}(Z)$ lies on the unit circle
$|Z| = 1$ and has multiplicity $1$. -/
@[expose] def GeneralizedRamanujanRootsConjecture : Prop :=
  ∀ ⦃k ℓ : ℕ⦄, 1 ≤ k → 1 ≤ ℓ → ∀ Z : ℂ,
    (generalizedRamanujanPoly k ℓ).aeval Z = 0 → Z.im ≠ 0 →
      ‖Z‖ = 1 ∧ ((generalizedRamanujanPoly k ℓ).map (algebraMap ℝ ℂ)).rootMultiplicity Z = 1

/-- Definitional formula for `Papers.«arxiv-2306.10283».GeneralizedRamanujanRootsConjecture`. -/
theorem generalizedRamanujanRootsConjecture_def :
    GeneralizedRamanujanRootsConjecture =
      (∀ ⦃k ℓ : ℕ⦄, 1 ≤ k → 1 ≤ ℓ → ∀ Z : ℂ,
        (generalizedRamanujanPoly k ℓ).aeval Z = 0 → Z.im ≠ 0 →
          ‖Z‖ = 1 ∧
            ((generalizedRamanujanPoly k ℓ).map (algebraMap ℝ ℂ)).rootMultiplicity Z = 1) :=
  rfl

private lemma bernoulli_four_eq : _root_.bernoulli 4 = -1 / 30 := by
  have h := _root_.sum_bernoulli 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, bernoulli_two,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3)] at h
  rw [show Nat.choose 5 2 = 10 by rfl] at h
  norm_num at h
  linarith

private lemma bernoulli_six_eq : _root_.bernoulli 6 = 1 / 42 := by
  have h := _root_.sum_bernoulli 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, bernoulli_two, bernoulli_four_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)] at h
  rw [show Nat.choose 7 2 = 21 by rfl, show Nat.choose 7 4 = 35 by rfl] at h
  norm_num at h
  linarith

private lemma bernoulli_eight_eq : _root_.bernoulli 8 = -1 / 30 := by
  have h := _root_.sum_bernoulli 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, _root_.bernoulli_zero,
    _root_.bernoulli_one, bernoulli_two, bernoulli_four_eq, bernoulli_six_eq,
    bernoulli_eq_zero_of_odd (by decide : Odd 3) (by decide : 1 < 3),
    bernoulli_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5),
    bernoulli_eq_zero_of_odd (by decide : Odd 7) (by decide : 1 < 7)] at h
  rw [show Nat.choose 9 2 = 36 by rfl, show Nat.choose 9 4 = 126 by rfl,
    show Nat.choose 9 6 = 84 by rfl] at h
  norm_num at h
  linarith

private lemma generalizedRamanujanPoly_one_eq (ℓ : ℕ) :
    generalizedRamanujanPoly 1 ℓ =
      C ((-1 / 720 : ℝ) ^ ℓ) * (X ^ 2 - C ((5 : ℝ) ^ ℓ) * X + 1) := by
  rw [generalizedRamanujanPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hb0 : (_root_.bernoulli 0 : ℝ) = 1 := by norm_num [_root_.bernoulli_zero]
  have hb2 : (_root_.bernoulli 2 : ℝ) = 1 / 6 := by norm_num [bernoulli_two]
  have hb4 : (_root_.bernoulli 4 : ℝ) = -1 / 30 := by norm_num [bernoulli_four_eq]
  have hf0 : (0! : ℝ) = 1 := by norm_num
  have hf2 : (2! : ℝ) = 2 := by norm_num
  have hf4 : (4! : ℝ) = 24 := by norm_num
  simp only [mul_zero, Nat.sub_zero, mul_one, show 2 * 1 + 2 - 2 = 2 by rfl,
    show 2 * 2 = 4 by rfl, Nat.sub_self, hb0, hb2, hb4, hf0, hf2, hf4, pow_zero, pow_one, one_pow,
    div_one, mul_one, one_mul]
  have hc0 : ((-1 / 30 : ℝ) ^ ℓ / (24 : ℝ) ^ ℓ) = (-1 / 720 : ℝ) ^ ℓ := by
    rw [← div_pow]; norm_num
  have hc1 : (-1 : ℝ) ^ (ℓ + 1) * ((1 / 6 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ) *
      ((1 / 6 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ) = -((-1 / 720 : ℝ) ^ ℓ * (5 : ℝ) ^ ℓ) := by
    calc (-1 : ℝ) ^ (ℓ + 1) * ((1 / 6 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ) *
            ((1 / 6 : ℝ) ^ ℓ / (2 : ℝ) ^ ℓ)
        = (-1 : ℝ) * ((-1 : ℝ) ^ ℓ * (((1 / 6 : ℝ) / 2) ^ ℓ * ((1 / 6 : ℝ) / 2) ^ ℓ)) := by
          rw [← div_pow, pow_succ]; ring
      _ = (-1 : ℝ) * ((-1 : ℝ) * ((1 / 6 : ℝ) / 2 * ((1 / 6 : ℝ) / 2))) ^ ℓ := by
          rw [← mul_pow, ← mul_pow]
      _ = -((-1 / 720 : ℝ) ^ ℓ * (5 : ℝ) ^ ℓ) := by
          rw [← mul_pow, show (-1 : ℝ) * ((1 / 6 : ℝ) / 2 * ((1 / 6 : ℝ) / 2)) =
            (-1 / 720 : ℝ) * 5 by norm_num]; ring
  have hsign2 : (-1 : ℝ) ^ ((ℓ + 1) * 2) = 1 := by
    rw [mul_comm (ℓ + 1) 2, pow_mul, neg_one_sq, one_pow]
  rw [hc0, hc1, hsign2, one_mul]
  simp only [C_neg, C_mul]
  ring

/-- For every $\ell \ge 1$, every complex root $Z \in \mathbb{C}$ of
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly 1 ℓ` is real (`Z.im = 0`). -/
theorem generalizedRamanujanPoly_one_roots_real {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Z : ℂ}
    (hZ : (generalizedRamanujanPoly 1 ℓ).aeval Z = 0) : Z.im = 0 := by
  rw [generalizedRamanujanPoly_one_eq, map_mul, aeval_C] at hZ
  have hc_ne : (algebraMap ℝ ℂ ((-1 / 720 : ℝ) ^ ℓ)) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap ℝ ℂ).injective]
    exact pow_ne_zero ℓ (by norm_num)
  have hquad : (X ^ 2 - C ((5 : ℝ) ^ ℓ) * X + 1 : ℝ[X]).aeval Z = 0 :=
    (mul_eq_zero.mp hZ).resolve_left hc_ne
  have hquad' : Z ^ 2 - (((5 : ℝ) ^ ℓ : ℝ) : ℂ) * Z + 1 = 0 := by
    simpa using hquad
  have him0 := congrArg Complex.im hquad'
  have hre0 := congrArg Complex.re hquad'
  simp only [sq, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_im, Complex.zero_im, zero_mul, add_zero] at him0
  simp only [sq, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re, zero_mul, sub_zero] at hre0
  by_contra him_ne
  have hfac : (2 * Z.re - (5 : ℝ) ^ ℓ) * Z.im = 0 := by linarith
  have h2re : 2 * Z.re = (5 : ℝ) ^ ℓ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right him_ne)
  have h5 : (5 : ℝ) ≤ (5 : ℝ) ^ ℓ := le_self_pow₀ (by norm_num) (by omega)
  nlinarith [sq_nonneg Z.im]

/-- At $k = 1$, the conclusion of `Papers.«arxiv-2306.10283».GeneralizedRamanujanRootsConjecture`
holds unconditionally for every $\ell \ge 1$. -/
theorem generalizedRamanujanPoly_one_conjecture_holds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Z : ℂ}
    (hZ : (generalizedRamanujanPoly 1 ℓ).aeval Z = 0) (him : Z.im ≠ 0) :
    ‖Z‖ = 1 ∧ ((generalizedRamanujanPoly 1 ℓ).map (algebraMap ℝ ℂ)).rootMultiplicity Z = 1 :=
  (him (generalizedRamanujanPoly_one_roots_real hℓ hZ)).elim

private lemma generalizedRamanujanPoly_three_one_eq :
    generalizedRamanujanPoly 3 1 =
      C (1 / 3628800 : ℝ) * (X ^ 2 + X + 1) * (-C 3 * X ^ 2 + C 13 * X - C 3) := by
  rw [generalizedRamanujanPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hb0 : (_root_.bernoulli 0 : ℝ) = 1 := by norm_num [_root_.bernoulli_zero]
  have hb2 : (_root_.bernoulli 2 : ℝ) = 1 / 6 := by norm_num [bernoulli_two]
  have hb4 : (_root_.bernoulli 4 : ℝ) = -1 / 30 := by norm_num [bernoulli_four_eq]
  have hb6 : (_root_.bernoulli 6 : ℝ) = 1 / 42 := by norm_num [bernoulli_six_eq]
  have hb8 : (_root_.bernoulli 8 : ℝ) = -1 / 30 := by norm_num [bernoulli_eight_eq]
  have hf0 : (0! : ℝ) = 1 := by norm_num
  have hf2 : (2! : ℝ) = 2 := by norm_num
  have hf4 : (4! : ℝ) = 24 := by norm_num
  have hf6 : (6! : ℝ) = 720 := by norm_num
  have hf8 : (8! : ℝ) = 40320 := by norm_num
  have h0 : (-1 : ℝ) ^ ((1 + 1) * 0) * ((_root_.bernoulli (2 * 0) : ℝ) ^ 1 / ((2 * 0)! : ℝ) ^ 1) *
      ((_root_.bernoulli (2 * 3 + 2 - 2 * 0) : ℝ) ^ 1 / ((2 * 3 + 2 - 2 * 0)! : ℝ) ^ 1) =
      -3 * (1 / 3628800 : ℝ) := by norm_num [hb0, hb8, hf0, hf8]
  have h1 : (-1 : ℝ) ^ ((1 + 1) * 1) * ((_root_.bernoulli (2 * 1) : ℝ) ^ 1 / ((2 * 1)! : ℝ) ^ 1) *
      ((_root_.bernoulli (2 * 3 + 2 - 2 * 1) : ℝ) ^ 1 / ((2 * 3 + 2 - 2 * 1)! : ℝ) ^ 1) =
      10 * (1 / 3628800 : ℝ) := by norm_num [hb2, hb6, hf2, hf6]
  have h2 : (-1 : ℝ) ^ ((1 + 1) * 2) * ((_root_.bernoulli (2 * 2) : ℝ) ^ 1 / ((2 * 2)! : ℝ) ^ 1) *
      ((_root_.bernoulli (2 * 3 + 2 - 2 * 2) : ℝ) ^ 1 / ((2 * 3 + 2 - 2 * 2)! : ℝ) ^ 1) =
      7 * (1 / 3628800 : ℝ) := by norm_num [hb4, hf4]
  have h3 : (-1 : ℝ) ^ ((1 + 1) * 3) * ((_root_.bernoulli (2 * 3) : ℝ) ^ 1 / ((2 * 3)! : ℝ) ^ 1) *
      ((_root_.bernoulli (2 * 3 + 2 - 2 * 3) : ℝ) ^ 1 / ((2 * 3 + 2 - 2 * 3)! : ℝ) ^ 1) =
      10 * (1 / 3628800 : ℝ) := by norm_num [hb6, hb2, hf6, hf2]
  have h4 : (-1 : ℝ) ^ ((1 + 1) * 4) * ((_root_.bernoulli (2 * 4) : ℝ) ^ 1 / ((2 * 4)! : ℝ) ^ 1) *
      ((_root_.bernoulli (2 * 3 + 2 - 2 * 4) : ℝ) ^ 1 / ((2 * 3 + 2 - 2 * 4)! : ℝ) ^ 1) =
      -3 * (1 / 3628800 : ℝ) := by norm_num [hb8, hb0, hf8, hf0]
  rw [h0, h1, h2, h3, h4]
  simp only [C_mul, C_neg, C_ofNat]
  ring

/-- Concrete non-real unit-circle root witness for
`Papers.«arxiv-2306.10283».generalizedRamanujanPoly 3 1`:
$Z_0 = -\frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}$ satisfies $\mathrm{Im}(Z_0) \ne 0$,
$\|Z_0\| = 1$, $R_7^{(1)}(Z_0) = 0$, and complex root multiplicity $1$. -/
theorem generalizedRamanujanPoly_three_one_nonreal_root_witness :
    let Z₀ : ℂ := -1 / 2 + (Real.sqrt 3 / 2) * Complex.I
    Z₀.im ≠ 0 ∧
      ‖Z₀‖ = 1 ∧
      (generalizedRamanujanPoly 3 1).aeval Z₀ = 0 ∧
      ((generalizedRamanujanPoly 3 1).map (algebraMap ℝ ℂ)).rootMultiplicity Z₀ = 1 := by
  dsimp only
  set Z₀ : ℂ := -1 / 2 + (Real.sqrt 3 / 2) * Complex.I
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hre : Z₀.re = -1 / 2 := by
    simp [Z₀]
  have him : Z₀.im = Real.sqrt 3 / 2 := by
    simp [Z₀]
  have him_ne : Z₀.im ≠ 0 := by
    rw [him]
    positivity
  have hnorm : ‖Z₀‖ = 1 := by
    have hnsq : Complex.normSq Z₀ = 1 := by
      rw [Complex.normSq_apply, hre, him]
      nlinarith [hsq3]
    have hsq : ‖Z₀‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hnsq, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg Z₀) zero_le_one).mp hsq
  have hcyclo : Z₀ ^ 2 + Z₀ + 1 = 0 := by
    apply Complex.ext
    · simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, hre, him]
      nlinarith [hsq3]
    · simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, hre, him]
      ring
  have haeval : (generalizedRamanujanPoly 3 1).aeval Z₀ = 0 := by
    rw [generalizedRamanujanPoly_three_one_eq, map_mul, map_mul]
    have hmid : (X ^ 2 + X + 1 : ℝ[X]).aeval Z₀ = 0 := by
      simpa using hcyclo
    rw [hmid, mul_zero, zero_mul]
  refine ⟨him_ne, hnorm, haeval, ?_⟩
  set P : ℂ[X] := (generalizedRamanujanPoly 3 1).map (algebraMap ℝ ℂ)
  have hP0 : P ≠ 0 :=
    Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective |>.mpr
      (generalizedRamanujanPoly_ne_zero 3 1)
  have hP_fac :
      P = C (1 / 3628800 : ℂ) * (X ^ 2 + X + 1) * (-C 3 * X ^ 2 + C 13 * X - C 3) := by
    dsimp only [P]
    rw [generalizedRamanujanPoly_three_one_eq]
    simp [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]
  have hP_root : P.IsRoot Z₀ := by
    rw [IsRoot.def, eval_map_algebraMap]
    exact haeval
  have hP_deriv_ne : ¬ P.derivative.IsRoot Z₀ := by
    rw [IsRoot.def, hP_fac, derivative_mul, eval_add, eval_mul, eval_mul, eval_mul,
      show (X ^ 2 + X + 1 : ℂ[X]).eval Z₀ = 0 by simpa using hcyclo, mul_zero, zero_mul, add_zero]
    have h1 : (C (1 / 3628800 : ℂ) * (X ^ 2 + X + 1)).derivative.eval Z₀ =
        (1 / 3628800 : ℂ) * (2 * Z₀ + 1) := by
      rw [derivative_C_mul, derivative_add, derivative_add, derivative_X_pow, derivative_X,
        derivative_one]
      simp
    have h2 : (-C 3 * X ^ 2 + C 13 * X - C 3 : ℂ[X]).eval Z₀ = 16 * Z₀ := by
      simp only [eval_sub, eval_add, eval_mul, eval_neg, eval_C, eval_pow, eval_X]
      linear_combination -3 * hcyclo
    rw [h1, h2]
    intro h0
    have him0 := congrArg Complex.im h0
    have hprod_im :
        ((1 / 3628800 : ℂ) * (2 * Z₀ + 1) * (16 * Z₀)).im = -Real.sqrt 3 / 453600 := by
      have hexp :
          (1 / 3628800 : ℂ) * (2 * Z₀ + 1) * (16 * Z₀) =
            (-1 / 226800 : ℂ) * Z₀ - (1 / 113400 : ℂ) := by
        linear_combination (32 / 3628800 : ℂ) * hcyclo
      rw [hexp, Complex.sub_im, Complex.mul_im, hre, him]
      norm_num
      ring
    rw [hprod_im, Complex.zero_im] at him0
    linarith
  have hpos_mult : 0 < P.rootMultiplicity Z₀ := (rootMultiplicity_pos hP0).mpr hP_root
  have hle_mult : P.rootMultiplicity Z₀ ≤ 1 := by
    rw [← not_lt, one_lt_rootMultiplicity_iff_isRoot hP0]
    exact fun ⟨_, hd⟩ ↦ hP_deriv_ne hd
  omega

end GeneralizedRootsConjectureAndWitnesses

end Papers.arxiv_2306_10283
