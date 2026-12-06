module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Bernstein Combinatorial Identities and Maximum Bernstein-Type Operators

This module formalizes the univariate Bernstein combinatorial identities, the composition
operator, the composed linear Bernstein operator, and the nonlinear maximum Bernstein-type
operator on $C([0, 1], \mathbb{R})$ studied in Section 4 of Sorin G. Gal and Constantin P.
Niculescu, *Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
theorems* (`arXiv:2302.04779v1`).

## Main declarations

- **Univariate monomials on $[0, 1]$**:
  - `Papers.arxiv_2302_04779.unitIntervalMonomial`: the continuous monomial $e_k(x) = x^k$ in
    `C(I, ℝ)`, together with `Papers.arxiv_2302_04779.unitIntervalMonomial_zero`,
    `Papers.arxiv_2302_04779.unitIntervalMonomial_one_apply`, and
    `Papers.arxiv_2302_04779.unitIntervalMonomial_two_eq_sq`.
- **Bernstein combinatorial identities**:
  - `Papers.arxiv_2302_04779.sum_choose_mul_pow_one_sub_pow`:
    $\sum_{k=0}^n \binom{n}{k} x^k (1 - x)^{n-k} = 1$ for all $x \in \mathbb{R}$.
  - `Papers.arxiv_2302_04779.sum_mul_choose_mul_pow_one_sub_pow`:
    $\sum_{k=0}^n k \binom{n}{k} x^k (1 - x)^{n-k} = n x$ for all $x \in \mathbb{R}$.
  - `Papers.arxiv_2302_04779.sum_sq_mul_choose_mul_pow_one_sub_pow`:
    $\sum_{k=0}^n k^2 \binom{n}{k} x^k (1 - x)^{n-k} = n x (1 - x + n x)$ for all
    $x \in \mathbb{R}$.
  - `Papers.arxiv_2302_04779.sum_mul_bernstein` and
    `Papers.arxiv_2302_04779.sum_sq_mul_bernstein`: first- and second-moment identities for
    the unit-interval Bernstein basis functions `bernstein n k`.
- **Composition and linear Bernstein-type operators**:
  - `Papers.arxiv_2302_04779.compOp`: the composition operator $A(f) = f \circ \varphi$ on
    `C(I, ℝ)`, together with linearity, monotonicity, positivity on `1`, and the Korovkin test
    identities `Papers.arxiv_2302_04779.compOp_one_mul_compOp_monomial_two` and
    `Papers.arxiv_2302_04779.compOp_one_mul_compOp_monomial_two_neg`.
  - `Papers.arxiv_2302_04779.compBernsteinOp`: the composed Bernstein operator
    $B_n(f)(x) = \sum_{k=0}^n p_{n,k}(\varphi(x)) f(k/n)$, together with
    `Papers.arxiv_2302_04779.compBernsteinOp_apply_range`,
    `Papers.arxiv_2302_04779.compBernsteinOp_neg_monomial_one`, and
    `Papers.arxiv_2302_04779.compBernsteinOp_monomial_two_apply`.
- **Nonlinear maximum Bernstein-type operator**:
  - `Papers.arxiv_2302_04779.maxBernsteinOp`: the nonlinear operator
    $T_n(f) = \max\{B_n(f), B_{n+1}(f)\}$, its monotonicity, subadditivity, positive
    homogeneity, strong translatability (`Papers.arxiv_2302_04779.maxBernsteinOp_add_const`),
    genuine nonlinearity (`Papers.arxiv_2302_04779.exists_maxBernsteinOp_id_add_ne`), moment
    formulas, and quadratic norm estimate
    `Papers.arxiv_2302_04779.norm_maxBernsteinOp_quadExpr_le`.

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`), Section 4:
- Eq. (4.1): `Papers.arxiv_2302_04779.sum_choose_mul_pow_one_sub_pow`.
- Eq. (4.2): `Papers.arxiv_2302_04779.sum_mul_choose_mul_pow_one_sub_pow`.
- Eq. (4.3): `Papers.arxiv_2302_04779.sum_sq_mul_choose_mul_pow_one_sub_pow`.
- Example 1: `Papers.arxiv_2302_04779.compOp`,
  `Papers.arxiv_2302_04779.compBernsteinOp`, `Papers.arxiv_2302_04779.maxBernsteinOp`,
  `Papers.arxiv_2302_04779.maxBernsteinOp_quadExpr_apply`,
  `Papers.arxiv_2302_04779.norm_maxBernsteinOp_quadExpr_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_04779

open scoped unitInterval

/-! ### Univariate monomials on the unit interval -/

/-- The univariate monomial $e_k(x) = x^k$ as a continuous real-valued function on $I = [0, 1]$. -/
@[nolint defsWithUnderscore]
def unitIntervalMonomial (k : ℕ) : C(I, ℝ) :=
  ⟨fun x : I ↦ (x : ℝ) ^ k, by fun_prop⟩

/-- Explicit constructor characterization of `unitIntervalMonomial`. -/
theorem unitIntervalMonomial_def (k : ℕ) :
    unitIntervalMonomial k = ⟨fun x : I ↦ (x : ℝ) ^ k, by fun_prop⟩ := by
  unfold unitIntervalMonomial
  rfl

@[simp, grind =]
theorem unitIntervalMonomial_apply (k : ℕ) (x : I) :
    unitIntervalMonomial k x = (x : ℝ) ^ k := by
  unfold unitIntervalMonomial
  rfl

/-- The zeroth monomial on $I$ is the constant function $1$. -/
@[simp, grind =]
theorem unitIntervalMonomial_zero : unitIntervalMonomial 0 = 1 := by
  ext x
  simp

/-- Pointwise evaluation of the first monomial $e_1(x) = x$ on $I$. -/
theorem unitIntervalMonomial_one_apply (x : I) :
    unitIntervalMonomial 1 x = (x : ℝ) := by
  simp

/-- The quadratic monomial $e_2$ on $I$ equals the square of $e_1$. -/
theorem unitIntervalMonomial_two_eq_sq :
    unitIntervalMonomial 2 = unitIntervalMonomial 1 ^ 2 := by
  ext x
  simp

/-! ### Combinatorial identities for Bernstein basis polynomials -/

/-- Partition of unity for the Bernstein basis polynomials over all $x \in \mathbb{R}$:
$\sum_{k=0}^n \binom{n}{k} x^k (1 - x)^{n-k} = 1$. -/
theorem sum_choose_mul_pow_one_sub_pow (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) = 1 := by
  have h := congr_arg (Polynomial.aeval x) (bernsteinPolynomial.sum ℝ n)
  simpa [bernsteinPolynomial] using h

/-- First-moment combinatorial identity for Bernstein basis polynomials over all $x \in \mathbb{R}$:
$\sum_{k=0}^n k \binom{n}{k} x^k (1 - x)^{n-k} = n x$. -/
theorem sum_mul_choose_mul_pow_one_sub_pow (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) =
      (n : ℝ) * x := by
  have h := congr_arg (Polynomial.aeval x) (bernsteinPolynomial.sum_smul ℝ n)
  simpa [bernsteinPolynomial, mul_assoc] using h

private lemma nat_mul_sub_one_cast_add (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℝ) + (m : ℝ) = (m : ℝ) ^ 2 := by
  rcases m with _ | m
  · simp
  · push_cast
    ring

/-- Second-moment combinatorial identity for Bernstein basis polynomials over all
$x \in \mathbb{R}$: $\sum_{k=0}^n k^2 \binom{n}{k} x^k (1 - x)^{n-k} = n x (1 - x + n x)$. -/
theorem sum_sq_mul_choose_mul_pow_one_sub_pow (n : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k)) =
      (n : ℝ) * x * (1 - x + (n : ℝ) * x) := by
  have h₂ := congr_arg (Polynomial.aeval x) (bernsteinPolynomial.sum_mul_smul ℝ n)
  simp only [bernsteinPolynomial, map_sum, map_mul, map_pow, map_sub, map_one,
    map_natCast, Polynomial.aeval_X, nsmul_eq_mul] at h₂
  have h₁ := sum_mul_choose_mul_pow_one_sub_pow n x
  calc
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
      = ∑ k ∈ Finset.range (n + 1),
          ((((k * (k - 1) : ℕ) : ℝ) + (k : ℝ)) *
            ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [nat_mul_sub_one_cast_add]
        ring
    _ = (∑ k ∈ Finset.range (n + 1),
          ((k * (k - 1) : ℕ) : ℝ) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))) +
        ∑ k ∈ Finset.range (n + 1),
          (k : ℝ) * (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ((n * (n - 1) : ℕ) : ℝ) * x ^ 2 + (n : ℝ) * x := by rw [h₂, h₁]
    _ = (n : ℝ) * x * (1 - x + (n : ℝ) * x) := by
        rcases n with _ | n
        · simp
        · push_cast
          ring

/-- First-moment identity for the Bernstein basis functions on $I = [0, 1]$:
$\sum_{k=0}^n k \, p_{n,k}(y) = n y$. -/
theorem sum_mul_bernstein (n : ℕ) (y : I) :
    (∑ k : Fin (n + 1), (k : ℝ) * bernstein n k y) = (n : ℝ) * (y : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) * bernstein n k y)]
  simpa [bernstein_apply, mul_assoc] using sum_mul_choose_mul_pow_one_sub_pow n (y : ℝ)

/-- Second-moment identity for the Bernstein basis functions on $I = [0, 1]$:
$\sum_{k=0}^n k^2 \, p_{n,k}(y) = n y (1 - y + n y)$. -/
theorem sum_sq_mul_bernstein (n : ℕ) (y : I) :
    (∑ k : Fin (n + 1), (k : ℝ) ^ 2 * bernstein n k y) =
      (n : ℝ) * (y : ℝ) * (1 - (y : ℝ) + (n : ℝ) * (y : ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (k : ℝ) ^ 2 * bernstein n k y)]
  simpa [bernstein_apply, mul_assoc] using sum_sq_mul_choose_mul_pow_one_sub_pow n (y : ℝ)

/-! ### Composition operator and composed Bernstein operator -/

section CompositionAndBernstein

variable (φ : C(I, I))

/-- The composition operator $A(f) = f \circ \varphi$ on $C(I, \mathbb{R})$ associated with a
continuous self-map $\varphi : C(I, I)$. -/
def compOp (f : C(I, ℝ)) : C(I, ℝ) :=
  f.comp φ

/-- Explicit definition of `compOp` as precomposition with `φ`. -/
theorem compOp_def (f : C(I, ℝ)) : compOp φ f = f.comp φ := by
  unfold compOp
  rfl

@[simp, grind =]
theorem compOp_apply (f : C(I, ℝ)) (x : I) : compOp φ f x = f (φ x) := by
  unfold compOp
  rfl

/-- The composition operator `compOp φ` is unital. -/
@[simp, grind =]
theorem compOp_one : compOp φ 1 = 1 := by
  ext x
  simp

/-- Additivity of the composition operator `compOp φ`. -/
theorem compOp_add (f g : C(I, ℝ)) : compOp φ (f + g) = compOp φ f + compOp φ g := by
  ext x
  simp

/-- Scalar homogeneity of the composition operator `compOp φ`. -/
theorem compOp_smul (α : ℝ) (f : C(I, ℝ)) : compOp φ (α • f) = α • compOp φ f := by
  ext x
  simp

/-- Monotonicity of the composition operator `compOp φ`. -/
theorem compOp_mono : Monotone (compOp φ) :=
  fun _ _ hfg x ↦ hfg (φ x)

/-- Pointwise strict positivity of `compOp φ 1` on $I$. -/
theorem compOp_one_pos (x : I) : 0 < compOp φ 1 x := by
  simp

/-- Univariate Korovkin test identity $A(1) A(e_2) = A(e_1)^2$ for
$A = \mathrm{compOp}\,\varphi$. -/
theorem compOp_one_mul_compOp_monomial_two :
    compOp φ 1 * compOp φ (unitIntervalMonomial 2) = (compOp φ (unitIntervalMonomial 1)) ^ 2 := by
  ext x
  simp [sq]

/-- Signed Korovkin test identity $A(1) A(e_2) = A(-e_1)^2$ for
$A = \mathrm{compOp}\,\varphi$. -/
theorem compOp_one_mul_compOp_monomial_two_neg :
    compOp φ 1 * compOp φ (unitIntervalMonomial 2) =
      (compOp φ (-unitIntervalMonomial 1)) ^ 2 := by
  ext x
  simp

/-- The Bernstein-type operator
$B_n(f) = (B_n^{\mathrm{std}} f) \circ \varphi$ on $C(I, \mathbb{R})$ attached to a continuous
map $\varphi : C(I, I)$. -/
noncomputable def compBernsteinOp (n : ℕ) (f : C(I, ℝ)) : C(I, ℝ) :=
  (bernsteinApproximation n f).comp φ

/-- Explicit definition of `compBernsteinOp` in terms of `bernsteinApproximation`. -/
theorem compBernsteinOp_def (n : ℕ) (f : C(I, ℝ)) :
    compBernsteinOp φ n f = (bernsteinApproximation n f).comp φ := by
  unfold compBernsteinOp
  rfl

@[simp, grind =]
theorem compBernsteinOp_apply (n : ℕ) (f : C(I, ℝ)) (x : I) :
    compBernsteinOp φ n f x = ∑ k : Fin (n + 1), bernstein n k (φ x) * f (bernstein.z k) := by
  simp [compBernsteinOp, bernsteinApproximation.apply]

/-- Explicit range-sum expansion
$B_n(f)(x) = \sum_{k=0}^n \binom{n}{k} \varphi(x)^k (1 - \varphi(x))^{n-k} f(k/n)$ of
`compBernsteinOp`. -/
theorem compBernsteinOp_apply_range (n : ℕ) (f : C(I, ℝ)) (x : I) :
    compBernsteinOp φ n f x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (φ x : ℝ) ^ k * (1 - (φ x : ℝ)) ^ (n - k) *
          f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ))) := by
  rw [compBernsteinOp_apply]
  have hz : ∀ k : Fin (n + 1),
      bernstein.z k = Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ)) := fun k ↦ by
    have hmem : ((k : ℝ) / (n : ℝ)) ∈ I :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast k.is_le) (by positivity)⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]
    rfl
  simp_rw [hz, bernstein_apply]
  exact Fin.sum_univ_eq_sum_range (fun k ↦
    (n.choose k : ℝ) * (φ x : ℝ) ^ k * (1 - (φ x : ℝ)) ^ (n - k) *
      f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / (n : ℝ)))) (n + 1)

/-- Additivity of the composed Bernstein operator `compBernsteinOp φ n`. -/
theorem compBernsteinOp_add (n : ℕ) (f g : C(I, ℝ)) :
    compBernsteinOp φ n (f + g) = compBernsteinOp φ n f + compBernsteinOp φ n g := by
  ext x
  simp [mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of the composed Bernstein operator `compBernsteinOp φ n`. -/
theorem compBernsteinOp_smul (n : ℕ) (α : ℝ) (f : C(I, ℝ)) :
    compBernsteinOp φ n (α • f) = α • compBernsteinOp φ n f := by
  ext x
  simp [Finset.mul_sum, mul_left_comm]

/-- Monotonicity of the composed Bernstein operator `compBernsteinOp φ n`. -/
theorem compBernsteinOp_mono (n : ℕ) : Monotone (compBernsteinOp φ n) := by
  intro f g hfg
  rw [ContinuousMap.le_def]
  intro x
  rw [compBernsteinOp_apply, compBernsteinOp_apply]
  gcongr with k
  exact hfg (bernstein.z k)

/-- The composed Bernstein operator `compBernsteinOp φ n` preserves the constant function `1`. -/
@[simp, grind =]
theorem compBernsteinOp_one (n : ℕ) : compBernsteinOp φ n 1 = 1 := by
  ext x
  simp

/-- Action of `compBernsteinOp φ n` on $-e_1$ for $n \ge 1$:
$B_n(-e_1) = -A(e_1) = -\varphi$. -/
theorem compBernsteinOp_neg_monomial_one {n : ℕ} (hn : 1 ≤ n) :
    compBernsteinOp φ n (-unitIntervalMonomial 1) = -compOp φ (unitIntervalMonomial 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  ext x
  simp only [compBernsteinOp_apply, ContinuousMap.neg_apply, unitIntervalMonomial_apply, pow_one,
    bernstein.z, compOp_apply]
  calc
    (∑ k : Fin (n + 1), bernstein n k (φ x) * -((k : ℝ) / (n : ℝ)))
      = -(1 / (n : ℝ)) * ∑ k : Fin (n + 1), (k : ℝ) * bernstein n k (φ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = -(1 / (n : ℝ)) * ((n : ℝ) * (φ x : ℝ)) := by rw [sum_mul_bernstein]
    _ = -(φ x : ℝ) := by field_simp

/-- Action of `compBernsteinOp φ n` on $e_2$ for $n \ge 1$:
$B_n(e_2)(x) = \varphi(x)^2 + \frac{\varphi(x)(1 - \varphi(x))}{n}$. -/
theorem compBernsteinOp_monomial_two_apply {n : ℕ} (hn : 1 ≤ n) (x : I) :
    compBernsteinOp φ n (unitIntervalMonomial 2) x =
      (φ x : ℝ) ^ 2 + (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [compBernsteinOp_apply, unitIntervalMonomial_apply, bernstein.z]
  calc
    (∑ k : Fin (n + 1), bernstein n k (φ x) * ((k : ℝ) / (n : ℝ)) ^ 2)
      = (1 / (n : ℝ) ^ 2) * ∑ k : Fin (n + 1), (k : ℝ) ^ 2 * bernstein n k (φ x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = (1 / (n : ℝ) ^ 2) *
          ((n : ℝ) * (φ x : ℝ) * (1 - (φ x : ℝ) + (n : ℝ) * (φ x : ℝ))) := by
        rw [sum_sq_mul_bernstein]
    _ = (φ x : ℝ) ^ 2 + (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ) := by
        field_simp
        ring

/-! ### Nonlinear maximum of consecutive Bernstein-type operators -/

/-- The nonlinear maximum Bernstein-type operator
$T_n(f) = \max\{B_n(f), B_{n+1}(f)\}$ on $C(I, \mathbb{R})$. -/
noncomputable def maxBernsteinOp (n : ℕ) (f : C(I, ℝ)) : C(I, ℝ) :=
  compBernsteinOp φ n f ⊔ compBernsteinOp φ (n + 1) f

/-- Explicit lattice-supremum definition of `maxBernsteinOp`. -/
theorem maxBernsteinOp_def (n : ℕ) (f : C(I, ℝ)) :
    maxBernsteinOp φ n f = compBernsteinOp φ n f ⊔ compBernsteinOp φ (n + 1) f := by
  unfold maxBernsteinOp
  rfl

@[simp, grind =]
theorem maxBernsteinOp_apply (n : ℕ) (f : C(I, ℝ)) (x : I) :
    maxBernsteinOp φ n f x = compBernsteinOp φ n f x ⊔ compBernsteinOp φ (n + 1) f x := by
  unfold maxBernsteinOp
  rfl

/-- Monotonicity of `maxBernsteinOp φ n`. -/
theorem maxBernsteinOp_mono (n : ℕ) : Monotone (maxBernsteinOp φ n) :=
  fun _ _ hfg ↦ sup_le_sup (compBernsteinOp_mono φ n hfg) (compBernsteinOp_mono φ (n + 1) hfg)

/-- Subadditivity of `maxBernsteinOp φ n`. -/
theorem maxBernsteinOp_subadditive (n : ℕ) (f g : C(I, ℝ)) :
    maxBernsteinOp φ n (f + g) ≤ maxBernsteinOp φ n f + maxBernsteinOp φ n g := by
  rw [maxBernsteinOp_def, compBernsteinOp_add, compBernsteinOp_add]
  exact sup_le (add_le_add le_sup_left le_sup_left) (add_le_add le_sup_right le_sup_right)

/-- Positive homogeneity of `maxBernsteinOp φ n` for nonnegative scalars $\alpha \ge 0$. -/
theorem maxBernsteinOp_smul_of_nonneg (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (f : C(I, ℝ)) :
    maxBernsteinOp φ n (α • f) = α • maxBernsteinOp φ n f := by
  ext x
  simp only [maxBernsteinOp_def, ContinuousMap.sup_apply, compBernsteinOp_smul,
    ContinuousMap.smul_apply, smul_eq_mul]
  exact (mul_max_of_nonneg (compBernsteinOp φ n f x) (compBernsteinOp φ (n + 1) f x) hα).symm

/-- Strong translatability of `maxBernsteinOp φ n` for all real constants
$\alpha \in \mathbb{R}$. -/
theorem maxBernsteinOp_add_const (n : ℕ) (f : C(I, ℝ)) (α : ℝ) :
    maxBernsteinOp φ n (f + α • 1) = maxBernsteinOp φ n f + α • 1 := by
  ext x
  simp only [maxBernsteinOp_def, ContinuousMap.sup_apply, compBernsteinOp_add,
    compBernsteinOp_smul, compBernsteinOp_one, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.one_apply, smul_eq_mul, mul_one]
  exact max_add_add_right (compBernsteinOp φ n f x) (compBernsteinOp φ (n + 1) f x) α

/-- The nonlinear operator `maxBernsteinOp φ n` is unital. -/
@[simp, grind =]
theorem maxBernsteinOp_one (n : ℕ) : maxBernsteinOp φ n 1 = 1 := by
  rw [maxBernsteinOp_def, compBernsteinOp_one, compBernsteinOp_one, sup_idem]

/-- For $\varphi = \mathrm{id}_I$ and every $n \ge 1$, `maxBernsteinOp (.id I) n` fails to be
additive on $C(I, \mathbb{R})$. -/
theorem exists_maxBernsteinOp_id_add_ne {n : ℕ} (hn : 1 ≤ n) :
    ∃ f g : C(I, ℝ),
      maxBernsteinOp (.id I) n (f + g) ≠
        maxBernsteinOp (.id I) n f + maxBernsteinOp (.id I) n g := by
  refine ⟨unitIntervalMonomial 2, -unitIntervalMonomial 2, ?_⟩
  intro hEq
  let x₀ : I := ⟨1 / 2, by norm_num⟩
  have hval := congr_arg (fun h : C(I, ℝ) ↦ h x₀) hEq
  have hzero : ∀ m : ℕ, compBernsteinOp (.id I) m 0 x₀ = 0 := fun m ↦ by simp
  have hlhs :
      maxBernsteinOp (.id I) n (unitIntervalMonomial 2 + -unitIntervalMonomial 2) x₀ = 0 := by
    rw [add_neg_cancel, maxBernsteinOp_def, ContinuousMap.sup_apply, hzero n, hzero (n + 1),
      sup_idem]
  have hneg : ∀ m : ℕ,
      compBernsteinOp (.id I) m (-unitIntervalMonomial 2) x₀ =
        -compBernsteinOp (.id I) m (unitIntervalMonomial 2) x₀ :=
    fun m ↦ by simp [Finset.sum_neg_distrib]
  have hm₁ := compBernsteinOp_monomial_two_apply (.id I) hn x₀
  have hm₂ := compBernsteinOp_monomial_two_apply (.id I) (by omega : 1 ≤ n + 1) x₀
  simp only [ContinuousMap.id_apply, x₀, Nat.cast_add, Nat.cast_one] at hm₁ hm₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : 1 / (4 * ((n : ℝ) + 1)) < 1 / (4 * (n : ℝ)) := by
    gcongr
    linarith
  have h1 : (1 / 2 : ℝ) ^ 2 + 1 / 2 * (1 - 1 / 2) / (n : ℝ) = 1 / 4 + 1 / (4 * (n : ℝ)) := by
    field_simp
    ring
  have h2 :
      (1 / 2 : ℝ) ^ 2 + 1 / 2 * (1 - 1 / 2) / ((n : ℝ) + 1) =
        1 / 4 + 1 / (4 * ((n : ℝ) + 1)) := by
    field_simp
    ring
  have hmax₁ :
      maxBernsteinOp (.id I) n (unitIntervalMonomial 2) x₀ = 1 / 4 + 1 / (4 * (n : ℝ)) := by
    rw [maxBernsteinOp_def, ContinuousMap.sup_apply, hm₁, hm₂, h1, h2]
    exact sup_eq_left.mpr (by linarith)
  have hmax₂ :
      maxBernsteinOp (.id I) n (-unitIntervalMonomial 2) x₀ =
        -(1 / 4 + 1 / (4 * ((n : ℝ) + 1))) := by
    rw [maxBernsteinOp_def, ContinuousMap.sup_apply, hneg n, hneg (n + 1), hm₁, hm₂, h1, h2]
    exact sup_eq_right.mpr (by linarith)
  rw [hlhs, ContinuousMap.add_apply, hmax₁, hmax₂] at hval
  linarith

/-- Action of `maxBernsteinOp φ n` on $-e_1$ for $n \ge 1$:
$T_n(-e_1) = -A(e_1) = -\varphi$. -/
theorem maxBernsteinOp_neg_monomial_one {n : ℕ} (hn : 1 ≤ n) :
    maxBernsteinOp φ n (-unitIntervalMonomial 1) = -compOp φ (unitIntervalMonomial 1) := by
  rw [maxBernsteinOp_def, compBernsteinOp_neg_monomial_one φ hn,
    compBernsteinOp_neg_monomial_one φ (by omega), sup_idem]

/-- Action of `maxBernsteinOp φ n` on $e_2$ for $n \ge 1$:
$T_n(e_2)(x) = \varphi(x)^2 + \frac{\varphi(x)(1 - \varphi(x))}{n}$. -/
theorem maxBernsteinOp_monomial_two_apply {n : ℕ} (hn : 1 ≤ n) (x : I) :
    maxBernsteinOp φ n (unitIntervalMonomial 2) x =
      (φ x : ℝ) ^ 2 + (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ) := by
  rw [maxBernsteinOp_def, ContinuousMap.sup_apply, compBernsteinOp_monomial_two_apply φ hn x,
    compBernsteinOp_monomial_two_apply φ (by omega) x]
  refine sup_eq_left.mpr ?_
  have h0 : (0 : ℝ) ≤ (φ x : ℝ) := by unit_interval
  have h1 : (0 : ℝ) ≤ 1 - (φ x : ℝ) := by unit_interval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  gcongr
  exact_mod_cast Nat.le_succ n

/-- Pointwise evaluation of the Korovkin quadratic test combination for `maxBernsteinOp φ n`
when $n \ge 1$. -/
theorem maxBernsteinOp_quadExpr_apply {n : ℕ} (hn : 1 ≤ n) (x : I) :
    (maxBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
      2 • (compOp φ (-unitIntervalMonomial 1) * maxBernsteinOp φ n (-unitIntervalMonomial 1)) +
      compOp φ (unitIntervalMonomial 2) * maxBernsteinOp φ n 1) x =
      (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ) := by
  rw [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.mul_apply, ContinuousMap.nsmul_apply, ContinuousMap.mul_apply,
    maxBernsteinOp_monomial_two_apply φ hn x, maxBernsteinOp_neg_monomial_one φ hn,
    maxBernsteinOp_one, compOp_one, ContinuousMap.one_apply, ContinuousMap.neg_apply,
    compOp_apply, compOp_apply, compOp_apply, ContinuousMap.neg_apply,
    unitIntervalMonomial_apply, unitIntervalMonomial_apply, pow_one, nsmul_eq_mul]
  ring

/-- Uniform norm estimate $\le \frac{1}{4n}$ for the Korovkin quadratic test combination of
`maxBernsteinOp φ n` when $n \ge 1$. -/
theorem norm_maxBernsteinOp_quadExpr_le {n : ℕ} (hn : 1 ≤ n) :
    ‖maxBernsteinOp φ n (unitIntervalMonomial 2) * compOp φ 1 -
      2 • (compOp φ (-unitIntervalMonomial 1) * maxBernsteinOp φ n (-unitIntervalMonomial 1)) +
      compOp φ (unitIntervalMonomial 2) * maxBernsteinOp φ n 1‖ ≤
      1 / (4 * (n : ℝ)) := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [maxBernsteinOp_quadExpr_apply φ hn x]
  have h0 : (0 : ℝ) ≤ (φ x : ℝ) := by unit_interval
  have h1 : (0 : ℝ) ≤ 1 - (φ x : ℝ) := by unit_interval
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnonneg : 0 ≤ (φ x : ℝ) * (1 - (φ x : ℝ)) / (n : ℝ) := by positivity
  rw [Real.norm_of_nonneg hnonneg, div_le_div_iff₀ hn_pos (by positivity)]
  have hq : (φ x : ℝ) * (1 - (φ x : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((φ x : ℝ) - 1 / 2)]
  nlinarith

end CompositionAndBernstein

attribute [nolint defsWithUnderscore] compOp compBernsteinOp maxBernsteinOp

end Papers.arxiv_2302_04779
