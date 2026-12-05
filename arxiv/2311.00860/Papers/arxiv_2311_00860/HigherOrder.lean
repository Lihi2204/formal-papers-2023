module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuangdai Leng, Mallikarjun Shankar, Jeyan
   Thiyagalingam, "Zero Coordinate Shift: Whetted Automatic Differentiation for Physics-informed
   Operator Learning", arXiv:2311.00860 (v1), https://arxiv.org/abs/2311.00860v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_00860.Defs

/-!
# Zero Coordinate Shift: Higher-Order Derivatives and Nonlinear Product Rules

Formalization of higher-order Zero Coordinate Shift (ZCS) identities and nonlinear quadratic
product formulas for Physics-Informed Neural Operators (PINOs) over standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_00860.iteratedDeriv_zcsShiftField` and
  `Papers.arxiv_2311_00860.iteratedDeriv_zcsShiftField_zero`: translation invariance of `n`-th
  iterated derivatives of the ZCS shifted field `v_{ij}(z) = f_θ(p_i, x_j + z)`.
* `Papers.arxiv_2311_00860.iteratedDeriv_shift_symm`: symmetry of `n`-th iterated derivatives
  between the coordinate variable and the shift variable.
* `Papers.arxiv_2311_00860.iteratedFDeriv_zcsShiftField` and
  `Papers.arxiv_2311_00860.iteratedFDeriv_zcsShiftField_zero`: Fréchet higher-order shift
  identities on arbitrary normed spaces.
* `Papers.arxiv_2311_00860.iteratedDeriv_zcsOmega_eq_sum` and
  `Papers.arxiv_2311_00860.iteratedDeriv_zcsOmega_update_eq`: linearity of `∂^n ω / ∂z^n` in the
  dummy adjoint weights `a`.
* `Papers.arxiv_2311_00860.zcs_higher_order_deriv` and
  `Papers.arxiv_2311_00860.zcs_higher_order_deriv_of_contDiff`: higher-order ZCS reverse-mode
  factorization (`eq:high`).
* `Papers.arxiv_2311_00860.iteratedDeriv_two_update_iteratedDeriv_zcsOmega`: vanishing of
  `∂² / ∂a_{ij}² (∂^n ω / ∂z^n)`.
* `Papers.arxiv_2311_00860.iteratedDeriv_two_mul` and
  `Papers.arxiv_2311_00860.iteratedDeriv_two_affine_mul`: second-order Leibniz product rule
  and affine-product differentiation identity.
* `Papers.arxiv_2311_00860.zcs_mul_higher_order_deriv`,
  `Papers.arxiv_2311_00860.zcs_sum_mul_higher_order_deriv`, and
  `Papers.arxiv_2311_00860.zcs_linear_add_quadratic_higher_order_deriv`: nonlinear product ZCS
  theorem (`eq:mul`) and simultaneous evaluation of linear and quadratic PDE term collections.

## Source correspondence

* Section 2.3 (`\label{sec:method}`, `eq:high`, `eq:mul`),
  `main.tex` lines 273–291.
* Appendix A, `main.tex` lines 587–630.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_00860

section ShiftInvariance

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
variable {ιp ιx P : Type*}

/-- Translation invariance of the `n`-th iterated derivative of the ZCS shifted field
`v_{ij}(z) = f(p_i, x_j + z)` at any shift `z`. -/
lemma iteratedDeriv_zcsShiftField
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜)
    (i : ιp) (j : ιx) (n : ℕ) (z : 𝕜) :
    iteratedDeriv n (zcsShiftField f p x i j) z =
      iteratedDeriv n (f (p i)) (x j + z) := by
  rw [zcsShiftField_def, iteratedDeriv_comp_const_add]

/-- Evaluating the `n`-th iterated derivative of `v_{ij}` with respect to `z` at `z = 0` recovers
the `n`-th derivative of `f(p_i, ·)` at `x_j`. -/
lemma iteratedDeriv_zcsShiftField_zero
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (x : ιx → 𝕜)
    (i : ιp) (j : ιx) (n : ℕ) :
    iteratedDeriv n (zcsShiftField f p x i j) 0 =
      iteratedDeriv n (f (p i)) (x j) := by
  rw [iteratedDeriv_zcsShiftField, add_zero]

/-- Symmetry of the `n`-th iterated derivative between the coordinate variable `ξ` and the shift
variable `ζ` in `(ξ, ζ) ↦ f(p_i, ξ + ζ)`. -/
lemma iteratedDeriv_shift_symm
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → 𝕜 → F) (p : ιp → P) (i : ιp) (n : ℕ) (x₀ z : 𝕜) :
    iteratedDeriv n (fun ξ ↦ f (p i) (ξ + z)) x₀ =
      iteratedDeriv n (fun ζ ↦ f (p i) (x₀ + ζ)) z := by
  have hL := congrFun (iteratedDeriv_comp_add_const n (f (p i)) z) x₀
  have hR := congrFun (iteratedDeriv_comp_const_add n (f (p i)) x₀) z
  exact hL.trans hR.symm

/-- Fréchet higher-order shift identity on general normed spaces at an arbitrary shift `z`. -/
lemma iteratedFDeriv_zcsShiftField
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) (n : ℕ) (z : E) :
    iteratedFDeriv 𝕜 n (zcsShiftField f p x i j) z =
      iteratedFDeriv 𝕜 n (f (p i)) (x j + z) := by
  rw [zcsShiftField_def, iteratedFDeriv_comp_add_left]

/-- Evaluating the `n`-th Fréchet derivative of `v_{ij}` with respect to `z` at `z = 0` recovers
the `n`-th Fréchet derivative of `f(p_i, ·)` at `x_j`. -/
lemma iteratedFDeriv_zcsShiftField_zero
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E)
    (i : ιp) (j : ιx) (n : ℕ) :
    iteratedFDeriv 𝕜 n (zcsShiftField f p x i j) 0 =
      iteratedFDeriv 𝕜 n (f (p i)) (x j) := by
  rw [iteratedFDeriv_zcsShiftField, add_zero]

end ShiftInvariance

section OmegaIteratedDerivLinearity

variable {ιp ιx P F : Type*}

private lemma contDiffAt_zcsShiftField
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P → ℝ → F} {p : ιp → P} {x : ιx → ℝ}
    {i : ιp} {j : ιx} {n : ℕ} {z : ℝ}
    (hf : ContDiffAt ℝ n (f (p i)) (x j + z)) :
    ContDiffAt ℝ n (zcsShiftField f p x i j) z := by
  rw [zcsShiftField_def]
  exact hf.fun_comp z ((contDiffAt_const (c := x j)).add contDiffAt_id)

/-- Zeroth-order identity for `zcsOmega`, requiring no regularity assumptions on `f`. -/
lemma iteratedDeriv_zero_zcsOmega_eq_sum
    [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ) (z : ℝ) :
    iteratedDeriv 0 (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • iteratedDeriv 0 (f (p ij.1)) (x ij.2 + z) := by
  simp only [iteratedDeriv_zero, zcsOmega_apply]

/-- First-order linearity of `∂ω / ∂z` in the dummy adjoint weights `a`, requiring only pointwise
differentiability at `x_{j'} + z`. -/
lemma iteratedDeriv_one_zcsOmega_eq_sum
    [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ) (z : ℝ)
    (hf : ∀ i' j', DifferentiableAt ℝ (f (p i')) (x j' + z)) :
    iteratedDeriv 1 (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • iteratedDeriv 1 (f (p ij.1)) (x ij.2 + z) := by
  have hfun : zcsOmega f p x a =
      fun w ↦ ∑ ij : ιp × ιx, a ij • zcsShiftField f p x ij.1 ij.2 w := by
    ext w
    simp only [zcsOmega_apply, zcsShiftField_apply]
  have hdiff : ∀ ij ∈ (Finset.univ : Finset (ιp × ιx)),
      DifferentiableAt ℝ (fun w ↦ a ij • zcsShiftField f p x ij.1 ij.2 w) z := by
    intro ij _
    refine DifferentiableAt.const_smul ?_ (a ij)
    rw [zcsShiftField_def]
    exact DifferentiableAt.fun_comp' z (hf ij.1 ij.2)
      ((differentiableAt_const (x ij.2)).add differentiableAt_id)
  rw [iteratedDeriv_one, hfun, deriv_fun_sum hdiff]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [← iteratedDeriv_one, iteratedDeriv_fun_const_smul_field, iteratedDeriv_zcsShiftField]

/-- Linearity of `∂^n ω / ∂z^n` in the dummy weights `a` under pointwise `C^n` regularity at
`x_{j'} + z`. -/
lemma iteratedDeriv_zcsOmega_eq_sum
    [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ) (n : ℕ) (z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedDeriv n (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • iteratedDeriv n (f (p ij.1)) (x ij.2 + z) := by
  have hfun : zcsOmega f p x a =
      fun w ↦ ∑ ij : ιp × ιx, a ij • zcsShiftField f p x ij.1 ij.2 w := by
    ext w
    simp only [zcsOmega_apply, zcsShiftField_apply]
  have hreg : ∀ ij ∈ (Finset.univ : Finset (ιp × ιx)),
      ContDiffAt ℝ n (fun w ↦ a ij • zcsShiftField f p x ij.1 ij.2 w) z := by
    intro ij _
    exact (contDiffAt_zcsShiftField (hf ij.1 ij.2)).const_smul (a ij)
  rw [hfun, iteratedDeriv_fun_sum hreg]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_zcsShiftField]

/-- Linearity of `∂^n ω / ∂z^n` in the dummy weights `a` under global `C^n` regularity. -/
lemma iteratedDeriv_zcsOmega_eq_sum_of_contDiff
    [Fintype ιp] [Fintype ιx] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ) (n : ℕ) (z : ℝ)
    (hf : ∀ i', ContDiff ℝ n (f (p i'))) :
    iteratedDeriv n (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • iteratedDeriv n (f (p ij.1)) (x ij.2 + z) :=
  iteratedDeriv_zcsOmega_eq_sum f p x a n z fun i' _ ↦ (hf i').contDiffAt

/-- Affine dependence of `∂^n ω / ∂z^n` on a single updated dummy weight `a_{ij} = t`. -/
lemma iteratedDeriv_zcsOmega_update_eq
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (t z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z =
      t • iteratedDeriv n (f (p i)) (x j + z) +
        ∑ k ∈ Finset.univ.erase (i, j), a k • iteratedDeriv n (f (p k.1)) (x k.2 + z) := by
  rw [iteratedDeriv_zcsOmega_eq_sum f p x (Function.update a (i, j) t) n z hf]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

end OmegaIteratedDerivLinearity

section HigherOrderReverseMode

variable {ιp ιx P F : Type*}

private lemma hasDerivAt_affine_smul_add
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v c : F) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t • v + c) v t₀ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) t₀ :=
    (hasDerivAt_id t₀).smul_const v
  rw [one_smul] at hlin
  exact hlin.add_const c

private lemma contDiffAt_affine_smul_add
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v c : F) (m : ℕ) (t₀ : ℝ) :
    ContDiffAt ℝ m (fun t : ℝ ↦ t • v + c) t₀ :=
  (contDiffAt_id.smul_const v).add contDiffAt_const

private lemma iteratedDeriv_two_affine_smul_add
    [NormedAddCommGroup F] [NormedSpace ℝ F] (v c : F) (t₀ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ t • v + c) t₀ = 0 := by
  have hderiv : deriv (fun t : ℝ ↦ t • v + c) = fun _ : ℝ ↦ v := by
    ext t
    exact (hasDerivAt_affine_smul_add v c t).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv]
  exact deriv_const t₀ v

/-- Differentiability with exact derivative for `t ↦ ∂^n ω(update a (i, j) t, z) / ∂z^n` at any
`t₀`. -/
lemma hasDerivAt_update_iteratedDeriv_zcsOmega
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (t₀ z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    HasDerivAt
      (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z)
      (iteratedDeriv n (f (p i)) (x j + z)) t₀ := by
  have hfun :
      (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z) =
        fun t : ℝ ↦ t • iteratedDeriv n (f (p i)) (x j + z) +
          ∑ k ∈ Finset.univ.erase (i, j), a k • iteratedDeriv n (f (p k.1)) (x k.2 + z) :=
    funext fun t ↦ iteratedDeriv_zcsOmega_update_eq f p x a i j n t z hf
  rw [hfun]
  exact hasDerivAt_affine_smul_add _ _ t₀

/-- Higher-order ZCS reverse-mode factorization at an arbitrary shift `z`. -/
lemma zcs_higher_order_deriv_at
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    deriv (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z)
        (a (i, j)) =
      iteratedDeriv n (f (p i)) (x j + z) :=
  (hasDerivAt_update_iteratedDeriv_zcsOmega f p x a i j n (a (i, j)) z hf).deriv

/-- Higher-order ZCS reverse-mode factorization (`eq:high`): differentiating `∂^n ω / ∂z^n |_{z=0}`
with respect to `a_{ij}` recovers `∂^n u_{ij} / ∂x_j^n` under pointwise `C^n` regularity. -/
theorem zcs_higher_order_deriv
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j')) :
    deriv (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) =
      iteratedDeriv n (f (p i)) (x j) := by
  have hf0 : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hf
  simpa only [add_zero] using zcs_higher_order_deriv_at f p x a i j n 0 hf0

/-- Higher-order ZCS reverse-mode factorization under global `C^n` regularity of `f(p_{i'}, ·)`. -/
theorem zcs_higher_order_deriv_of_contDiff
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ)
    (hf : ∀ i', ContDiff ℝ n (f (p i'))) :
    deriv (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) =
      iteratedDeriv n (f (p i)) (x j) :=
  zcs_higher_order_deriv f p x a i j n fun i' _ ↦ (hf i').contDiffAt

/-- Vanishing of the second derivative with respect to `a_{ij}` of `∂^n ω / ∂z^n` at any `t₀`. -/
lemma iteratedDeriv_two_update_iteratedDeriv_zcsOmega_at
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (t₀ z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedDeriv 2
        (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z) t₀ = 0 := by
  have hfun :
      (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z) =
        fun t : ℝ ↦ t • iteratedDeriv n (f (p i)) (x j + z) +
          ∑ k ∈ Finset.univ.erase (i, j), a k • iteratedDeriv n (f (p k.1)) (x k.2 + z) :=
    funext fun t ↦ iteratedDeriv_zcsOmega_update_eq f p x a i j n t z hf
  rw [hfun]
  exact iteratedDeriv_two_affine_smul_add _ _ t₀

/-- Vanishing of the second derivative with respect to `a_{ij}` of `∂^n ω / ∂z^n` at `a_{ij}`. -/
lemma iteratedDeriv_two_update_iteratedDeriv_zcsOmega
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → ℝ → F) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedDeriv 2
        (fun t : ℝ ↦ iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z)
        (a (i, j)) = 0 :=
  iteratedDeriv_two_update_iteratedDeriv_zcsOmega_at f p x a i j n (a (i, j)) z hf

/-- Linearity of the `n`-th Fréchet derivative `D_z^n ω` in the dummy adjoint weights `a` on any
normed space `E` (covering arbitrary spatial dimension and mixed partial directions). -/
lemma iteratedFDeriv_zcsOmega_eq_sum
    {E : Type*} [Fintype ιp] [Fintype ιx]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ) (n : ℕ) (z : E)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedFDeriv ℝ n (zcsOmega f p x a) z =
      ∑ ij : ιp × ιx, a ij • iteratedFDeriv ℝ n (f (p ij.1)) (x ij.2 + z) := by
  have hfun : zcsOmega f p x a =
      fun w ↦ ∑ ij : ιp × ιx, a ij • zcsShiftField f p x ij.1 ij.2 w := by
    ext w
    simp only [zcsOmega_apply, zcsShiftField_apply]
  have hreg : ∀ ij ∈ (Finset.univ : Finset (ιp × ιx)),
      ContDiffAt ℝ n (fun w ↦ a ij • zcsShiftField f p x ij.1 ij.2 w) z := by
    intro ij _
    rw [zcsShiftField_def]
    exact ((hf ij.1 ij.2).fun_comp z
      ((contDiffAt_const (c := x ij.2)).add contDiffAt_id)).const_smul (a ij)
  rw [hfun, iteratedFDeriv_fun_sum_apply hreg]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  have hshift : ContDiffAt ℝ n (zcsShiftField f p x ij.1 ij.2) z := by
    rw [zcsShiftField_def]
    exact (hf ij.1 ij.2).fun_comp z ((contDiffAt_const (c := x ij.2)).add contDiffAt_id)
  rw [iteratedFDeriv_const_smul_apply' hshift, iteratedFDeriv_zcsShiftField]

/-- Multi-dimensional higher-order ZCS reverse-mode factorization (`eq:high` on any normed space
`E`): differentiating `D_z^n ω|_{z=0}` along any multilinear tuple `m : Fin n → E` with respect to
`a_{ij}` recovers `D_x^n f(p_i)(x_j)(m)`. -/
theorem zcs_higher_order_fderiv
    {E : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (m : Fin n → E)
    (hf : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j')) :
    deriv (fun t : ℝ ↦
        iteratedFDeriv ℝ n (zcsOmega f p x (Function.update a (i, j) t)) 0 m) (a (i, j)) =
      iteratedFDeriv ℝ n (f (p i)) (x j) m := by
  have hf0 : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hf
  have hfun : (fun t : ℝ ↦
      iteratedFDeriv ℝ n (zcsOmega f p x (Function.update a (i, j) t)) 0 m) =
      fun t : ℝ ↦ t • iteratedFDeriv ℝ n (f (p i)) (x j) m +
        ∑ k ∈ Finset.univ.erase (i, j), a k • iteratedFDeriv ℝ n (f (p k.1)) (x k.2) m := by
    funext t
    rw [iteratedFDeriv_zcsOmega_eq_sum f p x (Function.update a (i, j) t) n 0 hf0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j)), Function.update_self]
    have hrest : ∑ k ∈ Finset.univ.erase (i, j),
        Function.update a (i, j) t k • iteratedFDeriv ℝ n (f (p k.1)) (x k.2 + 0) =
        ∑ k ∈ Finset.univ.erase (i, j), a k • iteratedFDeriv ℝ n (f (p k.1)) (x k.2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), add_zero]
    rw [hrest]
    simp only [add_zero, add_apply, sum_apply, smul_apply]
  rw [hfun]
  exact (hasDerivAt_affine_smul_add _ _ (a (i, j))).deriv

/-- Multi-dimensional higher-order ZCS reverse-mode factorization under global `ContDiff ℝ n`
regularity on any normed space `E`. -/
theorem zcs_higher_order_fderiv_of_contDiff
    {E : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : P → E → F) (p : ιp → P) (x : ιx → E) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (n : ℕ) (m : Fin n → E)
    (hf : ∀ i', ContDiff ℝ n (f (p i'))) :
    deriv (fun t : ℝ ↦
        iteratedFDeriv ℝ n (zcsOmega f p x (Function.update a (i, j) t)) 0 m) (a (i, j)) =
      iteratedFDeriv ℝ n (f (p i)) (x j) m :=
  zcs_higher_order_fderiv f p x a i j n m fun i' _ ↦ (hf i').contDiffAt

end HigherOrderReverseMode

section NonlinearProductZCS

variable {ιp ιx P : Type*}

/-- Second-order Leibniz product rule: `(φ * ψ)'' = φ'' * ψ + 2 * (φ' * ψ') + φ * ψ''` in any
normed `ℝ`-algebra. -/
private lemma iteratedDeriv_two_mul
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {φ ψ : ℝ → A} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) :
    iteratedDeriv 2 (fun t ↦ φ t * ψ t) t₀ =
      iteratedDeriv 2 φ t₀ * ψ t₀ + 2 * (deriv φ t₀ * deriv ψ t₀) +
        φ t₀ * iteratedDeriv 2 ψ t₀ := by
  rw [iteratedDeriv_fun_mul hφ hψ]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one, one_mul,
    iteratedDeriv_zero, Nat.choose_one_right, Nat.cast_ofNat, iteratedDeriv_one,
    Nat.choose_self]
  rw [mul_assoc (2 : A) (deriv φ t₀) (deriv ψ t₀)]
  abel

private lemma iteratedDeriv_two_mul_of_iteratedDeriv_two_eq_zero
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {φ ψ : ℝ → A} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀)
    (hφ2 : iteratedDeriv 2 φ t₀ = 0) (hψ2 : iteratedDeriv 2 ψ t₀ = 0) :
    iteratedDeriv 2 (fun t ↦ φ t * ψ t) t₀ = 2 * (deriv φ t₀ * deriv ψ t₀) := by
  rw [iteratedDeriv_two_mul hφ hψ, hφ2, hψ2, zero_mul, mul_zero, zero_add, add_zero]

private lemma deriv_mul_eq_half_iteratedDeriv_two
    {φ ψ : ℝ → ℝ} {t₀ : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀)
    (hφ2 : iteratedDeriv 2 φ t₀ = 0) (hψ2 : iteratedDeriv 2 ψ t₀ = 0) :
    deriv φ t₀ * deriv ψ t₀ =
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun t ↦ φ t * ψ t) t₀ := by
  rw [iteratedDeriv_two_mul_of_iteratedDeriv_two_eq_zero hφ hψ hφ2 hψ2]
  ring

/-- Second derivative of the product of two affine functions `t ↦ u * t + c₁` and
`t ↦ v * t + c₂`. -/
private lemma iteratedDeriv_two_affine_mul (u v c₁ c₂ t₀ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ (u * t + c₁) * (v * t + c₂)) t₀ = 2 * (u * v) := by
  have hφfun : (fun t : ℝ ↦ u * t + c₁) = fun t : ℝ ↦ t • u + c₁ := by
    ext t
    rw [smul_eq_mul, mul_comm]
  have hψfun : (fun t : ℝ ↦ v * t + c₂) = fun t : ℝ ↦ t • v + c₂ := by
    ext t
    rw [smul_eq_mul, mul_comm]
  have hφ : ContDiffAt ℝ 2 (fun t : ℝ ↦ u * t + c₁) t₀ := by
    rw [hφfun]
    exact contDiffAt_affine_smul_add u c₁ 2 t₀
  have hψ : ContDiffAt ℝ 2 (fun t : ℝ ↦ v * t + c₂) t₀ := by
    rw [hψfun]
    exact contDiffAt_affine_smul_add v c₂ 2 t₀
  have hφ2 : iteratedDeriv 2 (fun t : ℝ ↦ u * t + c₁) t₀ = 0 := by
    rw [hφfun]
    exact iteratedDeriv_two_affine_smul_add u c₁ t₀
  have hψ2 : iteratedDeriv 2 (fun t : ℝ ↦ v * t + c₂) t₀ = 0 := by
    rw [hψfun]
    exact iteratedDeriv_two_affine_smul_add v c₂ t₀
  have hdφ : deriv (fun t : ℝ ↦ u * t + c₁) t₀ = u := by
    rw [hφfun]
    exact (hasDerivAt_affine_smul_add u c₁ t₀).deriv
  have hdψ : deriv (fun t : ℝ ↦ v * t + c₂) t₀ = v := by
    rw [hψfun]
    exact (hasDerivAt_affine_smul_add v c₂ t₀).deriv
  rw [iteratedDeriv_two_mul_of_iteratedDeriv_two_eq_zero hφ hψ hφ2 hψ2, hdφ, hdψ]

private lemma contDiffAt_update_iteratedDeriv_zcsOmega
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (k : ℕ) (m : ℕ) (t₀ z : ℝ)
    (hf : ∀ i' j', ContDiffAt ℝ k (f (p i')) (x j' + z)) :
    ContDiffAt ℝ m
      (fun t : ℝ ↦ iteratedDeriv k (zcsOmega f p x (Function.update a (i, j) t)) z) t₀ := by
  have hfun :
      (fun t : ℝ ↦ iteratedDeriv k (zcsOmega f p x (Function.update a (i, j) t)) z) =
        fun t : ℝ ↦ t • iteratedDeriv k (f (p i)) (x j + z) +
          ∑ r ∈ Finset.univ.erase (i, j), a r • iteratedDeriv k (f (p r.1)) (x r.2 + z) :=
    funext fun t ↦ iteratedDeriv_zcsOmega_update_eq f p x a i j k t z hf
  rw [hfun]
  exact contDiffAt_affine_smul_add _ _ m t₀

/-- Nonlinear product ZCS identity at an arbitrary shift `z`. -/
lemma zcs_mul_higher_order_deriv_at
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (m n : ℕ) (z : ℝ)
    (hm : ∀ i' j', ContDiffAt ℝ m (f (p i')) (x j' + z))
    (hn : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + z)) :
    iteratedDeriv m (f (p i)) (x j + z) * iteratedDeriv n (f (p i)) (x j + z) =
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          iteratedDeriv m (zcsOmega f p x (Function.update a (i, j) t)) z *
          iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) z)
        (a (i, j)) := by
  have hφ := contDiffAt_update_iteratedDeriv_zcsOmega f p x a i j m 2 (a (i, j)) z hm
  have hψ := contDiffAt_update_iteratedDeriv_zcsOmega f p x a i j n 2 (a (i, j)) z hn
  have hφ2 := iteratedDeriv_two_update_iteratedDeriv_zcsOmega f p x a i j m z hm
  have hψ2 := iteratedDeriv_two_update_iteratedDeriv_zcsOmega f p x a i j n z hn
  have hm_deriv := zcs_higher_order_deriv_at f p x a i j m z hm
  have hn_deriv := zcs_higher_order_deriv_at f p x a i j n z hn
  rw [← hm_deriv, ← hn_deriv]
  exact deriv_mul_eq_half_iteratedDeriv_two hφ hψ hφ2 hψ2

/-- Nonlinear product ZCS theorem (`eq:mul`): the product `(∂^m u_{ij} / ∂x_j^m) *
(∂^n u_{ij} / ∂x_j^n)` is recovered from a single second derivative in `a_{ij}` of the
product `(∂^m ω / ∂z^m) * (∂^n ω / ∂z^n)` evaluated at `z = 0`. -/
theorem zcs_mul_higher_order_deriv
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (m n : ℕ)
    (hm : ∀ i' j', ContDiffAt ℝ m (f (p i')) (x j'))
    (hn : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j')) :
    iteratedDeriv m (f (p i)) (x j) * iteratedDeriv n (f (p i)) (x j) =
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          iteratedDeriv m (zcsOmega f p x (Function.update a (i, j) t)) 0 *
          iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) := by
  have hm0 : ∀ i' j', ContDiffAt ℝ m (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hm
  have hn0 : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hn
  simpa only [add_zero] using zcs_mul_higher_order_deriv_at f p x a i j m n 0 hm0 hn0

/-- Nonlinear product ZCS theorem (`eq:mul`) under global `C^{max m n}` regularity. -/
theorem zcs_mul_higher_order_deriv_of_contDiff
    [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx) (m n : ℕ)
    (hf : ∀ i', ContDiff ℝ (max m n) (f (p i'))) :
    iteratedDeriv m (f (p i)) (x j) * iteratedDeriv n (f (p i)) (x j) =
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          iteratedDeriv m (zcsOmega f p x (Function.update a (i, j) t)) 0 *
          iteratedDeriv n (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) := by
  have hm : ∀ i' j', ContDiffAt ℝ m (f (p i')) (x j') := fun i' _ ↦
    (hf i').contDiffAt.of_le (le_max_left _ _)
  have hn : ∀ i' j', ContDiffAt ℝ n (f (p i')) (x j') := fun i' _ ↦
    (hf i').contDiffAt.of_le (le_max_right _ _)
  exact zcs_mul_higher_order_deriv f p x a i j m n hm hn

/-- Collecting all linear derivative terms of a PDE into a single first derivative with respect to
`a_{ij}`. -/
theorem zcs_sum_higher_order_deriv
    {κ : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (S : Finset κ) (ℓ : κ → ℕ) (b : κ → ℝ)
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx)
    (hf : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (ℓ k) (f (p i')) (x j')) :
    ∑ k ∈ S, b k * iteratedDeriv (ℓ k) (f (p i)) (x j) =
      deriv
        (fun t : ℝ ↦
          ∑ k ∈ S, b k * iteratedDeriv (ℓ k) (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) := by
  have hf0 : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (ℓ k) (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hf
  have hdiff : ∀ k ∈ S, DifferentiableAt ℝ
      (fun t : ℝ ↦
        b k * iteratedDeriv (ℓ k) (zcsOmega f p x (Function.update a (i, j) t)) 0)
      (a (i, j)) := by
    intro k hk
    refine DifferentiableAt.const_mul ?_ (b k)
    exact (hasDerivAt_update_iteratedDeriv_zcsOmega
      f p x a i j (ℓ k) (a (i, j)) 0 (hf0 k hk)).differentiableAt
  rw [deriv_fun_sum hdiff]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_diff : DifferentiableAt ℝ
      (fun t : ℝ ↦ iteratedDeriv (ℓ k) (zcsOmega f p x (Function.update a (i, j) t)) 0)
      (a (i, j)) :=
    (hasDerivAt_update_iteratedDeriv_zcsOmega
      f p x a i j (ℓ k) (a (i, j)) 0 (hf0 k hk)).differentiableAt
  rw [deriv_const_mul (b k) hk_diff, zcs_higher_order_deriv f p x a i j (ℓ k) (hf k hk)]

/-- Collecting all quadratic derivative products of a nonlinear PDE into a single second derivative
with respect to `a_{ij}`. -/
theorem zcs_sum_mul_higher_order_deriv
    {κ : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (S : Finset κ) (m n : κ → ℕ) (c : κ → ℝ)
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx)
    (hm : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (m k) (f (p i')) (x j'))
    (hn : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (n k) (f (p i')) (x j')) :
    ∑ k ∈ S, c k * (iteratedDeriv (m k) (f (p i)) (x j) * iteratedDeriv (n k) (f (p i)) (x j)) =
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          ∑ k ∈ S, c k *
            (iteratedDeriv (m k) (zcsOmega f p x (Function.update a (i, j) t)) 0 *
             iteratedDeriv (n k) (zcsOmega f p x (Function.update a (i, j) t)) 0))
        (a (i, j)) := by
  have hm0 : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (m k) (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hm
  have hn0 : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (n k) (f (p i')) (x j' + 0) := by
    simpa only [add_zero] using hn
  have hreg : ∀ k ∈ S, ContDiffAt ℝ 2
      (fun t : ℝ ↦ c k *
        (iteratedDeriv (m k) (zcsOmega f p x (Function.update a (i, j) t)) 0 *
         iteratedDeriv (n k) (zcsOmega f p x (Function.update a (i, j) t)) 0))
      (a (i, j)) := by
    intro k hk
    have hmk := contDiffAt_update_iteratedDeriv_zcsOmega
      f p x a i j (m k) 2 (a (i, j)) 0 (hm0 k hk)
    have hnk := contDiffAt_update_iteratedDeriv_zcsOmega
      f p x a i j (n k) 2 (a (i, j)) 0 (hn0 k hk)
    exact (hmk.mul hnk).const_smul (c k)
  rw [iteratedDeriv_fun_sum hreg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hmul := zcs_mul_higher_order_deriv f p x a i j (m k) (n k) (hm k hk) (hn k hk)
  rw [hmul]
  ring

/-- Quadratic PDE term collection under a uniform global `ContDiff ℝ N` assumption. -/
theorem zcs_sum_mul_higher_order_deriv_of_contDiff
    {κ : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (S : Finset κ) (m n : κ → ℕ) (c : κ → ℝ) (N : ℕ)
    (hmN : ∀ k ∈ S, m k ≤ N) (hnN : ∀ k ∈ S, n k ≤ N)
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx)
    (hf : ∀ i', ContDiff ℝ N (f (p i'))) :
    ∑ k ∈ S, c k * (iteratedDeriv (m k) (f (p i)) (x j) * iteratedDeriv (n k) (f (p i)) (x j)) =
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          ∑ k ∈ S, c k *
            (iteratedDeriv (m k) (zcsOmega f p x (Function.update a (i, j) t)) 0 *
             iteratedDeriv (n k) (zcsOmega f p x (Function.update a (i, j) t)) 0))
        (a (i, j)) := by
  have hm : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (m k) (f (p i')) (x j') := fun k hk i' _ ↦
    (hf i').contDiffAt.of_le (mod_cast hmN k hk)
  have hn : ∀ k ∈ S, ∀ i' j', ContDiffAt ℝ (n k) (f (p i')) (x j') := fun k hk i' _ ↦
    (hf i').contDiffAt.of_le (mod_cast hnN k hk)
  exact zcs_sum_mul_higher_order_deriv S m n c f p x a i j hm hn

/-- Combined linear-plus-quadratic PDE term collection using one first derivative and one second
derivative with respect to `a_{ij}`. -/
theorem zcs_linear_add_quadratic_higher_order_deriv
    {κ₁ κ₂ : Type*} [Fintype ιp] [Fintype ιx] [DecidableEq ιp] [DecidableEq ιx]
    (S₁ : Finset κ₁) (ℓ : κ₁ → ℕ) (b : κ₁ → ℝ)
    (S₂ : Finset κ₂) (m n : κ₂ → ℕ) (c : κ₂ → ℝ)
    (f : P → ℝ → ℝ) (p : ιp → P) (x : ιx → ℝ) (a : ιp × ιx → ℝ)
    (i : ιp) (j : ιx)
    (hℓ : ∀ k ∈ S₁, ∀ i' j', ContDiffAt ℝ (ℓ k) (f (p i')) (x j'))
    (hm : ∀ k ∈ S₂, ∀ i' j', ContDiffAt ℝ (m k) (f (p i')) (x j'))
    (hn : ∀ k ∈ S₂, ∀ i' j', ContDiffAt ℝ (n k) (f (p i')) (x j')) :
    (∑ k ∈ S₁, b k * iteratedDeriv (ℓ k) (f (p i)) (x j)) +
      ∑ k ∈ S₂, c k *
        (iteratedDeriv (m k) (f (p i)) (x j) * iteratedDeriv (n k) (f (p i)) (x j)) =
      deriv
        (fun t : ℝ ↦
          ∑ k ∈ S₁, b k * iteratedDeriv (ℓ k) (zcsOmega f p x (Function.update a (i, j) t)) 0)
        (a (i, j)) +
      (1 / 2 : ℝ) * iteratedDeriv 2
        (fun t : ℝ ↦
          ∑ k ∈ S₂, c k *
            (iteratedDeriv (m k) (zcsOmega f p x (Function.update a (i, j) t)) 0 *
             iteratedDeriv (n k) (zcsOmega f p x (Function.update a (i, j) t)) 0))
        (a (i, j)) := by
  rw [zcs_sum_higher_order_deriv S₁ ℓ b f p x a i j hℓ,
    zcs_sum_mul_higher_order_deriv S₂ m n c f p x a i j hm hn]

end NonlinearProductZCS

end Papers.arxiv_2311_00860

end
