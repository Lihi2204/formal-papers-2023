module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willie Aboumrad, Dominic Widdows,
   "Mod2VQLS: a Variational Quantum Algorithm for Solving Systems of Linear Equations Modulo 2",
   arXiv:2311.12771 (v1), https://arxiv.org/abs/2311.12771v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2311_12771.VariationalAnsatz

/-!
# Cost Gradient, Critical-Point Algebraic Variety, and Landscape Counterexamples

This module formalizes the calculus and algebraic-geometry analysis of the Rotations variational
cost landscape in Section 4.1 of `arXiv:2311.12771v1` under standard
Lean axioms:

1. **Theorem 3**: coordinate partial derivative
   $$\frac{\partial}{\partial \theta_j}\widehat{C}(\theta) =
   \sum_{x \in A^{-1}(b)} (-1)^{x_j}\alpha_x(\theta)\alpha_{x \oplus e_j}(\theta),$$
   smoothness (`ContDiff ℝ ⊤`), and the sign-discrepancy counterexample
   `thm_cost_grad_counterexample` for the printed $(-1)^{1 - x_j}$ factor.
2. **Polynomial critical-point system** (lines 467–470): representation of the $n$ partial
   derivatives as polynomials `gradEntryMvPoly` of total degree $\le 2n$ in the $2n$ variables
   $(c_j, s_j) = (\cos(\theta_j/2), \sin(\theta_j/2))$ paired with the $n$ quadratic Pythagorean
   polynomials $c_j^2 + s_j^2 - 1$, and Fermat's theorem that every local extremum maps into their
   common real zero locus.
3. **Positive-dimensional global-maximum counterexample** (`bezout_extrema_counterexample`): for
   the $2 \times 2$ invertible system $A = I_2, b = 0$, the critical variety contains a
   1-dimensional circle component $c_0 = 0, s_0 = 1, c_1^2 + s_1^2 = 1$ yielding infinitely many
   distinct global maxima in $[-2\pi, 2\pi]^2$ and in $(c, s) \in \mathbb{R}^4$.

## Main declarations

- `Papers.arxiv_2311_12771.hasDerivAt_rotationsAmplitude`,
  `Papers.arxiv_2311_12771.hasDerivAt_rotationsCost`,
  `Papers.arxiv_2311_12771.partialDeriv_rotationsCost`,
  `Papers.arxiv_2311_12771.contDiff_rotationsCost`,
  `Papers.arxiv_2311_12771.thm_cost_grad_counterexample`.
- `Papers.arxiv_2311_12771.trigVarMap`, `Papers.arxiv_2311_12771.amplitudeMvPoly`,
  `Papers.arxiv_2311_12771.gradEntryMvPoly`, `Papers.arxiv_2311_12771.pythagoreanMvPoly`,
  `Papers.arxiv_2311_12771.eval_and_degree_gradEntryMvPoly`,
  `Papers.arxiv_2311_12771.isLocalExtr_eval_gradEntryMvPoly_eq_zero`,
  `Papers.arxiv_2311_12771.bezout_extrema_counterexample`.

## Source correspondence

- `linear_systems_mod_2.tex`, Section 4.1, Theorem 3, and lines 467–470
  (`arXiv:2311.12771v1`).

## Formalization Notes

- Theorem 3 (`\label{thm:cost grad}`, line 452 of `linear_systems_mod_2.tex` in
  `arXiv:2311.12771v1`): the printed sign factor $(-1)^{1 - x_j}$ omits the leading minus sign from
  $\widehat{C}(\theta) = 1 - \sum_{x \in A^{-1}(b)} \alpha_x(\theta)^2$; the exact partial
  derivative has sign factor $(-1)^{x_j}$ (`hasDerivAt_rotationsCost`,
  `thm_cost_grad_counterexample`).
- Section 4.1 prose remark (line 469 of `linear_systems_mod_2.tex` in `arXiv:2311.12771v1`):
  Bézout's bound $(4n)^n$ applies to isolated solutions of zero-dimensional intersections, whereas
  for $n \ge 2$ (e.g. $n = m = 2, A = I_2, b = 0$) the critical variety contains a 1-dimensional
  real circle of global maxima (`bezout_extrema_counterexample`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2311_12771

/-! ### 1. Partial derivatives, smoothness, and sign counterexample -/

section CostGradient

private noncomputable def restAmplitude {n : ℕ} (x : Fin n → ZMod 2)
    (θ : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, if x k = 0 then Real.cos (θ k / 2) else Real.sin (θ k / 2)

private lemma rotationsAmplitude_eq_mul_rest {n : ℕ} (x : Fin n → ZMod 2)
    (θ : Fin n → ℝ) (j : Fin n) :
    rotationsAmplitude x θ =
      (if x j = 0 then Real.cos (θ j / 2) else Real.sin (θ j / 2)) * restAmplitude x θ j := by
  rw [rotationsAmplitude_def]
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm

private lemma restAmplitude_update {n : ℕ} (x : Fin n → ZMod 2)
    (θ : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    restAmplitude x (Function.update θ j t) j = restAmplitude x θ j := by
  unfold restAmplitude
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

private lemma restAmplitude_add_single {n : ℕ} (x : Fin n → ZMod 2)
    (θ : Fin n → ℝ) (j : Fin n) :
    restAmplitude (x + Pi.single j 1) θ j = restAmplitude x θ j := by
  unfold restAmplitude
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hkj : k ≠ j := Finset.ne_of_mem_erase hk
  simp [Pi.single_eq_of_ne hkj]

/-- Coordinate derivative of $\alpha_x(\theta)$ with respect to $\theta_j$:
$\frac{\partial}{\partial \theta_j}\alpha_x(\theta) =
\frac{1}{2}(-1)^{1 - x_j}\alpha_{x \oplus e_j}(\theta)$. -/
theorem hasDerivAt_rotationsAmplitude {n : ℕ} (x : Fin n → ZMod 2)
    (θ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t ↦ rotationsAmplitude x (Function.update θ j t))
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ (1 - (x j).val) *
        rotationsAmplitude (x + Pi.single j 1) θ) (θ j) := by
  have hfun : (fun t ↦ rotationsAmplitude x (Function.update θ j t)) =
      fun t ↦ (if x j = 0 then Real.cos (t / 2) else Real.sin (t / 2)) *
        restAmplitude x θ j := by
    ext t
    rw [rotationsAmplitude_eq_mul_rest, Function.update_self, restAmplitude_update]
  rw [hfun, rotationsAmplitude_eq_mul_rest (x + Pi.single j 1) θ j, restAmplitude_add_single]
  have hhalf : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) (θ j) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (θ j)).mul_const ((2 : ℝ)⁻¹)
  rcases zmod_two_eq_zero_or_one (x j) with hxj | hxj
  · have hxj' : (x + Pi.single j 1 : Fin n → ZMod 2) j ≠ 0 := by simp [hxj]
    simp only [hxj, ↓reduceIte, hxj', ZMod.val_zero, tsub_zero, pow_one]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2) * restAmplitude x θ j)
        ((-Real.sin (θ j / 2) * (1 / 2)) * restAmplitude x θ j) (θ j) :=
      ((Real.hasDerivAt_cos (θ j / 2)).comp (θ j) hhalf).mul_const _
    convert hd using 1
    ring
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hxj' : (x + Pi.single j 1 : Fin n → ZMod 2) j = 0 := by
      simp only [Pi.add_apply, Pi.single_eq_same, hxj]
      decide
    simp only [hxj, h10, ↓reduceIte, hxj', hv1, tsub_self, pow_zero]
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2) * restAmplitude x θ j)
        ((Real.cos (θ j / 2) * (1 / 2)) * restAmplitude x θ j) (θ j) :=
      ((Real.hasDerivAt_sin (θ j / 2)).comp (θ j) hhalf).mul_const _
    convert hd using 1
    ring

/-- Coordinate derivative of $\widehat{C}(\theta)$ with respect to $\theta_j$:
$\frac{\partial}{\partial \theta_j}\widehat{C}(\theta) =
\sum_{x \in A^{-1}(b)} (-1)^{x_j} \alpha_x(\theta) \alpha_{x \oplus e_j}(\theta)$. -/
theorem hasDerivAt_rotationsCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t ↦ rotationsCost A b (Function.update θ j t))
      (∑ x ∈ solutionSet A b, (-1 : ℝ) ^ (x j).val *
        rotationsAmplitude x θ * rotationsAmplitude (x + Pi.single j 1) θ) (θ j) := by
  have hfun : (fun t ↦ rotationsCost A b (Function.update θ j t)) =
      fun t ↦ 1 - ∑ x ∈ solutionSet A b, rotationsAmplitude x (Function.update θ j t) ^ 2 := by
    ext t; exact rotationsCost_eq A b (Function.update θ j t)
  rw [hfun]
  have hterm : ∀ x ∈ solutionSet A b,
      HasDerivAt (fun t ↦ rotationsAmplitude x (Function.update θ j t) ^ 2)
        (-((-1 : ℝ) ^ (x j).val * rotationsAmplitude x θ *
          rotationsAmplitude (x + Pi.single j 1) θ)) (θ j) := by
    intro x _
    have hmul := (hasDerivAt_rotationsAmplitude x θ j).mul (hasDerivAt_rotationsAmplitude x θ j)
    simp only [Function.update_eq_self, ← sq] at hmul
    convert hmul using 1
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rcases zmod_two_eq_zero_or_one (x j) with hxj | hxj
    · simp [hxj]; ring
    · simp [hxj, hv1]; ring
  have hsum := HasDerivAt.sum hterm
  convert hsum.const_sub (1 : ℝ) using 1
  · ext t
    simp [Finset.sum_apply]
  · rw [Finset.sum_neg_distrib, neg_neg]

/-- Partial derivative formula for `rotationsCost` via `deriv` along coordinate $j$. -/
theorem partialDeriv_rotationsCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (θ : Fin n → ℝ) (j : Fin n) :
    deriv (fun t ↦ rotationsCost A b (Function.update θ j t)) (θ j) =
      ∑ x ∈ solutionSet A b, (-1 : ℝ) ^ (x j).val *
        rotationsAmplitude x θ * rotationsAmplitude (x + Pi.single j 1) θ :=
  (hasDerivAt_rotationsCost A b θ j).deriv

private lemma contDiff_rotationsAmplitude {n : ℕ} (x : Fin n → ZMod 2) :
    ContDiff ℝ ⊤ (rotationsAmplitude x) := by
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ ⊤ fun θ : Fin n → ℝ ↦
        ∏ j ∈ s, if x j = 0 then Real.cos (θ j / 2) else Real.sin (θ j / 2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp [contDiff_const]
    | @insert a t ha ih =>
      simp_rw [Finset.prod_insert ha]
      refine ContDiff.mul ?_ ih
      have hcoord : ContDiff ℝ ⊤ fun θ : Fin n → ℝ ↦ θ a / 2 :=
        ((contDiff_pi.mp contDiff_id) a).div_const 2
      by_cases hxa : x a = 0
      · simp only [hxa, ↓reduceIte]
        exact Real.contDiff_cos.comp hcoord
      · simp only [hxa, ↓reduceIte]
        exact Real.contDiff_sin.comp hcoord
  have heq : rotationsAmplitude x = fun θ ↦
      ∏ j ∈ Finset.univ, if x j = 0 then Real.cos (θ j / 2) else Real.sin (θ j / 2) := by
    ext θ; exact rotationsAmplitude_def x θ
  rw [heq]
  exact hprod Finset.univ

/-- Smoothness (`ContDiff ℝ ⊤`) of the Rotations variational cost $\widehat{C} : \mathbb{R}^n \to
\mathbb{R}$. -/
theorem contDiff_rotationsCost {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) :
    ContDiff ℝ ⊤ (rotationsCost A b) := by
  have heq : rotationsCost A b =
      fun θ ↦ 1 - ∑ x ∈ solutionSet A b, rotationsAmplitude x θ ^ 2 := by
    ext θ; exact rotationsCost_eq A b θ
  rw [heq]
  exact contDiff_const.sub (ContDiff.sum fun x _ ↦ (contDiff_rotationsAmplitude x).pow 2)

/-- Sign-discrepancy counterexample on $A = [1], b = [0]$ at $\theta_0 = \pi / 2$:
$\frac{d}{d\theta_0}\widehat{C}(\pi / 2) = \frac{1}{2}$, whereas the unnegated sum with
$(-1)^{1 - x_0}$ evaluates to $-\frac{1}{2}$. -/
theorem thm_cost_grad_counterexample :
    let A : Matrix (Fin 1) (Fin 1) (ZMod 2) := Matrix.of ![![1]]
    let b : Fin 1 → ZMod 2 := ![0]
    let θ : Fin 1 → ℝ := ![Real.pi / 2]
    HasDerivAt (fun t ↦ rotationsCost A b (Function.update θ 0 t)) (1 / 2 : ℝ) (θ 0) ∧
      (∑ x ∈ solutionSet A b, (-1 : ℝ) ^ (1 - (x 0).val) *
        rotationsAmplitude x θ * rotationsAmplitude (x + Pi.single 0 1) θ) = -(1 / 2 : ℝ) := by
  intro A b θ
  have hsol : solutionSet A b = {0} := by
    ext x
    simp only [mem_solutionSet_iff, Finset.mem_singleton]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by subst hx; ext i; fin_cases i; simp [A, b]⟩
    ext i; fin_cases i
    have h0 := congrFun hx 0
    simpa [A, b, Matrix.mulVec, dotProduct] using h0
  have hhalf : (Real.pi / 2) / 2 = Real.pi / 4 := by ring
  have h0_val : rotationsAmplitude (0 : Fin 1 → ZMod 2) θ = Real.cos (Real.pi / 4) := by
    simp [rotationsAmplitude_def, θ, hhalf]
  have h1_val : rotationsAmplitude ((0 : Fin 1 → ZMod 2) + Pi.single 0 1) θ =
      Real.sin (Real.pi / 4) := by
    simp [rotationsAmplitude_def, θ, hhalf]
  have hcs : Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 / 2 := by
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_mul_div_comm,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · have hd := hasDerivAt_rotationsCost A b θ 0
    rw [hsol, Finset.sum_singleton] at hd
    simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, one_mul, h0_val, h1_val, hcs] at hd
    exact hd
  · rw [hsol, Finset.sum_singleton]
    simp only [Pi.zero_apply, ZMod.val_zero, tsub_zero, pow_one, h0_val, h1_val]
    linarith

end CostGradient

/-! ### 2. Critical-point polynomial variety and Bézout finiteness counterexample -/

section CriticalVariety

/-- Trigonometric variable assignment $(c_j, s_j) = (\cos(\theta_j/2), \sin(\theta_j/2))$ on
$2n$ indeterminates `Fin n ⊕ Fin n`. -/
noncomputable def trigVarMap {n : ℕ} (θ : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ
  | Sum.inl j => Real.cos (θ j / 2)
  | Sum.inr j => Real.sin (θ j / 2)

@[simp]
lemma trigVarMap_inl {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    trigVarMap θ (Sum.inl j) = Real.cos (θ j / 2) := by rfl

@[simp]
lemma trigVarMap_inr {n : ℕ} (θ : Fin n → ℝ) (j : Fin n) :
    trigVarMap θ (Sum.inr j) = Real.sin (θ j / 2) := by rfl

/-- Monomial polynomial $\prod_{j=1}^n c_j^{1 - x_j} s_j^{x_j} \in
\mathbb{R}[c_1,\dots,c_n,s_1,\dots,s_n]$ representing $\alpha_x(\theta)$. -/
noncomputable def amplitudeMvPoly {n : ℕ} (x : Fin n → ZMod 2) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  ∏ j : Fin n, if x j = 0 then MvPolynomial.X (Sum.inl j) else MvPolynomial.X (Sum.inr j)

lemma amplitudeMvPoly_def {n : ℕ} (x : Fin n → ZMod 2) :
    amplitudeMvPoly x =
      ∏ j : Fin n, if x j = 0 then MvPolynomial.X (Sum.inl j)
        else MvPolynomial.X (Sum.inr j) := by rfl

lemma eval_amplitudeMvPoly {n : ℕ} (x : Fin n → ZMod 2) (θ : Fin n → ℝ) :
    MvPolynomial.eval (trigVarMap θ) (amplitudeMvPoly x) = rotationsAmplitude x θ := by
  simp only [amplitudeMvPoly_def, rotationsAmplitude_def, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

lemma totalDegree_amplitudeMvPoly_le {n : ℕ} (x : Fin n → ZMod 2) :
    (amplitudeMvPoly x).totalDegree ≤ n := by
  rw [amplitudeMvPoly_def]
  calc
    (∏ j : Fin n, if x j = 0 then MvPolynomial.X (R := ℝ) (Sum.inl j)
        else MvPolynomial.X (Sum.inr j)).totalDegree
      ≤ ∑ j : Fin n, (if x j = 0 then MvPolynomial.X (R := ℝ) (Sum.inl j)
          else MvPolynomial.X (Sum.inr j)).totalDegree :=
        MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _j : Fin n, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs <;> simp [MvPolynomial.totalDegree_X]
    _ = n := by simp

/-- Polynomial in $2n$ variables $(c_k, s_k)$ representing the $j$-th gradient component
$\partial_{\theta_j}\widehat{C}(\theta)$. -/
noncomputable def gradEntryMvPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  ∑ x ∈ solutionSet A b,
    MvPolynomial.C ((-1 : ℝ) ^ (x j).val) *
      amplitudeMvPoly x * amplitudeMvPoly (x + Pi.single j 1)

lemma gradEntryMvPoly_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (j : Fin n) :
    gradEntryMvPoly A b j = ∑ x ∈ solutionSet A b,
      MvPolynomial.C ((-1 : ℝ) ^ (x j).val) *
        amplitudeMvPoly x * amplitudeMvPoly (x + Pi.single j 1) := by rfl

/-- `gradEntryMvPoly A b j` has total degree at most $2n$ and evaluates under `trigVarMap θ` to
$\partial_{\theta_j}\widehat{C}(\theta)$. -/
theorem eval_and_degree_gradEntryMvPoly {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (b : Fin m → ZMod 2) (j : Fin n) (θ : Fin n → ℝ) :
    MvPolynomial.eval (trigVarMap θ) (gradEntryMvPoly A b j) =
        deriv (fun t ↦ rotationsCost A b (Function.update θ j t)) (θ j) ∧
      (gradEntryMvPoly A b j).totalDegree ≤ 2 * n := by
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_rotationsCost]
    simp [gradEntryMvPoly_def, eval_amplitudeMvPoly]
  · rw [gradEntryMvPoly_def]
    refine MvPolynomial.totalDegree_finsetSum_le fun x _ ↦ ?_
    calc
      (MvPolynomial.C ((-1 : ℝ) ^ (x j).val) * amplitudeMvPoly x *
          amplitudeMvPoly (x + Pi.single j 1)).totalDegree
        ≤ (MvPolynomial.C ((-1 : ℝ) ^ (x j).val) * amplitudeMvPoly x).totalDegree +
            (amplitudeMvPoly (x + Pi.single j 1)).totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ ((MvPolynomial.C ((-1 : ℝ) ^ (x j).val)).totalDegree +
            (amplitudeMvPoly x).totalDegree) +
            (amplitudeMvPoly (x + Pi.single j 1)).totalDegree :=
          Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ (0 + n) + n := by
          simp only [MvPolynomial.totalDegree_C]
          exact Nat.add_le_add (Nat.add_le_add_left (totalDegree_amplitudeMvPoly_le x) 0)
            (totalDegree_amplitudeMvPoly_le _)
      _ = 2 * n := by omega

/-- Quadratic Pythagorean polynomial $c_j^2 + s_j^2 - 1$ in
$\mathbb{R}[c_1,\dots,c_n,s_1,\dots,s_n]$. -/
noncomputable def pythagoreanMvPoly {n : ℕ} (j : Fin n) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  MvPolynomial.X (Sum.inl j) ^ 2 + MvPolynomial.X (Sum.inr j) ^ 2 - 1

lemma pythagoreanMvPoly_def {n : ℕ} (j : Fin n) :
    pythagoreanMvPoly j =
      MvPolynomial.X (Sum.inl j) ^ 2 + MvPolynomial.X (Sum.inr j) ^ 2 - 1 := by rfl

/-- Every local extremum $\theta$ of `rotationsCost A b` maps via `trigVarMap θ` to a common real
zero of the $2n$ polynomials `gradEntryMvPoly A b j` and `pythagoreanMvPoly j`. -/
theorem isLocalExtr_eval_gradEntryMvPoly_eq_zero {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (b : Fin m → ZMod 2)
    {θ : Fin n → ℝ} (hextr : IsLocalExtr (rotationsCost A b) θ) (j : Fin n) :
    MvPolynomial.eval (trigVarMap θ) (gradEntryMvPoly A b j) = 0 ∧
      MvPolynomial.eval (trigVarMap θ) (pythagoreanMvPoly j) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(eval_and_degree_gradEntryMvPoly A b j θ).1]
    have hcont : Continuous (fun t : ℝ ↦ Function.update θ j t) :=
      continuous_pi fun k ↦ by
        by_cases hkj : k = j
        · subst hkj
          have heq : (fun t : ℝ ↦ Function.update θ k t k) = fun t ↦ t := by
            ext t; simp
          rw [heq]
          exact continuous_id'
        · have heq : (fun t : ℝ ↦ Function.update θ j t k) = fun _ ↦ θ k := by
            ext t; exact Function.update_of_ne hkj t θ
          rw [heq]
          exact continuous_const
    have hca : ContinuousAt (fun t : ℝ ↦ Function.update θ j t) (θ j) := hcont.continuousAt
    have hpt : Function.update θ j (θ j) = θ := Function.update_eq_self j θ
    have htd : Filter.Tendsto (fun t : ℝ ↦ Function.update θ j t) (nhds (θ j)) (nhds θ) := by
      have h := hca.tendsto
      rwa [hpt] at h
    have hcomp : IsLocalExtr (fun t : ℝ ↦ rotationsCost A b (Function.update θ j t)) (θ j) := by
      rcases hextr with hmin | hmax
      · left
        change ∀ᶠ t in nhds (θ j),
          rotationsCost A b (Function.update θ j (θ j)) ≤
            rotationsCost A b (Function.update θ j t)
        rw [hpt]
        exact htd.eventually hmin
      · right
        change ∀ᶠ t in nhds (θ j),
          rotationsCost A b (Function.update θ j t) ≤
            rotationsCost A b (Function.update θ j (θ j))
        rw [hpt]
        exact htd.eventually hmax
    exact hcomp.deriv_eq_zero
  · simp only [pythagoreanMvPoly_def, map_sub, map_add, map_pow, map_one,
      MvPolynomial.eval_X, trigVarMap_inl, trigVarMap_inr]
    linarith [Real.cos_sq_add_sin_sq (θ j / 2)]

/-- Counterexample to the $(4n)^n$ Bézout finiteness remark for $n = 2$: on the invertible
$2 \times 2$ identity system $A = I_2, b = 0$, the set of `(c, s)` points arising from global
maxima $\theta \in [-2\pi, 2\pi]^2$ of `rotationsCost 1 0` is infinite (`Set.Infinite`), so it
cannot be bounded by $(4 \cdot 2)^2 = 64$. -/
theorem bezout_extrema_counterexample :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := 1
    let b : Fin 2 → ZMod 2 := 0
    Set.Infinite {cs : Fin 2 ⊕ Fin 2 → ℝ |
      ∃ θ : Fin 2 → ℝ, (∀ j, θ j ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)) ∧
        cs = trigVarMap θ ∧
        rotationsCost A b θ = 1 ∧
        ∀ θ' : Fin 2 → ℝ, rotationsCost A b θ' ≤ rotationsCost A b θ} := by
  intro A b
  have hsol : solutionSet A b = {0} := by
    ext x
    simp [mem_solutionSet_iff, A, b]
  let f : ℕ → (Fin 2 ⊕ Fin 2 → ℝ) := fun k ↦ trigVarMap ![Real.pi, Real.pi / ((k : ℝ) + 2)]
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun k ↦ ?_
  · intro k₁ k₂ heq
    have hs := congrFun heq (Sum.inr 1)
    simp only [f, trigVarMap_inr, Matrix.cons_val_one, Matrix.cons_val_zero] at hs
    have hmem : ∀ k : ℕ, (Real.pi / ((k : ℝ) + 2)) / 2 ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun k ↦ by
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hkge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have h1 : Real.pi / ((k : ℝ) + 2) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hkge
      refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hkpos], ?_⟩
      linarith [h1, Real.pi_pos]
    have hinj := Real.injOn_sin (hmem k₁) (hmem k₂) hs
    have hpos1 : ((k₁ : ℝ) + 2) ≠ 0 := by positivity
    have hpos2 : ((k₂ : ℝ) + 2) ≠ 0 := by positivity
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : Real.pi / ((k₁ : ℝ) + 2) = Real.pi / ((k₂ : ℝ) + 2) := by linarith
    have hden : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
      field_simp [hpos1, hpos2, hpi] at hdiv
      linarith
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = k₂)
  · refine ⟨![Real.pi, Real.pi / ((k : ℝ) + 2)], ?_, rfl, ?_, ?_⟩
    · intro j
      have hpi := Real.pi_pos
      have hkpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hkge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hdiv_le : Real.pi / ((k : ℝ) + 2) ≤ Real.pi := div_le_self hpi.le hkge
      fin_cases j
      · change Real.pi ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)
        exact ⟨by linarith, by linarith⟩
      · change Real.pi / ((k : ℝ) + 2) ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi)
        exact ⟨by linarith [div_pos hpi hkpos], by linarith⟩
    · have hamp0 : rotationsAmplitude 0 ![Real.pi, Real.pi / ((k : ℝ) + 2)] = 0 := by
        rw [rotationsAmplitude_def, Fin.prod_univ_two]
        simp [Real.cos_pi_div_two]
      rw [rotationsCost_eq, hsol, Finset.sum_singleton, hamp0]
      norm_num
    · intro θ'
      have hamp0 : rotationsAmplitude 0 ![Real.pi, Real.pi / ((k : ℝ) + 2)] = 0 := by
        rw [rotationsAmplitude_def, Fin.prod_univ_two]
        simp [Real.cos_pi_div_two]
      have hcost1 : rotationsCost A b ![Real.pi, Real.pi / ((k : ℝ) + 2)] = 1 := by
        rw [rotationsCost_eq, hsol, Finset.sum_singleton, hamp0]
        norm_num
      rw [hcost1]
      exact rotationsCost_le_one A b θ'

end CriticalVariety

end Papers.arxiv_2311_12771
