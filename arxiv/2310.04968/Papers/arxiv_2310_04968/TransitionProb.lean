module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
   "Multivariate Meixner polynomials as Birth and Death polynomials",
   arXiv:2310.04968 (v1), https://arxiv.org/abs/2310.04968v1. Copyright (c) 2023
   Ryu Sasaki, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5 of CC BY 4.0). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2310_04968.EigenSystem
public import Papers.arxiv_2310_04968.MvMeixnerOrthogonality

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Orthonormal Eigenbasis, Transition Probability, and Chapman–Kolmogorov Equation

Lean 4 formalization of Section 5.5 (`\label{sec:BDsol}`, `main.tex` lines 784–891) from
Ryu Sasaki, *Multivariate Meixner polynomials as Birth and Death polynomials*
(`arXiv:2310.04968v1`, `main.tex`), together with verified
counterexamples for the source discrepancies on `main.tex` lines 491, 508, and 834–838.

## Main declarations

* `mvMeixnerEigenvec`, `tsum_mvMeixnerEigenvec_mul`, `tsum_mvMeixnerEigenvec_dual`,
  `abs_mvMeixnerEigenvec_le_one`, `bdHamiltonian_mvMeixnerEigenvec`,
  `bdOperator_mvMeixnerWeight_mul_poly`: normalized orthonormal eigenvectors
  $\hat{\phi}_{\mathbf{m}}$ and dual orthogonality.
* `mvMeixnerTransitionProb`, `mvMeixnerTransitionProb_eq`, `mvMeixnerTransitionProb_zero`,
  `hasDerivAt_mvMeixnerTransitionProb`, `deriv_mvMeixnerTransitionProb_eq_bdOperator`: transition
  probability $\mathcal{T}(\mathbf{x}, \mathbf{y}; t)$, initial condition, and forward
  Kolmogorov differential equation.
* `tsum_mvMeixnerTransitionProb_mul_mvMeixnerTransitionProb`,
  `hasSum_mvMeixnerTransitionProb`, `tsum_mvMeixnerTransitionProb_eq_one`,
  `tendsto_mvMeixnerTransitionProb_atTop`: Chapman–Kolmogorov semigroup identity, unit column
  sum, and stationary limit as $t \to \infty$.

## Source correspondence

* Section 5.5 (`main.tex` lines 786–815), `\eqref{ortrel2}`, `\eqref{ortphiderf}`,
  `\eqref{dualort}`: `mvMeixnerEigenvec`, `mvMeixnerEigenvec_transpose`,
  `tsum_mvMeixnerEigenvec_mul`, `tsum_mvMeixnerEigenvec_dual`, `bdHamiltonian_mvMeixnerEigenvec`.
* Section 5.5 (`main.tex` lines 820–891), `\eqref{Tran1}` and forward Birth-and-Death properties:
  `mvMeixnerTransitionProb`, `mvMeixnerTransitionProb_eq`, `mvMeixnerTransitionProb_zero`,
  `hasDerivAt_mvMeixnerTransitionProb`, `deriv_mvMeixnerTransitionProb_eq_bdOperator`,
  `tsum_mvMeixnerTransitionProb_mul_mvMeixnerTransitionProb`, `tsum_mvMeixnerTransitionProb_eq_one`,
  `tendsto_mvMeixnerTransitionProb_atTop`.

## Formalization Notes

* `main.tex` line 491 (`erratum_line491_counterexample`): compatibility numerator prints $c_k c_k$
  in place of $c_j c_k$.
* `main.tex` line 508 (`hasSum_pochhammer_div_factorial_mul_pow`, `erratum_line508_counterexample`):
  `\eqref{sumform}` prints $(1 - |z|)^{-\gamma}$ instead of $(1 - z)^{-\gamma}$.
* `main.tex` lines 834, 838, and 842 (`erratum_lines834_838_counterexample`): $\bar{W}(\mathbf{m})$
  is misplaced into $\hat{\phi}_0$ and factored outside the $\mathbf{m}'$-sum in `\eqref{Tran1}`.
-/

public section

namespace Papers.arxiv_2310_04968

open scoped Nat Topology
open Finset Filter Matrix MvPolynomial Polynomial

/-! ### Orthonormal Basis $\hat{\phi}_{\mathbf{m}}$ (`\eqref{ortrel2}`, `\eqref{dualort}`) -/

section OrthonormalBasis

variable {n : ℕ}

/-- Orthonormal eigenvector $\hat{\phi}_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x}) =
\sqrt{W(\beta, \mathbf{c}; \mathbf{x})}\, P_{\mathbf{m}}(\beta, \mathbf{u}; \mathbf{x})
\sqrt{\bar{W}(\beta, \bar{\mathbf{c}}; \mathbf{m})}$ (`\eqref{ortphiderf}`). -/
@[expose] noncomputable def mvMeixnerEigenvec (β : ℝ) (c : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (m x : Fin n → ℕ) : ℝ :=
  Real.sqrt (mvMeixnerWeight β c x) *
    MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
    Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m)

/-- Defining formula for `mvMeixnerEigenvec`. -/
theorem mvMeixnerEigenvec_def (β : ℝ) (c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ)
    (m x : Fin n → ℕ) : mvMeixnerEigenvec β c u m x = Real.sqrt (mvMeixnerWeight β c x) *
      MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
      Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m) := rfl

/-- At multi-index `0`, `mvMeixnerEigenvec β c u 0 x = √(mvMeixnerWeight β c x)`. -/
@[simp] theorem mvMeixnerEigenvec_zero (β : ℝ) (c : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) :
    mvMeixnerEigenvec β c u 0 x = Real.sqrt (mvMeixnerWeight β c x) := by
  rw [mvMeixnerEigenvec_def, mvMeixnerPoly_zero, map_one, mvMeixnerDualWeight_zero,
    Real.sqrt_one, mul_one, mul_one]

/-- Strict positivity of `mvMeixnerEigenvec β c u 0 x` for positive weights. -/
theorem mvMeixnerEigenvec_zero_pos {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℕ) : 0 < mvMeixnerEigenvec β c u 0 x := by
  rw [mvMeixnerEigenvec_zero]; exact Real.sqrt_pos.mpr (mvMeixnerWeight_pos hβ hc_pos hc_sum x)

/-- Self-duality of `mvMeixnerEigenvec` under transpose (`uᵀ`, `mvMeixnerDualParam c u`). -/
theorem mvMeixnerEigenvec_transpose {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (m x : Fin n → ℕ) :
    mvMeixnerEigenvec β c u m x = mvMeixnerEigenvec β (mvMeixnerDualParam c u) uᵀ x m := by
  rw [mvMeixnerEigenvec_def, mvMeixnerEigenvec_def,
    funext (mvMeixnerDualParam_transpose hc_pos hc_sum hu), mvMeixnerWeight_def,
    mvMeixnerWeight_def, ← mvMeixnerDualWeight_def β c x,
    ← mvMeixnerDualWeight_def β (mvMeixnerDualParam c u) m, sum_mvMeixnerDualParam hc_pos
    hc_sum hu, Real.sqrt_mul (mvMeixnerDualWeight_pos hβ hc_pos x).le, Real.sqrt_mul
    (mvMeixnerDualWeight_pos hβ (mvMeixnerDualParam_pos hc_pos hc_sum u) m).le,
    eval_natCast_mvMeixnerPoly_symm]; ring

private lemma mvMeixnerEigenvec_mul_eq {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) (m m' x : Fin n → ℕ) :
    mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m' x =
      (Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m) *
          Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m')) *
        (mvMeixnerWeight β c x *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m')) := by
  rw [mvMeixnerEigenvec_def, mvMeixnerEigenvec_def,
    show ∀ a b d e f : ℝ, (a * b * d) * (a * e * f) = (d * f) * ((a * a) * b * e)
      from fun _ _ _ _ _ ↦ by ring,
    Real.mul_self_sqrt (mvMeixnerWeight_nonneg hβ hc0 hc_sum.le x)]

/-- Summability over lattice states `x : Fin n → ℕ` of products of `mvMeixnerEigenvec`. -/
theorem summable_mvMeixnerEigenvec_mul_x {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) (m m' : Fin n → ℕ) :
    Summable (fun x ↦ mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m' x) := by
  simp_rw [mvMeixnerEigenvec_mul_eq hβ hc0 hc_sum]
  exact (summable_mvMeixnerWeight_mul_eval hβ hc0 hc_sum
    (mvMeixnerPoly β u m) (mvMeixnerPoly β u m')).mul_left _

/-- Direct orthogonality `\eqref{ortrel2}` of `mvMeixnerEigenvec` over `x : Fin n → ℕ`. -/
theorem tsum_mvMeixnerEigenvec_mul {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (m m' : Fin n → ℕ) :
    (∑' x : Fin n → ℕ, mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m' x) =
      if m = m' then 1 else 0 := by
  simp_rw [mvMeixnerEigenvec_mul_eq hβ (fun i ↦ (hc_pos i).le) hc_sum]
  rw [tsum_mul_left, tsum_mvMeixnerWeight_mul_mvMeixnerPoly_of_isIlievParam hβ hc_pos hc_sum hu]
  by_cases hmm' : m = m'
  · subst hmm'; have hWb := mvMeixnerDualWeight_pos hβ (mvMeixnerDualParam_pos hc_pos hc_sum u) m
    simp only [↓reduceIte]; rw [Real.mul_self_sqrt hWb.le, mul_one_div_cancel hWb.ne']
  · simp [hmm', Ne.symm hmm']

/-- Summability over spectral indices `m : Fin n → ℕ` of products of `mvMeixnerEigenvec`. -/
theorem summable_mvMeixnerEigenvec_mul_m {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (x y : Fin n → ℕ) :
    Summable (fun m ↦ mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m y) := by
  simp_rw [mvMeixnerEigenvec_transpose hβ hc_pos hc_sum hu]
  exact summable_mvMeixnerEigenvec_mul_x hβ
    (fun j ↦ (mvMeixnerDualParam_pos hc_pos hc_sum u j).le)
    (sum_mvMeixnerDualParam_lt_one hc_pos hc_sum hu) uᵀ x y

/-- Dual orthogonality / completeness `\eqref{dualort}` of `mvMeixnerEigenvec` over `m`. -/
theorem tsum_mvMeixnerEigenvec_dual {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (x y : Fin n → ℕ) :
    (∑' m : Fin n → ℕ, mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m y) =
      if x = y then 1 else 0 := by
  simp_rw [mvMeixnerEigenvec_transpose hβ hc_pos hc_sum hu]
  exact tsum_mvMeixnerEigenvec_mul hβ (mvMeixnerDualParam_pos hc_pos hc_sum u)
    (sum_mvMeixnerDualParam_lt_one hc_pos hc_sum hu)
    (isIlievParam_transpose hc_pos hc_sum hu) x y

/-- Unit $L^\infty$ bound `|mvMeixnerEigenvec β c u m x| ≤ 1` from dual orthogonality. -/
theorem abs_mvMeixnerEigenvec_le_one {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (m x : Fin n → ℕ) :
    |mvMeixnerEigenvec β c u m x| ≤ 1 := by
  have hs : Summable (fun k : Fin n → ℕ ↦ mvMeixnerEigenvec β c u k x ^ 2) := by
    simpa only [sq] using summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu x x
  have ht : ∑' k : Fin n → ℕ, mvMeixnerEigenvec β c u k x ^ 2 = 1 := by
    simpa only [sq, ite_true] using tsum_mvMeixnerEigenvec_dual hβ hc_pos hc_sum hu x x
  exact abs_le.mpr (abs_le_of_sq_le_sq' ((ht ▸ hs.le_tsum m fun _ _ ↦ sq_nonneg _).trans_eq
    (one_pow 2).symm) zero_le_one)

private lemma abs_mul_le_sq_avg (a b : ℝ) : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

private lemma summable_sq_avg {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun z ↦ f z * f z)) (hg : Summable (fun z ↦ g z * g z)) :
    Summable (fun z ↦ (f z ^ 2 + g z ^ 2) / 2) :=
  ((hf.add hg).mul_right (1 / 2)).congr fun z ↦ by simp only [sq]; ring

private lemma tsum_sq_avg {α : Type*} {f g : α → ℝ}
    (hf : Summable (fun z ↦ f z * f z)) (hg : Summable (fun z ↦ g z * g z))
    (htf : ∑' z, f z * f z = 1) (htg : ∑' z, g z * g z = 1) :
    (∑' z, (f z ^ 2 + g z ^ 2) / 2) = 1 := by
  rw [show (fun z ↦ (f z ^ 2 + g z ^ 2) / 2) = fun z ↦ (f z * f z + g z * g z) * (1 / 2)
      from funext fun z ↦ by simp only [sq]; ring, tsum_mul_right, hf.tsum_add hg, htf, htg]
  norm_num

private lemma bdDiffOp_const_mul (B D : Fin n → (Fin n → ℕ) → ℝ) (a : ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdDiffOp B D (fun y ↦ a * f y) x = a * bdDiffOp B D f x := by
  rw [bdDiffOp_apply, bdDiffOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hxj : x j = 0 <;> (simp [hxj]; ring)

private lemma bdOperator_const_mul (B D : Fin n → (Fin n → ℕ) → ℝ) (a : ℝ)
    (f : (Fin n → ℕ) → ℝ) (x : Fin n → ℕ) :
    bdOperator B D (fun y ↦ a * f y) x = a * bdOperator B D f x := by
  rw [bdOperator_apply, bdOperator_apply, mul_add, mul_add, mul_neg, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (-·)
    (Finset.sum_congr rfl fun j _ ↦ by ring)) (Finset.sum_congr rfl fun j _ ↦ by
      by_cases h : x j = 0 <;> simp [h]; ring)) (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Eigenvector equation for the symmetric Birth-and-Death Hamiltonian:
$\mathcal{H} \hat{\phi}_{\mathbf{m}} = \mathcal{E}(\mathbf{m}) \hat{\phi}_{\mathbf{m}}$. -/
theorem bdHamiltonian_mvMeixnerEigenvec {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (m x : Fin n → ℕ) :
    bdHamiltonian (meixnerBirthRate β) (meixnerDeathRate c)
        (mvMeixnerEigenvec β c (canonicalMeixnerParam c) m) x =
      meixnerSpectrum c m * mvMeixnerEigenvec β c (canonicalMeixnerParam c) m x := by
  have hW_pos := mvMeixnerWeight_pos hβ hc_pos hc_sum
  let a := Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c (canonicalMeixnerParam c)) m)
  have hsim := bdDiffOp_eq_sqrt_inv_bdHamiltonian_mul_sqrt (isBirthDeathRates_meixner hβ hc_pos)
    hW_pos (satisfiesDetailedBalance_meixner β fun i ↦ (hc_pos i).ne')
    (fun y ↦ a * MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ))
      (mvMeixnerPoly β (canonicalMeixnerParam c) m)) x
  rw [show (fun y ↦ Real.sqrt (mvMeixnerWeight β c y) * (a * MvPolynomial.eval
      (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β (canonicalMeixnerParam c) m))) =
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) m from
    funext fun y ↦ by rw [mvMeixnerEigenvec_def]; dsimp only [a]; ring,
    bdDiffOp_const_mul, bdDiffOp_mvMeixnerPoly hβ hc_pos hc_sum hc_inj m x] at hsim
  have hmul := congrArg (Real.sqrt (mvMeixnerWeight β c x) * ·) hsim
  rw [← mul_assoc _ (Real.sqrt _)⁻¹, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hW_pos x)).ne',
    one_mul] at hmul
  rw [← hmul, mvMeixnerEigenvec_def]; dsimp only [a]; ring

/-- Eigenmode equation for the Birth-and-Death operator:
$L_{\mathrm{BD}} (W P_{\mathbf{m}}) = -\mathcal{E}(\mathbf{m}) W P_{\mathbf{m}}$. -/
theorem bdOperator_mvMeixnerWeight_mul_poly {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (m x : Fin n → ℕ) :
    bdOperator (meixnerBirthRate β) (meixnerDeathRate c)
        (fun y ↦ mvMeixnerWeight β c y * MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ))
          (mvMeixnerPoly β (canonicalMeixnerParam c) m)) x =
      -meixnerSpectrum c m * (mvMeixnerWeight β c x * MvPolynomial.eval
        (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β (canonicalMeixnerParam c) m)) := by
  rw [bdOperator_mul_eq_neg_mul_bdDiffOp (fun j y hy ↦ by simp [meixnerDeathRate_apply, hy])
    (satisfiesDetailedBalance_meixner β fun i ↦ (hc_pos i).ne'),
    bdDiffOp_mvMeixnerPoly hβ hc_pos hc_sum hc_inj m x]; ring

end OrthonormalBasis

/-! ### Transition Probability `\eqref{Tran1}` and Semigroup Properties -/

section TransitionProbability

variable {n : ℕ}

/-- Spectral transition probability $\mathcal{T}(\mathbf{x}, \mathbf{y}; t)$ (`\eqref{Tran1}`). -/
@[expose] noncomputable def mvMeixnerTransitionProb (β : ℝ) (c : Fin n → ℝ)
    (x y : Fin n → ℕ) (t : ℝ) : ℝ :=
  mvMeixnerEigenvec β c (canonicalMeixnerParam c) 0 x *
    (mvMeixnerEigenvec β c (canonicalMeixnerParam c) 0 y)⁻¹ *
    ∑' m : Fin n → ℕ, Real.exp (-meixnerSpectrum c m * t) *
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) m x *
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) m y

/-- Defining formula for `mvMeixnerTransitionProb`. -/
theorem mvMeixnerTransitionProb_def (β : ℝ) (c : Fin n → ℝ) (x y : Fin n → ℕ) (t : ℝ) :
    mvMeixnerTransitionProb β c x y t =
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) 0 x *
        (mvMeixnerEigenvec β c (canonicalMeixnerParam c) 0 y)⁻¹ *
        ∑' m : Fin n → ℕ, Real.exp (-meixnerSpectrum c m * t) *
          mvMeixnerEigenvec β c (canonicalMeixnerParam c) m x *
          mvMeixnerEigenvec β c (canonicalMeixnerParam c) m y := rfl

/-- Reduced polynomial expansion of `mvMeixnerTransitionProb` eliminating square roots. -/
theorem mvMeixnerTransitionProb_eq {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (x y : Fin n → ℕ) (t : ℝ) :
    mvMeixnerTransitionProb β c x y t =
      mvMeixnerWeight β c x * ∑' m : Fin n → ℕ, Real.exp (-meixnerSpectrum c m * t) *
        mvMeixnerDualWeight β (mvMeixnerDualParam c (canonicalMeixnerParam c)) m *
        MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ))
          (mvMeixnerPoly β (canonicalMeixnerParam c) m) *
        MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ))
          (mvMeixnerPoly β (canonicalMeixnerParam c) m) := by
  rw [mvMeixnerTransitionProb_def]; set u := canonicalMeixnerParam c
  have hterm (m : Fin n → ℕ) : Real.exp (-meixnerSpectrum c m * t) *
      mvMeixnerEigenvec β c u m x * mvMeixnerEigenvec β c u m y =
      (Real.sqrt (mvMeixnerWeight β c x) * Real.sqrt (mvMeixnerWeight β c y)) *
        (Real.exp (-meixnerSpectrum c m * t) * mvMeixnerDualWeight β (mvMeixnerDualParam c u) m *
          MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m) *
          MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β u m)) := by
    rw [mvMeixnerEigenvec_def, mvMeixnerEigenvec_def,
      show ∀ a b d e f g : ℝ, a * (b * d * e) * (f * g * e) = (b * f) * (a * (e * e) * d * g)
        from fun _ _ _ _ _ _ ↦ by ring, Real.mul_self_sqrt (mvMeixnerDualWeight_pos hβ
          (mvMeixnerDualParam_pos hc_pos hc_sum u) m).le]
  simp_rw [hterm, tsum_mul_left, mvMeixnerEigenvec_zero]
  rw [show ∀ a b c : ℝ, a * b⁻¹ * ((a * b) * c) = (a * a) * (b⁻¹ * b) * c from fun _ _ _ ↦
    by ring, Real.mul_self_sqrt (mvMeixnerWeight_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le x),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (mvMeixnerWeight_pos hβ hc_pos hc_sum y)).ne', mul_one]

/-- Initial condition at `t = 0`: $\mathcal{T}(\mathbf{x}, \mathbf{y}; 0) =
\delta_{\mathbf{x}, \mathbf{y}}$. -/
theorem mvMeixnerTransitionProb_zero {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) :
    mvMeixnerTransitionProb β c x y 0 = if x = y then 1 else 0 := by
  rw [mvMeixnerTransitionProb_def]; simp only [mul_zero, Real.exp_zero, one_mul]
  rw [tsum_mvMeixnerEigenvec_dual hβ hc_pos hc_sum
    (isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj) x y]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte, mul_one]
    exact mul_inv_cancel₀ (mvMeixnerEigenvec_zero_pos hβ hc_pos hc_sum _ x).ne'
  · simp only [hxy, ↓reduceIte, mul_zero]

private lemma summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).mpr
    ⟨fun a ↦ hg.mul_left (f a), by simp_rw [tsum_mul_left]; exact hf.mul_right _⟩

private lemma summable_prod_pow :
    ∀ {m : ℕ} (r : Fin m → ℝ), (∀ j : Fin m, 0 ≤ r j ∧ r j < 1) →
      Summable (fun k : Fin m → ℕ ↦ ∏ j : Fin m, r j ^ k j)
  | 0, _, _ => summable_of_ne_finset_zero (s := {0}) fun k hk ↦
      absurd (Subsingleton.elim k 0) (Finset.mem_singleton.not.mp hk)
  | m + 1, r, hr => by
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := ⟨fun p ↦ Fin.cons p.1 p.2,
      fun k ↦ (k 0, Fin.tail k), fun ⟨_, _⟩ ↦ rfl, Fin.cons_self_tail⟩
    rw [← e.summable_iff]
    refine (summable_prod_mul_nonneg (fun a ↦ pow_nonneg (hr 0).1 a)
      (fun b ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hr j.succ).1 (b j))
      (summable_geometric_of_lt_one (hr 0).1 (hr 0).2)
      (summable_prod_pow (fun j ↦ r j.succ) (fun j ↦ hr j.succ))).congr fun p ↦ ?_
    dsimp only [Function.comp_apply, e, Equiv.coe_fn_mk]; rw [Fin.prod_univ_succ]; simp

/-- Summability of `m ↦ Real.exp (-meixnerSpectrum c m * t)` for every `0 < t`. -/
theorem summable_exp_neg_meixnerSpectrum {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i)
    (hc_sum : ∑ i : Fin n, c i < 1) (hc_inj : Function.Injective c) {t : ℝ} (ht : 0 < t) :
    Summable (fun m : Fin n → ℕ ↦ Real.exp (-meixnerSpectrum c m * t)) := by
  let r : Fin n → ℝ := fun j ↦ Real.exp (-meixnerEigenvalue c j * t)
  refine (summable_prod_pow r fun j ↦ ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by
    nlinarith [meixnerEigenvalue_pos hc_pos hc_sum hc_inj j])⟩).congr fun m ↦ ?_
  rw [meixnerSpectrum_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma summable_exp_neg_meixnerSpectrum_mul_eigenvec {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun m : Fin n → ℕ ↦ Real.exp (-meixnerSpectrum c m * t) *
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) m x *
      mvMeixnerEigenvec β c (canonicalMeixnerParam c) m y) := by
  have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
  refine (summable_sq_avg (summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu x x)
    (summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu y y)).of_norm_bounded fun m ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  exact (mul_le_mul (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (meixnerSpectrum_nonneg hc_pos hc_sum hc_inj m)) ht))
    (abs_mul_le_sq_avg _ _) (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma bdOperator_tsum (B D : Fin n → (Fin n → ℕ) → ℝ)
    (F : (Fin n → ℕ) → (Fin n → ℕ) → ℝ) (hF : ∀ z : Fin n → ℕ, Summable (fun m ↦ F m z))
    (x : Fin n → ℕ) :
    HasSum (fun m ↦ bdOperator B D (F m) x) (bdOperator B D (fun z ↦ ∑' m, F m z) x) := by
  have hdn (j : Fin n) : HasSum (fun m ↦ latticeShiftDown j (fun z ↦ B j z * F m z) x)
      (latticeShiftDown j (fun z ↦ B j z * ∑' m, F m z) x) := by
    by_cases hxj : x j = 0
    · simp only [latticeShiftDown_of_eq_zero j _ hxj]; exact hasSum_zero
    · simp only [latticeShiftDown_of_ne_zero j _ hxj]
      exact (hF _).hasSum.mul_left (B j (x - Pi.single j 1))
  rw [bdOperator_apply]
  exact (((hasSum_sum (s := Finset.univ) fun j _ ↦ (hF x).hasSum.mul_left
      (B j x + D j x)).neg.add (hasSum_sum (s := Finset.univ) fun j _ ↦ hdn j)).add
    (hasSum_sum (s := Finset.univ) fun j _ ↦ (hF (x + Pi.single j 1)).hasSum.mul_left
      (D j (x + Pi.single j 1)))).congr_fun fun m ↦ (bdOperator_apply B D (F m) x).symm

private lemma mvMeixnerEigenvec_zero_mul {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc0 : ∀ i : Fin n, 0 ≤ c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (u : Matrix (Fin n) (Fin n) ℝ) (m z : Fin n → ℕ) :
    mvMeixnerEigenvec β c u 0 z * mvMeixnerEigenvec β c u m z =
      Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m) * (mvMeixnerWeight β c z *
        MvPolynomial.eval (fun i : Fin n ↦ (z i : ℝ)) (mvMeixnerPoly β u m)) := by
  rw [mvMeixnerEigenvec_zero, mvMeixnerEigenvec_def,
    show ∀ a b d : ℝ, a * (a * b * d) = d * ((a * a) * b) from fun _ _ _ ↦ by ring,
    Real.mul_self_sqrt (mvMeixnerWeight_nonneg hβ hc0 hc_sum.le z)]

/-- Differentiability and Birth-and-Death master equation `\eqref{bdeqformal2}` (`0 < t`). -/
theorem hasDerivAt_mvMeixnerTransitionProb {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (mvMeixnerTransitionProb β c x y)
      (bdOperator (meixnerBirthRate β) (meixnerDeathRate c)
        (fun z ↦ mvMeixnerTransitionProb β c z y t) x) t := by
  let u := canonicalMeixnerParam c; let phi := mvMeixnerEigenvec β c u; let s₀ : ℝ := t / 2
  have hs₀ : 0 < s₀ := half_pos ht
  have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
  let g (m : Fin n → ℕ) (s : ℝ) : ℝ := Real.exp (-meixnerSpectrum c m * s) * phi m x * phi m y
  let g' (m : Fin n → ℕ) (s : ℝ) : ℝ :=
    (-meixnerSpectrum c m * Real.exp (-meixnerSpectrum c m * s)) * phi m x * phi m y
  let u_dom (m : Fin n → ℕ) : ℝ := (1 / s₀) * ((phi m x ^ 2 + phi m y ^ 2) / 2)
  have hu_summ : Summable u_dom := (summable_sq_avg
    (summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu x x)
    (summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu y y)).mul_left (1 / s₀)
  have hg_deriv : ∀ m s, s ∈ Set.Ioi s₀ → HasDerivAt (g m) (g' m s) s := fun m s _ ↦
    ((((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul
      (-meixnerSpectrum c m))).mul_const _).mul_const _).congr_deriv
      (by dsimp only [g', id]; ring)
  have hg'_bound : ∀ m s, s ∈ Set.Ioi s₀ → ‖g' m s‖ ≤ u_dom m := fun m s hs ↦ by
    have hEm := meixnerSpectrum_nonneg hc_pos hc_sum hc_inj m
    have hexp_prod : meixnerSpectrum c m * Real.exp (-meixnerSpectrum c m * s₀) ≤ 1 / s₀ := by
      rw [show -meixnerSpectrum c m * s₀ = -(meixnerSpectrum c m * s₀) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hs₀]
      linarith [Real.add_one_le_exp (meixnerSpectrum c m * s₀)]
    dsimp only [g', u_dom]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hEm, abs_of_pos (Real.exp_pos _), mul_assoc]
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by nlinarith [hs.out])) hEm).trans hexp_prod)
      (abs_mul_le_sq_avg _ _) (by positivity) (div_nonneg zero_le_one hs₀.le)
  have ht_mem : t ∈ Set.Ioi s₀ := by change s₀ < t; dsimp only [s₀]; linarith
  have htsum_d := (hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioi isPreconnected_Ioi
    hg_deriv hg'_bound ht_mem
    (summable_exp_neg_meixnerSpectrum_mul_eigenvec hβ hc_pos hc_sum hc_inj x y ht.le)
    ht_mem).const_mul (phi 0 x * (phi 0 y)⁻¹)
  let F (m z : Fin n → ℕ) : ℝ := (Real.exp (-meixnerSpectrum c m * t) * (phi 0 y)⁻¹ * phi m y *
    Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m)) * (mvMeixnerWeight β c z *
      MvPolynomial.eval (fun i : Fin n ↦ (z i : ℝ)) (mvMeixnerPoly β u m))
  have hF_eq (m z : Fin n → ℕ) : F m z = (phi 0 z * (phi 0 y)⁻¹) *
      (Real.exp (-meixnerSpectrum c m * t) * phi m z * phi m y) := by
    dsimp only [F, phi]; rw [show ∀ a d e : ℝ, (a * d) * e = a * (d * e) from fun _ _ _ ↦ by ring,
      ← mvMeixnerEigenvec_zero_mul hβ (fun i ↦ (hc_pos i).le) hc_sum u m z]; ring
  have hbd_eq (m : Fin n → ℕ) : bdOperator (meixnerBirthRate β) (meixnerDeathRate c) (F m) x =
      phi 0 x * (phi 0 y)⁻¹ * g' m t := by
    dsimp only [F, g', phi, u]; rw [bdOperator_const_mul,
      bdOperator_mvMeixnerWeight_mul_poly hβ hc_pos hc_sum hc_inj m x,
      show ∀ a b d e : ℝ, (a * b) * (d * e) = (a * d) * (b * e) from fun _ _ _ _ ↦ by ring,
      ← mvMeixnerEigenvec_zero_mul hβ (fun i ↦ (hc_pos i).le) hc_sum (canonicalMeixnerParam c) m
        x]; ring
  have hbd := (bdOperator_tsum (meixnerBirthRate β) (meixnerDeathRate c) F (fun z ↦ by
    simp_rw [hF_eq]; exact (summable_exp_neg_meixnerSpectrum_mul_eigenvec hβ hc_pos
      hc_sum hc_inj z y ht.le).mul_left _) x).congr_fun fun m ↦ (hbd_eq m).symm
  rw [show (fun z ↦ ∑' m, F m z) = fun z ↦ mvMeixnerTransitionProb β c z y t from funext fun z ↦
    by simp_rw [hF_eq]; dsimp only [phi]; rw [tsum_mul_left, mvMeixnerTransitionProb_def]] at hbd
  rw [← tsum_mul_left, hbd.tsum_eq] at htsum_d
  rwa [show (fun s ↦ phi 0 x * (phi 0 y)⁻¹ * ∑' m, g m s) = mvMeixnerTransitionProb β c x y from
    funext fun s ↦ by dsimp only [phi, g]; rw [mvMeixnerTransitionProb_def]] at htsum_d

/-- Derivative identity `\eqref{bdeqformal2}`:
$\frac{d}{dt} \mathcal{T}(\mathbf{x}, \mathbf{y}; t) =
(L_{\mathrm{BD}} \mathcal{T}(\cdot, \mathbf{y}; t))(\mathbf{x})$ for `0 < t`. -/
theorem deriv_mvMeixnerTransitionProb_eq_bdOperator {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) {t : ℝ} (ht : 0 < t) :
    deriv (mvMeixnerTransitionProb β c x y) t =
      bdOperator (meixnerBirthRate β) (meixnerDeathRate c)
        (fun z ↦ mvMeixnerTransitionProb β c z y t) x :=
  (hasDerivAt_mvMeixnerTransitionProb hβ hc_pos hc_sum hc_inj x y ht).deriv

private lemma summable_prod_majorant {ι κ : Type*} {w : ι → ℝ} {b : ι → κ → ℝ}
    {F : κ × ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) (hb0 : ∀ i z, 0 ≤ b i z)
    (hb_s : ∀ i, Summable (b i)) (hb_t : ∀ i, ∑' z, b i z = 1)
    (hF : ∀ z i, ‖F (z, i)‖ ≤ w i * b i z) : Summable F :=
  ((summable_prod_of_nonneg fun q : ι × κ ↦ mul_nonneg (hw0 q.1) (hb0 q.1 q.2)).mpr
    ⟨fun i ↦ (hb_s i).mul_left (w i), by
      simpa only [tsum_mul_left, hb_t, mul_one] using hw⟩).prod_symm.of_norm_bounded
    fun ⟨z, i⟩ ↦ hF z i

private lemma summable_prod_eigenvec_majorant {ι : Type*} {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsIlievParam c u) (p₁ p₂ : ι → Fin n → ℕ)
    {w : ι → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw : Summable w) {F : (Fin n → ℕ) × ι → ℝ}
    (hF : ∀ z i, ‖F (z, i)‖ ≤ w i *
      ((mvMeixnerEigenvec β c u (p₁ i) z ^ 2 + mvMeixnerEigenvec β c u (p₂ i) z ^ 2) / 2)) :
    Summable F := by
  let s := fun m ↦ summable_mvMeixnerEigenvec_mul_x hβ (fun i ↦ (hc_pos i).le) hc_sum u m m
  have ht (m : Fin n → ℕ) : ∑' z, mvMeixnerEigenvec β c u m z * mvMeixnerEigenvec β c u m z = 1 :=
    by simpa only [↓reduceIte] using tsum_mvMeixnerEigenvec_mul hβ hc_pos hc_sum hu m m
  exact summable_prod_majorant hw0 hw (fun _ _ ↦ by positivity)
    (fun i ↦ summable_sq_avg (s (p₁ i)) (s (p₂ i)))
    (fun i ↦ tsum_sq_avg (s (p₁ i)) (s (p₂ i)) (ht _) (ht _)) hF

/-- Chapman–Kolmogorov semigroup identity (`main.tex` lines 858–891) for `0 ≤ t` and `0 ≤ t'`. -/
theorem tsum_mvMeixnerTransitionProb_mul_mvMeixnerTransitionProb {β : ℝ} (hβ : 0 < β)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') :
    (∑' z : Fin n → ℕ,
      mvMeixnerTransitionProb β c x z t * mvMeixnerTransitionProb β c z y t') =
      mvMeixnerTransitionProb β c x y (t + t') := by
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · rcases lt_or_eq_of_le ht' with ht'_pos | rfl
    · let u := canonicalMeixnerParam c; let phi := mvMeixnerEigenvec β c u
      have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
      let F : (Fin n → ℕ) × ((Fin n → ℕ) × (Fin n → ℕ)) → ℝ := fun ⟨z, m, m'⟩ ↦
        (Real.exp (-meixnerSpectrum c m * t) * phi m x * phi m z) *
          (Real.exp (-meixnerSpectrum c m' * t') * phi m' z * phi m' y)
      have hF_summ : Summable F := summable_prod_eigenvec_majorant hβ hc_pos hc_sum hu Prod.fst
        Prod.snd (w := fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦
          Real.exp (-meixnerSpectrum c p.1 * t) * Real.exp (-meixnerSpectrum c p.2 * t'))
        (fun _ ↦ by positivity)
        (summable_prod_mul_nonneg (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
          (summable_exp_neg_meixnerSpectrum hc_pos hc_sum hc_inj ht_pos)
          (summable_exp_neg_meixnerSpectrum hc_pos hc_sum hc_inj ht'_pos))
        fun z ⟨m, m'⟩ ↦ (show ‖F (z, (m, m'))‖ = (Real.exp (-meixnerSpectrum c m * t) *
            Real.exp (-meixnerSpectrum c m' * t')) * (|phi m x| * |phi m' y| *
            (|phi m z| * |phi m' z|)) by dsimp only [F]; simp only [Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]; ring).trans_le ((mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul (abs_mvMeixnerEigenvec_le_one hβ hc_pos hc_sum hu m x)
              (abs_mvMeixnerEigenvec_le_one hβ hc_pos hc_sum hu m' y) (abs_nonneg _) zero_le_one)
            (abs_mul_le_sq_avg _ _) (by positivity) (mul_nonneg zero_le_one zero_le_one))
            (by positivity)).trans_eq (by ring))
      have hprod_z (z : Fin n → ℕ) :
          mvMeixnerTransitionProb β c x z t * mvMeixnerTransitionProb β c z y t' =
            (phi 0 x * (phi 0 y)⁻¹) * ∑' p : (Fin n → ℕ) × (Fin n → ℕ), F (z, p) := by
        have h1 := summable_exp_neg_meixnerSpectrum_mul_eigenvec hβ hc_pos hc_sum hc_inj
        rw [mvMeixnerTransitionProb_def, mvMeixnerTransitionProb_def,
          show ∀ a b c d e : ℝ, (a * b⁻¹ * c) * (b * d⁻¹ * e) = (a * d⁻¹) * (b⁻¹ * b) * (c * e)
            from fun _ _ _ _ _ ↦ by ring,
          inv_mul_cancel₀ (mvMeixnerEigenvec_zero_pos hβ hc_pos hc_sum u z).ne', mul_one,
          (h1 x z ht_pos.le).tsum_mul_tsum (h1 z y ht'_pos.le) (hF_summ.prod_factor z)]
      simp_rw [hprod_z, tsum_mul_left]
      rw [← hF_summ.tsum_comm' (fun z ↦ hF_summ.prod_factor z)
        (fun p ↦ hF_summ.prod_symm.prod_factor p)]
      have hinner_p (p : (Fin n → ℕ) × (Fin n → ℕ)) : (∑' z : Fin n → ℕ, F (z, p)) =
          if p.1 = p.2 then Real.exp (-meixnerSpectrum c p.1 * (t + t')) * phi p.1 x * phi p.1 y
          else 0 := by
        rw [show (fun z ↦ F (z, p)) = fun z ↦ (Real.exp (-meixnerSpectrum c p.1 * t) *
            Real.exp (-meixnerSpectrum c p.2 * t') * phi p.1 x * phi p.2 y) *
            (phi p.1 z * phi p.2 z) from funext fun z ↦ by dsimp only [F]; ring,
          tsum_mul_left, tsum_mvMeixnerEigenvec_mul hβ hc_pos hc_sum hu p.1 p.2]
        by_cases hp : p.1 = p.2
        · rw [hp]; simp only [↓reduceIte, mul_one, ← Real.exp_add, ← mul_add]
        · simp only [hp, ↓reduceIte, mul_zero]
      have hsumm_p : Summable (fun p : (Fin n → ℕ) × (Fin n → ℕ) ↦ ∑' z : Fin n → ℕ, F (z, p)) :=
        hF_summ.prod_symm.prod
      simp_rw [hinner_p] at hsumm_p ⊢
      rw [hsumm_p.tsum_prod' hsumm_p.prod_factor, mvMeixnerTransitionProb_def]
      congr 1; refine tsum_congr fun m ↦ ?_
      rw [tsum_eq_single m (fun m' hm' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm')]
      simp only [↓reduceIte]; rfl
    · rw [add_zero, tsum_eq_single y (fun z hz ↦ by
        simp [mvMeixnerTransitionProb_zero hβ hc_pos hc_sum hc_inj z y, hz]),
        mvMeixnerTransitionProb_zero hβ hc_pos hc_sum hc_inj y y]; simp
  · rw [zero_add, tsum_eq_single x (fun z hz ↦ by
      simp [mvMeixnerTransitionProb_zero hβ hc_pos hc_sum hc_inj x z, Ne.symm hz]),
      mvMeixnerTransitionProb_zero hβ hc_pos hc_sum hc_inj x x]; simp

/-- Probability conservation (`HasSum`): for `0 ≤ t`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} \mathcal{T}(\mathbf{x}, \mathbf{y}; t) = 1$. -/
theorem hasSum_mvMeixnerTransitionProb {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (y : Fin n → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun x : Fin n → ℕ ↦ mvMeixnerTransitionProb β c x y t) 1 := by
  rcases lt_or_eq_of_le ht with ht_pos | rfl
  · let u := canonicalMeixnerParam c; let phi := mvMeixnerEigenvec β c u
    have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
    let G : (Fin n → ℕ) × (Fin n → ℕ) → ℝ := fun ⟨x, m⟩ ↦
      (phi 0 y)⁻¹ * Real.exp (-meixnerSpectrum c m * t) * phi m y * (phi 0 x * phi m x)
    have hG_summ : Summable G := summable_prod_eigenvec_majorant hβ hc_pos hc_sum hu
      (fun _ ↦ 0) (fun m ↦ m) (w := fun m ↦ |(phi 0 y)⁻¹| * Real.exp (-meixnerSpectrum c m * t))
      (fun _ ↦ by positivity)
      ((summable_exp_neg_meixnerSpectrum hc_pos hc_sum hc_inj ht_pos).mul_left _) fun x m ↦
        (show ‖G (x, m)‖ = |(phi 0 y)⁻¹| * Real.exp (-meixnerSpectrum c m * t) * (|phi m y| *
            (|phi 0 x| * |phi m x|)) by dsimp only [G]; simp only [Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]; ring).trans_le ((mul_le_mul_of_nonneg_left (mul_le_mul
            (abs_mvMeixnerEigenvec_le_one hβ hc_pos hc_sum hu m y) (abs_mul_le_sq_avg _ _)
            (by positivity) zero_le_one) (by positivity)).trans_eq (by dsimp only [phi]; ring))
    have hT_eq : (fun x : Fin n → ℕ ↦ mvMeixnerTransitionProb β c x y t) =
        fun x ↦ ∑' m : Fin n → ℕ, G (x, m) := funext fun x ↦ by
      rw [mvMeixnerTransitionProb_def, ← tsum_mul_left]; congr 1; ext m; dsimp only [G]; ring
    have htsum_eq : (∑' x : Fin n → ℕ, mvMeixnerTransitionProb β c x y t) = 1 := by
      rw [hT_eq, ← hG_summ.tsum_comm' (fun x ↦ hG_summ.prod_factor x)
        (fun m ↦ hG_summ.prod_symm.prod_factor m)]
      have hinner (m : Fin n → ℕ) : (∑' x : Fin n → ℕ, G (x, m)) = if m = 0 then 1 else 0 := by
        rw [show (fun x ↦ G (x, m)) = fun x ↦ ((phi 0 y)⁻¹ * Real.exp (-meixnerSpectrum c m * t) *
            phi m y) * (phi 0 x * phi m x) from funext fun x ↦ by dsimp only [G],
          tsum_mul_left, tsum_mvMeixnerEigenvec_mul hβ hc_pos hc_sum hu 0 m]
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte, mul_one, meixnerSpectrum_zero, neg_zero, zero_mul,
            Real.exp_zero]
          exact inv_mul_cancel₀ (mvMeixnerEigenvec_zero_pos hβ hc_pos hc_sum u y).ne'
        · simp only [hm0, Ne.symm hm0, ↓reduceIte, mul_zero]
      simp_rw [hinner]; exact tsum_ite_eq (0 : Fin n → ℕ) 1
    exact htsum_eq ▸ (hT_eq ▸ hG_summ.prod).hasSum
  · exact (hasSum_ite_eq y 1).congr_fun fun x ↦
      mvMeixnerTransitionProb_zero hβ hc_pos hc_sum hc_inj x y

/-- Probability conservation (`tsum`): for `0 ≤ t`,
$\sum_{\mathbf{x} \in \mathbb{N}_0^n} \mathcal{T}(\mathbf{x}, \mathbf{y}; t) = 1$. -/
theorem tsum_mvMeixnerTransitionProb_eq_one {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (y : Fin n → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∑' x : Fin n → ℕ, mvMeixnerTransitionProb β c x y t) = 1 :=
  (hasSum_mvMeixnerTransitionProb hβ hc_pos hc_sum hc_inj y ht).tsum_eq

/-- Long-time convergence to the stationary multivariate Meixner distribution:
$\lim_{t \to \infty} \mathcal{T}(\mathbf{x}, \mathbf{y}; t) =
W(\beta, \mathbf{c}; \mathbf{x})$. -/
theorem tendsto_mvMeixnerTransitionProb_atTop {β : ℝ} (hβ : 0 < β) {c : Fin n → ℝ}
    (hc_pos : ∀ i : Fin n, 0 < c i) (hc_sum : ∑ i : Fin n, c i < 1)
    (hc_inj : Function.Injective c) (x y : Fin n → ℕ) :
    Tendsto (mvMeixnerTransitionProb β c x y) atTop (𝓝 (mvMeixnerWeight β c x)) := by
  let u := canonicalMeixnerParam c; let phi := mvMeixnerEigenvec β c u
  have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_); symm
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0, mvMeixnerTransitionProb_def,
      tsum_eq_single (0 : Fin 0 → ℕ) fun m hm ↦ absurd (Subsingleton.elim m 0) hm,
      meixnerSpectrum_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, ← mul_assoc,
      mul_inv_cancel₀ (mvMeixnerEigenvec_zero_pos hβ hc_pos hc_sum u 0).ne', one_mul,
      mvMeixnerEigenvec_zero,
      Real.mul_self_sqrt (mvMeixnerWeight_nonneg hβ (fun i ↦ (hc_pos i).le) hc_sum.le 0)]
  · let j₀ : Fin n := ⟨0, hn⟩; let lam₀ : ℝ := meixnerEigenvalue c j₀
    have hlam₀ := meixnerEigenvalue_pos hc_pos hc_sum hc_inj j₀
    have hspec_ge (m : Fin n → ℕ) (hm : m ≠ 0) : lam₀ ≤ meixnerSpectrum c m := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
      have hlam_le := (strictMono_meixnerEigenvalue hc_pos hc_sum hc_inj).monotone
        (show j₀ ≤ j from Nat.zero_le j.1)
      exact (hlam_le.trans (le_mul_of_one_le_left
          (meixnerEigenvalue_pos hc_pos hc_sum hc_inj j).le
          (by exact_mod_cast Nat.pos_of_ne_zero hj))).trans
        (Finset.single_le_sum (fun r _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (meixnerEigenvalue_pos hc_pos hc_sum hc_inj r).le) (Finset.mem_univ j))
    have hW_sq : phi 0 x * (phi 0 y)⁻¹ * (phi 0 x * phi 0 y) = mvMeixnerWeight β c x := by
      rw [mul_comm (phi 0 x) (phi 0 y), mul_assoc (phi 0 x),
        inv_mul_cancel_left₀ (mvMeixnerEigenvec_zero_pos hβ hc_pos hc_sum u y).ne']
      dsimp only [phi]; rw [mvMeixnerEigenvec_zero, Real.mul_self_sqrt (mvMeixnerWeight_nonneg
        hβ (fun i ↦ (hc_pos i).le) hc_sum.le x)]
    let C : ℝ := |phi 0 x * (phi 0 y)⁻¹|
    have hsx := summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu x x
    have hsy := summable_mvMeixnerEigenvec_mul_m hβ hc_pos hc_sum hu y y
    have hbound (t : ℝ) (ht : 0 ≤ t) : ‖mvMeixnerTransitionProb β c x y t -
        mvMeixnerWeight β c x‖ ≤ C * Real.exp (-lam₀ * t) := by
      let f (m : Fin n → ℕ) : ℝ := Real.exp (-meixnerSpectrum c m * t) * phi m x * phi m y
      have hf_s := summable_exp_neg_meixnerSpectrum_mul_eigenvec hβ hc_pos hc_sum hc_inj x y ht
      let f₀ (m : Fin n → ℕ) : ℝ := if m = 0 then f 0 else 0
      have hf₀_s : Summable f₀ := (hasSum_ite_eq 0 (f 0)).summable
      have hdiff : mvMeixnerTransitionProb β c x y t - mvMeixnerWeight β c x =
          (phi 0 x * (phi 0 y)⁻¹) * ∑' m, (f m - f₀ m) := by
        have h := hf_s.tsum_sub hf₀_s; rw [(hasSum_ite_eq 0 (f 0)).tsum_eq] at h
        change phi 0 x * (phi 0 y)⁻¹ * (∑' m, f m) - mvMeixnerWeight β c x = _
        rw [show ∑' m, f m = f 0 + ∑' m, (f m - f₀ m) by linarith,
          show f 0 = phi 0 x * phi 0 y by simp [f], mul_add, hW_sq]; ring
      have hpt (m : Fin n → ℕ) : ‖f m - f₀ m‖ ≤
          Real.exp (-lam₀ * t) * ((phi m x ^ 2 + phi m y ^ 2) / 2) := by
        by_cases hm0 : m = 0
        · subst hm0; simp only [f₀, ↓reduceIte, sub_self, norm_zero]; positivity
        · simp only [f₀, hm0, ↓reduceIte, sub_zero, f, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _), mul_assoc]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hspec_ge m hm0]))
            (abs_mul_le_sq_avg _ _) (by positivity) (Real.exp_pos _).le
      rw [hdiff, norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm (hf_s.sub hf₀_s).norm).trans
        (((hf_s.sub hf₀_s).norm.tsum_le_tsum hpt
          ((summable_sq_avg hsx hsy).mul_left _)).trans_eq ?_)) (norm_nonneg _)
      rw [tsum_mul_left, tsum_sq_avg hsx hsy
        (by simpa only [↓reduceIte] using tsum_mvMeixnerEigenvec_dual hβ hc_pos hc_sum hu x x)
        (by simpa only [↓reduceIte] using tsum_mvMeixnerEigenvec_dual hβ hc_pos hc_sum hu y y),
        mul_one]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨0, hbound⟩) (by simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam₀) tendsto_id)).const_mul C)

end TransitionProbability

/-! ### Source Discrepancy Counterexamples (`main.tex` lines 491, 508, 834–838) -/

section SourceErrata

/-- Counterexample witnessing `main.tex` line 491 (`c_k c_k` vs `c_j c_k`). -/
theorem erratum_line491_counterexample :
    let n := 2; let β : ℝ := 1; let c : Fin n → ℝ := ![1 / 4, 2 / 5]
    let x : Fin n → ℕ := 0; let j : Fin n := 0; let k : Fin n := 1
    (meixnerBirthRate β j x / meixnerDeathRate c j (x + Pi.single j 1)) *
        (meixnerBirthRate β k (x + Pi.single j 1) /
          meixnerDeathRate c k (x + Pi.single j 1 + Pi.single k 1)) = 1 / 5 ∧
      (c j * c k * (β + ∑ i : Fin n, (x i : ℝ)) * (β + ∑ i : Fin n, (x i : ℝ) + 1)) /
        (((x j : ℝ) + 1) * ((x k : ℝ) + 1)) = 1 / 5 ∧
      (c k * c k * (β + ∑ i : Fin n, (x i : ℝ)) * (β + ∑ i : Fin n, (x i : ℝ) + 1)) /
        (((x j : ℝ) + 1) * ((x k : ℝ) + 1)) = 8 / 25 ∧ (1 / 5 : ℝ) ≠ 8 / 25 := by
  intro n β c x j k; dsimp only [n, β, c, x, j, k]
  simp [meixnerBirthRate_apply, meixnerDeathRate_apply, Fin.sum_univ_two]; norm_num

/-- Binomial summation formula `\eqref{sumform}`: for `|z| < 1`,
$\sum_{k=0}^\infty \frac{(\gamma)_k}{k!} z^k = (1 - z)^{-\gamma}$. -/
theorem hasSum_pochhammer_div_factorial_mul_pow {γ z : ℝ} (hz : |z| < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ k).eval γ / (k ! : ℝ) * z ^ k) ((1 - z) ^ (-γ)) := by
  have hbin := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := γ) hz
  rw [one_div, ← Real.rpow_neg (sub_pos.mpr (abs_lt.mp hz).2).le] at hbin
  refine hbin.congr_fun fun k ↦ ?_
  have hmc : (k ! : ℝ) * Ring.multichoose γ k = (ascPochhammer ℝ k).eval γ := by
    simpa [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] using
      Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ k
  rw [← hmc, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)]

/-- Counterexample witnessing `main.tex` line 508 (`\eqref{sumform}`: `(1 - |z|)^{-\gamma}`). -/
theorem erratum_line508_counterexample :
    let γ : ℝ := 1; let z : ℝ := -1 / 2
    |z| < 1 ∧ (∑' k : ℕ, (ascPochhammer ℝ k).eval γ / (k ! : ℝ) * z ^ k) = 2 / 3 ∧
      (1 - |z|) ^ (-γ) = 2 ∧
      (∑' k : ℕ, (ascPochhammer ℝ k).eval γ / (k ! : ℝ) * z ^ k) ≠ (1 - |z|) ^ (-γ) := by
  intro γ z; have hz : |z| < 1 := by norm_num [z]
  have hsum := (hasSum_pochhammer_div_factorial_mul_pow (γ := γ) hz).tsum_eq
  rw [show (1 - z) ^ (-γ) = 2 / 3 by norm_num [γ, z]] at hsum
  exact ⟨hz, hsum, by norm_num [γ, z], by rw [hsum]; norm_num [γ, z]⟩

/-- Counterexample witnessing `main.tex` lines 834, 838, and 842 (`\bar{W}(\mathbf{m})`
placed in `\hat{\phi}_0` and factored outside the `\mathbf{m}'` sum). -/
theorem erratum_lines834_838_counterexample :
    let n := 1; let β : ℝ := 1; let c : Fin n → ℝ := ![1 / 2]
    let u := canonicalMeixnerParam c; let m : Fin n → ℕ := ![1]
    let x : Fin n → ℕ := 0; let y : Fin n → ℕ := 0; let t : ℝ := 1
    mvMeixnerEigenvec β c u 0 x ≠ Real.sqrt (mvMeixnerWeight β c x) *
        Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m) ∧
      mvMeixnerWeight β c x * mvMeixnerDualWeight β (mvMeixnerDualParam c u) m *
          (∑' m' : Fin n → ℕ, Real.exp (-meixnerSpectrum c m' * t) *
            MvPolynomial.eval (fun i : Fin n ↦ (x i : ℝ)) (mvMeixnerPoly β u m') *
            MvPolynomial.eval (fun i : Fin n ↦ (y i : ℝ)) (mvMeixnerPoly β u m')) ≠
        mvMeixnerTransitionProb β c x y t := by
  intro n β c u m x y t
  have hc_pos : ∀ i : Fin 1, 0 < c i := fun i ↦ by fin_cases i; norm_num [c]
  have hc_sum : ∑ i : Fin 1, c i < 1 := by norm_num [c]
  have hc_inj : Function.Injective c := fun i j _ ↦ by fin_cases i; fin_cases j; rfl
  have hu := isIlievParam_canonicalMeixnerParam hc_pos hc_sum hc_inj
  have hcbar : mvMeixnerDualParam c u = ![1 / 2] := funext fun i ↦ by
    fin_cases i; simpa [u, c] using sum_mvMeixnerDualParam hc_pos hc_sum hu
  have hWx : mvMeixnerWeight β c x = 1 / 2 := by simp [x, β, c, mvMeixnerWeight_zero]; norm_num
  have hWbar_all (m' : Fin 1 → ℕ) :
      mvMeixnerDualWeight β (mvMeixnerDualParam c u) m' = (1 / 2 : ℝ) ^ m' 0 := by
    rw [mvMeixnerDualWeight_def, hcbar]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Finset.prod_singleton, Matrix.cons_val_fin_one, β, ascPochhammer_eval_one]
    rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (m' 0).factorial_ne_zero)]
  have hWm := (hWbar_all m).trans (by simp [m] : (1 / 2 : ℝ) ^ m 0 = 1 / 2)
  have hline834 : mvMeixnerEigenvec β c u 0 x ≠ Real.sqrt (mvMeixnerWeight β c x) *
      Real.sqrt (mvMeixnerDualWeight β (mvMeixnerDualParam c u) m) := by
    rw [mvMeixnerEigenvec_zero, hWx, hWm, Real.mul_self_sqrt (by norm_num)]
    intro h; have := congrArg (· ^ 2) h; rw [Real.sq_sqrt (by norm_num)] at this; linarith
  obtain ⟨j, hj⟩ := (eval_meixnerCharPoly_eq_zero_iff_exists_meixnerEigenvalue hc_pos hc_sum
    hc_inj 1).mp (by rw [eval_meixnerCharPoly]; norm_num [c])
  have hspec (m' : Fin 1 → ℕ) : meixnerSpectrum c m' = (m' 0 : ℝ) := by
    rw [Fin.eq_zero j] at hj; rw [meixnerSpectrum_apply, Fin.sum_univ_one, hj, mul_one]
  have he_sum (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) {f : (Fin 1 → ℕ) → ℝ}
      (hf : ∀ k : ℕ, f (fun _ ↦ k) = a ^ k) : (∑' m', f m') = (1 - a)⁻¹ := by
    exact (((Equiv.funUnique (Fin 1) ℕ).symm.hasSum_iff (f := f)).mp
      ((hasSum_geometric_of_lt_one ha0 ha1).congr_fun fun k ↦ hf k)).tsum_eq
  have hx0 : (fun i : Fin 1 ↦ (x i : ℝ)) = 0 := by ext i; simp [x]
  have hpow (k : ℕ) : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul]
  have hS1 := he_sum (Real.exp (-1)) (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    (f := fun m' ↦ Real.exp (-meixnerSpectrum c m' * t) *
      MvPolynomial.eval (fun i : Fin 1 ↦ (x i : ℝ)) (mvMeixnerPoly β u m') *
      MvPolynomial.eval (fun i : Fin 1 ↦ (y i : ℝ)) (mvMeixnerPoly β u m')) fun k ↦ by
    rw [hspec, hx0, eval_zero_mvMeixnerPoly]; simp [t, hpow]
  have hS2 : mvMeixnerTransitionProb β c x y t = (1 / 2) * (1 - Real.exp (-1) / 2)⁻¹ := by
    rw [mvMeixnerTransitionProb_eq (by norm_num) hc_pos hc_sum x y t, hWx]
    congr 1; exact he_sum (Real.exp (-1) / 2) (by positivity)
      (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]) fun k ↦ by
      rw [hspec, hWbar_all, hx0, eval_zero_mvMeixnerPoly]
      simp only [t, mul_one, hpow, ← mul_pow, ← div_eq_mul_one_div]
  refine ⟨hline834, ?_⟩; rw [hWx, hWm, hS1, hS2]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp one_ne_zero]
  intro heq; have hcross := congrArg (· * ((1 - Real.exp (-1)) * (1 - Real.exp (-1) / 2))) heq
  field_simp [(by linarith : 1 - Real.exp (-1) ≠ 0), (by linarith : 2 - Real.exp (-1) ≠ 0),
    (by linarith : 1 - Real.exp (-1) / 2 ≠ 0)] at hcross; linarith

end SourceErrata

end Papers.arxiv_2310_04968
