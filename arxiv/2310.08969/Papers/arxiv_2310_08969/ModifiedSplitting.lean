module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Papers.arxiv_2310_08969.SplittingMethods

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Chin's Modified Potential Splitting Method and Abstract Nonlinear Commutators

This module formalizes Section 1 (`\eqref{eq:G2Introduction}`) and Section 3 (with Section 2's
`\eqref{eq:ModifiedSplittingLinear}`) of Blanes, Casas, González, and Thalhammer
(`arXiv:2310.08969`), establishing Chin's fourth-order modified potential splitting method,
algebraic fourth-order Taylor/BCH cancellation, and the general $C^2$ Fréchet expansion of the
iterated nonlinear commutator $G_2$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_08969.chinLinearStep`, `Papers.arxiv_2310_08969.chinNonlinearStep`,
  `Papers.arxiv_2310_08969.chin_weights_pos`, `Papers.arxiv_2310_08969.expTrunc4`,
  `Papers.arxiv_2310_08969.chin_fourth_order_truncation_poly`, and
  `Papers.arxiv_2310_08969.chin_fourth_order_truncation`: Chin's fourth-order modified potential
  splitting scheme for linear and nonlinear evolution equations
  (`\eqref{eq:ModifiedSplittingLinear}`, `\eqref{eq:ModifiedSplittingNonlinear}`), its formal
  degree-4 polynomial Taylor truncation identity in `Polynomial R`, and its evaluation at
  arbitrary step sizes `τ : ℚ`.
* `Papers.arxiv_2310_08969.gateauxDeriv`, `Papers.arxiv_2310_08969.nonlinearCommutator₁`,
  `Papers.arxiv_2310_08969.nonlinearCommutator₂`,
  `Papers.arxiv_2310_08969.nonlinearCommutator₁_eq_fderiv`, and
  `Papers.arxiv_2310_08969.nonlinearCommutator₂_eq_fderiv2`: Gâteaux directional derivative
  (`\eqref{eq:Gateaux}`), nonlinear first and iterated commutators $G_1, G_2$
  (`\eqref{eq:IteratedCommutator}`), continuous linear reduction, and the $C^2$ second Fréchet
  derivative formula (`\eqref{eq:G2Introduction}`).

## Source correspondence

* Section 1, `\eqref{eq:G2Introduction}`: `nonlinearCommutator₂_eq_fderiv2`.
* Section 2, `\eqref{eq:ModifiedSplittingLinear}`: `chinLinearStep`,
  `chin_fourth_order_truncation_poly`, `chin_fourth_order_truncation`.
* Section 3, `\eqref{eq:ModifiedSplittingNonlinear}`: `chinNonlinearStep`.
* Section 3, `\eqref{eq:IteratedCommutator}`, `\eqref{eq:Gateaux}`: `gateauxDeriv`,
  `nonlinearCommutator₁`, `nonlinearCommutator₂`.

## Formalization Notes

None in Sections 1 and 3.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff

/-! ### Chin's fourth-order modified potential splitting method -/

/-- One step of Chin's fourth-order modified potential splitting method for linear evolution
equations (`\eqref{eq:ModifiedSplittingLinear}`):
$$\mathcal{E}\!\left(\tfrac{1}{6}\tau B\right) \mathcal{E}\!\left(\tfrac{1}{2}\tau A\right)
\mathcal{E}\!\left(\tfrac{2}{3}\tau B - \tfrac{1}{72}\tau^3 [B, [B, A]]\right)
\mathcal{E}\!\left(\tfrac{1}{2}\tau A\right) \mathcal{E}\!\left(\tfrac{1}{6}\tau B\right).$$ -/
def chinLinearStep {R : Type*} [Ring R] [Module ℚ R]
    (expOp : R → R) (A B : R) (τ : ℚ) : R :=
  expOp ((1 / 6 : ℚ) • (τ • B)) *
    expOp ((1 / 2 : ℚ) • (τ • A)) *
    expOp ((2 / 3 : ℚ) • (τ • B) - (1 / 72 : ℚ) • (τ ^ 3 • iteratedCommutator B A)) *
    expOp ((1 / 2 : ℚ) • (τ • A)) *
    expOp ((1 / 6 : ℚ) • (τ • B))

/-- Definitional unfolding of `chinLinearStep`. -/
theorem chinLinearStep_def {R : Type*} [Ring R] [Module ℚ R]
    (expOp : R → R) (A B : R) (τ : ℚ) :
    chinLinearStep expOp A B τ =
      expOp ((1 / 6 : ℚ) • (τ • B)) *
        expOp ((1 / 2 : ℚ) • (τ • A)) *
        expOp ((2 / 3 : ℚ) • (τ • B) - (1 / 72 : ℚ) • (τ ^ 3 • iteratedCommutator B A)) *
        expOp ((1 / 2 : ℚ) • (τ • A)) *
        expOp ((1 / 6 : ℚ) • (τ • B)) := by
  unfold chinLinearStep
  rfl

/-- One step of Chin's fourth-order modified potential splitting method generalized to nonlinear
evolution equations (`\eqref{eq:ModifiedSplittingNonlinear}`):
$$u_{n+1} = \big(\mathcal{E}_{\tau, \frac{1}{6} F_2} \circ \mathcal{E}_{\tau, \frac{1}{2} F_1} \circ
\mathcal{E}_{\tau, \frac{2}{3} F_2 - \frac{1}{72} \tau^2 G_2} \circ
\mathcal{E}_{\tau, \frac{1}{2} F_1} \circ \mathcal{E}_{\tau, \frac{1}{6} F_2}\big)(u_n).$$ -/
def chinNonlinearStep {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (flow : 𝕜 → (X → X) → X → X) (F₁ F₂ G₂ : X → X) (τ : 𝕜) (u₀ : X) : X :=
  (flow τ ((1 / 6 : 𝕜) • F₂) ∘
    flow τ ((1 / 2 : 𝕜) • F₁) ∘
    flow τ ((2 / 3 : 𝕜) • F₂ - (1 / 72 : 𝕜) • (τ ^ 2 • G₂)) ∘
    flow τ ((1 / 2 : 𝕜) • F₁) ∘
    flow τ ((1 / 6 : 𝕜) • F₂)) u₀

/-- Definitional unfolding of `chinNonlinearStep`. -/
theorem chinNonlinearStep_def {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X]
    (flow : 𝕜 → (X → X) → X → X) (F₁ F₂ G₂ : X → X) (τ : 𝕜) (u₀ : X) :
    chinNonlinearStep flow F₁ F₂ G₂ τ u₀ =
      (flow τ ((1 / 6 : 𝕜) • F₂) ∘
        flow τ ((1 / 2 : 𝕜) • F₁) ∘
        flow τ ((2 / 3 : 𝕜) • F₂ - (1 / 72 : 𝕜) • (τ ^ 2 • G₂)) ∘
        flow τ ((1 / 2 : 𝕜) • F₁) ∘
        flow τ ((1 / 6 : 𝕜) • F₂)) u₀ := by
  unfold chinNonlinearStep
  rfl

/-- Positivity and consistency of the splitting weights in Chin's fourth-order method. -/
theorem chin_weights_pos :
    (0 : ℝ) < 1 / 6 ∧ (0 : ℝ) < 1 / 2 ∧ (0 : ℝ) < 2 / 3 ∧ (0 : ℝ) < 1 / 72 ∧
    (1 / 6 : ℝ) + 2 / 3 + 1 / 6 = 1 ∧ (1 / 2 : ℝ) + 1 / 2 = 1 := by
  norm_num

/-- Degree-4 Taylor truncation of the exponential map in an associative `ℚ`-algebra:
$\mathrm{exp}_4(X) = 1 + X + \frac{1}{2} X^2 + \frac{1}{6} X^3 + \frac{1}{24} X^4$. -/
def expTrunc4 {R : Type*} [Ring R] [Module ℚ R] (X : R) : R :=
  1 + X + (1 / 2 : ℚ) • X ^ 2 + (1 / 6 : ℚ) • X ^ 3 + (1 / 24 : ℚ) • X ^ 4

/-- Definitional unfolding of `expTrunc4`. -/
theorem expTrunc4_def {R : Type*} [Ring R] [Module ℚ R] (X : R) :
    expTrunc4 X = 1 + X + (1 / 2 : ℚ) • X ^ 2 + (1 / 6 : ℚ) • X ^ 3 + (1 / 24 : ℚ) • X ^ 4 := by
  unfold expTrunc4
  rfl

private lemma exists_X_pow_five_mul {R : Type*} [Ring R] (p : Polynomial R)
    (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0) (h2 : p.coeff 2 = 0)
    (h3 : p.coeff 3 = 0) (h4 : p.coeff 4 = 0) :
    ∃ rem : Polynomial R, p = Polynomial.X ^ 5 * rem := by
  have hinj : Function.Injective (· + 5) := fun _ _ h ↦ Nat.add_right_cancel h
  refine ⟨AddMonoidAlgebra.comapDomain (· + 5) hinj p, ?_⟩
  ext n
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hn
  · have hcoeff :
        (AddMonoidAlgebra.comapDomain (· + 5) hinj p).coeff (n - 5) = p.coeff n := by
      rw [DFunLike.congr_fun (AddMonoidAlgebra.coeff_comapDomain (· + 5) hinj p) (n - 5),
        Finsupp.comapDomain_apply, Nat.sub_add_cancel hn]
    exact hcoeff.symm
  · rcases n with _ | _ | _ | _ | _ | n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · omega

private lemma coeff_mul_one {R : Type*} [Ring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} from by decide]
  simp

private lemma coeff_mul_two {R : Type*} [Ring R] (p q : Polynomial R) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from by decide]
  simp [add_assoc]

private lemma coeff_mul_three {R : Type*} [Ring R] (p q : Polynomial R) :
    (p * q).coeff 3 =
      p.coeff 0 * q.coeff 3 + p.coeff 1 * q.coeff 2 +
        p.coeff 2 * q.coeff 1 + p.coeff 3 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} from by decide]
  simp [add_assoc]

private lemma coeff_mul_four {R : Type*} [Ring R] (p q : Polynomial R) :
    (p * q).coeff 4 =
      p.coeff 0 * q.coeff 4 + p.coeff 1 * q.coeff 3 + p.coeff 2 * q.coeff 2 +
        p.coeff 3 * q.coeff 1 + p.coeff 4 * q.coeff 0 := by
  rw [Polynomial.coeff_mul,
    show Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} from by decide]
  simp [add_assoc]

private lemma coeff_X_pow_mul_C {R : Type*} [Ring R] (k n : ℕ) (r : R) :
    (Polynomial.X ^ k * Polynomial.C r).coeff n = if n = k then r else 0 := by
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · omega
  · rfl

private lemma coeff_expTrunc4_X_mul_C {R : Type*} [Ring R] [Module ℚ R] (r : R) :
    (expTrunc4 (Polynomial.X * Polynomial.C r)).coeff 0 = 1 ∧
      (expTrunc4 (Polynomial.X * Polynomial.C r)).coeff 1 = r ∧
      (expTrunc4 (Polynomial.X * Polynomial.C r)).coeff 2 = (1 / 2 : ℚ) • r ^ 2 ∧
      (expTrunc4 (Polynomial.X * Polynomial.C r)).coeff 3 = (1 / 6 : ℚ) • r ^ 3 ∧
      (expTrunc4 (Polynomial.X * Polynomial.C r)).coeff 4 = (1 / 24 : ℚ) • r ^ 4 := by
  have hpow : ∀ k : ℕ,
      (Polynomial.X * Polynomial.C r) ^ k = Polynomial.X ^ k * Polynomial.C (r ^ k) := by
    intro k
    rw [(Polynomial.commute_X (Polynomial.C r)).mul_pow, map_pow]
  have h1 : Polynomial.X * Polynomial.C r = Polynomial.X ^ 1 * Polynomial.C r := by
    rw [pow_one]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [expTrunc4_def, hpow 2, hpow 3, hpow 4, h1]
     simp only [Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_one,
       coeff_X_pow_mul_C]
     simp)

private lemma coeff_expTrunc4_middle {R : Type*} [Ring R] [Algebra ℚ R] (B C : R) :
    let P := expTrunc4 ((2 / 3 : ℚ) • (Polynomial.X * Polynomial.C B) -
      (1 / 72 : ℚ) • (Polynomial.X ^ 3 * Polynomial.C C))
    P.coeff 0 = 1 ∧
      P.coeff 1 = (2 / 3 : ℚ) • B ∧
      P.coeff 2 = (2 / 9 : ℚ) • B ^ 2 ∧
      P.coeff 3 = (4 / 81 : ℚ) • B ^ 3 - (1 / 72 : ℚ) • C ∧
      P.coeff 4 = (2 / 243 : ℚ) • B ^ 4 - (1 / 216 : ℚ) • (B * C + C * B) := by
  set Y : Polynomial R :=
    (2 / 3 : ℚ) • (Polynomial.X * Polynomial.C B) -
      (1 / 72 : ℚ) • (Polynomial.X ^ 3 * Polynomial.C C)
  have hY : Y = Polynomial.X ^ 1 * Polynomial.C ((2 / 3 : ℚ) • B) -
      Polynomial.X ^ 3 * Polynomial.C ((1 / 72 : ℚ) • C) := by
    simp only [Y, pow_one, ← mul_smul_comm, Polynomial.smul_C]
  have hY0 : Y.coeff 0 = 0 := by simp [hY]
  have hY1 : Y.coeff 1 = (2 / 3 : ℚ) • B := by simp [hY]
  have hY2 : Y.coeff 2 = 0 := by simp [hY]
  have hY3 : Y.coeff 3 = -((1 / 72 : ℚ) • C) := by simp [hY]
  have hY4 : Y.coeff 4 = 0 := by simp [hY]
  have hY2_0 : (Y ^ 2).coeff 0 = 0 := by simp [pow_two, hY0]
  have hY2_1 : (Y ^ 2).coeff 1 = 0 := by simp [pow_two, coeff_mul_one, hY0, hY1]
  have hY2_2 : (Y ^ 2).coeff 2 = (4 / 9 : ℚ) • B ^ 2 := by
    simp only [pow_two, coeff_mul_two, hY0, hY1, hY2, mul_zero, zero_add, add_zero,
      smul_mul_smul_comm]
    norm_num
  have hY2_3 : (Y ^ 2).coeff 3 = 0 := by
    simp [pow_two, coeff_mul_three, hY0, hY1, hY2, hY3]
  have hY2_4 : (Y ^ 2).coeff 4 = -((1 / 108 : ℚ) • (B * C + C * B)) := by
    simp only [pow_two, coeff_mul_four, hY0, hY1, hY2, hY3, hY4, mul_zero, zero_add, add_zero,
      mul_neg, neg_mul, smul_mul_smul_comm, smul_add]
    norm_num
    module
  have hY3_0 : (Y ^ 3).coeff 0 = 0 := by simp [pow_three, hY0]
  have hY3_1 : (Y ^ 3).coeff 1 = 0 := by
    rw [show Y ^ 3 = Y * Y ^ 2 from by rw [pow_succ', pow_two]]
    simp [coeff_mul_one, hY0, hY2_0, hY2_1]
  have hY3_2 : (Y ^ 3).coeff 2 = 0 := by
    rw [show Y ^ 3 = Y * Y ^ 2 from by rw [pow_succ', pow_two]]
    simp [coeff_mul_two, hY0, hY2_0, hY2_1, hY2_2]
  have hY3_3 : (Y ^ 3).coeff 3 = (8 / 27 : ℚ) • B ^ 3 := by
    rw [show Y ^ 3 = Y * Y ^ 2 from by rw [pow_succ', pow_two]]
    simp only [coeff_mul_three, hY0, hY1, hY2, hY3, hY2_0, hY2_1, hY2_2, hY2_3, mul_zero,
      zero_add, add_zero, smul_mul_smul_comm]
    rw [show B * B ^ 2 = B ^ 3 from by rw [← pow_succ']]
    norm_num
  have hY3_4 : (Y ^ 3).coeff 4 = 0 := by
    rw [show Y ^ 3 = Y * Y ^ 2 from by rw [pow_succ', pow_two]]
    simp [coeff_mul_four, hY0, hY1, hY2, hY3, hY4, hY2_0, hY2_1, hY2_2, hY2_3]
  have hY4_0 : (Y ^ 4).coeff 0 = 0 := by
    rw [show Y ^ 4 = Y * Y ^ 3 from by rw [pow_succ']]
    simp [hY0]
  have hY4_1 : (Y ^ 4).coeff 1 = 0 := by
    rw [show Y ^ 4 = Y * Y ^ 3 from by rw [pow_succ']]
    simp [coeff_mul_one, hY0, hY3_0]
  have hY4_2 : (Y ^ 4).coeff 2 = 0 := by
    rw [show Y ^ 4 = Y * Y ^ 3 from by rw [pow_succ']]
    simp [coeff_mul_two, hY0, hY3_0, hY3_1]
  have hY4_3 : (Y ^ 4).coeff 3 = 0 := by
    rw [show Y ^ 4 = Y * Y ^ 3 from by rw [pow_succ']]
    simp [coeff_mul_three, hY0, hY3_0, hY3_1, hY3_2]
  have hY4_4 : (Y ^ 4).coeff 4 = (16 / 81 : ℚ) • B ^ 4 := by
    rw [show Y ^ 4 = Y * Y ^ 3 from by rw [pow_succ']]
    simp only [coeff_mul_four, hY0, hY1, hY2, hY3, hY4, hY3_0, hY3_1, hY3_2, hY3_3, zero_mul,
      mul_zero, zero_add, add_zero, smul_mul_smul_comm]
    rw [show B * B ^ 3 = B ^ 4 from by rw [← pow_succ']]
    norm_num
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [expTrunc4_def, hY0, hY2_0, hY3_0, hY4_0]
  · simp [expTrunc4_def, Polynomial.coeff_one, hY1, hY2_1, hY3_1, hY4_1]
  · simp only [expTrunc4_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_one, hY2, hY2_2, hY3_2, hY4_2, smul_zero, add_zero, smul_smul]
    norm_num
  · simp only [expTrunc4_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_one, hY3, hY2_3, hY3_3, hY4_3, smul_zero, add_zero, smul_smul]
    norm_num
    module
  · simp only [expTrunc4_def, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_one, hY4, hY2_4, hY3_4, hY4_4, smul_zero, add_zero, smul_neg, smul_smul]
    norm_num
    module

/-- Formal polynomial fourth-order accuracy of Chin's modified potential splitting method
(`\eqref{eq:ModifiedSplittingLinear}`): in `Polynomial R` over any associative `ℚ`-algebra `R`,
the five-stage product of degree-4 exponential truncations matches
`expTrunc4 (X * C (A + B))` identically in degrees `0, 1, 2, 3, 4`, leaving a remainder
divisible by `X ^ 5`. -/
theorem chin_fourth_order_truncation_poly {R : Type*} [Ring R] [Algebra ℚ R] (A B : R) :
    ∃ rem : Polynomial R,
      expTrunc4 ((1 / 6 : ℚ) • (Polynomial.X * Polynomial.C B)) *
        expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C A)) *
        expTrunc4 ((2 / 3 : ℚ) • (Polynomial.X * Polynomial.C B) -
          (1 / 72 : ℚ) • (Polynomial.X ^ 3 * Polynomial.C (iteratedCommutator B A))) *
        expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C A)) *
        expTrunc4 ((1 / 6 : ℚ) • (Polynomial.X * Polynomial.C B)) =
      expTrunc4 (Polynomial.X * Polynomial.C (A + B)) + Polynomial.X ^ 5 * rem := by
  set P₁ : Polynomial R := expTrunc4 ((1 / 6 : ℚ) • (Polynomial.X * Polynomial.C B))
  set P₂ : Polynomial R := expTrunc4 ((1 / 2 : ℚ) • (Polynomial.X * Polynomial.C A))
  set C : R := iteratedCommutator B A
  set P₃ : Polynomial R :=
    expTrunc4 ((2 / 3 : ℚ) • (Polynomial.X * Polynomial.C B) -
      (1 / 72 : ℚ) • (Polynomial.X ^ 3 * Polynomial.C C))
  set PRhs : Polynomial R := expTrunc4 (Polynomial.X * Polynomial.C (A + B))
  have hP₁_eq : P₁ = expTrunc4 (Polynomial.X * Polynomial.C ((1 / 6 : ℚ) • B)) := by
    simp only [P₁, ← mul_smul_comm, Polynomial.smul_C]
  have hP₂_eq : P₂ = expTrunc4 (Polynomial.X * Polynomial.C ((1 / 2 : ℚ) • A)) := by
    simp only [P₂, ← mul_smul_comm, Polynomial.smul_C]
  obtain ⟨h10, h11, h12, h13, h14⟩ := coeff_expTrunc4_X_mul_C ((1 / 6 : ℚ) • B)
  rw [← hP₁_eq] at h10 h11 h12 h13 h14
  obtain ⟨h20, h21, h22, h23, h24⟩ := coeff_expTrunc4_X_mul_C ((1 / 2 : ℚ) • A)
  rw [← hP₂_eq] at h20 h21 h22 h23 h24
  obtain ⟨h30, h31, h32, h33, h34⟩ :
      P₃.coeff 0 = 1 ∧
        P₃.coeff 1 = (2 / 3 : ℚ) • B ∧
        P₃.coeff 2 = (2 / 9 : ℚ) • B ^ 2 ∧
        P₃.coeff 3 = (4 / 81 : ℚ) • B ^ 3 - (1 / 72 : ℚ) • C ∧
        P₃.coeff 4 = (2 / 243 : ℚ) • B ^ 4 - (1 / 216 : ℚ) • (B * C + C * B) :=
    coeff_expTrunc4_middle B C
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ :
      PRhs.coeff 0 = 1 ∧
        PRhs.coeff 1 = A + B ∧
        PRhs.coeff 2 = (1 / 2 : ℚ) • (A + B) ^ 2 ∧
        PRhs.coeff 3 = (1 / 6 : ℚ) • (A + B) ^ 3 ∧
        PRhs.coeff 4 = (1 / 24 : ℚ) • (A + B) ^ 4 :=
    coeff_expTrunc4_X_mul_C (A + B)
  have hqr : ∀ (a b : ℚ) (x : R),
      algebraMap ℚ R a * (algebraMap ℚ R b * x) = algebraMap ℚ R (a * b) * x :=
    fun a b x ↦ by rw [← mul_assoc, ← map_mul]
  have hqA : ∀ (a : ℚ) (y : R), A * (algebraMap ℚ R a * y) = algebraMap ℚ R a * (A * y) :=
    fun a y ↦ by rw [← mul_assoc, ← Algebra.commutes a A, mul_assoc]
  have hqB : ∀ (a : ℚ) (y : R), B * (algebraMap ℚ R a * y) = algebraMap ℚ R a * (B * y) :=
    fun a y ↦ by rw [← mul_assoc, ← Algebra.commutes a B, mul_assoc]
  have hp2 : ∀ x : R, x ^ 2 = x * x := pow_two
  have hp3 : ∀ x : R, x ^ 3 = x * (x * x) := pow_three
  have hp4 : ∀ x : R, x ^ 4 = x * (x * (x * x)) := fun x ↦ by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', hp3]
  have hsm : ∀ (a : ℚ) (x : R), algebraMap ℚ R a * x = a • x :=
    fun a x ↦ (Algebra.smul_def a x).symm
  have htwo : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
  suffices h : ∃ rem : Polynomial R, P₁ * P₂ * P₃ * P₂ * P₁ - PRhs = Polynomial.X ^ 5 * rem by
    obtain ⟨rem, hrem⟩ := h
    exact ⟨rem, eq_add_of_sub_eq' hrem⟩
  apply exists_X_pow_five_mul
  · simp [h10, h20, h30, hr0]
  all_goals
    simp only [Polynomial.coeff_sub, coeff_mul_four, coeff_mul_three, coeff_mul_two, coeff_mul_one,
      Polynomial.mul_coeff_zero, h10, h11, h12, h13, h14, h20, h21, h22, h23, h24, h30, h31, h32,
      h33, h34, hr1, hr2, hr3, hr4, C, iteratedCommutator_eq, htwo, Algebra.smul_def, hp2, hp3,
      hp4, mul_add, add_mul, sub_mul, mul_sub, mul_assoc, hqA, hqB, hqr]
    simp only [hsm]
    norm_num
    module

private lemma eval_mul_central {R : Type*} [Ring R] (p q : Polynomial R) {t : R}
    (ht : ∀ r : R, r * t = t * r) :
    (p * q).eval t = p.eval t * q.eval t := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [mul_add, Polynomial.eval_add, Polynomial.eval_add, ih₁, ih₂, mul_add]
  | monomial n a =>
    have hmon : Polynomial.monomial n a = Polynomial.C a * Polynomial.X ^ n := by
      rw [Polynomial.C_mul_X_pow_eq_monomial]
    rw [hmon, ← mul_assoc, Polynomial.eval_mul_X_pow,
      Polynomial.eval_mul_C_of_commute (ht a), Polynomial.eval_mul_X_pow, Polynomial.eval_C,
      mul_assoc]

private lemma eval_pow_central {R : Type*} [Ring R] (p : Polynomial R) (n : ℕ) {t : R}
    (ht : ∀ r : R, r * t = t * r) :
    (p ^ n).eval t = (p.eval t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, eval_mul_central _ _ ht, ih, pow_succ]

private lemma eval_expTrunc4_central {R : Type*} [Ring R] [Algebra ℚ R] (p : Polynomial R) {t : R}
    (ht : ∀ r : R, r * t = t * r) :
    (expTrunc4 p).eval t = expTrunc4 (p.eval t) := by
  simp only [expTrunc4_def, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_smul,
    eval_pow_central _ _ ht]

/-- Fourth-order accuracy of Chin's modified potential splitting method
(`\eqref{eq:ModifiedSplittingLinear}`): in any associative `ℚ`-algebra, there exists a single
step-size-independent remainder polynomial `rem : Polynomial R` such that for every `τ : ℚ`, the
degree-4 Taylor truncations of the five-stage splitting product match `expTrunc4 (τ • (A + B))` up
to `τ ^ 5 • rem.eval (algebraMap ℚ R τ)`. -/
theorem chin_fourth_order_truncation {R : Type*} [Ring R] [Algebra ℚ R] (A B : R) :
    ∃ rem : Polynomial R, ∀ τ : ℚ,
      chinLinearStep expTrunc4 A B τ =
        expTrunc4 (τ • (A + B)) + τ ^ 5 • rem.eval (algebraMap ℚ R τ) := by
  obtain ⟨rem, hpoly⟩ := chin_fourth_order_truncation_poly A B
  refine ⟨rem, fun τ ↦ ?_⟩
  have ht : ∀ r : R, r * algebraMap ℚ R τ = algebraMap ℚ R τ * r :=
    fun r ↦ (Algebra.commutes τ r).symm
  have heval := congrArg (Polynomial.eval (algebraMap ℚ R τ)) hpoly
  rw [chinLinearStep_def]
  simpa only [eval_mul_central _ _ ht, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_smul, eval_expTrunc4_central _ ht, eval_pow_central _ _ ht, Polynomial.eval_X,
    Polynomial.eval_C, ← map_pow, ← Algebra.smul_def] using heval

/-! ### Gâteaux derivative and nonlinear iterated commutators -/

/-- Directional Gâteaux derivative $H'(v) w = \lim_{\varepsilon \to 0} \frac{1}{\varepsilon}
(H(v + \varepsilon w) - H(v))$ (`\eqref{eq:Gateaux}`), formalized via `lineDeriv ℝ`. -/
noncomputable def gateauxDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E → F) (v w : E) : F :=
  lineDeriv ℝ H v w

/-- First nonlinear commutator $G_1(v) = F_2'(v) F_1(v) - F_1'(v) F_2(v)$
(`\eqref{eq:IteratedCommutator}`). -/
noncomputable def nonlinearCommutator₁ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : E → E) (v : E) : E :=
  gateauxDeriv F₂ v (F₁ v) - gateauxDeriv F₁ v (F₂ v)

/-- Second (iterated) nonlinear commutator $G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$
(`\eqref{eq:IteratedCommutator}`). -/
noncomputable def nonlinearCommutator₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : E → E) (v : E) : E :=
  gateauxDeriv F₂ v (nonlinearCommutator₁ F₁ F₂ v) -
    gateauxDeriv (nonlinearCommutator₁ F₁ F₂) v (F₂ v)

theorem gateauxDeriv_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (H : E → F) (v w : E) :
    gateauxDeriv H v w = lineDeriv ℝ H v w := by
  unfold gateauxDeriv
  rfl

theorem nonlinearCommutator₁_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : E → E) (v : E) :
    nonlinearCommutator₁ F₁ F₂ v = gateauxDeriv F₂ v (F₁ v) - gateauxDeriv F₁ v (F₂ v) := by
  unfold nonlinearCommutator₁
  rfl

theorem nonlinearCommutator₂_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F₁ F₂ : E → E) (v : E) :
    nonlinearCommutator₂ F₁ F₂ v =
      gateauxDeriv F₂ v (nonlinearCommutator₁ F₁ F₂ v) -
        gateauxDeriv (nonlinearCommutator₁ F₁ F₂) v (F₂ v) := by
  unfold nonlinearCommutator₂
  rfl

theorem gateauxDeriv_eq_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : E → F} {v : E}
    (hH : DifferentiableAt ℝ H v) (w : E) :
    gateauxDeriv H v w = fderiv ℝ H v w :=
  hH.lineDeriv_eq_fderiv

@[simp]
theorem gateauxDeriv_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (v w : E) :
    gateauxDeriv L v w = L w := by
  rw [gateauxDeriv_eq_fderiv L.differentiableAt, L.fderiv]

theorem nonlinearCommutator₁_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : E → E} {v : E} (hF₁ : DifferentiableAt ℝ F₁ v) (hF₂ : DifferentiableAt ℝ F₂ v) :
    nonlinearCommutator₁ F₁ F₂ v = fderiv ℝ F₂ v (F₁ v) - fderiv ℝ F₁ v (F₂ v) := by
  simp only [nonlinearCommutator₁_def, gateauxDeriv_eq_fderiv hF₂, gateauxDeriv_eq_fderiv hF₁]

/-- For continuous linear operators $A, B : E \to_L E$, the first nonlinear commutator reduces
to the linear operator commutator $[B, A] v = (B A - A B) v$. -/
theorem nonlinearCommutator₁_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (v : E) :
    nonlinearCommutator₁ A B v = ringCommutator B A v := by
  simp [nonlinearCommutator₁_def, ringCommutator_def]

/-- For continuous linear operators $A, B : E \to_L E$, the iterated nonlinear commutator reduces
to the double linear commutator $[B, [B, A]] v = (B^2 A - 2 B A B + A B^2) v$. -/
theorem nonlinearCommutator₂_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (v : E) :
    nonlinearCommutator₂ A B v = iteratedCommutator B A v := by
  have hG₁ : nonlinearCommutator₁ A B = ⇑(ringCommutator B A) := by
    ext x
    exact nonlinearCommutator₁_clm A B x
  rw [nonlinearCommutator₂_def, hG₁, gateauxDeriv_clm, gateauxDeriv_clm, iteratedCommutator_def]
  simp only [ringCommutator_def]
  rfl

private lemma differentiableAt_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → E} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (v w : E) :
    DifferentiableAt ℝ (fun x ↦ fderiv ℝ F x (G x)) v ∧
      fderiv ℝ (fun x ↦ fderiv ℝ F x (G x)) v w =
        fderiv ℝ (fderiv ℝ F) v w (G v) + fderiv ℝ F v (fderiv ℝ G v w) := by
  have hdF' : DifferentiableAt ℝ (fderiv ℝ F) v :=
    (hF.contDiffAt.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hdG : DifferentiableAt ℝ G v :=
    (hG.differentiable two_ne_zero) v
  let B : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
  have hB : DifferentiableAt ℝ
      (fun p : E × (E →L[ℝ] E) ↦ B p.1 p.2) (G v, fderiv ℝ F v) :=
    B.isBoundedBilinearMap.differentiableAt (G v, fderiv ℝ F v)
  change DifferentiableAt ℝ ((fun p : E × (E →L[ℝ] E) ↦ B p.1 p.2) ∘
      (fun x ↦ (G x, fderiv ℝ F x))) v ∧
    fderiv ℝ (fun y ↦ B (G y) (fderiv ℝ F y)) v w =
      fderiv ℝ (fderiv ℝ F) v w (G v) + fderiv ℝ F v (fderiv ℝ G v w)
  refine ⟨hB.comp v (hdG.prodMk hdF'), ?_⟩
  rw [B.fderiv_of_bilinear hdG hdF']
  dsimp only [B]
  simp only [add_apply]
  rfl

/-- Second-order Fréchet derivative formula for the iterated nonlinear commutator
(`\eqref{eq:G2Introduction}`):
$$G_2(v) = F_1''(v) F_2(v) F_2(v) + F_1'(v) F_2'(v) F_2(v) + F_2'(v) F_2'(v) F_1(v)
- F_2''(v) F_1(v) F_2(v) - 2 F_2'(v) F_1'(v) F_2(v),$$
using symmetry of the second Fréchet derivative $F_2''(v)$ for $C^2$ maps. -/
theorem nonlinearCommutator₂_eq_fderiv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F₁ F₂ : E → E} (hF₁ : ContDiff ℝ 2 F₁) (hF₂ : ContDiff ℝ 2 F₂) (v : E) :
    nonlinearCommutator₂ F₁ F₂ v =
      fderiv ℝ (fderiv ℝ F₁) v (F₂ v) (F₂ v) +
      fderiv ℝ F₁ v (fderiv ℝ F₂ v (F₂ v)) +
      fderiv ℝ F₂ v (fderiv ℝ F₂ v (F₁ v)) -
      fderiv ℝ (fderiv ℝ F₂) v (F₁ v) (F₂ v) -
      (2 : ℝ) • fderiv ℝ F₂ v (fderiv ℝ F₁ v (F₂ v)) := by
  have hd₁ : ∀ x, DifferentiableAt ℝ F₁ x := fun x ↦ (hF₁.differentiable two_ne_zero) x
  have hd₂ : ∀ x, DifferentiableAt ℝ F₂ x := fun x ↦ (hF₂.differentiable two_ne_zero) x
  have hG₁ : nonlinearCommutator₁ F₁ F₂ =
      (fun x ↦ fderiv ℝ F₂ x (F₁ x)) - (fun x ↦ fderiv ℝ F₁ x (F₂ x)) := by
    ext x
    exact nonlinearCommutator₁_eq_fderiv (hd₁ x) (hd₂ x)
  obtain ⟨hd21, hf21⟩ := differentiableAt_fderiv_apply hF₂ hF₁ v (F₂ v)
  obtain ⟨hd12, hf12⟩ := differentiableAt_fderiv_apply hF₁ hF₂ v (F₂ v)
  have hdG₁ : DifferentiableAt ℝ (nonlinearCommutator₁ F₁ F₂) v := by
    rw [hG₁]
    exact hd21.sub hd12
  have hsymm :
      fderiv ℝ (fderiv ℝ F₂) v (F₂ v) (F₁ v) = fderiv ℝ (fderiv ℝ F₂) v (F₁ v) (F₂ v) :=
    (hF₂.contDiffAt.isSymmSndFDerivAt (by simp)).eq (F₂ v) (F₁ v)
  simp only [nonlinearCommutator₂_def, gateauxDeriv_eq_fderiv (hd₂ v), gateauxDeriv_eq_fderiv hdG₁]
  rw [hG₁, Pi.sub_apply, map_sub, fderiv_sub hd21 hd12]
  simp only [sub_apply, hf21, hf12, hsymm]
  module

end Papers.arxiv_2310_08969
