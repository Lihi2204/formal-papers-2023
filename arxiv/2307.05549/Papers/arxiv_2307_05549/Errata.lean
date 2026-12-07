module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Sanju Mandal,
   "Characterization of solutions of refined Fermat-type functional equations in $ \mathbb{C}^n
   $", arXiv:2307.05549, https://arxiv.org/abs/2307.05549. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.BorelUnitSum
public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrderEntire
public import Papers.arxiv_2307_05549.Equations
public import TauCeti.Analysis.Complex.PartialDeriv

import Papers.arxiv_2307_05549.Lemmas
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples Documenting Boundary Conditions in `arXiv:2307.05549`

This module formalizes concrete finite-order transcendental entire solutions on genuine
$\mathbb{C}^n$ carriers satisfying every standing and local hypothesis of Theorems 3.1–3.4,
Remark 3.2, and Remark 3.5 of `arXiv:2307.05549v1`, demonstrating the exact boundary conditions
documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2307_05549.errata_theorem31_nonconst_P`: finite-order transcendental entire
  solution `f(z) = exp(z₀)` on $\mathbb{C}^1$ of equation (2.2) (`a = b = a₁ = 1`, `a₀ = 0`,
  `c = 1`) with non-constant `P(z) = z₀`, showing that the reduction of `P` to a constant in
  Theorem 3.1 and Remark 3.1(iv) applies only to Case (i) (`h₂ - h₁`
  non-constant) and not to Case (ii) (`h₂ - h₁` constant).
* `Papers.arxiv_2307_05549.errata_theorem31_a1_zero`: finite-order transcendental entire
  solution `f(z) = exp(z₀²)` on $\mathbb{C}^1$ of equation (2.2) with `a₁ = 0` and quadratic
  `g(z) = 2 z₀²`, showing `a₁ ≠ 0` is necessary in Theorem 3.1.
* `Papers.arxiv_2307_05549.errata_theorem32_nonconst_PQ`: finite-order transcendental entire
  solution `f(z) = exp(z₀ - 1)` on $\mathbb{C}^1$ of equation (2.3) (`a = b = 1`, `c = 1`)
  with non-constant `P(z) = z₀` and `Q(z) = 1 + e⁻² z₀²`, showing that `P` and `Q` need not
  reduce to constants in Case (ii) of Theorem 3.2.
* `Papers.arxiv_2307_05549.errata_theorem32_degenerate_pderiv`: finite-order transcendental
  entire solution `f(z₀, z₁) = exp(z₁²)` on $\mathbb{C}^2$ of equation (2.3) (`i = 0`,
  `c = (0, 1)`, `a = b = 1`, `P = Q = 1`, `g(z₀, z₁) = 2 z₁² + 4 z₁ + 2`) satisfying
  `∂_{z₀} f ≡ 0` and `g(z + c) - g(z) = 4 z₁ + 6` (non-constant), showing that Theorem 3.2(ii)
  implicitly assumes `∂_{z_i} f ≢ 0` when `n ≥ 2`.
* `Papers.arxiv_2307_05549.errata_remark35_case3`: finite-order transcendental entire solution
  `f(z) = exp(2 z₀) / (e² + 4)` on $\mathbb{C}^1$ of equation (3.1) (`a = 9`, `b = 1`, `sa = 3`,
  `sb = 1`, `γ₁ = γ₂ = 1`) with non-periodic `g(z) = 4 z₀`, refuting the printed sign/radical
  condition and denominator in Remark 3.5 Case 3 (`main.tex:571-578`) without zero `μ` or
  denominator degeneracies.
* `Papers.arxiv_2307_05549.errata_remark32_non_univariate`,
  `Papers.arxiv_2307_05549.errata_theorem31_non_univariate_shift_invariant`,
  `Papers.arxiv_2307_05549.errata_theorem33_non_univariate_shift_invariant`, and
  `Papers.arxiv_2307_05549.errata_theorem34_non_univariate_shift_invariant`: concrete
  counterexamples on $\mathbb{C}^3$ showing that `c`-shift-invariant polynomials in `n ≥ 3`
  variables need not be univariate polynomials `H(s)` in a single linear form `s`
  (`main.tex:367-371,392,463,630`).

## Source correspondence

In `main.tex` (`arXiv:2307.05549v1`):

* Theorem 3.1 & Remark 3.1(iv) (`main.tex:363-377,388`): `errata_theorem31_nonconst_P`,
  `errata_theorem31_a1_zero`, `errata_theorem31_non_univariate_shift_invariant`.
* Remark 3.2 (`main.tex:391-393`): `errata_remark32_non_univariate`.
* Theorem 3.2 (`main.tex:433-449`): `errata_theorem32_nonconst_PQ`,
  `errata_theorem32_degenerate_pderiv`.
* Remark 3.5 Case 3 (`main.tex:571-578`): `errata_remark35_case3`.
* Theorems 3.3 & 3.4 (`main.tex:462-486,629-653`):
  `errata_theorem33_non_univariate_shift_invariant`,
  `errata_theorem34_non_univariate_shift_invariant`.
-/

public section

namespace Papers.arxiv_2307_05549

open Complex MvPolynomial

private lemma norm_mvPolynomial_eval_le {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    ∃ C > 0, ∀ z : Fin n → ℂ, ‖eval z P‖ ≤ C * (1 + ‖z‖) ^ P.totalDegree := by
  refine ⟨(∑ d ∈ P.support, ‖P.coeff d‖) + 1, by positivity, fun z ↦ ?_⟩
  rw [eval_eq']
  calc ‖∑ d ∈ P.support, P.coeff d * ∏ i, z i ^ d i‖
      ≤ ∑ d ∈ P.support, ‖P.coeff d * ∏ i, z i ^ d i‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ P.support, ‖P.coeff d‖ * (1 + ‖z‖) ^ P.totalDegree := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [norm_mul, norm_prod]
        gcongr
        calc ∏ i : Fin n, ‖z i ^ d i‖
            = ∏ i : Fin n, ‖z i‖ ^ d i := by simp [norm_pow]
          _ ≤ ∏ i : Fin n, (1 + ‖z‖) ^ d i := by
              have hprod_le : ∀ s : Finset (Fin n),
                  ∏ i ∈ s, ‖z i‖ ^ d i ≤ ∏ i ∈ s, (1 + ‖z‖) ^ d i := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert a s ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul
                    (pow_le_pow_left₀ (norm_nonneg _)
                      ((norm_le_pi_norm z a).trans (le_add_of_nonneg_left zero_le_one)) _)
                    ih (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
                    (pow_nonneg (by linarith [norm_nonneg z]) _)
              exact hprod_le Finset.univ
          _ = (1 + ‖z‖) ^ (∑ i : Fin n, d i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ (1 + ‖z‖) ^ P.totalDegree := by
              refine pow_le_pow_right₀ (by linarith [norm_nonneg z]) ?_
              have hle := le_totalDegree hd
              simpa [Finsupp.sum_fintype] using hle
    _ = (∑ d ∈ P.support, ‖P.coeff d‖) * (1 + ‖z‖) ^ P.totalDegree := by
        rw [Finset.sum_mul]
    _ ≤ ((∑ d ∈ P.support, ‖P.coeff d‖) + 1) * (1 + ‖z‖) ^ P.totalDegree := by
        gcongr; linarith

private lemma not_poly_of_scaled_exp_pow_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) {c₀ : ℝ} (hc₀ : 0 < c₀) (m : ℕ) (hm : 1 ≤ m)
    (z : ℝ → Fin n → ℂ)
    (hz_norm : ∀ R : ℝ, 1 ≤ R → ‖z R‖ = R)
    (hz_val : ∀ R : ℝ, 1 ≤ R → ‖f (z R)‖ = c₀ * Real.exp (R ^ m)) :
    IsTranscendentalMvEntire f := by
  refine isTranscendentalMvEntire_def.mpr ⟨hf_diff, fun P hP ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := norm_mvPolynomial_eval_le P
  let d : ℕ := P.totalDegree
  let k : ℕ := d + 1
  let R : ℝ := max 1 ((C / c₀) * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_big : (C / c₀) * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hRm : R ≤ R ^ m := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ m := pow_le_pow_right₀ hR1 hm
  have hexp_ge : (R ^ k) / (k.factorial : ℝ) ≤ Real.exp (R ^ m) := by
    calc (R ^ k) / (k.factorial : ℝ) ≤ Real.exp R :=
          Real.sum_le_exp_of_nonneg hR_pos.le (k + 1) |>.trans'
            (Finset.single_le_sum (fun j _ ↦ div_nonneg (pow_nonneg hR_pos.le j)
              (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
      _ ≤ Real.exp (R ^ m) := Real.exp_le_exp.mpr hRm
  have hz_eq := congrArg norm (congrFun hP (z R))
  rw [hz_val R hR1] at hz_eq
  have h3 : c₀ * ((R ^ k) / (k.factorial : ℝ)) ≤ C * (2 : ℝ) ^ d * R ^ d := by
    calc c₀ * ((R ^ k) / (k.factorial : ℝ)) ≤ c₀ * Real.exp (R ^ m) :=
          mul_le_mul_of_nonneg_left hexp_ge hc₀.le
      _ = ‖eval (z R) P‖ := hz_eq
      _ ≤ C * (1 + ‖z R‖) ^ d := hbound _
      _ = C * (1 + R) ^ d := by rw [hz_norm R hR1]
      _ ≤ C * (2 * R) ^ d := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) d) hC.le
      _ = C * (2 : ℝ) ^ d * R ^ d := by rw [mul_pow]; ring
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h3' : (R ^ k) / (k.factorial : ℝ) ≤ (C / c₀) * (2 : ℝ) ^ d * R ^ d := by
    rw [show (C / c₀) * (2 : ℝ) ^ d * R ^ d = (C * (2 : ℝ) ^ d * R ^ d) / c₀ by ring,
      le_div_iff₀ hc₀]
    linarith [h3]
  have h4 : R ^ (d + 1) ≤ ((C / c₀) * (2 : ℝ) ^ d * (k.factorial : ℝ)) * R ^ d := by
    have hmul := (div_le_iff₀ hfac_pos).mp h3'
    dsimp [k] at hmul
    linarith
  rw [pow_succ'] at h4
  have h5 : R ≤ (C / c₀) * (2 : ℝ) ^ d * (k.factorial : ℝ) :=
    le_of_mul_le_mul_right h4 (pow_pos hR_pos d)
  linarith

private lemma isTranscendental_exp_coord0 :
    IsTranscendentalMvEntire (fun z : Fin 1 → ℂ ↦ exp (z 0)) := by
  refine not_poly_of_scaled_exp_pow_slice
    (Complex.differentiable_exp.comp (differentiable_apply 0)) one_pos 1 le_rfl
    (fun R _ ↦ (R : ℂ)) (fun R hR ↦ ?_) (fun R _ ↦ ?_)
  · have hR0 : 0 ≤ R := zero_le_one.trans hR
    rw [le_antisymm_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun _ ↦ by simp [abs_of_nonneg hR0], ?_⟩
    simp [abs_of_nonneg hR0]
  · simp [Complex.norm_exp]

private lemma isFiniteMvOrder_exp_coord0 :
    IsFiniteMvOrder (fun z : Fin 1 → ℂ ↦ exp (z 0)) := by
  have heq : (fun z : Fin 1 → ℂ ↦ exp (z 0)) = fun z ↦ exp (eval z (X 0)) := by
    ext z; simp
  rw [heq, isFiniteMvOrder_def]
  exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval (X 0)⟩

private lemma isTranscendental_exp_coord0_sub_one :
    IsTranscendentalMvEntire (fun z : Fin 1 → ℂ ↦ exp (z 0 - 1)) := by
  refine isTranscendentalMvEntire_def.mpr
    ⟨Complex.differentiable_exp.comp ((differentiable_apply 0).sub_const 1), fun P hP ↦ ?_⟩
  apply (isTranscendentalMvEntire_def.mp isTranscendental_exp_coord0).2 (C (exp 1) * P)
  ext z
  have hz := congrFun hP z
  rw [map_mul, eval_C, ← hz, ← exp_add]
  congr 1; ring

private lemma isFiniteMvOrder_exp_coord0_sub_one :
    IsFiniteMvOrder (fun z : Fin 1 → ℂ ↦ exp (z 0 - 1)) := by
  have heq : (fun z : Fin 1 → ℂ ↦ exp (z 0 - 1)) = fun z ↦ exp (eval z (X 0 - 1)) := by
    ext z; simp
  rw [heq, isFiniteMvOrder_def]
  exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval (X 0 - 1)⟩

/-- **Counterexample to Theorem 3.1 & Remark 3.1(iv).**
In `ℂ¹` (`n = 1`), with `c = ![1]`, `a = 1`, `b = 1`, `a₁ = 1`, `a₀ = 0`, `P(z) = z₀`,
`Q(z) = 1 + exp(2) * z₀^2`, and `g(z) = 2 * z₀`, the function `f(z) = exp(z₀)` is a finite-order
transcendental entire solution of `SatisfiesEq31 1 1 1 1 0 c P Q g f` with non-constant `P(z)`. -/
theorem errata_theorem31_nonconst_P :
    (let c : Fin 1 → ℂ := ![1]
    let P : MvPolynomial (Fin 1) ℂ := X 0
    let Q : MvPolynomial (Fin 1) ℂ := 1 + C (exp 2) * (X 0) ^ 2
    let g : MvPolynomial (Fin 1) ℂ := C 2 * X 0
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ exp (z 0)
    c ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ g ≠ 0 ∧
      (∀ p₀ : ℂ, P ≠ C p₀) ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq31 1 1 1 1 0 c P Q g f) := by
  intro c P Q g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hP_nonconst : ∀ p₀ : ℂ, P ≠ C p₀ := by
    intro p₀ h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval ![1]) h
    simp only [P, eval_X, eval_C, Matrix.cons_val_zero] at h0 h1
    rw [← h0] at h1
    exact zero_ne_one h1.symm
  have hP_ne : P ≠ 0 := by simpa using hP_nonconst 0
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hz := congrArg (eval 0) h0
    simp [Q] at hz
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![1]) h0
    simp [g] at hz
  refine ⟨hc, hP_ne, hQ_ne, hg_ne, hP_nonconst, isTranscendental_exp_coord0,
    isFiniteMvOrder_exp_coord0, ?_⟩
  rw [satisfiesEq31_def]
  intro z
  dsimp [f, P, Q, g, c]
  simp only [one_mul, zero_mul, add_zero, map_add, map_one,
    map_mul, map_pow, eval_C, eval_X]
  have hexp1 : (exp (z 0 + 1)) ^ 2 = exp 2 * exp (2 * z 0) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1; ring
  have hexp0 : (exp (z 0)) ^ 2 = exp (2 * z 0) := by
    rw [sq, ← exp_add, two_mul]
  rw [hexp0, hexp1]
  ring

/-- **Counterexample to Theorem 3.2 (Case ii non-constant `P, Q`).**
In `ℂ¹` (`n = 1`, `i = 0`), with `c = ![1]`, `a = 1`, `b = 1`, `P(z) = z₀`,
`Q(z) = 1 + exp(-2) * z₀^2`, and `g(z) = 2 * z₀`, the function `f(z) = exp(z₀ - 1)` is a
finite-order transcendental entire solution of `SatisfiesEq32 1 0 1 1 c P Q g f` in which both
`P(z)` and `Q(z)` are non-constant. -/
theorem errata_theorem32_nonconst_PQ :
    (let c : Fin 1 → ℂ := ![1]
    let P : MvPolynomial (Fin 1) ℂ := X 0
    let Q : MvPolynomial (Fin 1) ℂ := 1 + C (exp (-2)) * (X 0) ^ 2
    let g : MvPolynomial (Fin 1) ℂ := C 2 * X 0
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ exp (z 0 - 1)
    c ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ g ≠ 0 ∧
      (∀ p₀ : ℂ, P ≠ C p₀) ∧ (∀ q₀ : ℂ, Q ≠ C q₀) ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq32 1 0 1 1 c P Q g f) := by
  intro c P Q g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hP_nonconst : ∀ p₀ : ℂ, P ≠ C p₀ := by
    intro p₀ h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval ![1]) h
    simp only [P, eval_X, eval_C, Matrix.cons_val_zero] at h0 h1
    rw [← h0] at h1
    exact zero_ne_one h1.symm
  have hQ_nonconst : ∀ q₀ : ℂ, Q ≠ C q₀ := by
    intro q₀ h
    have h0 := congrArg (eval 0) h
    have h1 := congrArg (eval ![1]) h
    simp [Q] at h0 h1
    have hexp_ne : exp (-2 : ℂ) ≠ 0 := exp_ne_zero _
    apply hexp_ne
    linear_combination h1 - h0
  have hP_ne : P ≠ 0 := by simpa using hP_nonconst 0
  have hQ_ne : Q ≠ 0 := by simpa using hQ_nonconst 0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![1]) h0
    simp [g] at hz
  have hpd_f : ∀ z : Fin 1 → ℂ, TauCeti.partialDeriv 0 f z = exp (z 0 - 1) := by
    intro z
    have h1 : f = fun w : Fin 1 → ℂ ↦ eval w 1 * exp (eval w (X 0 - 1)) := by
      ext w; simp [f]
    rw [h1, TauCeti.partialDeriv_apply]
    have hd : HasFDerivAt (fun w : Fin 1 → ℂ ↦ exp (w 0 - 1))
        ((exp (z 0 - 1)) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0)) z := by
      have hcoord : HasFDerivAt (fun w : Fin 1 → ℂ ↦ w 0 - 1)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).hasFDerivAt.sub_const 1
      simpa using hcoord.cexp
    have hfderiv := hd.fderiv
    simp only [map_one, one_mul, map_sub, eval_X] at hfderiv ⊢
    rw [hfderiv]
    simp
  refine ⟨hc, hP_ne, hQ_ne, hg_ne, hP_nonconst, hQ_nonconst, isTranscendental_exp_coord0_sub_one,
    isFiniteMvOrder_exp_coord0_sub_one, ?_⟩
  rw [satisfiesEq32_def]
  intro z
  rw [hpd_f z]
  dsimp [f, P, Q, g, c]
  simp only [add_sub_cancel_right, one_mul, map_add, map_one,
    map_mul, map_pow, eval_C, eval_X]
  have hexp0 : (exp (z 0)) ^ 2 = exp (2 * z 0) := by
    rw [sq, ← exp_add, two_mul]
  have hexp_sub : (exp (z 0 - 1)) ^ 2 = exp (-2) * exp (2 * z 0) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1; ring
  rw [hexp0, hexp_sub]
  ring

/-- **Counterexample to Theorem 3.2 (degenerate `∂_{z_i} f ≡ 0`, `n ≥ 2`).**
In `ℂ²` (`n = 2`, `i = 0`), with `c = ![0, 1]`, `a = 1`, `b = 1`, `P = 1`, `Q = 1`, and
`g(z₀, z₁) = 2 z₁² + 4 z₁ + 2`, the function `f(z₀, z₁) = exp(z₁²)` is a finite-order
transcendental entire solution of `SatisfiesEq32 2 0 1 1 c P Q g f` with `∂_{z₀} f ≡ 0` and
`g(z + c) - g(z) = 4 z₁ + 6` non-constant, so `g` does not decompose as `2 (L₁ + H) + r₅` with `H`
`c`-periodic. -/
theorem errata_theorem32_degenerate_pderiv :
    (let c : Fin 2 → ℂ := ![0, 1]
    let g : MvPolynomial (Fin 2) ℂ := C 2 * (X 1) ^ 2 + C 4 * X 1 + C 2
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ exp ((z 1) ^ 2)
    c ≠ 0 ∧ g ≠ 0 ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      (∀ z : Fin 2 → ℂ, TauCeti.partialDeriv 0 f z = 0) ∧
      (∀ (ξ : Fin 2 → ℂ) (H : MvPolynomial (Fin 2) ℂ) (r₅ : ℂ),
        H.IsShiftInvariant c → g ≠ (2 : ℂ) • (linForm ξ + H) + C r₅) ∧
      SatisfiesEq32 2 0 1 1 c 1 1 g f) := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [c] at h1
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval 0) h0
    simp [g] at hz
  have htrans : IsTranscendentalMvEntire f := by
    refine not_poly_of_scaled_exp_pow_slice
      (Complex.differentiable_exp.comp ((differentiable_apply 1).pow 2)) one_pos 2 (by norm_num)
      (fun R ↦ ![0, (R : ℂ)]) (fun R hR ↦ ?_) (fun R _ ↦ ?_)
    · have hR0 : 0 ≤ R := zero_le_one.trans hR
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ by
        fin_cases j <;> simp [abs_of_nonneg hR0, hR0], ?_⟩
      simpa [abs_of_nonneg hR0] using norm_le_pi_norm (![0, (R : ℂ)] : Fin 2 → ℂ) 1
    · simp [f, Complex.norm_exp, ← Complex.ofReal_pow]
  have hfin : IsFiniteMvOrder f := by
    have heq : f = fun z ↦ exp (eval z ((X 1) ^ 2)) := by
      ext z; simp [f]
    rw [heq, isFiniteMvOrder_def]
    exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval ((X 1) ^ 2)⟩
  have hpd_zero : ∀ z : Fin 2 → ℂ, TauCeti.partialDeriv 0 f z = 0 := by
    intro z
    rw [TauCeti.partialDeriv_apply]
    have hd : HasFDerivAt f
        ((2 * z 1 * exp ((z 1) ^ 2)) •
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1)) z := by
      have hcoord : HasFDerivAt (fun w : Fin 2 → ℂ ↦ w 1)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) 1).hasFDerivAt
      convert (hcoord.pow 2).cexp using 1
      ext v; simp [smul_eq_mul]; ring
    rw [hd.fderiv]
    simp
  have hno_decomp : ∀ (ξ : Fin 2 → ℂ) (H : MvPolynomial (Fin 2) ℂ) (r₅ : ℂ),
      H.IsShiftInvariant c → g ≠ (2 : ℂ) • (linForm ξ + H) + C r₅ := by
    intro ξ H r₅ hH_inv hg_eq
    have hdiff_g : eval (![0, 1] + c) g - eval ![0, 1] g = 10 := by
      simp [g, c]; ring
    have hdiff_rhs : ∀ w : Fin 2 → ℂ,
        eval (w + c) ((2 : ℂ) • (linForm ξ + H) + C r₅) -
          eval w ((2 : ℂ) • (linForm ξ + H) + C r₅) = 2 * ξ 1 := by
      intro w
      have hHw : eval (w + c) H = eval w H := isShiftInvariant_iff_forall_eval.mp hH_inv w
      simp only [map_add, Algebra.smul_def, algebraMap_eq, map_mul, eval_linForm, eval_C,
        Fin.sum_univ_two, Pi.add_apply, hHw]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hdiff_0 : eval (0 + c) g - eval 0 g = 6 := by
      simp [g, c]; ring
    rw [hg_eq] at hdiff_g hdiff_0
    rw [hdiff_rhs] at hdiff_g hdiff_0
    norm_num [hdiff_0] at hdiff_g
  refine ⟨hc, hg_ne, htrans, hfin, hpd_zero, hno_decomp, ?_⟩
  rw [satisfiesEq32_def]
  intro z
  rw [hpd_zero z]
  dsimp [f, g, c]
  simp only [one_mul, map_one, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, map_add,
    map_mul, map_pow, eval_C, eval_X]
  rw [sq, ← exp_add]
  congr 1; ring

private lemma not_poly_of_exp_sq_slice {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (z : ℝ → Fin n → ℂ)
    (hz_norm : ∀ R : ℝ, 1 ≤ R → ‖z R‖ = R)
    (hz_val : ∀ R : ℝ, 1 ≤ R → ‖f (z R)‖ = Real.exp (R ^ 2)) :
    IsTranscendentalMvEntire f :=
  not_poly_of_scaled_exp_pow_slice hf_diff one_pos 2 (by norm_num) z hz_norm
    (fun R hR ↦ by simpa using hz_val R hR)

private lemma coeff_two_aeval_linSlice (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B a b : ℂ) :
    (MvPolynomial.aeval
      (![0, Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X] :
        Fin 3 → Polynomial ℂ)
      (linForm α + Polynomial.aeval (linForm d) H + C B)).coeff 2 =
      H.coeff 2 * (d 1 * a + d 2 * b) ^ 2 := by
  let v : Fin 3 → Polynomial ℂ :=
    ![0, Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X]
  let φ := MvPolynomial.aeval (R := ℂ) v
  have hlin_α : φ (linForm α) = Polynomial.C (α 1 * a + α 2 * b) * Polynomial.X := by
    simp [φ, linForm_def, Fin.sum_univ_three, v, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hlin_d : φ (linForm d) = Polynomial.C (d 1 * a + d 2 * b) * Polynomial.X := by
    simp [φ, linForm_def, Fin.sum_univ_three, v, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hC_B : φ (C B) = Polynomial.C B := by
    simp [φ]
  have hH_expand :
      Polynomial.aeval (linForm d) H =
        ∑ k ∈ H.support, MvPolynomial.C (H.coeff k) * (linForm d) ^ k := by
    conv_lhs => arg 2; rw [Polynomial.as_sum_support_C_mul_X_pow H]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
  have hH_phi :
      φ (Polynomial.aeval (linForm d) H) =
        ∑ k ∈ H.support,
          Polynomial.C (H.coeff k * (d 1 * a + d 2 * b) ^ k) * Polynomial.X ^ k := by
    rw [hH_expand, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [φ, map_mul, map_pow, MvPolynomial.aeval_C, ← Polynomial.C_eq_algebraMap]
    rw [hlin_d, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  have hc_α : (φ (linForm α)).coeff 2 = 0 := by
    rw [hlin_α, Polynomial.coeff_C_mul_X]; simp
  have hc_B : (φ (C B)).coeff 2 = 0 := by
    rw [hC_B, Polynomial.coeff_C]; simp
  have hsum_coeff : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ),
      (∑ k ∈ s, f k).coeff 2 = ∑ k ∈ s, (f k).coeff 2 := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, Polynomial.coeff_add, ih]
  rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add]
  change (φ (linForm α)).coeff 2 + (φ (Polynomial.aeval (linForm d) H)).coeff 2 +
      (φ (C B)).coeff 2 = H.coeff 2 * (d 1 * a + d 2 * b) ^ 2
  rw [hc_α, hc_B, zero_add, add_zero, hH_phi, hsum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h2 : (2 : ℕ) ∈ H.support
  · rw [Finset.sum_eq_single 2]
    · simp
    · intro k _ hk; simp [hk.symm]
    · intro habs; exact absurd h2 habs
  · have hH2 : H.coeff 2 = 0 := Polynomial.notMem_support_iff.mp h2
    rw [Finset.sum_eq_zero]
    · simp [hH2]
    · intro k hk
      have hk2 : k ≠ 2 := fun h ↦ h2 (h ▸ hk)
      simp [hk2.symm]

private lemma not_univariate_of_add_X1_sq_add_X2_sq {r₀ r r₁ : ℂ} (hr : r ≠ 0)
    (p : MvPolynomial (Fin 3) ℂ)
    (hp : p = C r₀ * X 0 + C r * (X 1) ^ 2 + C r * (X 2) ^ 2 + C r₁) :
    ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
      p ≠ linForm α + Polynomial.aeval (linForm d) H + C B := by
  intro α d H B heq
  let slice (a b : ℂ) :=
    MvPolynomial.aeval (R := ℂ)
      (![0, Polynomial.C a * Polynomial.X, Polynomial.C b * Polynomial.X] :
        Fin 3 → Polynomial ℂ)
  have hslice_p : ∀ a b : ℂ,
      (slice a b p).coeff 2 = r * (a ^ 2 + b ^ 2) := by
    intro a b
    have hslice_eq : slice a b p =
        Polynomial.C (r * (a ^ 2 + b ^ 2)) * Polynomial.X ^ 2 + Polynomial.C r₁ := by
      rw [hp]
      simp [slice, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_pow]
      ring
    rw [hslice_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
    simp
  have h10 := congrArg (fun q ↦ (slice 1 0 q).coeff 2) heq
  have h01 := congrArg (fun q ↦ (slice 0 1 q).coeff 2) heq
  have h11 := congrArg (fun q ↦ (slice 1 1 q).coeff 2) heq
  have h1n1 := congrArg (fun q ↦ (slice 1 (-1) q).coeff 2) heq
  rw [hslice_p 1 0, coeff_two_aeval_linSlice] at h10
  rw [hslice_p 0 1, coeff_two_aeval_linSlice] at h01
  rw [hslice_p 1 1, coeff_two_aeval_linSlice] at h11
  rw [hslice_p 1 (-1), coeff_two_aeval_linSlice] at h1n1
  have hd1 : H.coeff 2 * (d 1) ^ 2 = r := by linear_combination -h10
  have hd2 : H.coeff 2 * (d 2) ^ 2 = r := by linear_combination -h01
  have hprod0 : H.coeff 2 * d 1 * d 2 = 0 := by
    have h4 : 4 * (H.coeff 2 * d 1 * d 2) = 0 := by
      calc 4 * (H.coeff 2 * d 1 * d 2)
          = H.coeff 2 * (d 1 * 1 + d 2 * 1) ^ 2 -
              H.coeff 2 * (d 1 * 1 + d 2 * (-1)) ^ 2 := by ring
        _ = r * (1 ^ 2 + 1 ^ 2) - r * (1 ^ 2 + (-1) ^ 2) := by rw [← h11, ← h1n1]
        _ = 0 := by ring
    exact (mul_eq_zero.mp h4).resolve_left (by norm_num)
  have hr2 : r ^ 2 = 0 := by
    calc r ^ 2 = (H.coeff 2 * (d 1) ^ 2) * (H.coeff 2 * (d 2) ^ 2) := by rw [hd1, hd2]; ring
      _ = (H.coeff 2 * d 1 * d 2) ^ 2 := by ring
      _ = 0 := by rw [hprod0]; ring
  exact hr (sq_eq_zero_iff.mp hr2)

/-- **Counterexample to dropping `a₁ ≠ 0` in Theorem 3.1 (`main.tex:363-377`).**
In `ℂ¹` (`n = 1`), with `c = ![1]`, `a = 1`, `b = 1`, `a₁ = 0`, `a₀ = 0`, `P = 1`, `Q = 1`, and
`g(z) = 2 z₀²`, the function `f(z) = exp(z₀²)` is a finite-order transcendental entire solution
of `SatisfiesEq31 1 1 1 0 0 c 1 1 g f`, yet `g` is quadratic and cannot take the
linear-plus-shift-invariant form of Theorem 3.1(i)–(ii). -/
theorem errata_theorem31_a1_zero :
    (let c : Fin 1 → ℂ := ![1]
    let g : MvPolynomial (Fin 1) ℂ := C 2 * (X 0) ^ 2
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ exp ((z 0) ^ 2)
    c ≠ 0 ∧ g ≠ 0 ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq31 1 1 1 0 0 c 1 1 g f ∧
      ∀ (α : Fin 1 → ℂ) (H : MvPolynomial (Fin 1) ℂ) (B : ℂ),
        H.IsShiftInvariant c → g ≠ linForm α + H + C B) := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![1]) h0
    simp [g] at hz
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp ((differentiable_apply 0).pow 2)
  have htrans : IsTranscendentalMvEntire f := by
    refine not_poly_of_exp_sq_slice hf_diff (fun R ↦ ![(R : ℂ)]) (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    · have hR0 : 0 ≤ R := by linarith
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ by
        fin_cases j; simp [abs_of_nonneg hR0], ?_⟩
      simpa [abs_of_nonneg hR0] using norm_le_pi_norm (![(R : ℂ)] : Fin 1 → ℂ) 0
    · simp [f, Complex.norm_exp, ← Complex.ofReal_pow]
  have hfin : IsFiniteMvOrder f := by
    have heq : f = fun z ↦ exp (eval z ((X 0) ^ 2)) := by ext z; simp [f]
    rw [heq, isFiniteMvOrder_def]
    exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval ((X 0) ^ 2)⟩
  have heq31 : SatisfiesEq31 1 1 1 0 0 c 1 1 g f := by
    rw [satisfiesEq31_def]
    intro z
    dsimp [f, g]
    simp only [one_mul, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, map_one, map_mul, map_pow, eval_C, eval_X]
    rw [sq, ← exp_add]
    congr 1; ring
  have hno_lin : ∀ (α : Fin 1 → ℂ) (H : MvPolynomial (Fin 1) ℂ) (B : ℂ),
      H.IsShiftInvariant c → g ≠ linForm α + H + C B := by
    intro α H B hH hg_eq
    obtain ⟨h₀, rfl⟩ := isShiftInvariant_fin_one_eq_C hc hH
    have h0 := congrArg (eval ![0]) hg_eq
    have h1 := congrArg (eval ![1]) hg_eq
    have h2 := congrArg (eval ![2]) hg_eq
    simp only [g, linForm_def, Fin.sum_univ_one, map_add, map_mul, map_pow, eval_C, eval_X,
      Matrix.cons_val_zero] at h0 h1 h2
    exact absurd (by linear_combination h2 - 2 * h1 + h0 : (4 : ℂ) = 0) (by norm_num)
  exact ⟨hc, hg_ne, htrans, hfin, heq31, hno_lin⟩

/-- **Counterexample to Remark 3.5 Case 3 (`main.tex:571-578`).**
In `ℂ¹` (`n = 1`), with `c = ![1]`, `a = 9`, `b = 1`, `sa = 3`, `sb = 1`, `sgn₁ = sgn₂ = 1`,
`γ₁ = γ₂ = 1`, and `g(z) = 4 z₀` (non-constant and non-periodic),
`f(z) = exp(2 z₀) / (e² + 4)` is a finite-order transcendental entire solution of `SatisfiesEq36`
and `SatisfiesEq33`, yet:
1. None of the 8 sign choices of `± e^{L(c)/2} = ±(√a ± √(b(γ₁+γ₂))) ∓ 1` (`main.tex:577`) hold;
2. `f` does not admit the periodic-plus-constant-denominator form (`main.tex:573`) for any
   `c`-periodic `π` and any signs `sgn₁', sgn₂' ∈ {±1}` (with `μ ∈ {-4, 2}` both nonzero and
   denominators `3 + sgn₁' * 2 ∈ {5, 1}` both nonzero). -/
theorem errata_remark35_case3 :
    (let c : Fin 1 → ℂ := ![1]
    let g : MvPolynomial (Fin 1) ℂ := C 4 * X 0
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ (1 / ((Real.exp 2 : ℂ) + 4)) * exp (2 * z 0)
    c ≠ 0 ∧ g ≠ 0 ∧ (∀ z : Fin 1 → ℂ, eval (z + c) g ≠ eval z g) ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq36 1 3 1 1 1 1 1 c g f ∧
      SatisfiesEq33 1 9 1 3 1 1 c g f ∧
      (∀ ε₁ ε₂ ε₃ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ε₃ ^ 2 = 1 →
        ε₁ * Real.exp ((eval c g).re / 2) ≠
          ε₂ * (Real.sqrt 9 + ε₃ * Real.sqrt (1 * (1 + 1))) - ε₂ * 1) ∧
      (∀ (π : (Fin 1 → ℂ) → ℂ) (μ sgn₁' sgn₂' : ℂ),
        (∀ z : Fin 1 → ℂ, π (z + c) = π z) →
        sgn₁' ^ 2 = 1 → sgn₂' ^ 2 = 1 →
        μ = -(3 + sgn₁' * 1 * 1) / (sgn₁' * 1 * 1) →
        ¬ ∀ z : Fin 1 → ℂ,
          f z = exp (Complex.log μ * z 0) * π z +
            sgn₂' * exp (eval z g / 2) / (3 + sgn₁' * (1 + 1) * 1))) := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![1]) h0
    simp [g] at hz
  have hg_nonper : ∀ z : Fin 1 → ℂ, eval (z + c) g ≠ eval z g := by
    intro z h
    have hz0 : (z + c) 0 = z 0 + 1 := rfl
    simp only [g, map_mul, eval_C, eval_X, hz0] at h
    exact absurd (by linear_combination h : (4 : ℂ) = 0) (by norm_num)
  have hf_diff : Differentiable ℂ f :=
    (((differentiable_apply 0).const_mul 2).cexp).const_mul _
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he2_eq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
  have he2_gt6 : (6 : ℝ) < Real.exp 2 := by rw [he2_eq]; nlinarith
  have he24_ne : (Real.exp 2 : ℂ) + 4 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  have htrans : IsTranscendentalMvEntire f := by
    let c₀ : ℝ := 1 / (Real.exp 2 + 4)
    have hc₀_pos : 0 < c₀ := div_pos one_pos (by linarith)
    let f' : (Fin 1 → ℂ) → ℂ := fun z ↦ f (fun i ↦ z i / 2)
    have hf'_diff : Differentiable ℂ f' := by
      have hfeq : f' = fun z ↦ (1 / ((Real.exp 2 : ℂ) + 4)) * exp (z 0) := by
        ext z; dsimp [f', f]; ring_nf
      rw [hfeq]
      exact ((differentiable_apply (0 : Fin 1)).cexp).const_mul _
    have htrans' : IsTranscendentalMvEntire f' := by
      refine not_poly_of_scaled_exp_pow_slice hf'_diff hc₀_pos 1 le_rfl
        (fun R ↦ ![(R : ℂ)]) (fun R hR ↦ ?_) (fun R _ ↦ ?_)
      · have hR0 : 0 ≤ R := zero_le_one.trans hR
        rw [le_antisymm_iff]
        refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ by
          fin_cases j; simp [abs_of_nonneg hR0], ?_⟩
        simpa [abs_of_nonneg hR0] using norm_le_pi_norm (![(R : ℂ)] : Fin 1 → ℂ) 0
      · have hpos : 0 < Real.exp 2 + 4 := by linarith
        have h2div : (2 : ℂ) * ((R : ℂ) / 2) = (R : ℂ) := by ring
        dsimp [f', f, c₀]
        rw [h2div, norm_mul, norm_div, norm_one, Complex.norm_exp]
        have hden : ‖(Real.exp 2 : ℂ) + 4‖ = Real.exp 2 + 4 := by
          rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg hpos.le]
        rw [hden]
        simp [div_eq_mul_inv]
    refine isTranscendentalMvEntire_def.mpr ⟨hf_diff, fun P hP ↦ ?_⟩
    refine (isTranscendentalMvEntire_def.mp htrans').2
      (MvPolynomial.aeval (fun i ↦ C (2⁻¹ : ℂ) * X i) P) (funext fun z ↦ ?_)
    have hz_eq := congrFun hP (fun i ↦ z i / 2)
    have h2 : (fun i : Fin 1 ↦ z i / 2) = fun i ↦ (2⁻¹ : ℂ) * z i := by
      ext i; ring
    have hP_eval : ∀ Q : MvPolynomial (Fin 1) ℂ,
        eval z (MvPolynomial.aeval (fun i ↦ C (2⁻¹ : ℂ) * X i) Q) =
          eval (fun i ↦ (2⁻¹ : ℂ) * z i) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    dsimp [f']
    rw [hz_eq, h2, hP_eval P]
  have hfin : IsFiniteMvOrder f := by
    have heq : f = fun z ↦ (1 / ((Real.exp 2 : ℂ) + 4)) * exp (eval z (C 2 * X 0)) := by
      ext z; simp [f]
    rw [heq]
    refine (isFiniteMvOrder_const _).mul ?_
    rw [isFiniteMvOrder_def]
    exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval (C 2 * X 0)⟩
  have heq36 : SatisfiesEq36 1 3 1 1 1 1 1 c g f := by
    rw [satisfiesEq36_def]
    intro z
    have hc0 : c 0 = 1 := rfl
    dsimp [f, g]
    simp only [one_mul, map_mul, eval_C, eval_X, hc0]
    have h2 : (4 * z 0) / 2 = 2 * z 0 := by ring
    have hexp_shift : exp (2 * (z 0 + 1)) = (Real.exp 2 : ℂ) * exp (2 * z 0) := by
      have he2c : exp (2 : ℂ) = (Real.exp 2 : ℂ) := by
        rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_exp]
      rw [show 2 * (z 0 + 1) = 2 * z 0 + 2 by ring, exp_add, he2c, mul_comm]
    rw [h2, hexp_shift]
    field_simp [he24_ne]
    ring
  have heq33 : SatisfiesEq33 1 9 1 3 1 1 c g f := by
    simpa only [one_mul, mul_one] using heq36.toSatisfiesEq33
      (by norm_num : (3 : ℂ) ^ 2 = 9) (by norm_num : (1 : ℂ) ^ 2 = 1)
      (by norm_num : (1 : ℂ) ^ 2 = 1) (by norm_num : (1 : ℂ) ^ 2 = 1)
  have hcond_fails : ∀ ε₁ ε₂ ε₃ : ℝ, ε₁ ^ 2 = 1 → ε₂ ^ 2 = 1 → ε₃ ^ 2 = 1 →
      ε₁ * Real.exp ((eval c g).re / 2) ≠
        ε₂ * (Real.sqrt 9 + ε₃ * Real.sqrt (1 * (1 + 1))) - ε₂ * 1 := by
    intro ε₁ ε₂ ε₃ h1 h2 h3 heq_c
    have hce : (eval c g).re / 2 = 2 := by simp [g, c]; norm_num
    rw [hce] at heq_c
    have hs9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs2_lt2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hε₁ : ε₁ = 1 ∨ ε₁ = -1 := sq_eq_one_iff.mp h1
    have hε₂ : ε₂ = 1 ∨ ε₂ = -1 := sq_eq_one_iff.mp h2
    have hε₃ : ε₃ = 1 ∨ ε₃ = -1 := sq_eq_one_iff.mp h3
    simp only [hs9, one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at heq_c
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;>
      linarith
  have hform_fails : ∀ (π : (Fin 1 → ℂ) → ℂ) (μ sgn₁' sgn₂' : ℂ),
      (∀ z : Fin 1 → ℂ, π (z + c) = π z) →
      sgn₁' ^ 2 = 1 → sgn₂' ^ 2 = 1 →
      μ = -(3 + sgn₁' * 1 * 1) / (sgn₁' * 1 * 1) →
      ¬ ∀ z : Fin 1 → ℂ,
        f z = exp (Complex.log μ * z 0) * π z +
          sgn₂' * exp (eval z g / 2) / (3 + sgn₁' * (1 + 1) * 1) := by
    intro π μ sgn₁' sgn₂' hπ_per hs1 hs2 hμ hf_eq
    have hz0 := hf_eq 0
    have hzc := hf_eq c
    have hπc : π c = π 0 := by simpa using hπ_per 0
    have he2 : exp (2 : ℂ) = (Real.exp 2 : ℂ) := by
      rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_exp]
    have hf0 : f 0 = 1 / ((Real.exp 2 : ℂ) + 4) := by simp [f]
    have hfc : f c = (Real.exp 2 : ℂ) / ((Real.exp 2 : ℂ) + 4) := by
      have hc0 : c 0 = 1 := rfl
      dsimp [f]
      rw [hc0, mul_one, he2]
      ring
    have hg0 : eval 0 g / 2 = 0 := by simp [g]
    have hgc : eval c g / 2 = 2 := by simp [g, c]; norm_num
    have hpos : 0 ≤ Real.exp 2 + 4 := by linarith
    have hnorm_e24 : ‖(Real.exp 2 : ℂ) + 4‖ = Real.exp 2 + 4 := by
      rw [← Complex.ofReal_ofNat 4, ← Complex.ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg hpos]
    have hs2n : ‖sgn₂'‖ = 1 := by
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> simp
    rw [hf0, hg0, exp_zero, mul_one] at hz0
    rw [hfc, hπc, hgc, he2] at hzc
    simp only [Pi.zero_apply, mul_zero, exp_zero, one_mul] at hz0
    rcases sq_eq_one_iff.mp hs1 with rfl | rfl
    · have hμ4 : μ = -4 := by norm_num [hμ]
      have hexp_μ : exp (Complex.log μ * c 0) = -4 := by
        rw [hμ4]
        simp [c, Complex.exp_log (by norm_num : (-4 : ℂ) ≠ 0)]
      rw [hexp_μ] at hzc
      have hden5 : (3 : ℂ) + 1 * (1 + 1) * 1 = 5 := by norm_num
      rw [hden5] at hz0 hzc
      have hcomb : ((Real.exp 2 : ℂ) + 4) / ((Real.exp 2 : ℂ) + 4) =
          sgn₂' * ((Real.exp 2 : ℂ) + 4) / 5 := by
        calc ((Real.exp 2 : ℂ) + 4) / ((Real.exp 2 : ℂ) + 4)
            = (Real.exp 2 : ℂ) / ((Real.exp 2 : ℂ) + 4) +
                4 * (1 / ((Real.exp 2 : ℂ) + 4)) := by ring
          _ = (-4 * π 0 + sgn₂' * (Real.exp 2 : ℂ) / 5) + 4 * (π 0 + sgn₂' / 5) := by
              rw [hzc, hz0]
          _ = sgn₂' * ((Real.exp 2 : ℂ) + 4) / 5 := by ring
      rw [div_self he24_ne] at hcomb
      have hsgn2_eq : sgn₂' * ((Real.exp 2 : ℂ) + 4) = 5 := by
        linear_combination -5 * hcomb
      have hn := congrArg norm hsgn2_eq
      rw [norm_mul, hs2n, one_mul, hnorm_e24] at hn
      have h5n : ‖(5 : ℂ)‖ = 5 := by norm_num
      rw [h5n] at hn
      linarith
    · have hμ2 : μ = 2 := by norm_num [hμ]
      have hexp_μ : exp (Complex.log μ * c 0) = 2 := by
        rw [hμ2]
        simp [c, Complex.exp_log (by norm_num : (2 : ℂ) ≠ 0)]
      rw [hexp_μ] at hzc
      have hden1 : (3 : ℂ) + -1 * (1 + 1) * 1 = 1 := by norm_num
      simp only [hden1, div_one] at hz0 hzc
      have he2_ne : (Real.exp 2 : ℂ) - 2 ≠ 0 := by
        intro h
        have hre := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat, Complex.zero_re] at hre
        linarith
      have hdiff : ((Real.exp 2 : ℂ) - 2) / ((Real.exp 2 : ℂ) + 4) =
          sgn₂' * ((Real.exp 2 : ℂ) - 2) := by
        calc ((Real.exp 2 : ℂ) - 2) / ((Real.exp 2 : ℂ) + 4)
            = (Real.exp 2 : ℂ) / ((Real.exp 2 : ℂ) + 4) -
                2 * (1 / ((Real.exp 2 : ℂ) + 4)) := by ring
          _ = (2 * π 0 + sgn₂' * (Real.exp 2 : ℂ)) - 2 * (π 0 + sgn₂') := by
              rw [hzc, hz0]
          _ = sgn₂' * ((Real.exp 2 : ℂ) - 2) := by ring
      have hdiv : 1 / ((Real.exp 2 : ℂ) + 4) = sgn₂' := by
        apply mul_right_cancel₀ he2_ne
        calc (1 / ((Real.exp 2 : ℂ) + 4)) * ((Real.exp 2 : ℂ) - 2)
            = ((Real.exp 2 : ℂ) - 2) / ((Real.exp 2 : ℂ) + 4) := by ring
          _ = sgn₂' * ((Real.exp 2 : ℂ) - 2) := by rw [hdiff]
      have hsgn2_eq : sgn₂' * ((Real.exp 2 : ℂ) + 4) = 1 := by
        have hmul := congrArg (· * ((Real.exp 2 : ℂ) + 4)) hdiv
        rw [div_mul_cancel₀ 1 he24_ne] at hmul
        exact hmul.symm
      have hn := congrArg norm hsgn2_eq
      rw [norm_mul, hs2n, one_mul, hnorm_e24, norm_one] at hn
      linarith
  exact ⟨hc, hg_ne, hg_nonper, htrans, hfin, heq36, heq33, hcond_fails, hform_fails⟩

/-- **Counterexample to Remark 3.2 in `ℂ³` (`main.tex:391-393`).**
For `c = ![1, 0, 0]`, the polynomial `p(z) = z₀ + z₁² + z₂²` satisfies `p(z + c) - p(z) = 1`, yet
`p` cannot be written as `linForm α + H(s) + B` for any single linear form `s = linForm d` and
univariate polynomial `H`. -/
theorem errata_remark32_non_univariate :
    (let c : Fin 3 → ℂ := ![1, 0, 0]
    let p : MvPolynomial (Fin 3) ℂ := X 0 + (X 1) ^ 2 + (X 2) ^ 2
    c ≠ 0 ∧ (∀ z : Fin 3 → ℂ, eval (z + c) p - eval z p = 1) ∧
      ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
        p ≠ linForm α + Polynomial.aeval (linForm d) H + C B) := by
  intro c p
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hdiff : ∀ z : Fin 3 → ℂ, eval (z + c) p - eval z p = 1 := by
    intro z
    have h0 : c 0 = 1 := rfl
    have h1 : c 1 = 0 := rfl
    have h2 : c 2 = 0 := rfl
    simp only [p, map_add, map_pow, eval_X, Pi.add_apply, h0, h1, h2]
    ring
  have hnonuni : ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
      p ≠ linForm α + Polynomial.aeval (linForm d) H + C B :=
    not_univariate_of_add_X1_sq_add_X2_sq (r₀ := 1) (r := 1) (r₁ := 0) one_ne_zero p
      (by simp [p])
  exact ⟨hc, hdiff, hnonuni⟩

/-- **Counterexample to univariate `H(s)` in Theorems 3.3–3.4 for `n ≥ 3` (`main.tex:463,630`).**
In `ℂ³` with `c = ![1, 0, 0]`, `g(z) = 2πi z₀ + 2 z₁² + 2 z₂²` and
`f(z) = exp(πi z₀ + z₁² + z₂²)` satisfy `SatisfiesEq37 3 1 1 1 1 c g f` (and `SatisfiesEq33` with
`ω = 0`), with `f` transcendental entire of finite order, yet `g` does not decompose as
`linForm α + H(s) + B` for any single linear form `s = linForm d`. -/
theorem errata_theorem34_non_univariate_shift_invariant :
    (let c : Fin 3 → ℂ := ![1, 0, 0]
    let g : MvPolynomial (Fin 3) ℂ :=
      C (2 * Real.pi * I) * X 0 + C 2 * (X 1) ^ 2 + C 2 * (X 2) ^ 2
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦ exp (Real.pi * I * z 0 + (z 1) ^ 2 + (z 2) ^ 2)
    c ≠ 0 ∧ g ≠ 0 ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq37 3 1 1 1 1 c g f ∧
      SatisfiesEq33 3 1 1 0 1 1 c g f ∧
      ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
        g ≠ linForm α + Polynomial.aeval (linForm d) H + C B) := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![0, 1, 0]) h0
    simp [g] at hz
  have hf_diff : Differentiable ℂ f :=
    Complex.differentiable_exp.comp
      ((((differentiable_apply 0).const_mul _).add ((differentiable_apply 1).pow 2)).add
        ((differentiable_apply 2).pow 2))
  have htrans : IsTranscendentalMvEntire f := by
    refine not_poly_of_exp_sq_slice hf_diff (fun R ↦ ![0, (R : ℂ), 0])
      (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    · have hR0 : 0 ≤ R := by linarith
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ by
        fin_cases j <;> simp [abs_of_nonneg hR0, hR0], ?_⟩
      simpa [abs_of_nonneg hR0] using norm_le_pi_norm (![0, (R : ℂ), 0] : Fin 3 → ℂ) 1
    · simp [f, Complex.norm_exp, ← Complex.ofReal_pow]
  have hfin : IsFiniteMvOrder f := by
    let P₀ : MvPolynomial (Fin 3) ℂ := C (Real.pi * I) * X 0 + (X 1) ^ 2 + (X 2) ^ 2
    have heq : f = fun z ↦ exp (eval z P₀) := by ext z; simp [f, P₀]
    rw [heq, isFiniteMvOrder_def]
    exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval P₀⟩
  have heq37 : SatisfiesEq37 3 1 1 1 1 c g f := by
    rw [satisfiesEq37_def]
    intro z
    have hshift : f (z + c) = -f z := by
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = 0 := rfl
      have hc2 : c 2 = 0 := rfl
      dsimp [f]
      simp only [hc0, hc1, hc2, add_zero]
      have harg : Real.pi * I * (z 0 + 1) + z 1 ^ 2 + z 2 ^ 2 =
          (Real.pi * I * z 0 + z 1 ^ 2 + z 2 ^ 2) + Real.pi * I := by ring
      rw [harg, exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hshift]
    dsimp [f, g]
    simp only [one_mul, neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, map_add, map_mul, map_pow, eval_C, eval_X]
    rw [sq, ← exp_add]
    congr 1; ring
  have heq33 : SatisfiesEq33 3 1 1 0 1 1 c g f :=
    (satisfiesEq37_iff_satisfiesEq33_zero 3 1 1 1 1 c g f).mp heq37
  have hnonuni : ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
      g ≠ linForm α + Polynomial.aeval (linForm d) H + C B :=
    not_univariate_of_add_X1_sq_add_X2_sq
      (r₀ := 2 * Real.pi * I) (r := 2) (r₁ := 0) (by norm_num) g (by simp [g])
  exact ⟨hc, hg_ne, htrans, hfin, heq37, heq33, hnonuni⟩

/-- **Counterexample to univariate `H(s)` in Theorem 3.3 (`ω ≠ 0`, `ω ^ 2 ≠ a * b`) for `n ≥ 3`.**
In `ℂ³` with `c = ![1, 0, 0]`, `a = b = 1`, `ω = 1 / 2`, `γ₁ = γ₂ = 1`,
`g(z) = 2πi z₀ + 2 z₁² + 2 z₂²`, and `f(z) = exp(πi z₀ + z₁² + z₂²)` satisfy `ω ≠ 0`,
`ω ^ 2 ≠ 1 * 1`, and `SatisfiesEq33 3 1 1 ω 1 1 c g f`, with `f` transcendental entire of finite
order, yet `g` does not decompose as `linForm α + H(s) + B` for any single linear form
`s = linForm d`. -/
theorem errata_theorem33_non_univariate_shift_invariant :
    (let c : Fin 3 → ℂ := ![1, 0, 0]
    let ω : ℂ := 1 / 2
    let g : MvPolynomial (Fin 3) ℂ :=
      C (2 * Real.pi * I) * X 0 + C 2 * (X 1) ^ 2 + C 2 * (X 2) ^ 2
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦ exp (Real.pi * I * z 0 + (z 1) ^ 2 + (z 2) ^ 2)
    c ≠ 0 ∧ ω ≠ 0 ∧ ω ^ 2 ≠ 1 * 1 ∧ g ≠ 0 ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq33 3 1 1 ω 1 1 c g f ∧
      ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
        g ≠ linForm α + Polynomial.aeval (linForm d) H + C B) := by
  intro c ω g f
  obtain ⟨hc, hg_ne, htrans, hfin, _, _, hnonuni⟩ :=
    errata_theorem34_non_univariate_shift_invariant
  have hω0 : ω ≠ 0 := by norm_num [ω]
  have hωab : ω ^ 2 ≠ 1 * 1 := by norm_num [ω]
  have heq33 : SatisfiesEq33 3 1 1 ω 1 1 c g f := by
    rw [satisfiesEq33_def]
    intro z
    have hshift : f (z + c) = -f z := by
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = 0 := rfl
      have hc2 : c 2 = 0 := rfl
      dsimp [f]
      simp only [hc0, hc1, hc2, add_zero]
      have harg : Real.pi * I * (z 0 + 1) + z 1 ^ 2 + z 2 ^ 2 =
          (Real.pi * I * z 0 + z 1 ^ 2 + z 2 ^ 2) + Real.pi * I := by ring
      rw [harg, exp_add, Complex.exp_pi_mul_I]
      ring
    rw [hshift]
    dsimp [f, g]
    simp only [one_mul, neg_add_cancel, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, map_add, map_mul, map_pow, eval_C, eval_X]
    rw [sq, ← exp_add]
    congr 1; ring
  exact ⟨hc, hω0, hωab, hg_ne, htrans, hfin, heq33, hnonuni⟩

/-- **Counterexample to univariate `H(s)` in Theorem 3.1 for `n ≥ 3` (`main.tex:367-371`).**
In `ℂ³` with `c = ![1, 0, 0]`, `g(z) = 2 z₁² + 2 z₂²` (which is `c`-shift-invariant and nonzero)
and `f(z) = cos(π z₀ / 2) * exp(z₁² + z₂²)` satisfy `SatisfiesEq31 3 1 1 1 0 c 1 1 g f` with `f`
transcendental entire of finite order, yet `g` is not of the form `linForm α + H(s) + B` for any
single linear form `s = linForm d`. -/
theorem errata_theorem31_non_univariate_shift_invariant :
    (let c : Fin 3 → ℂ := ![1, 0, 0]
    let g : MvPolynomial (Fin 3) ℂ := C 2 * (X 1) ^ 2 + C 2 * (X 2) ^ 2
    let f : (Fin 3 → ℂ) → ℂ := fun z ↦ Complex.cos (Real.pi / 2 * z 0) * exp ((z 1) ^ 2 + (z 2) ^ 2)
    c ≠ 0 ∧ g ≠ 0 ∧ g.IsShiftInvariant c ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq31 3 1 1 1 0 c 1 1 g f ∧
      ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
        g ≠ linForm α + Polynomial.aeval (linForm d) H + C B) := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [c] at h0
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval ![0, 1, 0]) h0
    simp [g] at hz
  have hg_inv : g.IsShiftInvariant c := by
    rw [isShiftInvariant_iff_forall_eval]
    intro z
    have h1 : (z + c) 1 = z 1 := add_zero _
    have h2 : (z + c) 2 = z 2 := add_zero _
    simp only [g, map_add, map_mul, map_pow, eval_C, eval_X, h1, h2]
  have hf_diff : Differentiable ℂ f :=
    (Complex.differentiable_cos.comp ((differentiable_apply 0).const_mul _)).mul
      (Complex.differentiable_exp.comp
        (((differentiable_apply 1).pow 2).add ((differentiable_apply 2).pow 2)))
  have htrans : IsTranscendentalMvEntire f := by
    refine not_poly_of_exp_sq_slice hf_diff (fun R ↦ ![0, (R : ℂ), 0])
      (fun R hR ↦ ?_) (fun R hR ↦ ?_)
    · have hR0 : 0 ≤ R := by linarith
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR0).mpr fun j ↦ by
        fin_cases j <;> simp [abs_of_nonneg hR0, hR0], ?_⟩
      simpa [abs_of_nonneg hR0] using norm_le_pi_norm (![0, (R : ℂ), 0] : Fin 3 → ℂ) 1
    · simp [f, Complex.norm_exp, ← Complex.ofReal_pow]
  have hfin : IsFiniteMvOrder f := by
    let P₁ : MvPolynomial (Fin 3) ℂ := C (I * (Real.pi / 2)) * X 0
    let P₂ : MvPolynomial (Fin 3) ℂ := C (-I * (Real.pi / 2)) * X 0
    let P₃ : MvPolynomial (Fin 3) ℂ := (X 1) ^ 2 + (X 2) ^ 2
    have hexp_p : ∀ P : MvPolynomial (Fin 3) ℂ,
        IsFiniteMvOrder (fun z : Fin 3 → ℂ ↦ exp (eval z P)) := fun P ↦ by
      rw [isFiniteMvOrder_def]
      exact ⟨_, mvOrderLE_cexp_mvPolynomial_eval P⟩
    have hcos : (fun z : Fin 3 → ℂ ↦ Complex.cos (Real.pi / 2 * z 0)) =
        fun z ↦ ((1 / 2 : ℂ) * exp (eval z P₁) + (1 / 2 : ℂ) * exp (eval z P₂)) := by
      ext z
      rw [Complex.cos]
      simp only [P₁, P₂, map_mul, eval_C, eval_X]
      ring_nf
    have hcos_fin : IsFiniteMvOrder (fun z : Fin 3 → ℂ ↦ Complex.cos (Real.pi / 2 * z 0)) := by
      rw [hcos]
      exact ((isFiniteMvOrder_const _).mul (hexp_p P₁)).add
        ((isFiniteMvOrder_const _).mul (hexp_p P₂))
    have hexp_fin : IsFiniteMvOrder (fun z : Fin 3 → ℂ ↦ exp ((z 1) ^ 2 + (z 2) ^ 2)) := by
      have heq : (fun z : Fin 3 → ℂ ↦ exp ((z 1) ^ 2 + (z 2) ^ 2)) =
          fun z ↦ exp (eval z P₃) := by ext z; simp [P₃]
      rw [heq]
      exact hexp_p P₃
    exact hcos_fin.mul hexp_fin
  have heq31 : SatisfiesEq31 3 1 1 1 0 c 1 1 g f := by
    rw [satisfiesEq31_def]
    intro z
    have hshift : f (z + c) = -Complex.sin (Real.pi / 2 * z 0) * exp ((z 1) ^ 2 + (z 2) ^ 2) := by
      have hc0 : c 0 = 1 := rfl
      have hc1 : c 1 = 0 := rfl
      have hc2 : c 2 = 0 := rfl
      dsimp [f]
      simp only [hc0, hc1, hc2, add_zero]
      have harg : (Real.pi : ℂ) / 2 * (z 0 + 1) = (Real.pi / 2 * z 0) + Real.pi / 2 := by ring
      rw [harg, Complex.cos_add_pi_div_two]
    rw [hshift]
    dsimp [f, g]
    simp only [one_mul, zero_mul, add_zero, one_pow, map_one, map_add, map_mul, map_pow, eval_C,
      eval_X]
    have htrig : (Complex.cos (Real.pi / 2 * z 0)) ^ 2 +
        (-Complex.sin (Real.pi / 2 * z 0)) ^ 2 = 1 := by
      rw [neg_sq]
      exact Complex.cos_sq_add_sin_sq _
    calc (Complex.cos (Real.pi / 2 * z 0) * exp (z 1 ^ 2 + z 2 ^ 2)) ^ 2 +
          (-Complex.sin (Real.pi / 2 * z 0) * exp (z 1 ^ 2 + z 2 ^ 2)) ^ 2
        = (Complex.cos (Real.pi / 2 * z 0) ^ 2 + (-Complex.sin (Real.pi / 2 * z 0)) ^ 2) *
            exp (z 1 ^ 2 + z 2 ^ 2) ^ 2 := by ring
      _ = 1 * exp (2 * z 1 ^ 2 + 2 * z 2 ^ 2) := by
          rw [htrig, sq, ← exp_add]
          congr 2; ring
      _ = exp (2 * z 1 ^ 2 + 2 * z 2 ^ 2) := one_mul _
  have hnonuni : ∀ (α d : Fin 3 → ℂ) (H : Polynomial ℂ) (B : ℂ),
      g ≠ linForm α + Polynomial.aeval (linForm d) H + C B :=
    not_univariate_of_add_X1_sq_add_X2_sq
      (r₀ := 0) (r := 2) (r₁ := 0) (by norm_num) g (by simp [g])
  exact ⟨hc, hg_ne, hg_inv, htrans, hfin, heq31, hnonuni⟩

end Papers.arxiv_2307_05549
