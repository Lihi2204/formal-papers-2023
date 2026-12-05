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
public import Papers.arxiv_2307_05549.Lemmas
public import TauCeti.Analysis.Complex.PartialDeriv

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Explicit Counterexamples Documenting Boundary Conditions in `arXiv:2307.05549`

This module formalizes concrete finite-order transcendental entire solutions on genuine
$\mathbb{C}^n$ carriers satisfying every standing and local hypothesis of Theorems 3.1 and 3.2 of
`arXiv:2307.05549`, demonstrating the exact boundary conditions documented in
`README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2307_05549.errata_theorem31_nonconst_P`: finite-order transcendental entire
  solution `f(z) = exp(z₀)` on $\mathbb{C}^1$ of equation (2.2) (`a = b = a₁ = 1`, `a₀ = 0`,
  `c = 1`) with non-constant `P(z) = z₀`, showing that the reduction of `P` to a constant in
  Theorem 3.1 and Remark 3.1(iv) applies only to Case (i) (`h₂ - h₁`
  non-constant) and not to Case (ii) (`h₂ - h₁` constant).
* `Papers.arxiv_2307_05549.errata_theorem32_nonconst_PQ`: finite-order transcendental entire
  solution `f(z) = exp(z₀ - 1)` on $\mathbb{C}^1$ of equation (2.3) (`a = b = 1`, `c = 1`)
  with non-constant `P(z) = z₀` and `Q(z) = 1 + e⁻² z₀²`, showing that `P` and `Q` need not
  reduce to constants in Case (ii) of Theorem 3.2.
* `Papers.arxiv_2307_05549.errata_theorem32_degenerate_pderiv`: finite-order transcendental
  entire solution `f(z₀, z₁) = exp(z₁²)` on $\mathbb{C}^2$ of equation (2.3) (`i = 0`,
  `c = (0, 1)`, `a = b = 1`, `P = Q = 1`, `g(z₀, z₁) = 2 z₁² + 4 z₁ + 2`) satisfying
  `∂_{z₀} f ≡ 0` and `g(z + c) - g(z) = 4 z₁ + 6` (non-constant), showing that Theorem 3.2(ii)
  implicitly assumes `∂_{z_i} f ≢ 0` when `n ≥ 2`.

## Source correspondence

In `main.tex` (`arXiv:2307.05549`):

* Theorem 3.1 & Remark 3.1(iv): `errata_theorem31_nonconst_P`.
* Theorem 3.2: `errata_theorem32_nonconst_PQ`,
  `errata_theorem32_degenerate_pderiv`.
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

private lemma isTranscendental_exp_coord0 :
    IsTranscendentalMvEntire (fun z : Fin 1 → ℂ ↦ exp (z 0)) := by
  refine isTranscendentalMvEntire_def.mpr
    ⟨Complex.differentiable_exp.comp (differentiable_apply 0), fun P hP ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := norm_mvPolynomial_eval_le P
  let d : ℕ := P.totalDegree
  let k : ℕ := d + 1
  have hgrowth : ∀ r : ℝ, 1 ≤ r →
      (r ^ k) / (k.factorial : ℝ) ≤ C * (1 + r) ^ d := by
    intro r hr
    have hr0 : 0 ≤ r := zero_le_one.trans hr
    have hexp_ge : (r ^ k) / (k.factorial : ℝ) ≤ Real.exp r :=
      Real.sum_le_exp_of_nonneg hr0 (k + 1) |>.trans'
        (Finset.single_le_sum (fun m _ ↦ div_nonneg (pow_nonneg hr0 m)
          (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hz_eq := congrArg norm (congrFun hP (fun _ : Fin 1 ↦ (r : ℂ)))
    rw [Complex.norm_exp, Complex.ofReal_re] at hz_eq
    have hnorm_z : ‖(fun _ : Fin 1 ↦ (r : ℂ))‖ = r := by
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hr0).mpr fun _ ↦ by simp [abs_of_nonneg hr0], ?_⟩
      simp [abs_of_nonneg hr0]
    calc (r ^ k) / (k.factorial : ℝ) ≤ Real.exp r := hexp_ge
      _ = ‖eval (fun _ : Fin 1 ↦ (r : ℂ)) P‖ := hz_eq
      _ ≤ C * (1 + ‖(fun _ : Fin 1 ↦ (r : ℂ))‖) ^ d := hbound _
      _ = C * (1 + r) ^ d := by rw [hnorm_z]
  let R : ℝ := max 1 (C * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_big : C * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have h1 : (R ^ k) / (k.factorial : ℝ) ≤ C * (1 + R) ^ d := hgrowth R hR1
  have h1R : 1 + R ≤ 2 * R := by linarith
  have h2 : C * (1 + R) ^ d ≤ C * (2 * R) ^ d :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h1R d) hC.le
  have h3 : (R ^ k) / (k.factorial : ℝ) ≤ C * (2 : ℝ) ^ d * R ^ d := by
    rw [mul_pow] at h2
    linarith
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h4 : R ^ (d + 1) ≤ (C * (2 : ℝ) ^ d * (k.factorial : ℝ)) * R ^ d := by
    have hmul := (div_le_iff₀ hfac_pos).mp h3
    dsimp [k] at hmul
    linarith
  rw [pow_succ'] at h4
  have hRd_pos : 0 < R ^ d := pow_pos hR_pos d
  have h5 : R ≤ C * (2 : ℝ) ^ d * (k.factorial : ℝ) := le_of_mul_le_mul_right h4 hRd_pos
  linarith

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
    let c : Fin 1 → ℂ := ![1]
    let P : MvPolynomial (Fin 1) ℂ := X 0
    let Q : MvPolynomial (Fin 1) ℂ := 1 + C (exp 2) * (X 0) ^ 2
    let g : MvPolynomial (Fin 1) ℂ := C 2 * X 0
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ exp (z 0)
    c ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ g ≠ 0 ∧
      (∀ p₀ : ℂ, P ≠ C p₀) ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq31 1 1 1 1 0 c P Q g f := by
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
    let c : Fin 1 → ℂ := ![1]
    let P : MvPolynomial (Fin 1) ℂ := X 0
    let Q : MvPolynomial (Fin 1) ℂ := 1 + C (exp (-2)) * (X 0) ^ 2
    let g : MvPolynomial (Fin 1) ℂ := C 2 * X 0
    let f : (Fin 1 → ℂ) → ℂ := fun z ↦ exp (z 0 - 1)
    c ≠ 0 ∧ P ≠ 0 ∧ Q ≠ 0 ∧ g ≠ 0 ∧
      (∀ p₀ : ℂ, P ≠ C p₀) ∧ (∀ q₀ : ℂ, Q ≠ C q₀) ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      SatisfiesEq32 1 0 1 1 c P Q g f := by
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
    let c : Fin 2 → ℂ := ![0, 1]
    let g : MvPolynomial (Fin 2) ℂ := C 2 * (X 1) ^ 2 + C 4 * X 1 + C 2
    let f : (Fin 2 → ℂ) → ℂ := fun z ↦ exp ((z 1) ^ 2)
    c ≠ 0 ∧ g ≠ 0 ∧
      IsTranscendentalMvEntire f ∧ IsFiniteMvOrder f ∧
      (∀ z : Fin 2 → ℂ, TauCeti.partialDeriv 0 f z = 0) ∧
      (∀ (ξ : Fin 2 → ℂ) (H : MvPolynomial (Fin 2) ℂ) (r₅ : ℂ),
        H.IsShiftInvariant c → g ≠ (2 : ℂ) • (linForm ξ + H) + C r₅) ∧
      SatisfiesEq32 2 0 1 1 c 1 1 g f := by
  intro c g f
  have hc : c ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp [c] at h1
  have hg_ne : g ≠ 0 := by
    intro h0
    have hz := congrArg (eval 0) h0
    simp [g] at hz
  have htrans : IsTranscendentalMvEntire f := by
    refine isTranscendentalMvEntire_def.mpr
      ⟨Complex.differentiable_exp.comp ((differentiable_apply 1).pow 2), fun P hP ↦ ?_⟩
    obtain ⟨C, hC, hbound⟩ := norm_mvPolynomial_eval_le P
    let d : ℕ := P.totalDegree
    let k : ℕ := d + 1
    let R : ℝ := max 1 (C * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hR_big : C * (2 : ℝ) ^ d * (k.factorial : ℝ) + 1 ≤ R := le_max_right _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hR2 : R ≤ R ^ 2 := by nlinarith
    have hexp_ge : (R ^ k) / (k.factorial : ℝ) ≤ Real.exp (R ^ 2) := by
      calc (R ^ k) / (k.factorial : ℝ) ≤ Real.exp R :=
            Real.sum_le_exp_of_nonneg hR_pos.le (k + 1) |>.trans'
              (Finset.single_le_sum (fun m _ ↦ div_nonneg (pow_nonneg hR_pos.le m)
                (Nat.cast_nonneg _)) (Finset.mem_range.mpr (Nat.lt_succ_self k)))
        _ ≤ Real.exp (R ^ 2) := Real.exp_le_exp.mpr hR2
    have hz_eq := congrArg norm (congrFun hP ![0, (R : ℂ)])
    simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.norm_exp,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hz_eq
    have hnorm_z : ‖(![0, (R : ℂ)] : Fin 2 → ℂ)‖ = R := by
      rw [le_antisymm_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg hR_pos.le).mpr fun j ↦ by
        fin_cases j <;> simp [abs_of_nonneg hR_pos.le, hR_pos.le], ?_⟩
      simpa [abs_of_nonneg hR_pos.le] using norm_le_pi_norm (![0, (R : ℂ)] : Fin 2 → ℂ) 1
    have h3 : (R ^ k) / (k.factorial : ℝ) ≤ C * (2 : ℝ) ^ d * R ^ d := by
      calc (R ^ k) / (k.factorial : ℝ) ≤ Real.exp (R ^ 2) := hexp_ge
        _ = ‖eval ![0, (R : ℂ)] P‖ := hz_eq
        _ ≤ C * (1 + ‖(![0, (R : ℂ)] : Fin 2 → ℂ)‖) ^ d := hbound _
        _ = C * (1 + R) ^ d := by rw [hnorm_z]
        _ ≤ C * (2 * R) ^ d := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (by linarith) d) hC.le
        _ = C * (2 : ℝ) ^ d * R ^ d := by rw [mul_pow]; ring
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h4 : R ^ (d + 1) ≤ (C * (2 : ℝ) ^ d * (k.factorial : ℝ)) * R ^ d := by
      have hmul := (div_le_iff₀ hfac_pos).mp h3
      dsimp [k] at hmul
      linarith
    rw [pow_succ'] at h4
    have h5 : R ≤ C * (2 : ℝ) ^ d * (k.factorial : ℝ) :=
      le_of_mul_le_mul_right h4 (pow_pos hR_pos d)
    linarith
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

end Papers.arxiv_2307_05549
