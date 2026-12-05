module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Alireza Hosseini, Kamal
   Jamshidi, "An Alternative Approach to Inverse Z-Transform of Rational Functions",
   arXiv:2310.09808, https://arxiv.org/abs/2310.09808. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ZTransform
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_09808.Combinatorics

import PaperLib.Analysis.Complex.CauchyBinomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Inverse Z-Transforms of Rational Terms with Complex Conjugate Poles

This module formalizes Section 3.3, Appendix A, and Appendix B of Vaez--Hosseini--Jamshidi
(`arXiv:2310.09808v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_09808.paperF0`, `Papers.arxiv_2310_09808.paperF1`,
  `Papers.arxiv_2310_09808.paperG`: closed-form real inverse Z-transform sequences
  `\eqref{main_theorem}`, `\eqref{corollary}`, and `\eqref{building_blocks}`, together with their
  unfolding identities and initial vanishing properties `paperF0_eq_zero_of_lt`, `paperF0_zero`,
  and `paperF1_eq_zero_of_lt` (Remark `\ref{remark_2}`).
- `Papers.arxiv_2310_09808.complexQuadPoly`,
  `Papers.arxiv_2310_09808.complexQuadPoly_eval_eq_mul`,
  `Papers.arxiv_2310_09808.complexQuadInvSeq`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_complexQuadInvSeq`,
  `Papers.arxiv_2310_09808.complexQuadInvSeq_eq_zero_of_lt`: quadratic denominator factorization
  and the Appendix B causal-convolution representation proving Lemma `\ref{lemma}`.
- `Papers.arxiv_2310_09808.complexQuadInvSeq_eq_paperF0`: Appendix A residue inversion, Leibniz
  expansion, conjugate pairing, sum interchange, and combinatorial simplification.
- `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_paperF0`,
  `Papers.arxiv_2310_09808.eq_paperF0_of_hasUnilateralZTransformOn`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_paperF1`,
  `Papers.arxiv_2310_09808.eq_paperF1_of_hasUnilateralZTransformOn`,
  `Papers.arxiv_2310_09808.hasUnilateralZTransformOn_paperG`,
  `Papers.arxiv_2310_09808.eq_paperG_of_hasUnilateralZTransformOn`: Theorem `\ref{f0_theorem}`,
  Corollary `\ref{f1_theorem}`, and Corollary `\ref{general_cor}`.

## Source correspondence

Source: `main.tex` (`arXiv:2310.09808v1`):

- Theorem `\ref{f0_theorem}` (`\eqref{main_theorem}`, L242--253): `paperF0`, `paperF0_def`,
  `hasUnilateralZTransformOn_paperF0`, `eq_paperF0_of_hasUnilateralZTransformOn`.
- Corollary `\ref{f1_theorem}` (`\eqref{corollary}`, L259--288): `paperF1`, `paperF1_def`,
  `hasUnilateralZTransformOn_paperF1`, `eq_paperF1_of_hasUnilateralZTransformOn`.
- Corollary `\ref{general_cor}` (`\eqref{building_blocks}`, L291--298): `paperG`, `paperG_def`,
  `paperG_eq_paperF0`, `hasUnilateralZTransformOn_paperG`,
  `eq_paperG_of_hasUnilateralZTransformOn`.
- Remark `\ref{remark_2}` (L325--327): `paperF0_eq_zero_of_lt`, `paperF0_zero`,
  `paperF1_eq_zero_of_lt`.
- Lemma `\ref{lemma}` and Appendix B (L421--427, L657--669): `complexQuadPoly`,
  `complexQuadPoly_def`, `complexQuadPoly_eval`, `complexQuadPoly_eval_eq_mul`,
  `complexQuadInvSeq`, `complexQuadInvSeq_def`, `hasUnilateralZTransformOn_complexQuadInvSeq`,
  `complexQuadInvSeq_eq_zero_of_lt`.
- Appendix A (L428--654): `complexQuadInvSeq_eq_paperF0`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_09808

open scoped Nat Polynomial Finset
open Filter

/-! ### Closed-form sequences `f₀`, `f₁`, and `g` (Section 3.3 & Remark 2) -/

/-- Closed-form sequence $f_0[n]$ in `\eqref{main_theorem}` for the inverse Z-transform of
$(z^2 - 2az + (a^2 + b^2))^{-k}$ with $a \pm ib = r e^{\pm i\theta}$. -/
noncomputable def paperF0 (r θ : ℝ) (k n : ℕ) : ℝ :=
  2 * (-1 : ℝ) ^ (k - 1) * r ^ (n - 2 * k) / (2 * Real.sin θ) ^ (2 * k - 1) *
    ∑ j ∈ Finset.range k,
      (-1 : ℝ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℝ) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ) *
        Real.sin (((n : ℝ) - 2 * (j : ℝ) - 1) * θ)

/-- Unfolding identity for `paperF0`. -/
theorem paperF0_def (r θ : ℝ) (k n : ℕ) :
    paperF0 r θ k n =
      2 * (-1 : ℝ) ^ (k - 1) * r ^ (n - 2 * k) / (2 * Real.sin θ) ^ (2 * k - 1) *
        ∑ j ∈ Finset.range k,
          (-1 : ℝ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℝ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ) *
            Real.sin (((n : ℝ) - 2 * (j : ℝ) - 1) * θ) := rfl

/-- Closed-form sequence $f_1[n] = f_0[n + 1]$ in `\eqref{corollary}` for the inverse Z-transform
of $z (z^2 - 2az + (a^2 + b^2))^{-k}$. -/
noncomputable def paperF1 (r θ : ℝ) (k n : ℕ) : ℝ :=
  paperF0 r θ k (n + 1)

/-- Unfolding identity for `paperF1`. -/
theorem paperF1_def (r θ : ℝ) (k n : ℕ) :
    paperF1 r θ k n = paperF0 r θ k (n + 1) := rfl

/-- Closed-form building-block sequence $g[n] = A_1 f_1[n] + A_0 f_0[n]$ in
`\eqref{building_blocks}` for the inverse Z-transform of
$(A_1 z + A_0) (z^2 - 2az + (a^2 + b^2))^{-k}$. -/
noncomputable def paperG (A₁ A₀ r θ : ℝ) (k n : ℕ) : ℝ :=
  A₁ * paperF1 r θ k n + A₀ * paperF0 r θ k n

/-- Unfolding identity for `paperG`. -/
theorem paperG_def (A₁ A₀ r θ : ℝ) (k n : ℕ) :
    paperG A₁ A₀ r θ k n = A₁ * paperF1 r θ k n + A₀ * paperF0 r θ k n := rfl

/-- Expansion of `paperG` in terms of `paperF0` (`\eqref{building_blocks}`). -/
theorem paperG_eq_paperF0 (A₁ A₀ r θ : ℝ) (k n : ℕ) :
    paperG A₁ A₀ r θ k n = A₁ * paperF0 r θ k (n + 1) + A₀ * paperF0 r θ k n := rfl

/-- Remark `\ref{remark_2}` for $f_0$: for every $n < 2k$, $f_0[n] = 0$. -/
theorem paperF0_eq_zero_of_lt {r θ : ℝ} {k n : ℕ} (hn : n < 2 * k) :
    paperF0 r θ k n = 0 := by
  rw [paperF0_def]
  have hsum : ∑ j ∈ Finset.range k,
      (-1 : ℝ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℝ) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ) *
        Real.sin (((n : ℝ) - 2 * (j : ℝ) - 1) * θ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hprod : (paperChoose ((n : ℤ) - 1) j : ℝ) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ) = 0 := by
      exact_mod_cast paperChoose_prod_eq_zero_of_lt (j := j) hn
    calc
      (-1 : ℝ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℝ) *
          (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ) *
          Real.sin (((n : ℝ) - 2 * (j : ℝ) - 1) * θ)
        = (-1 : ℝ) ^ j * ((paperChoose ((n : ℤ) - 1) j : ℝ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℝ)) *
            Real.sin (((n : ℝ) - 2 * (j : ℝ) - 1) * θ) := by ring
      _ = 0 := by rw [hprod, mul_zero, zero_mul]
  rw [hsum, mul_zero]

/-- Initial condition $f_0[0] = 0$ for all $k \ge 1$ used in Corollary `\ref{f1_theorem}`. -/
theorem paperF0_zero {r θ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    paperF0 r θ k 0 = 0 :=
  paperF0_eq_zero_of_lt (by omega)

/-- Remark `\ref{remark_2}` for $f_1$: for every $n + 1 < 2k$, $f_1[n] = 0$. -/
theorem paperF1_eq_zero_of_lt {r θ : ℝ} {k n : ℕ} (hn : n + 1 < 2 * k) :
    paperF1 r θ k n = 0 :=
  paperF0_eq_zero_of_lt hn

/-! ### Quadratic factorization and Appendix B causal convolution -/

/-- Real-coefficient quadratic denominator polynomial $z^2 - 2az + (a^2 + b^2)$ in `ℂ[X]`. -/
noncomputable def complexQuadPoly (a b : ℝ) : ℂ[X] :=
  Polynomial.X ^ 2 - Polynomial.C (2 * (a : ℂ)) * Polynomial.X +
    Polynomial.C ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)

/-- Unfolding identity for `complexQuadPoly`. -/
theorem complexQuadPoly_def (a b : ℝ) :
    complexQuadPoly a b =
      Polynomial.X ^ 2 - Polynomial.C (2 * (a : ℂ)) * Polynomial.X +
        Polynomial.C ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := rfl

/-- Evaluation of `complexQuadPoly a b` at `z : ℂ`. -/
@[simp]
theorem complexQuadPoly_eval (a b : ℝ) (z : ℂ) :
    (complexQuadPoly a b).eval z =
      z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
  simp [complexQuadPoly_def]

/-- Factorization of $z^2 - 2az + (a^2 + b^2)$ into $(z - (a + ib))(z - (a - ib))$. -/
theorem complexQuadPoly_eval_eq_mul (a b : ℝ) (z : ℂ) :
    (complexQuadPoly a b).eval z =
      (z - ((a : ℂ) + (b : ℂ) * Complex.I)) * (z - ((a : ℂ) - (b : ℂ) * Complex.I)) := by
  rw [complexQuadPoly_eval]
  linear_combination (b : ℂ) ^ 2 * Complex.I_sq

private lemma quad_eq_mul_complex (a b : ℝ) (z : ℂ) :
    z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) =
      (z - ((a : ℂ) + (b : ℂ) * Complex.I)) * (z - ((a : ℂ) - (b : ℂ) * Complex.I)) := by
  simpa only [complexQuadPoly_eval] using complexQuadPoly_eval_eq_mul a b z

/-- Canonical inverse Z-transform sequence of $(z^2 - 2az + (a^2 + b^2))^{-k}$ obtained via
Appendix B causal convolution (`\eqref{663}`--`\eqref{666}`). -/
noncomputable def complexQuadInvSeq (a b : ℝ) (k : ℕ) : ℕ → ℂ :=
  Complex.causalConv
    (fun n : ℕ ↦
      if k ≤ n then (Nat.choose (n - 1) (k - 1) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ (n - k)
      else 0)
    (fun n : ℕ ↦
      if k ≤ n then (Nat.choose (n - 1) (k - 1) : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ (n - k)
      else 0)

/-- Unfolding identity for `complexQuadInvSeq`. -/
theorem complexQuadInvSeq_def (a b : ℝ) (k : ℕ) :
    complexQuadInvSeq a b k =
      Complex.causalConv
        (fun n : ℕ ↦
          if k ≤ n then
            (Nat.choose (n - 1) (k - 1) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ (n - k)
          else 0)
        (fun n : ℕ ↦
          if k ≤ n then
            (Nat.choose (n - 1) (k - 1) : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ (n - k)
          else 0) := rfl

private lemma norm_sub_mul_I_eq (a b : ℝ) :
    ‖(a : ℂ) - (b : ℂ) * Complex.I‖ = ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have hconj : starRingEnd ℂ ((a : ℂ) + (b : ℂ) * Complex.I) =
      (a : ℂ) - (b : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  rw [← hconj, Complex.norm_conj]

/-- Unilateral Z-transform of `complexQuadInvSeq a b k` on `‖a + ib‖ < ‖z‖` via causal
convolution (`\eqref{662}`--`\eqref{663}`). -/
theorem hasUnilateralZTransformOn_complexQuadInvSeq {k : ℕ} (hk : 1 ≤ k) (a b : ℝ) :
    Complex.HasUnilateralZTransformOn (complexQuadInvSeq a b k)
      (fun z : ℂ ↦ 1 / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k)
      ‖(a : ℂ) + (b : ℂ) * Complex.I‖ := by
  have h1 := Complex.hasUnilateralZTransformOn_inv_sub_pow hk ((a : ℂ) + (b : ℂ) * Complex.I)
  have h2 := Complex.hasUnilateralZTransformOn_inv_sub_pow hk ((a : ℂ) - (b : ℂ) * Complex.I)
  have hconv := h1.causalConv h2
  rw [norm_sub_mul_I_eq, max_self] at hconv
  refine hconv.congr fun z _ ↦ ?_
  rw [quad_eq_mul_complex, mul_pow, one_div, mul_inv, inv_pow, inv_pow]

/-- Appendix B finite-sum expansion `\eqref{665}` for `2 * k ≤ n`. -/
theorem complexQuadInvSeq_eq_sum_Icc {a b : ℝ} {k n : ℕ} (hn : 2 * k ≤ n) :
    complexQuadInvSeq a b k n =
      ∑ m ∈ Finset.Icc k (n - k),
        (Nat.choose (m - 1) (k - 1) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ (m - k) *
          ((Nat.choose (n - m - 1) (k - 1) : ℂ) *
            ((a : ℂ) - (b : ℂ) * Complex.I) ^ (n - m - k)) := by
  rw [complexQuadInvSeq_def, Complex.causalConv_def]
  have hsub : Finset.Icc k (n - k) ⊆ Finset.range (n + 1) := by
    intro m hm
    have hm_le : m ≤ n - k := (Finset.mem_Icc.mp hm).2
    exact Finset.mem_range.mpr (by omega)
  symm
  have hcongr :
      ∑ m ∈ Finset.Icc k (n - k),
        (Nat.choose (m - 1) (k - 1) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ (m - k) *
          ((Nat.choose (n - m - 1) (k - 1) : ℂ) *
            ((a : ℂ) - (b : ℂ) * Complex.I) ^ (n - m - k)) =
      ∑ m ∈ Finset.Icc k (n - k),
        (if k ≤ m then
          (Nat.choose (m - 1) (k - 1) : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ^ (m - k)
        else 0) *
        (if k ≤ n - m then
          (Nat.choose (n - m - 1) (k - 1) : ℂ) * ((a : ℂ) - (b : ℂ) * Complex.I) ^ (n - m - k)
        else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases Finset.mem_Icc.mp hm with ⟨hkm, hm_le⟩
    rw [ite_eq_left hkm, ite_eq_left (by omega : k ≤ n - m)]
  rw [hcongr]
  refine Finset.sum_subset hsub fun m hm hnot ↦ ?_
  have hmn : m < n + 1 := Finset.mem_range.mp hm
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnot
  rcases hnot with hlt1 | hlt2
  · rw [ite_eq_right (Nat.not_le.mpr hlt1), zero_mul]
  · rw [ite_eq_right (by omega : ¬ k ≤ n - m), mul_zero]

/-- **Lemma `\ref{lemma}` (Appendix B proof, `\eqref{668}`)**: for every $k \ge 1$ and $n < 2k$,
the inverse Z-transform sequence vanishes: `complexQuadInvSeq a b k n = 0`. -/
theorem complexQuadInvSeq_eq_zero_of_lt {a b : ℝ} {k n : ℕ} (hn : n < 2 * k) :
    complexQuadInvSeq a b k n = 0 := by
  rw [complexQuadInvSeq_def, Complex.causalConv_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hkm : k ≤ m
  · rw [ite_eq_right (by omega : ¬ k ≤ n - m), mul_zero]
  · rw [ite_eq_right hkm, zero_mul]

/-! ### Appendix A residue evaluation and Leibniz expansion -/

private lemma add_mul_I_eq_polar {a b r θ : ℝ} (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    (a : ℂ) + (b : ℂ) * Complex.I = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [ha, hb, Complex.exp_mul_I]
  push_cast
  ring

private lemma sub_mul_I_eq_polar {a b r θ : ℝ} (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    (a : ℂ) - (b : ℂ) * Complex.I = (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [ha, hb, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private lemma norm_polar_eq {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma polar_sub_conj_polar (r θ : ℝ) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) -
      (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) =
      2 * (r : ℂ) * Complex.I * Complex.sin (θ : ℂ) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

private lemma polar_sub_div_eq (r θ : ℝ) (hr : r ≠ 0) :
    ((r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) -
        (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) /
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-2 * (θ : ℂ) * Complex.I) - 1 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  rw [sub_div, mul_div_mul_left _ _ hrC, div_self (mul_ne_zero hrC hexp),
    ← Complex.exp_sub]
  congr 2
  ring

private lemma iteratedDeriv_comp_sub_const (f : ℂ → ℂ) (m : ℕ) (ξ : ℂ) :
    iteratedDeriv m (fun u : ℂ ↦ f (u - ξ)) = fun u : ℂ ↦ iteratedDeriv m f (u - ξ) := by
  induction m generalizing f with
  | zero => ext u; simp
  | succ m ih =>
    ext u
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ih f]
    simpa using (deriv_comp_sub_const (iteratedDeriv m f) ξ u)

private lemma inv_factorial_mul_iteratedDeriv_sub_inv_pow
    (q k : ℕ) (hk : 1 ≤ k) {ξ η : ℂ} (hξη : ξ ≠ η) :
    (q ! : ℂ)⁻¹ * iteratedDeriv q (fun u : ℂ ↦ (u - η)⁻¹ ^ k) ξ =
      (Nat.choose (q + k - 1) q : ℂ) * (-1 : ℂ) ^ q * (ξ - η)⁻¹ ^ (q + k) := by
  have hsub_ne : ξ - η ≠ 0 := sub_ne_zero.mpr hξη
  let y : ℂ := -(ξ - η)⁻¹
  have hfun : (fun u : ℂ ↦ (u - η)⁻¹ ^ k) =
      fun u : ℂ ↦ (ξ - η)⁻¹ ^ k * (1 - (u - ξ) * y)⁻¹ ^ ((k - 1) + 1) := by
    ext u
    have hid : u - η = (ξ - η) * (1 - (u - ξ) * y) := by
      dsimp only [y]
      calc
        u - η = (ξ - η) + (u - ξ) * ((ξ - η) * (ξ - η)⁻¹) := by
          rw [mul_inv_cancel₀ hsub_ne, mul_one]
          ring
        _ = (ξ - η) * (1 - (u - ξ) * -(ξ - η)⁻¹) := by ring
    rw [Nat.sub_add_cancel hk, hid, mul_inv, mul_pow]
  rw [hfun, iteratedDeriv_const_mul_field,
    congrFun (iteratedDeriv_comp_sub_const (fun v : ℂ ↦ (1 - v * y)⁻¹ ^ ((k - 1) + 1)) q ξ) ξ,
    sub_self]
  have hcb := Complex.inv_factorial_mul_iteratedDeriv_inv_one_sub_mul_pow q (k - 1)
    (x := 0) (y := y) (by simp)
  simp only [zero_mul, sub_zero, inv_one, one_pow, mul_one] at hcb
  have hq1 : q + (k - 1) = q + k - 1 := by omega
  rw [hq1] at hcb
  calc
    (q ! : ℂ)⁻¹ * ((ξ - η)⁻¹ ^ k *
        iteratedDeriv q (fun v : ℂ ↦ (1 - v * y)⁻¹ ^ ((k - 1) + 1)) 0)
      = (ξ - η)⁻¹ ^ k *
          ((q ! : ℂ)⁻¹ * iteratedDeriv q (fun v : ℂ ↦ (1 - v * y)⁻¹ ^ ((k - 1) + 1)) 0) := by
        ring
    _ = (ξ - η)⁻¹ ^ k * ((Nat.choose (q + k - 1) q : ℂ) * y ^ q) := by rw [hcb]
    _ = (Nat.choose (q + k - 1) q : ℂ) * (-1 : ℂ) ^ q * (ξ - η)⁻¹ ^ (q + k) := by
        dsimp only [y]
        rw [neg_eq_neg_one_mul, mul_pow, pow_add]
        ring

private lemma choose_mul_factorial_eq_div {k t : ℕ} (ht : t < k) :
    (Nat.choose (2 * k - 2 - t) (k - 1 - t) : ℂ) =
      ((k - 1)! : ℂ)⁻¹ * (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) := by
  have hdvd : (k - 1 - t)! ∣ (2 * k - 2 - t)! := Nat.factorial_dvd_factorial (by omega)
  have hnat : Nat.choose (2 * k - 2 - t) (k - 1 - t) * (k - 1)! =
      (2 * k - 2 - t)! / (k - 1 - t)! := by
    apply Nat.mul_right_cancel (Nat.factorial_pos (k - 1 - t))
    rw [Nat.div_mul_cancel hdvd]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 - t ≤ 2 * k - 2 - t)
    rw [show 2 * k - 2 - t - (k - 1 - t) = k - 1 by omega] at hch
    linarith
  have hcast : (Nat.choose (2 * k - 2 - t) (k - 1 - t) : ℂ) * ((k - 1)! : ℂ) =
      (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have hkne : ((k - 1)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hcast]
  field_simp [hkne]

private lemma general_pole_leibniz {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {ξ η : ℂ} (hξ : ξ ≠ 0) (hξη : ξ ≠ η) :
    ((k - 1)! : ℂ)⁻¹ * iteratedDeriv (k - 1) (fun z : ℂ ↦ z ^ (n - 1) / (z - η) ^ k) ξ =
      ξ ^ (n - 1) * (-1 : ℂ) ^ (k - 1) * (ξ - η)⁻¹ ^ (2 * k - 1) * ((k - 1)! : ℂ)⁻¹ *
        ∑ t ∈ Finset.range k,
          (paperChoose ((n : ℤ) - 1) t : ℂ) *
            (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) * ((η - ξ) / ξ) ^ t := by
  have hsub_ne : ξ - η ≠ 0 := sub_ne_zero.mpr hξη
  have hfun : (fun z : ℂ ↦ z ^ (n - 1) / (z - η) ^ k) =
      (fun z : ℂ ↦ z ^ (n - 1)) * (fun z : ℂ ↦ (z - η)⁻¹ ^ k) := by
    ext z
    rw [Pi.mul_apply, div_eq_mul_inv, inv_pow]
  have hcd1 : ContDiffAt ℂ (k - 1) (fun z : ℂ ↦ z ^ (n - 1)) ξ := contDiffAt_id.pow (n - 1)
  have hcd2 : ContDiffAt ℂ (k - 1) (fun z : ℂ ↦ (z - η)⁻¹ ^ k) ξ :=
    ((contDiffAt_id.sub contDiffAt_const).inv hsub_ne).pow k
  rw [hfun, iteratedDeriv_mul hcd1 hcd2, Nat.sub_add_cancel hk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htk : t < k := Finset.mem_range.mp ht
  have htk1 : t ≤ k - 1 := by omega
  have h1 : iteratedDeriv t (fun z : ℂ ↦ z ^ (n - 1)) ξ =
      (t ! : ℂ) * (Nat.choose (n - 1) t : ℂ) * ξ ^ (n - 1 - t) := by
    have hzpow := Complex.inv_factorial_mul_iteratedDeriv_zpow ((n - 1 : ℕ) : ℤ) t hξ
    have htne : (t ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    have hpow_eq : (fun z : ℂ ↦ z ^ ((n - 1 : ℕ) : ℤ)) = fun z : ℂ ↦ z ^ (n - 1) := by
      ext z; rw [zpow_natCast]
    rw [hpow_eq, Ring.choose_natCast, Int.cast_natCast,
      show ((n - 1 : ℕ) : ℤ) - (t : ℤ) = ((n - 1 - t : ℕ) : ℤ) by omega, zpow_natCast] at hzpow
    calc
      iteratedDeriv t (fun z : ℂ ↦ z ^ (n - 1)) ξ
        = (t ! : ℂ) * ((t ! : ℂ)⁻¹ * iteratedDeriv t (fun z : ℂ ↦ z ^ (n - 1)) ξ) := by
          rw [← mul_assoc, mul_inv_cancel₀ htne, one_mul]
      _ = (t ! : ℂ) * ((Nat.choose (n - 1) t : ℂ) * ξ ^ (n - 1 - t)) := by rw [hzpow]
      _ = (t ! : ℂ) * (Nat.choose (n - 1) t : ℂ) * ξ ^ (n - 1 - t) := by ring
  have h2 : iteratedDeriv (k - 1 - t) (fun z : ℂ ↦ (z - η)⁻¹ ^ k) ξ =
      ((k - 1 - t)! : ℂ) * (Nat.choose (2 * k - 2 - t) (k - 1 - t) : ℂ) *
        (-1 : ℂ) ^ (k - 1 - t) * (ξ - η)⁻¹ ^ (2 * k - 1 - t) := by
    have hinv := inv_factorial_mul_iteratedDeriv_sub_inv_pow (k - 1 - t) k hk hξη
    have hqne : ((k - 1 - t)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show k - 1 - t + k - 1 = 2 * k - 2 - t by omega,
      show k - 1 - t + k = 2 * k - 1 - t by omega] at hinv
    calc
      iteratedDeriv (k - 1 - t) (fun z : ℂ ↦ (z - η)⁻¹ ^ k) ξ
        = ((k - 1 - t)! : ℂ) *
            (((k - 1 - t)! : ℂ)⁻¹ * iteratedDeriv (k - 1 - t) (fun z : ℂ ↦ (z - η)⁻¹ ^ k) ξ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hqne, one_mul]
      _ = ((k - 1 - t)! : ℂ) *
            ((Nat.choose (2 * k - 2 - t) (k - 1 - t) : ℂ) *
              (-1 : ℂ) ^ (k - 1 - t) * (ξ - η)⁻¹ ^ (2 * k - 1 - t)) := by rw [hinv]
      _ = ((k - 1 - t)! : ℂ) * (Nat.choose (2 * k - 2 - t) (k - 1 - t) : ℂ) *
            (-1 : ℂ) ^ (k - 1 - t) * (ξ - η)⁻¹ ^ (2 * k - 1 - t) := by ring
  have hcm : ((k - 1)! : ℂ)⁻¹ *
      ((Nat.choose (k - 1) t : ℂ) * (t ! : ℂ) * ((k - 1 - t)! : ℂ)) = 1 := by
    have hnat : (Nat.choose (k - 1) t : ℂ) * (t ! : ℂ) * ((k - 1 - t)! : ℂ) = ((k - 1)! : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial htk1
    rw [hnat, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  have hξ_pow : ξ ^ (n - 1 - t) = ξ ^ (n - 1) * (ξ⁻¹) ^ t := by
    have hadd : (n - 1 - t) + t = n - 1 := by omega
    calc
      ξ ^ (n - 1 - t) = ξ ^ (n - 1 - t) * (ξ ^ t * (ξ⁻¹) ^ t) := by
        rw [← mul_pow, mul_inv_cancel₀ hξ, one_pow, mul_one]
      _ = (ξ ^ (n - 1 - t) * ξ ^ t) * (ξ⁻¹) ^ t := by ring
      _ = ξ ^ (n - 1) * (ξ⁻¹) ^ t := by rw [← pow_add, hadd]
  have hneg_pow : (-1 : ℂ) ^ (k - 1 - t) = (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ t := by
    have hadd : (k - 1 - t) + t = k - 1 := by omega
    calc
      (-1 : ℂ) ^ (k - 1 - t) = (-1 : ℂ) ^ (k - 1 - t) * ((-1 : ℂ) ^ t * (-1 : ℂ) ^ t) := by
        rw [← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      _ = ((-1 : ℂ) ^ (k - 1 - t) * (-1 : ℂ) ^ t) * (-1 : ℂ) ^ t := by ring
      _ = (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ t := by rw [← pow_add, hadd]
  have hsub_pow : (ξ - η)⁻¹ ^ (2 * k - 1 - t) = (ξ - η)⁻¹ ^ (2 * k - 1) * (ξ - η) ^ t := by
    have hadd : (2 * k - 1 - t) + t = 2 * k - 1 := by omega
    calc
      (ξ - η)⁻¹ ^ (2 * k - 1 - t)
        = (ξ - η)⁻¹ ^ (2 * k - 1 - t) * ((ξ - η)⁻¹ ^ t * (ξ - η) ^ t) := by
          rw [← mul_pow, inv_mul_cancel₀ hsub_ne, one_pow, mul_one]
      _ = ((ξ - η)⁻¹ ^ (2 * k - 1 - t) * (ξ - η)⁻¹ ^ t) * (ξ - η) ^ t := by ring
      _ = (ξ - η)⁻¹ ^ (2 * k - 1) * (ξ - η) ^ t := by rw [← pow_add, hadd]
  have hratio : (-1 : ℂ) ^ t * (ξ - η) ^ t * (ξ⁻¹) ^ t = ((η - ξ) / ξ) ^ t := by
    rw [← mul_pow, ← mul_pow, div_eq_mul_inv]
    congr 1
    ring
  have hpchoose : (Nat.choose (n - 1) t : ℂ) = (paperChoose ((n : ℤ) - 1) t : ℂ) := by
    rw [show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, paperChoose_natCast]
  rw [h1, h2, choose_mul_factorial_eq_div htk, hξ_pow, hneg_pow, hsub_pow, hpchoose]
  calc
    ((k - 1)! : ℂ)⁻¹ * ((Nat.choose (k - 1) t : ℂ) *
        ((t ! : ℂ) * (paperChoose ((n : ℤ) - 1) t : ℂ) * (ξ ^ (n - 1) * (ξ⁻¹) ^ t)) *
        (((k - 1 - t)! : ℂ) * (((k - 1)! : ℂ)⁻¹ * (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ)) *
          ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ t) * ((ξ - η)⁻¹ ^ (2 * k - 1) * (ξ - η) ^ t)))
      = (((k - 1)! : ℂ)⁻¹ * ((Nat.choose (k - 1) t : ℂ) * (t ! : ℂ) * ((k - 1 - t)! : ℂ))) *
          (ξ ^ (n - 1) * (-1 : ℂ) ^ (k - 1) * (ξ - η)⁻¹ ^ (2 * k - 1) * ((k - 1)! : ℂ)⁻¹ *
            ((paperChoose ((n : ℤ) - 1) t : ℂ) *
              (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) *
              ((-1 : ℂ) ^ t * (ξ - η) ^ t * (ξ⁻¹) ^ t))) := by ring
    _ = _ := by rw [hcm, one_mul, hratio]

private lemma sum_range_sum_range_succ_eq_sum_range_sum_Ico {α : Type*} [AddCommMonoid α]
    (k : ℕ) (f : ℕ → ℕ → α) :
    ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range (t + 1), f t j =
      ∑ j ∈ Finset.range k, ∑ t ∈ Finset.Ico j k, f t j := by
  have h1 : ∑ t ∈ Finset.range k, ∑ j ∈ Finset.range (t + 1), f t j =
      ∑ p ∈ (Finset.range k).sigma (fun t ↦ Finset.range (t + 1)), f p.1 p.2 :=
    Finset.sum_sigma' (Finset.range k) (fun t ↦ Finset.range (t + 1)) f
  have h2 : ∑ j ∈ Finset.range k, ∑ t ∈ Finset.Ico j k, f t j =
      ∑ p ∈ (Finset.range k).sigma (fun j ↦ Finset.Ico j k), f p.2 p.1 :=
    Finset.sum_sigma' (Finset.range k) (fun j ↦ Finset.Ico j k) (fun j t ↦ f t j)
  rw [h1, h2]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨ht, hj⟩
    have htk : p.1 < k := Finset.mem_range.mp ht
    have hjt : p.2 ≤ p.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩ <;>
      dsimp only <;> omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hj, ht⟩
    rcases Finset.mem_Ico.mp ht with ⟨hjt, htk⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩ <;>
      dsimp only <;> omega
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

private lemma polar_single_pole_term {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    {r : ℝ} (hr : 0 < r) (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    let ξ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    let η : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
    ((k - 1)! : ℂ)⁻¹ * iteratedDeriv (k - 1) (fun z : ℂ ↦ z ^ (n - 1) / (z - η) ^ k) ξ =
      (-1 : ℂ) ^ (k - 1) * (-Complex.I) * (r : ℂ) ^ (n - 2 * k) /
        ((2 : ℂ) * Complex.sin (θ : ℂ)) ^ (2 * k - 1) *
        ∑ j ∈ Finset.range k,
          (-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) *
            Complex.exp (((n : ℝ) - 2 * (j : ℝ) - 1) * (θ : ℂ) * Complex.I) := by
  intro ξ η
  have hξ : ξ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_polar_eq hr]
    exact hr.ne'
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hξη_diff : ξ - η = 2 * (r : ℂ) * Complex.I * Complex.sin (θ : ℂ) :=
    polar_sub_conj_polar r θ
  have hξη : ξ ≠ η := by
    intro heq
    have hzero : ξ - η = 0 := sub_eq_zero.mpr heq
    rw [hξη_diff] at hzero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero) hsinC hzero
  rw [general_pole_leibniz hk hn hξ hξη, polar_sub_div_eq r θ hr.ne']
  have hbinom :
      ∑ t ∈ Finset.range k,
        (paperChoose ((n : ℤ) - 1) t : ℂ) *
          (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) *
          (Complex.exp (-2 * (θ : ℂ) * Complex.I) - 1) ^ t =
      ∑ j ∈ Finset.range k,
        (-1 : ℂ) ^ j * Complex.exp (-2 * (j : ℂ) * (θ : ℂ) * Complex.I) *
          (internalSum k j (n : ℤ) : ℂ) := by
    have hexp : ∀ t ∈ Finset.range k,
        (paperChoose ((n : ℤ) - 1) t : ℂ) *
          (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) *
          (Complex.exp (-2 * (θ : ℂ) * Complex.I) - 1) ^ t =
        ∑ j ∈ Finset.range (t + 1),
          (-1 : ℂ) ^ j * Complex.exp (-2 * (j : ℂ) * (θ : ℂ) * Complex.I) *
            ((paperChoose ((n : ℤ) - 1) t : ℂ) *
              (((2 * k - 2 - t)! / (k - 1 - t)! : ℕ) : ℂ) *
              (Nat.choose t j : ℂ) * (-1 : ℂ) ^ t) := by
      intro t _
      rw [sub_eq_add_neg (Complex.exp _) 1, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp_j : Complex.exp (-2 * (θ : ℂ) * Complex.I) ^ j =
          Complex.exp (-2 * (j : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]
        congr 1
        ring
      have hneg_j : (-1 : ℂ) ^ (t - j) = (-1 : ℂ) ^ j * (-1 : ℂ) ^ t := by
        have hadd : j + (t - j) = t := Nat.add_sub_of_le hjt
        calc
          (-1 : ℂ) ^ (t - j) = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * (-1 : ℂ) ^ (t - j) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
          _ = (-1 : ℂ) ^ j * ((-1 : ℂ) ^ j * (-1 : ℂ) ^ (t - j)) := by ring
          _ = (-1 : ℂ) ^ j * (-1 : ℂ) ^ t := by rw [← pow_add, hadd]
      rw [hexp_j, hneg_j]
      ring
    rw [Finset.sum_congr rfl hexp, sum_range_sum_range_succ_eq_sum_range_sum_Ico]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [internalSum_def, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hbinom]
  have hpref :
      ξ ^ (n - 1) * (-1 : ℂ) ^ (k - 1) * (ξ - η)⁻¹ ^ (2 * k - 1) =
        (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-Complex.I) * (r : ℂ) ^ (n - 2 * k) /
          ((2 : ℂ) * Complex.sin (θ : ℂ)) ^ (2 * k - 1) *
          Complex.exp (((n - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
    have hξ_pow : ξ ^ (n - 1) =
        (r : ℂ) ^ (n - 1) * Complex.exp (((n - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) := by
      dsimp only [ξ]
      rw [mul_pow, ← Complex.exp_nat_mul]
      congr 2
      ring
    have hr_pow : (r : ℂ) ^ (n - 1) * ((r : ℂ)⁻¹) ^ (2 * k - 1) = (r : ℂ) ^ (n - 2 * k) := by
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hadd : (n - 2 * k) + (2 * k - 1) = n - 1 := by omega
      calc
        (r : ℂ) ^ (n - 1) * ((r : ℂ)⁻¹) ^ (2 * k - 1)
          = ((r : ℂ) ^ (n - 2 * k) * (r : ℂ) ^ (2 * k - 1)) * ((r : ℂ)⁻¹) ^ (2 * k - 1) := by
            rw [← pow_add, hadd]
        _ = (r : ℂ) ^ (n - 2 * k) * (((r : ℂ) * (r : ℂ)⁻¹) ^ (2 * k - 1)) := by
            rw [mul_pow]; ring
        _ = (r : ℂ) ^ (n - 2 * k) := by rw [mul_inv_cancel₀ hrC, one_pow, mul_one]
    have hI_pow : (Complex.I⁻¹) ^ (2 * k - 1) = (-1 : ℂ) ^ (k - 1) * (-Complex.I) := by
      have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
      rw [Complex.inv_I, hodd, pow_succ, pow_mul]
      have hsq : (-Complex.I) ^ 2 = -1 := by
        calc
          (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      rw [hsq]
    rw [hξ_pow, hξη_diff]
    have hinv_split : (2 * (r : ℂ) * Complex.I * Complex.sin (θ : ℂ))⁻¹ ^ (2 * k - 1) =
        ((2 : ℂ) * Complex.sin (θ : ℂ))⁻¹ ^ (2 * k - 1) *
          ((r : ℂ)⁻¹) ^ (2 * k - 1) * (Complex.I⁻¹) ^ (2 * k - 1) := by
      have hrew : 2 * (r : ℂ) * Complex.I * Complex.sin (θ : ℂ) =
          ((2 : ℂ) * Complex.sin (θ : ℂ)) * (r : ℂ) * Complex.I := by ring
      rw [hrew, mul_inv, mul_inv, mul_pow, mul_pow]
    rw [hinv_split, hI_pow, div_eq_mul_inv, ← inv_pow]
    calc
      (r : ℂ) ^ (n - 1) * Complex.exp (↑(n - 1) * ↑θ * Complex.I) * (-1 : ℂ) ^ (k - 1) *
          (((2 : ℂ) * Complex.sin ↑θ)⁻¹ ^ (2 * k - 1) *
            ((r : ℂ)⁻¹) ^ (2 * k - 1) * ((-1 : ℂ) ^ (k - 1) * -Complex.I))
        = (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-Complex.I) *
            ((r : ℂ) ^ (n - 1) * ((r : ℂ)⁻¹) ^ (2 * k - 1)) *
            ((2 : ℂ) * Complex.sin ↑θ)⁻¹ ^ (2 * k - 1) *
            Complex.exp (↑(n - 1) * ↑θ * Complex.I) := by ring
      _ = _ := by rw [hr_pow]
  rw [hpref, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hdiv : ((k - 1)! : ℂ)⁻¹ * (internalSum k j (n : ℤ) : ℂ) =
      (-1 : ℂ) ^ (k - 1) * (paperChoose ((n : ℤ) - 1) j : ℂ) *
        (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) := by
    rw [← div_eq_inv_mul]
    exact internalSum_div_factorial_eq (R := ℂ) hk hjk hn
  have hsign : (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) =
      (-1 : ℂ) ^ (k - 1) := by
    calc
      (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1)
        = ((-1 : ℂ) * (-1 : ℂ)) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) := by rw [mul_pow]
      _ = (-1 : ℂ) ^ (k - 1) := by norm_num
  have hexp_comb :
      Complex.exp (((n - 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp (-2 * (j : ℂ) * (θ : ℂ) * Complex.I) =
        Complex.exp (((n : ℝ) - 2 * (j : ℝ) - 1) * (θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    have hn1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1]
    push_cast
    ring
  calc
    (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-Complex.I) * (r : ℂ) ^ (n - 2 * k) /
          ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
        Complex.exp (↑(n - 1) * ↑θ * Complex.I) *
      ((k - 1)! : ℂ)⁻¹ *
      ((-1 : ℂ) ^ j * Complex.exp (-2 * ↑j * ↑θ * Complex.I) * (internalSum k j ↑n : ℂ))
      = (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-Complex.I) * (r : ℂ) ^ (n - 2 * k) /
            ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
          ((-1 : ℂ) ^ j * (((k - 1)! : ℂ)⁻¹ * (internalSum k j ↑n : ℂ)) *
            (Complex.exp (↑(n - 1) * ↑θ * Complex.I) *
              Complex.exp (-2 * ↑j * ↑θ * Complex.I))) := by
        ring
    _ = ((-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1) * (-1 : ℂ) ^ (k - 1)) * (-Complex.I) *
            (r : ℂ) ^ (n - 2 * k) / ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
          ((-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) *
            Complex.exp (((n : ℝ) - 2 * (j : ℝ) - 1) * ↑θ * Complex.I)) := by
        rw [hdiv, hexp_comb]
        ring
    _ = _ := by rw [hsign]

private lemma complexQuadInvSeq_eq_paperF0_of_le {a b r θ : ℝ} {k n : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) (hn : 2 * k ≤ n) :
    complexQuadInvSeq a b k n = (paperF0 r θ k n : ℂ) := by
  let ξ : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let η : ℂ := (r : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I)
  let Xfn : ℂ → ℂ := fun z ↦ 1 / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k
  have hξ_eq : (a : ℂ) + (b : ℂ) * Complex.I = ξ := add_mul_I_eq_polar ha hb
  have hη_eq : (a : ℂ) - (b : ℂ) * Complex.I = η := sub_mul_I_eq_polar ha hb
  have hsinC : Complex.sin (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin
  have hξη_diff : ξ - η = 2 * (r : ℂ) * Complex.I * Complex.sin (θ : ℂ) :=
    polar_sub_conj_polar r θ
  have hξη : ξ ≠ η := by
    intro heq
    have hzero : ξ - η = 0 := sub_eq_zero.mpr heq
    rw [hξη_diff] at hzero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr hr.ne')) Complex.I_ne_zero) hsinC hzero
  have hzt : Complex.HasUnilateralZTransformOn (complexQuadInvSeq a b k) Xfn r := by
    have h0 := hasUnilateralZTransformOn_complexQuadInvSeq hk a b
    rwa [hξ_eq, norm_polar_eq hr] at h0
  have hS : (({ξ, η} : Finset ℂ) : Set ℂ) ⊆ Metric.ball 0 (r + 1) := by
    intro z hz
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    simp only [Metric.mem_ball, dist_zero_right]
    rcases hz with rfl | rfl
    · rw [norm_polar_eq hr]; linarith
    · have hη_norm : ‖η‖ = r := by
        dsimp only [η]
        rw [← Complex.ofReal_neg]
        exact norm_polar_eq hr (-θ)
      rw [hη_norm]; linarith
  have hmero : MeromorphicOn Xfn (Metric.closedBall 0 (r + 1)) := fun z _ ↦ by
    dsimp only [Xfn]
    fun_prop
  have hsupp : ∀ z ∈ Metric.closedBall 0 (r + 1), meromorphicOrderAt Xfn z < 0 →
      z ∈ ({ξ, η} : Finset ℂ) := by
    intro z _ hneg
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hq_ne : z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
      rw [quad_eq_mul_complex, hξ_eq, hη_eq]
      exact mul_ne_zero (sub_ne_zero.mpr hnot.1) (sub_ne_zero.mpr hnot.2)
    have han : AnalyticAt ℂ Xfn z := by
      dsimp only [Xfn]
      exact analyticAt_const.div (by fun_prop) (pow_ne_zero k hq_ne)
    exact hneg.not_ge han.meromorphicOrderAt_nonneg
  have hres_sum := hzt.eq_sum_residue_of_pos (by linarith : r < r + 1) (by omega : 1 ≤ n)
    {ξ, η} hS hmero hsupp
  rw [Finset.sum_pair hξη] at hres_sum
  have hfun_ξ : (fun z : ℂ ↦ Xfn z * z ^ ((n : ℤ) - 1)) =
      fun z : ℂ ↦ (z ^ (n - 1) / (z - η) ^ k) / (z - ξ) ^ ((k - 1) + 1) := by
    ext z
    dsimp only [Xfn]
    rw [quad_eq_mul_complex, hξ_eq, hη_eq, Nat.sub_add_cancel hk,
      show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, mul_pow]
    ring
  have hfun_η : (fun z : ℂ ↦ Xfn z * z ^ ((n : ℤ) - 1)) =
      fun z : ℂ ↦ (z ^ (n - 1) / (z - ξ) ^ k) / (z - η) ^ ((k - 1) + 1) := by
    ext z
    dsimp only [Xfn]
    rw [quad_eq_mul_complex, hξ_eq, hη_eq, Nat.sub_add_cancel hk,
      show (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) by omega, zpow_natCast, mul_pow]
    ring
  have han_ξ : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (n - 1) / (z - η) ^ k) ξ :=
    (analyticAt_id.pow (n - 1)).div ((analyticAt_id.sub analyticAt_const).pow k)
      (pow_ne_zero k (sub_ne_zero.mpr hξη))
  have han_η : AnalyticAt ℂ (fun z : ℂ ↦ z ^ (n - 1) / (z - ξ) ^ k) η :=
    (analyticAt_id.pow (n - 1)).div ((analyticAt_id.sub analyticAt_const).pow k)
      (pow_ne_zero k (sub_ne_zero.mpr hξη.symm))
  have hres1 : TauCeti.Contour.residue (fun z ↦ Xfn z * z ^ ((n : ℤ) - 1)) ξ =
      ((k - 1)! : ℂ)⁻¹ * iteratedDeriv (k - 1) (fun z : ℂ ↦ z ^ (n - 1) / (z - η) ^ k) ξ := by
    rw [hfun_ξ, TauCeti.Contour.residue_div_sub_pow_of_analyticAt han_ξ (k - 1),
      div_eq_inv_mul, mul_comm]
  have hres2 : TauCeti.Contour.residue (fun z ↦ Xfn z * z ^ ((n : ℤ) - 1)) η =
      ((k - 1)! : ℂ)⁻¹ * iteratedDeriv (k - 1) (fun z : ℂ ↦ z ^ (n - 1) / (z - ξ) ^ k) η := by
    rw [hfun_η, TauCeti.Contour.residue_div_sub_pow_of_analyticAt han_η (k - 1),
      div_eq_inv_mul, mul_comm]
  have hterm1 := polar_single_pole_term hk hn hr θ hsin
  have hterm2 := polar_single_pole_term hk hn hr (-θ) (by simpa [Real.sin_neg] using hsin)
  simp only [Complex.ofReal_neg, neg_neg] at hterm2
  rw [hres_sum, hres1, hres2, hterm1, hterm2]
  have hsin_neg : ((2 : ℂ) * Complex.sin (-(θ : ℂ))) ^ (2 * k - 1) =
      -((2 : ℂ) * Complex.sin (θ : ℂ)) ^ (2 * k - 1) := by
    have hodd : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    rw [Complex.sin_neg, hodd, pow_succ, pow_succ]
    have hsq : ((2 : ℂ) * -Complex.sin (θ : ℂ)) ^ 2 = ((2 : ℂ) * Complex.sin (θ : ℂ)) ^ 2 := by
      ring
    rw [pow_mul, pow_mul, hsq]
    ring
  rw [hsin_neg, div_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [paperF0_def]
  push_cast
  conv_lhs => rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set ang : ℂ := ((n : ℂ) - 2 * (j : ℂ) - 1) * (θ : ℂ)
  have hang_neg : ((n : ℂ) - 2 * (j : ℂ) - 1) * -(θ : ℂ) * Complex.I = -(ang * Complex.I) := by
    dsimp only [ang]
    ring
  have heuler :
      -Complex.I * Complex.exp (ang * Complex.I) - -Complex.I * Complex.exp (-(ang * Complex.I)) =
        2 * Complex.sin ang := by
    rw [Complex.exp_mul_I, show -(ang * Complex.I) = (-ang) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    linear_combination -2 * Complex.sin ang * Complex.I_sq
  rw [hang_neg]
  calc
    (-1 : ℂ) ^ (k - 1) * (-Complex.I) * (r : ℂ) ^ (n - 2 * k) /
          ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
        ((-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) *
            Complex.exp (ang * Complex.I) -
          (-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) *
            Complex.exp (-(ang * Complex.I)))
      = (-1 : ℂ) ^ (k - 1) * (r : ℂ) ^ (n - 2 * k) / ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
          ((-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) *
            (-Complex.I * Complex.exp (ang * Complex.I) -
              -Complex.I * Complex.exp (-(ang * Complex.I)))) := by ring
    _ = 2 * (-1 : ℂ) ^ (k - 1) * (r : ℂ) ^ (n - 2 * k) /
            ((2 : ℂ) * Complex.sin ↑θ) ^ (2 * k - 1) *
          ((-1 : ℂ) ^ j * (paperChoose ((n : ℤ) - 1) j : ℂ) *
            (paperChoose ((n : ℤ) - (k + 1 + j)) (k - 1 - j) : ℂ) * Complex.sin ang) := by
        rw [heuler]; ring

/-- **Appendix A identity**: for all `n : ℕ`, the causal-convolution inverse Z-transform sequence
`complexQuadInvSeq a b k n` equals the closed-form real sequence `(paperF0 r θ k n : ℂ)` when
$a = r \cos\theta$, $b = r \sin\theta$, $r > 0$, $\sin\theta \ne 0$, and $k \ge 1$. -/
theorem complexQuadInvSeq_eq_paperF0 {a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) (n : ℕ) :
    complexQuadInvSeq a b k n = (paperF0 r θ k n : ℂ) := by
  by_cases hn : n < 2 * k
  · rw [complexQuadInvSeq_eq_zero_of_lt hn, paperF0_eq_zero_of_lt hn, Complex.ofReal_zero]
  · exact complexQuadInvSeq_eq_paperF0_of_le hk hr hsin ha hb (Nat.le_of_not_gt hn)

/-! ### Main theorems for complex-pole building blocks (Theorem 3.4 & Corollaries 3.5–3.6) -/

/-- **Theorem `\ref{f0_theorem}` (`\eqref{main_theorem}`)**: for $a = r \cos\theta$,
$b = r \sin\theta$ with $r > 0$, $\sin\theta \ne 0$, and $k \ge 1$, the sequence
$n \mapsto f_0[n]$ has unilateral Z-transform
$z \mapsto (z^2 - 2az + (a^2 + b^2))^{-k}$ on $\{z \in \mathbb{C} : r < \|z\|\}$. -/
theorem hasUnilateralZTransformOn_paperF0 {a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    Complex.HasUnilateralZTransformOn (fun n : ℕ ↦ (paperF0 r θ k n : ℂ))
      (fun z : ℂ ↦ 1 / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r := by
  have h0 := hasUnilateralZTransformOn_complexQuadInvSeq hk a b
  have hnorm : ‖(a : ℂ) + (b : ℂ) * Complex.I‖ = r := by
    rw [add_mul_I_eq_polar ha hb, norm_polar_eq hr]
  have hseq : complexQuadInvSeq a b k = fun n : ℕ ↦ (paperF0 r θ k n : ℂ) :=
    funext (complexQuadInvSeq_eq_paperF0 hk hr hsin ha hb)
  rwa [hnorm, hseq] at h0

/-- Uniqueness form of **Theorem `\ref{f0_theorem}` (`\eqref{main_theorem}`)**: any causal
sequence whose unilateral Z-transform equals $z \mapsto (z^2 - 2az + (a^2 + b^2))^{-k}$ on some
exterior disk coincides with $n \mapsto f_0[n]$. -/
theorem eq_paperF0_of_hasUnilateralZTransformOn {x : ℕ → ℂ} {r₀ a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ)
    (hx : Complex.HasUnilateralZTransformOn x
      (fun z : ℂ ↦ 1 / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r₀) :
    x = fun n : ℕ ↦ (paperF0 r θ k n : ℂ) :=
  hx.eq_of_eqOn (hasUnilateralZTransformOn_paperF0 hk hr hsin ha hb) fun _ _ ↦ rfl

/-- **Corollary `\ref{f1_theorem}` (`\eqref{corollary}`)**: for $a = r \cos\theta$,
$b = r \sin\theta$ with $r > 0$, $\sin\theta \ne 0$, and $k \ge 1$, the shifted sequence
$n \mapsto f_1[n] = f_0[n + 1]$ has unilateral Z-transform
$z \mapsto z / (z^2 - 2az + (a^2 + b^2))^k$ on $\{z \in \mathbb{C} : r < \|z\|\}$. -/
theorem hasUnilateralZTransformOn_paperF1 {a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    Complex.HasUnilateralZTransformOn (fun n : ℕ ↦ (paperF1 r θ k n : ℂ))
      (fun z : ℂ ↦ z / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r := by
  have hf0 := hasUnilateralZTransformOn_paperF0 hk hr hsin ha hb
  have hzero : (fun n : ℕ ↦ (paperF0 r θ k n : ℂ)) 0 = 0 := by
    simp [paperF0_zero hk]
  have hshift := hf0.shift_one_of_zero hzero
  refine hshift.congr fun z _ ↦ ?_
  rw [mul_one_div]

/-- Uniqueness form of **Corollary `\ref{f1_theorem}` (`\eqref{corollary}`)**: any causal
sequence whose unilateral Z-transform equals $z \mapsto z / (z^2 - 2az + (a^2 + b^2))^k$ on
some exterior disk coincides with $n \mapsto f_1[n]$. -/
theorem eq_paperF1_of_hasUnilateralZTransformOn {x : ℕ → ℂ} {r₀ a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ)
    (hx : Complex.HasUnilateralZTransformOn x
      (fun z : ℂ ↦ z / (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r₀) :
    x = fun n : ℕ ↦ (paperF1 r θ k n : ℂ) :=
  hx.eq_of_eqOn (hasUnilateralZTransformOn_paperF1 hk hr hsin ha hb) fun _ _ ↦ rfl

/-- **Corollary `\ref{general_cor}` (`\eqref{building_blocks}`)**: for $a = r \cos\theta$,
$b = r \sin\theta$ with $r > 0$, $\sin\theta \ne 0$, and $k \ge 1$, the linear combination
$n \mapsto g[n] = A_1 f_1[n] + A_0 f_0[n]$ has unilateral Z-transform
$z \mapsto (A_1 z + A_0) / (z^2 - 2az + (a^2 + b^2))^k$ on $\{z \in \mathbb{C} : r < \|z\|\}$. -/
theorem hasUnilateralZTransformOn_paperG (A₁ A₀ : ℝ) {a b r θ : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ) :
    Complex.HasUnilateralZTransformOn (fun n : ℕ ↦ (paperG A₁ A₀ r θ k n : ℂ))
      (fun z : ℂ ↦
        ((A₁ : ℂ) * z + (A₀ : ℂ)) /
          (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r := by
  have h1 := (hasUnilateralZTransformOn_paperF1 hk hr hsin ha hb).const_mul (A₁ : ℂ)
  have h0 := (hasUnilateralZTransformOn_paperF0 hk hr hsin ha hb).const_mul (A₀ : ℂ)
  have hadd := h1.add h0
  have hseq : (fun n : ℕ ↦
      (A₁ : ℂ) * (paperF1 r θ k n : ℂ) + (A₀ : ℂ) * (paperF0 r θ k n : ℂ)) =
      fun n : ℕ ↦ (paperG A₁ A₀ r θ k n : ℂ) := by
    funext n
    rw [paperG_def]
    push_cast
    rfl
  rw [hseq] at hadd
  refine hadd.congr fun z _ ↦ ?_
  ring

/-- Uniqueness form of **Corollary `\ref{general_cor}` (`\eqref{building_blocks}`)**: any causal
sequence whose unilateral Z-transform equals
$z \mapsto (A_1 z + A_0) / (z^2 - 2az + (a^2 + b^2))^k$ on some exterior disk coincides with
$n \mapsto g[n]$. -/
theorem eq_paperG_of_hasUnilateralZTransformOn {x : ℕ → ℂ} {r₀ : ℝ} (A₁ A₀ : ℝ) {a b r θ : ℝ}
    {k : ℕ} (hk : 1 ≤ k) (hr : 0 < r) (hsin : Real.sin θ ≠ 0)
    (ha : a = r * Real.cos θ) (hb : b = r * Real.sin θ)
    (hx : Complex.HasUnilateralZTransformOn x
      (fun z : ℂ ↦
        ((A₁ : ℂ) * z + (A₀ : ℂ)) /
          (z ^ 2 - 2 * (a : ℂ) * z + ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) ^ k) r₀) :
    x = fun n : ℕ ↦ (paperG A₁ A₀ r θ k n : ℂ) :=
  hx.eq_of_eqOn (hasUnilateralZTransformOn_paperG A₁ A₀ hk hr hsin ha hb) fun _ _ ↦ rfl

end Papers.arxiv_2310_09808
