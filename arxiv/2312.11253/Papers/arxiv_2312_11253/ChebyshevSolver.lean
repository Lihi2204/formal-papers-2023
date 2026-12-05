module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadhossein Mohammadisiahroudi, Brandon
   Augustino, Pouya Sampourmahani, Tamás Terlaky, "Quantum computing inspired iterative
   refinement for semidefinite optimization", arXiv:2312.11253,
   https://arxiv.org/abs/2312.11253, DOI: https://doi.org/10.1007/s10107-024-02183-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Papers.arxiv_2312_11253.OrthogonalSubspacesThm3

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Appendix B: Chebyshev Normal-Equation Solver and Line 1435 Erratum

Formalizes the Chebyshev polynomial approximation to $1/u$ on $[\kappa^{-2}, 1]$ and the resulting
matrix-free normal-equation solver $q(M^\top M) M^\top v \approx M^{-1} v$ from Appendix B
(`\label{sec: CGM}`, `sn-article.tex`, lines 1433–1435) of Mohammadisiahroudi, Augustino,
Sampourmahani, and Terlaky (`arXiv:2312.11253`), *Quantum Computing Inspired Iterative Refinement
for Semidefinite Optimization*, under standard Lean axioms.

## Main declarations

- **Chebyshev inverse approximation polynomial**: `chebyshevRescaledPoly`,
  `chebyshevRescaledPoly_eval`, `chebyshevRescaledPoly_eval_zero`, `chebyshevInvApproxPoly`,
  `chebyshevInvApproxPoly_natDegree_le_sub_one`, `chebyshevInvApproxPoly_natDegree_le`,
  `one_sub_mul_chebyshevInvApproxPoly_eq`, `chebyshevInvApproxPoly_err`.
- **Normal-equation solver and error bounds**: `chebyshevNormalApprox`, `normalHornerEval`,
  `chebyshevNormalApprox_eq_normalHornerEval`, `chebyshevNormalApprox_err`,
  `chebyshevNormalApprox_err_of_opNorm_eq_one`, `chebyshevNormalApprox_scaled_err`.
- **`Fin 2` erratum and normalization witnesses**:
  `exists_literal_chebyshev_q_M2_erratum_fin_two`,
  `exists_chebyshevNormalApprox_err_fails_of_le_one_fin_two`.

## Source correspondence

`sn-article.tex`, Appendix B (`\label{sec: CGM}`, line 1435):
- Line 1435 (polynomial approximation $q$ of $1/u$ on $[1/\kappa(M)^2, 1]$ of degree
  $\approx \kappa \log(1/\xi)$): `chebyshevRescaledPoly`, `chebyshevInvApproxPoly`,
  `chebyshevInvApproxPoly_natDegree_le`, `one_sub_mul_chebyshevInvApproxPoly_eq`,
  `chebyshevInvApproxPoly_err`.
- Line 1435 (matrix-free evaluation in $2 \deg(q) + 1$ matrix–vector products and relative error
  bound): `chebyshevNormalApprox`, `normalHornerEval`,
  `chebyshevNormalApprox_eq_normalHornerEval`, `chebyshevNormalApprox_err`,
  `chebyshevNormalApprox_err_of_opNorm_eq_one`, `chebyshevNormalApprox_scaled_err`.

## Formalization Notes and sharpness notes

1. **Line 1435 (`q(M^2) M v` vs. `q(M^\top M) M^\top v`)**: starting from the normal equations
   $M^\top M u = M^\top v$ and approximating $(M^\top M)^{-1} \approx q(M^\top M)$, the literal
   text writes $u \approx q(M^2) M v$ (valid only for symmetric $M$), which fails even for the
   orthogonal rotation `M = !![0, -1; 1, 0]` at `κ = 1`, `d = 1`, `v = ![1, 0]`, giving
   `q(M^2) M v = ![0, 1]` at Euclidean distance `2` from `M⁻¹ v = ![0, -1]`, whereas the repaired
   formula `chebyshevNormalApprox M v 1 1 = q(M^\top M) M^\top v` recovers `M⁻¹ v` exactly
   (`exists_literal_chebyshev_q_M2_erratum_fin_two`).
2. **Implicit singular-value normalization in `[1 / κ^2, 1]`**: assuming only `‖M‖ ≤ 1` and
   `M.l2CondNumber ≤ κ` does not place the eigenvalues of `Mᵀ * M` in `[κ⁻², 1]` unless `M` is
   normalized (`‖M‖ = 1`, `chebyshevNormalApprox_err_of_opNorm_eq_one`, or rescaled by `‖M‖⁻¹`,
   `chebyshevNormalApprox_scaled_err`) or `‖M⁻¹‖ ≤ κ` (`chebyshevNormalApprox_err`), as witnessed
   by `exists_chebyshevNormalApprox_err_fails_of_le_one_fin_two`.
-/

public section

namespace Papers.arxiv_2312_11253

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### 1. Chebyshev Polynomial Approximation of `1 / u` on `[κ⁻², 1]` -/

section ChebyshevPolyApprox

/-- Rescaled Chebyshev polynomial `T_d(ϕ(u)) / T_d((κ² + 1) / (κ² - 1))`, where
`ϕ(u) = (1 + κ⁻² - 2u) / (1 - κ⁻²)` maps `[κ⁻², 1]` onto `[-1, 1]` for `κ > 1` and evaluates to
`1` at `u = 0`. -/
noncomputable def chebyshevRescaledPoly (κ : ℝ) (d : ℕ) : ℝ[X] :=
  Polynomial.C (((Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)))⁻¹) *
    (Polynomial.Chebyshev.T ℝ d).comp
      (Polynomial.C ((1 + κ ^ (-2 : ℤ)) / (1 - κ ^ (-2 : ℤ))) -
        Polynomial.C (2 / (1 - κ ^ (-2 : ℤ))) * Polynomial.X)

/-- Definitional expansion of `chebyshevRescaledPoly`. -/
lemma chebyshevRescaledPoly_def (κ : ℝ) (d : ℕ) :
    chebyshevRescaledPoly κ d =
      Polynomial.C (((Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)))⁻¹) *
        (Polynomial.Chebyshev.T ℝ d).comp
          (Polynomial.C ((1 + κ ^ (-2 : ℤ)) / (1 - κ ^ (-2 : ℤ))) -
            Polynomial.C (2 / (1 - κ ^ (-2 : ℤ))) * Polynomial.X) := by rfl

/-- Pointwise evaluation formula for `chebyshevRescaledPoly`. -/
@[simp, grind =] theorem chebyshevRescaledPoly_eval (κ : ℝ) (d : ℕ) (u : ℝ) :
    (chebyshevRescaledPoly κ d).eval u =
      ((Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)))⁻¹ *
        (Polynomial.Chebyshev.T ℝ d).eval
          ((1 + κ ^ (-2 : ℤ) - 2 * u) / (1 - κ ^ (-2 : ℤ))) := by
  rw [chebyshevRescaledPoly_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_X]
  congr 2
  ring

private lemma affine_zero_eq_ratio {κ : ℝ} (hκ : 1 < κ) :
    (1 + κ ^ (-2 : ℤ)) / (1 - κ ^ (-2 : ℤ)) = (κ ^ 2 + 1) / (κ ^ 2 - 1) := by
  have hκ0 : κ ≠ 0 := by linarith
  have hκ2_pos : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ0
  have hden1 : 1 - κ ^ (-2 : ℤ) ≠ 0 := by
    have hlt : κ ^ (-2 : ℤ) < 1 := by
      rw [_root_.zpow_neg, zpow_two]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    linarith
  have hden2 : κ ^ 2 - 1 ≠ 0 := by nlinarith
  have hz : κ ^ (-2 : ℤ) * κ ^ 2 = 1 := by
    rw [← zpow_natCast κ 2, ← zpow_add₀ hκ0]
    norm_num
  rw [div_eq_div_iff hden1 hden2]
  linear_combination (κ ^ 2 + 1) * hz - (κ ^ 2 - 1) * hz

private lemma one_lt_chebyshev_anchor {κ : ℝ} (hκ : 1 < κ) :
    1 < (κ ^ 2 + 1) / (κ ^ 2 - 1) := by
  have hden : 0 < κ ^ 2 - 1 := by nlinarith
  rw [one_lt_div hden]
  linarith

/-- Normalization at zero: for `1 < κ`, `(chebyshevRescaledPoly κ d).eval 0 = 1`. -/
theorem chebyshevRescaledPoly_eval_zero {κ : ℝ} (hκ : 1 < κ) (d : ℕ) :
    (chebyshevRescaledPoly κ d).eval 0 = 1 := by
  rw [chebyshevRescaledPoly_eval, mul_zero, sub_zero, affine_zero_eq_ratio hκ]
  have hT_ge : 1 ≤ (Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)) :=
    Polynomial.Chebyshev.one_le_eval_T_real d (one_lt_chebyshev_anchor hκ).le
  exact inv_mul_cancel₀ (by linarith)

/-- Degree-`(d - 1)` Chebyshev polynomial approximation `q(u) = (1 - r(u)) / u` to `1 / u` on
`[κ⁻², 1]` (defaulting to the exact inverse `1` on `[1, 1]` when `κ ≤ 1`). -/
noncomputable def chebyshevInvApproxPoly (κ : ℝ) (d : ℕ) : ℝ[X] :=
  if κ ≤ 1 then 1 else Polynomial.divX (1 - chebyshevRescaledPoly κ d)

/-- Definitional expansion of `chebyshevInvApproxPoly`. -/
lemma chebyshevInvApproxPoly_def (κ : ℝ) (d : ℕ) :
    chebyshevInvApproxPoly κ d =
      if κ ≤ 1 then 1 else Polynomial.divX (1 - chebyshevRescaledPoly κ d) := by rfl

/-- When `κ ≤ 1`, `chebyshevInvApproxPoly κ d` reduces to `1`. -/
@[simp] theorem chebyshevInvApproxPoly_of_le_one {κ : ℝ} (hκ : κ ≤ 1) (d : ℕ) :
    chebyshevInvApproxPoly κ d = 1 := by
  rw [chebyshevInvApproxPoly_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

/-- When `1 < κ`, `chebyshevInvApproxPoly κ d` equals `divX (1 - chebyshevRescaledPoly κ d)`. -/
theorem chebyshevInvApproxPoly_of_one_lt {κ : ℝ} (hκ : 1 < κ) (d : ℕ) :
    chebyshevInvApproxPoly κ d = Polynomial.divX (1 - chebyshevRescaledPoly κ d) := by
  rw [chebyshevInvApproxPoly_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hκ)

/-- Sharp degree bound: `(chebyshevInvApproxPoly κ d).natDegree ≤ d - 1` for all `κ : ℝ` and
`d : ℕ`. -/
theorem chebyshevInvApproxPoly_natDegree_le_sub_one (κ : ℝ) (d : ℕ) :
    (chebyshevInvApproxPoly κ d).natDegree ≤ d - 1 := by
  by_cases hκ : κ ≤ 1
  · rw [chebyshevInvApproxPoly_of_le_one hκ, Polynomial.natDegree_one]
    exact Nat.zero_le _
  · rw [chebyshevInvApproxPoly_of_one_lt (lt_of_not_ge hκ),
      Polynomial.natDegree_divX_eq_natDegree_tsub_one]
    refine Nat.sub_le_sub_right ?_ 1
    refine (Polynomial.natDegree_sub_le 1 (chebyshevRescaledPoly κ d)).trans ?_
    rw [Polynomial.natDegree_one, Nat.zero_max, chebyshevRescaledPoly_def]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_comp_le).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have haff : (Polynomial.C ((1 + κ ^ (-2 : ℤ)) / (1 - κ ^ (-2 : ℤ))) -
        Polynomial.C (2 / (1 - κ ^ (-2 : ℤ))) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C, Nat.zero_max]
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left d haff).trans_eq (Nat.mul_one d)

/-- Degree bound `(chebyshevInvApproxPoly κ d).natDegree ≤ d`. -/
theorem chebyshevInvApproxPoly_natDegree_le (κ : ℝ) (d : ℕ) :
    (chebyshevInvApproxPoly κ d).natDegree ≤ d :=
  (chebyshevInvApproxPoly_natDegree_le_sub_one κ d).trans (Nat.sub_le d 1)

/-- Polynomial factorization identity
`1 - X * chebyshevInvApproxPoly κ d = chebyshevRescaledPoly κ d` for `1 < κ`. -/
theorem one_sub_mul_chebyshevInvApproxPoly_eq {κ : ℝ} (hκ : 1 < κ) (d : ℕ) :
    1 - Polynomial.X * chebyshevInvApproxPoly κ d = chebyshevRescaledPoly κ d := by
  rw [chebyshevInvApproxPoly_of_one_lt hκ]
  have hconst : (1 - chebyshevRescaledPoly κ d).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_sub, Polynomial.eval_one,
      chebyshevRescaledPoly_eval_zero hκ d, sub_self]
  have hx := Polynomial.X_mul_divX_add (1 - chebyshevRescaledPoly κ d)
  rw [hconst, map_zero, add_zero] at hx
  rw [hx]
  ring

private lemma abs_affine_map_le_one {κ u : ℝ} (hκ : 1 < κ) (hu : u ∈ Set.Icc (κ ^ (-2 : ℤ)) 1) :
    |(1 + κ ^ (-2 : ℤ) - 2 * u) / (1 - κ ^ (-2 : ℤ))| ≤ 1 := by
  have hden : 0 < 1 - κ ^ (-2 : ℤ) := by
    have hlt : κ ^ (-2 : ℤ) < 1 := by
      rw [_root_.zpow_neg, zpow_two]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    linarith
  rw [abs_div, abs_of_pos hden, div_le_one hden, abs_le]
  constructor <;> linarith [hu.1, hu.2]

private lemma chebyshev_T_anchor_ge {κ : ℝ} (hκ : 1 < κ) (d : ℕ) :
    ((κ + 1) / (κ - 1)) ^ d / 2 ≤
      (Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)) := by
  let θ : ℝ := Real.log ((κ + 1) / (κ - 1))
  have hκm : 0 < κ - 1 := sub_pos.mpr hκ
  have hκp : 0 < κ + 1 := by linarith
  have hratio_pos : 0 < (κ + 1) / (κ - 1) := div_pos hκp hκm
  have hexpθ : Real.exp θ = (κ + 1) / (κ - 1) := Real.exp_log hratio_pos
  have hexpnθ : Real.exp (-θ) = (κ - 1) / (κ + 1) := by
    rw [Real.exp_neg, hexpθ, inv_div]
  have hcoshθ : Real.cosh θ = (κ ^ 2 + 1) / (κ ^ 2 - 1) := by
    rw [Real.cosh_eq, hexpθ, hexpnθ]
    have hden2 : κ ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [hκm.ne', hκp.ne', hden2]
    ring
  rw [← hcoshθ, Polynomial.Chebyshev.T_real_cosh, Real.cosh_eq]
  have hexp_d : Real.exp ((d : ℤ) * θ) = ((κ + 1) / (κ - 1)) ^ d := by
    rw [Int.cast_natCast, Real.exp_nat_mul, hexpθ]
  have hneg_pos : 0 < Real.exp (-((d : ℤ) * θ)) := Real.exp_pos _
  linarith

private lemma one_sub_ratio_pow_le_exp {κ : ℝ} (hκ : 1 ≤ κ) (d : ℕ) :
    ((κ - 1) / (κ + 1)) ^ d ≤ Real.exp (-(d : ℝ) / κ) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hκp : 0 < κ + 1 := by linarith
  have hbase_nn : 0 ≤ (κ - 1) / (κ + 1) := div_nonneg (sub_nonneg.mpr hκ) hκp.le
  have hbase_le : (κ - 1) / (κ + 1) ≤ Real.exp (-1 / κ) := by
    have hsplit : (κ - 1) / (κ + 1) = -2 / (κ + 1) + 1 := by field_simp [hκp.ne']; ring
    have hle1 : -2 / (κ + 1) + 1 ≤ Real.exp (-2 / (κ + 1)) := Real.add_one_le_exp _
    have hle2 : -2 / (κ + 1) ≤ -1 / κ := by
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hκ0 hκp]
      linarith
    exact hsplit.symm ▸ hle1.trans (Real.exp_le_exp.mpr hle2)
  calc ((κ - 1) / (κ + 1)) ^ d
    _ ≤ (Real.exp (-1 / κ)) ^ d := pow_le_pow_left₀ hbase_nn hbase_le d
    _ = Real.exp (-(d : ℝ) / κ) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

/-- **Uniform Chebyshev polynomial approximation error on `[κ⁻², 1]`**: for `1 < κ` and every
`u ∈ [κ⁻², 1]`,
`|1 - u * (chebyshevInvApproxPoly κ d).eval u| ≤ 2 * ((κ - 1) / (κ + 1)) ^ d ≤ 2 * exp (-d / κ)`. -/
theorem chebyshevInvApproxPoly_err {κ : ℝ} (d : ℕ) (hκ : 1 < κ)
    {u : ℝ} (hu : u ∈ Set.Icc (κ ^ (-2 : ℤ)) 1) :
    |1 - u * (chebyshevInvApproxPoly κ d).eval u| ≤ 2 * ((κ - 1) / (κ + 1)) ^ d ∧
      |1 - u * (chebyshevInvApproxPoly κ d).eval u| ≤ 2 * Real.exp (-(d : ℝ) / κ) := by
  have heq : 1 - u * (chebyshevInvApproxPoly κ d).eval u =
      (chebyshevRescaledPoly κ d).eval u := by
    rw [← one_sub_mul_chebyshevInvApproxPoly_eq hκ d]
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X]
  rw [heq, chebyshevRescaledPoly_eval, abs_mul]
  have hT_anchor : ((κ + 1) / (κ - 1)) ^ d / 2 ≤
      (Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)) :=
    chebyshev_T_anchor_ge hκ d
  have hratio_pos : 0 < ((κ + 1) / (κ - 1)) ^ d / 2 := by
    have hκm : 0 < κ - 1 := sub_pos.mpr hκ
    have hκp : 0 < κ + 1 := by linarith
    positivity
  have hT_pos : 0 < (Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)) :=
    lt_of_lt_of_le hratio_pos hT_anchor
  have hinv_le :
      |((Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)))⁻¹| ≤
        2 * ((κ - 1) / (κ + 1)) ^ d := by
    rw [abs_inv, abs_of_pos hT_pos]
    have hinv := inv_anti₀ hratio_pos hT_anchor
    have hid : (((κ + 1) / (κ - 1)) ^ d / 2)⁻¹ = 2 * ((κ - 1) / (κ + 1)) ^ d := by
      rw [inv_div, div_eq_mul_inv, ← inv_pow, inv_div]
    exact hinv.trans_eq hid
  have hT_num :
      |(Polynomial.Chebyshev.T ℝ d).eval ((1 + κ ^ (-2 : ℤ) - 2 * u) / (1 - κ ^ (-2 : ℤ)))| ≤ 1 :=
    Polynomial.Chebyshev.abs_eval_T_real_le_one d (abs_affine_map_le_one hκ hu)
  have h1 : |((Polynomial.Chebyshev.T ℝ d).eval ((κ ^ 2 + 1) / (κ ^ 2 - 1)))⁻¹| *
      |(Polynomial.Chebyshev.T ℝ d).eval ((1 + κ ^ (-2 : ℤ) - 2 * u) / (1 - κ ^ (-2 : ℤ)))| ≤
        2 * ((κ - 1) / (κ + 1)) ^ d := by
    calc _ ≤ (2 * ((κ - 1) / (κ + 1)) ^ d) * 1 :=
          mul_le_mul hinv_le hT_num (abs_nonneg _) (by positivity)
      _ = 2 * ((κ - 1) / (κ + 1)) ^ d := mul_one _
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left (one_sub_ratio_pow_le_exp hκ.le d) (by norm_num))⟩

end ChebyshevPolyApprox

/-! ### 2. Normal-Equation Matrix–Vector Solver `q(Mᵀ M) Mᵀ v` -/

section NormalEquationSolver

/-- Chebyshev polynomial normal-equation approximate solver
`q(Mᵀ * M) *ᵥ (Mᵀ *ᵥ v)` using `q = chebyshevInvApproxPoly κ d`. -/
noncomputable def chebyshevNormalApprox {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (κ : ℝ) (d : ℕ) : Fin N → ℝ :=
  (Polynomial.aeval (Mᵀ * M) (chebyshevInvApproxPoly κ d)) *ᵥ (Mᵀ *ᵥ v)

/-- Definitional expansion of `chebyshevNormalApprox`. -/
lemma chebyshevNormalApprox_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (κ : ℝ) (d : ℕ) :
    chebyshevNormalApprox M v κ d =
      (Polynomial.aeval (Mᵀ * M) (chebyshevInvApproxPoly κ d)) *ᵥ (Mᵀ *ᵥ v) := by rfl

/-- When `κ ≤ 1`, `chebyshevNormalApprox M v κ d` reduces to `Mᵀ *ᵥ v`. -/
@[simp] theorem chebyshevNormalApprox_of_le_one {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) {κ : ℝ} (hκ : κ ≤ 1) (d : ℕ) :
    chebyshevNormalApprox M v κ d = Mᵀ *ᵥ v := by
  rw [chebyshevNormalApprox_def, chebyshevInvApproxPoly_of_le_one hκ, map_one, one_mulVec]

/-- Matrix-free Horner evaluation of `q(Mᵀ * M) *ᵥ w` using `2 * k` matrix–vector products
(`M *ᵥ ·` followed by `Mᵀ *ᵥ ·`) without forming `Mᵀ * M`. -/
noncomputable def normalHornerEval {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    ℕ → ℝ[X] → Fin N → ℝ
  | 0, q => q.coeff 0 • w
  | k + 1, q => Mᵀ *ᵥ (M *ᵥ normalHornerEval M w k q.divX) + q.coeff 0 • w

/-- Base case of `normalHornerEval` at `k = 0`. -/
lemma normalHornerEval_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) (q : ℝ[X]) :
    normalHornerEval M w 0 q = q.coeff 0 • w := by rfl

/-- Step recurrence of `normalHornerEval` at `k + 1`. -/
lemma normalHornerEval_succ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ)
    (k : ℕ) (q : ℝ[X]) :
    normalHornerEval M w (k + 1) q =
      Mᵀ *ᵥ (M *ᵥ normalHornerEval M w k q.divX) + q.coeff 0 • w := by rfl

/-- Correctness of matrix-free Horner evaluation: whenever `q.natDegree ≤ k`,
`normalHornerEval M w k q = (Polynomial.aeval (Mᵀ * M) q) *ᵥ w`. -/
theorem normalHornerEval_eq_aeval_mulVec {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (w : Fin N → ℝ) :
    ∀ (k : ℕ) (q : ℝ[X]), q.natDegree ≤ k →
      normalHornerEval M w k q = (Polynomial.aeval (Mᵀ * M) q) *ᵥ w
  | 0, q, hdeg => by
      have hq : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
      rw [normalHornerEval_zero]
      nth_rw 2 [hq]
      rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
  | k + 1, q, hdeg => by
      have hdiv_deg : q.divX.natDegree ≤ k := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        exact Nat.sub_le_of_le_add hdeg
      have ih := normalHornerEval_eq_aeval_mulVec M w k q.divX hdiv_deg
      rw [normalHornerEval_succ, ih, mulVec_mulVec]
      calc (Mᵀ * M) *ᵥ (Polynomial.aeval (Mᵀ * M) q.divX *ᵥ w) + q.coeff 0 • w
        _ = (Mᵀ * M * Polynomial.aeval (Mᵀ * M) q.divX +
              q.coeff 0 • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ w := by
            rw [add_mulVec, mulVec_mulVec, smul_mulVec, one_mulVec]
        _ = (Polynomial.aeval (Mᵀ * M)
              (Polynomial.X * q.divX + Polynomial.C (q.coeff 0))) *ᵥ w := by
            simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
              Algebra.algebraMap_eq_smul_one]
        _ = (Polynomial.aeval (Mᵀ * M) q) *ᵥ w := by rw [Polynomial.X_mul_divX_add]

/-- `chebyshevNormalApprox M v κ d` equals `normalHornerEval` at degree
`(chebyshevInvApproxPoly κ d).natDegree ≤ d - 1`, using at most `2 * d - 1` (hence `≤ 2 * d + 1`)
matrix–vector products with `M` and `Mᵀ` without forming `Mᵀ * M`. -/
theorem chebyshevNormalApprox_eq_normalHornerEval {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) (κ : ℝ) (d : ℕ) :
    chebyshevNormalApprox M v κ d =
      normalHornerEval M (Mᵀ *ᵥ v) (chebyshevInvApproxPoly κ d).natDegree
        (chebyshevInvApproxPoly κ d) :=
  (normalHornerEval_eq_aeval_mulVec M (Mᵀ *ᵥ v) _ _ le_rfl).symm

private def conjOrthogonalAlgHom {N : ℕ} (O : orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ →ₐ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun A := (O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ
  map_one' := by
    rw [Matrix.mul_one]
    exact (mem_orthogonalGroup_iff _ _).mp O.property
  map_mul' A B := by
    have hOl : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
      (mem_orthogonalGroup_iff' _ _).mp O.property
    calc (O : Matrix (Fin N) (Fin N) ℝ) * (A * B) * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ
      _ = ((O : Matrix (Fin N) (Fin N) ℝ) * A) *
            (1 * (B * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)) := by
          simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = ((O : Matrix (Fin N) (Fin N) ℝ) * A) *
            (((O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ)) *
              (B * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)) := by rw [hOl]
      _ = ((O : Matrix (Fin N) (Fin N) ℝ) * A * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) *
            ((O : Matrix (Fin N) (Fin N) ℝ) * B * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) := by
          simp only [Matrix.mul_assoc]
  map_zero' := by simp
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (mem_orthogonalGroup_iff _ _).mp O.property]

private def diagAlgHom (N : ℕ) : (Fin N → ℝ) →ₐ[ℝ] Matrix (Fin N) (Fin N) ℝ where
  toFun := diagonal
  map_one' := diagonal_one
  map_mul' a b := (diagonal_mul_diagonal a b).symm
  map_zero' := diagonal_zero
  map_add' a b := (diagonal_add a b).symm
  commutes' r := by
    ext j k
    by_cases hjk : j = k <;>
      simp [Algebra.algebraMap_eq_smul_one, hjk]

private lemma aeval_orthogonal_mul_diagonal_mul_transpose {N : ℕ}
    (O : orthogonalGroup (Fin N) ℝ) (lam : Fin N → ℝ) (p : ℝ[X]) :
    Polynomial.aeval
        ((O : Matrix (Fin N) (Fin N) ℝ) * diagonal lam * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) p =
      (O : Matrix (Fin N) (Fin N) ℝ) * diagonal (fun i ↦ p.eval (lam i)) *
        (O : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
  have h1 : Polynomial.aeval (conjOrthogonalAlgHom O (diagonal lam)) p =
      conjOrthogonalAlgHom O (Polynomial.aeval (diagonal lam) p) :=
    Polynomial.aeval_algHom_apply (conjOrthogonalAlgHom O) (diagonal lam) p
  have hdiag : Polynomial.aeval (diagonal lam) p = diagonal (fun i ↦ p.eval (lam i)) := by
    have h2 : Polynomial.aeval (diagAlgHom N lam) p = diagAlgHom N (Polynomial.aeval lam p) :=
      Polynomial.aeval_algHom_apply (diagAlgHom N) lam p
    change Polynomial.aeval (diagAlgHom N lam) p = diagonal (fun i ↦ p.eval (lam i))
    rw [h2]
    change diagonal (Polynomial.aeval lam p) = diagonal (fun i ↦ p.eval (lam i))
    congr 1
    funext i
    rw [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp
  change Polynomial.aeval (conjOrthogonalAlgHom O (diagonal lam)) p =
    conjOrthogonalAlgHom O (diagonal (fun i ↦ p.eval (lam i)))
  rw [h1, hdiag]

private lemma euclidean_norm_sq_eq_dotProduct {N : ℕ} (x : Fin N → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

private lemma euclidean_norm_orthogonal_mul_diagonal_mulVec_le {N : ℕ}
    (O : orthogonalGroup (Fin N) ℝ) (d' w : Fin N → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd' : ∀ i, |d' i| ≤ C) :
    ‖WithLp.toLp 2
        (((O : Matrix (Fin N) (Fin N) ℝ) * diagonal d' *
          (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) *ᵥ w)‖ ≤
      C * ‖WithLp.toLp 2 w‖ := by
  have hOl : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp O.property
  have hOr : (O : Matrix (Fin N) (Fin N) ℝ) * (O : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
    (mem_orthogonalGroup_iff _ _).mp O.property
  let y : Fin N → ℝ := (O : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ w
  have hy_dot : y ⬝ᵥ y = w ⬝ᵥ w := by
    dsimp [y]
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hOr, one_mulVec]
  have hmul :
      ((O : Matrix (Fin N) (Fin N) ℝ) * diagonal d' *
          (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) *ᵥ w =
        (O : Matrix (Fin N) (Fin N) ℝ) *ᵥ (diagonal d' *ᵥ y) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hdot_le :
      (((O : Matrix (Fin N) (Fin N) ℝ) * diagonal d' *
            (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) *ᵥ w) ⬝ᵥ
          (((O : Matrix (Fin N) (Fin N) ℝ) * diagonal d' *
            (O : Matrix (Fin N) (Fin N) ℝ)ᵀ) *ᵥ w) ≤
        C ^ 2 * (w ⬝ᵥ w) := by
    rw [hmul, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hOl, one_mulVec, ← hy_dot]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : d' i ^ 2 ≤ C ^ 2 := by
      have habs : |d' i| ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hd' i) 2
      simpa only [sq_abs] using habs
    have hy2 : 0 ≤ y i * y i := mul_self_nonneg (y i)
    calc (d' i * y i) * (d' i * y i)
      _ = d' i ^ 2 * (y i * y i) := by ring
      _ ≤ C ^ 2 * (y i * y i) := mul_le_mul_of_nonneg_right hsq hy2
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp ?_
  rw [euclidean_norm_sq_eq_dotProduct, mul_pow, euclidean_norm_sq_eq_dotProduct]
  exact hdot_le

private lemma orthogonal_eigenvalues_mem_Icc {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {O : orthogonalGroup (Fin N) ℝ} {lam : Fin N → ℝ} {κ : ℝ}
    (hM : IsUnit M) (hM_norm : ‖M‖ ≤ 1) (hMinv_norm : ‖M⁻¹‖ ≤ κ)
    (hlam_pos : ∀ i, 0 < lam i)
    (hspec : Mᵀ * M = (O : Matrix (Fin N) (Fin N) ℝ) * diagonal lam *
      (O : Matrix (Fin N) (Fin N) ℝ)ᵀ)
    (i : Fin N) :
    lam i ∈ Set.Icc (κ ^ (-2 : ℤ)) 1 := by
  have hOl : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ * (O : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (mem_orthogonalGroup_iff' _ _).mp O.property
  let u : Fin N → ℝ := (O : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single i (1 : ℝ)
  have hu_dot : u ⬝ᵥ u = 1 := by
    dsimp [u]
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hOl, one_mulVec]
    simp [dotProduct, Pi.single_apply]
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow]
    exact (euclidean_norm_sq_eq_dotProduct u).trans hu_dot
  have hOtu : (O : Matrix (Fin N) (Fin N) ℝ)ᵀ *ᵥ u = Pi.single i (1 : ℝ) := by
    dsimp [u]
    rw [mulVec_mulVec, hOl, one_mulVec]
  have hlam_eq : lam i = u ⬝ᵥ ((Mᵀ * M) *ᵥ u) := by
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, hOtu, dotProduct_mulVec, ← mulVec_transpose, hOtu]
    simp [dotProduct, Pi.single_apply]
  have hlam_le : lam i ≤ 1 := by
    have hMu_norm : ‖WithLp.toLp 2 (M *ᵥ u)‖ ≤ ‖M‖ := by
      have h0 := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 u)
      rw [WithLp.ofLp_toLp, hu_norm, mul_one] at h0
      exact h0
    have hMu_dot : u ⬝ᵥ ((Mᵀ * M) *ᵥ u) = ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        ← euclidean_norm_sq_eq_dotProduct (M *ᵥ u)]
    calc lam i
      _ = ‖WithLp.toLp 2 (M *ᵥ u)‖ ^ 2 := hlam_eq.trans hMu_dot
      _ ≤ ‖M‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hMu_norm 2
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hM_norm 2
      _ = 1 := one_pow 2
  have hinv_spec : (Mᵀ * M)⁻¹ = (O : Matrix (Fin N) (Fin N) ℝ) * diagonal (fun j ↦ (lam j)⁻¹) *
      (O : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    rw [hspec]
    exact inv_orthogonal_mul_diagonal_mul_transpose O (fun j ↦ (hlam_pos j).ne')
  have hinv_lam_eq : (lam i)⁻¹ = u ⬝ᵥ ((Mᵀ * M)⁻¹ *ᵥ u) := by
    rw [hinv_spec, ← mulVec_mulVec, ← mulVec_mulVec, hOtu, dotProduct_mulVec, ← mulVec_transpose,
      hOtu]
    simp [dotProduct, Pi.single_apply]
  have hMtM_inv : (Mᵀ * M)⁻¹ = M⁻¹ * (M⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
  have hinv_dot : u ⬝ᵥ ((Mᵀ * M)⁻¹ *ᵥ u) = ‖WithLp.toLp 2 ((M⁻¹)ᵀ *ᵥ u)‖ ^ 2 := by
    rw [hMtM_inv, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      ← euclidean_norm_sq_eq_dotProduct ((M⁻¹)ᵀ *ᵥ u)]
  have hMinvt_norm : ‖(M⁻¹)ᵀ‖ = ‖M⁻¹‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose M⁻¹
  have hMinvt_u_norm : ‖WithLp.toLp 2 ((M⁻¹)ᵀ *ᵥ u)‖ ≤ κ := by
    have h1 := Matrix.l2_opNorm_mulVec (M⁻¹)ᵀ (WithLp.toLp 2 u)
    rw [WithLp.ofLp_toLp, hu_norm, mul_one, hMinvt_norm] at h1
    exact h1.trans hMinv_norm
  have hinv_lam_le : (lam i)⁻¹ ≤ κ ^ 2 := by
    rw [hinv_lam_eq, hinv_dot]
    exact pow_le_pow_left₀ (norm_nonneg _) hMinvt_u_norm 2
  have hκ_pos : 0 < κ := by
    by_cases hM0 : M⁻¹ = 0
    · have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
      have h10 : (1 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
        rw [← mul_nonsing_inv M hdet, hM0, Matrix.mul_zero]
      have hcontra : (1 : ℝ) = 0 := by
        have hii := congrFun (congrFun h10 i) i
        simp at hii
      norm_num at hcontra
    · exact lt_of_lt_of_le (norm_pos_iff.mpr hM0) hMinv_norm
  have hκ2_le : κ ^ (-2 : ℤ) ≤ lam i := by
    rw [_root_.zpow_neg, show κ ^ (2 : ℤ) = κ ^ 2 by norm_cast]
    calc (κ ^ 2)⁻¹
      _ ≤ ((lam i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hlam_pos i)) hinv_lam_le
      _ = lam i := inv_inv (lam i)
  exact ⟨hκ2_le, hlam_le⟩

private lemma one_le_cond_of_norm_bounds {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    {κ : ℝ} (hM : IsUnit M) (hM_norm : ‖M‖ ≤ 1) (hMinv_norm : ‖M⁻¹‖ ≤ κ) :
    1 ≤ κ := by
  calc (1 : ℝ) ≤ M.l2CondNumber := one_le_l2CondNumber hM
    _ = ‖M‖ * ‖M⁻¹‖ := l2CondNumber_def M
    _ ≤ 1 * κ := mul_le_mul hM_norm hMinv_norm (norm_nonneg _) zero_le_one
    _ = κ := one_mul κ

private lemma posDef_transpose_mul_self {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : IsUnit M) :
    (Mᵀ * M).PosDef := by
  have hinj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.mpr hM
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    (Matrix.PosDef.one (n := Fin N) (R := ℝ)).conjTranspose_mul_mul_same hinj

/-- **Normal-equation Chebyshev solver relative error bound**: for invertible `M` with
`‖M‖ ≤ 1` and `‖M⁻¹‖ ≤ κ`,
`‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤`
`2 * exp (-d / κ) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖`,
and whenever `d ≥ Nat.ceil (κ * Real.log (2 / ξ))` (`0 < ξ ≤ 1`), the error is
`≤ ξ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖`. -/
theorem chebyshevNormalApprox_err {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (v : Fin N → ℝ) {κ : ℝ} {d : ℕ}
    (hM : IsUnit M) (hM_norm : ‖M‖ ≤ 1) (hMinv_norm : ‖M⁻¹‖ ≤ κ) :
    ‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤
        2 * Real.exp (-(d : ℝ) / κ) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ ∧
      ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 → Nat.ceil (κ * Real.log (2 / ξ)) ≤ d →
        ‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤
          ξ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ := by
  have hκ1 : 1 ≤ κ := one_le_cond_of_norm_bounds hM hM_norm hMinv_norm
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  obtain ⟨O, lam, hlam_pos, hspec⟩ :=
    (posDef_transpose_mul_self hM).exists_orthogonal_mul_diagonal_mul_transpose
  have hlam_mem : ∀ i, lam i ∈ Set.Icc (κ ^ (-2 : ℤ)) 1 := fun i ↦
    orthogonal_eigenvalues_mem_Icc hM hM_norm hMinv_norm hlam_pos hspec i
  have hdetM : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  have hv_eq : Mᵀ *ᵥ v = (Mᵀ * M) *ᵥ (M⁻¹ *ᵥ v) := by
    calc Mᵀ *ᵥ v = (Mᵀ * 1) *ᵥ v := by rw [Matrix.mul_one]
      _ = (Mᵀ * (M * M⁻¹)) *ᵥ v := by rw [mul_nonsing_inv M hdetM]
      _ = ((Mᵀ * M) * M⁻¹) *ᵥ v := by rw [Matrix.mul_assoc]
      _ = (Mᵀ * M) *ᵥ (M⁻¹ *ᵥ v) := (mulVec_mulVec _ _ _).symm
  let q := chebyshevInvApproxPoly κ d
  let w : Fin N → ℝ := M⁻¹ *ᵥ v
  have herr_vec : chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v =
      -(Polynomial.aeval (Mᵀ * M) (1 - Polynomial.X * q) *ᵥ w) := by
    rw [chebyshevNormalApprox_def, mul_comm Polynomial.X q, map_sub, map_one, map_mul,
      Polynomial.aeval_X, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← hv_eq, neg_sub]
  have hbound :
      ‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤
        2 * Real.exp (-(d : ℝ) / κ) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ := by
    rw [herr_vec, WithLp.toLp_neg, norm_neg, hspec, aeval_orthogonal_mul_diagonal_mul_transpose]
    refine euclidean_norm_orthogonal_mul_diagonal_mulVec_le O _ w (by positivity) fun i ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X]
    rcases eq_or_lt_of_le hκ1 with rfl | hκ_gt
    · have hlam_one : lam i = 1 := by
        have hmem := hlam_mem i
        simp only [_root_.one_zpow, Set.mem_Icc] at hmem
        linarith
      rw [hlam_one, one_mul]
      simp only [q, chebyshevInvApproxPoly_of_le_one le_rfl, Polynomial.eval_one, sub_self,
        abs_zero]
      positivity
    · exact (chebyshevInvApproxPoly_err d hκ_gt (hlam_mem i)).2
  refine ⟨hbound, fun {ξ} hξ0 _ hdξ ↦ ?_⟩
  have hceil : κ * Real.log (2 / ξ) ≤ (d : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hdξ)
  have hlog : Real.log (2 / ξ) ≤ (d : ℝ) / κ := (le_div_iff₀ hκ_pos).mpr (by linarith)
  have hneg : -(d : ℝ) / κ ≤ Real.log (ξ / 2) := by
    have hlog_inv : Real.log (ξ / 2) = -Real.log (2 / ξ) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv, neg_div]
    linarith
  have hexp_le : 2 * Real.exp (-(d : ℝ) / κ) ≤ ξ := by
    calc 2 * Real.exp (-(d : ℝ) / κ)
      _ ≤ 2 * Real.exp (Real.log (ξ / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hneg) (by norm_num)
      _ = 2 * (ξ / 2) := by rw [Real.exp_log (by positivity)]
      _ = ξ := by ring
  exact hbound.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))

/-- Unit-norm corollary of `chebyshevNormalApprox_err`: if `‖M‖ = 1` and `M.l2CondNumber ≤ κ`,
then `‖M⁻¹‖ ≤ κ` and the normal-equation Chebyshev error bounds hold. -/
theorem chebyshevNormalApprox_err_of_opNorm_eq_one {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (v : Fin N → ℝ) {κ : ℝ} {d : ℕ}
    (hM : IsUnit M) (hM_norm : ‖M‖ = 1) (hM_cond : M.l2CondNumber ≤ κ) :
    ‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤
        2 * Real.exp (-(d : ℝ) / κ) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ ∧
      ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 → Nat.ceil (κ * Real.log (2 / ξ)) ≤ d →
        ‖WithLp.toLp 2 (chebyshevNormalApprox M v κ d - M⁻¹ *ᵥ v)‖ ≤
          ξ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ :=
  chebyshevNormalApprox_err v hM hM_norm.le (by
    rwa [← one_mul ‖M⁻¹‖, ← hM_norm, ← l2CondNumber_def])

/-- Unnormalized Chebyshev solver error bound via operator-norm rescaling: for any invertible `M`
with `M.l2CondNumber ≤ κ`, normalizing `(M, v)` to `(‖M‖⁻¹ • M, ‖M‖⁻¹ • v)` achieves the same
`2 * exp (-d / κ)` and `ξ` relative error bounds against `M⁻¹ *ᵥ v`. -/
theorem chebyshevNormalApprox_scaled_err {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℝ}
    (v : Fin N → ℝ) {κ : ℝ} {d : ℕ} (hM : IsUnit M) (hM_cond : M.l2CondNumber ≤ κ) :
    let s : ℝ := ‖M‖⁻¹
    ‖WithLp.toLp 2 (chebyshevNormalApprox (s • M) (s • v) κ d - M⁻¹ *ᵥ v)‖ ≤
        2 * Real.exp (-(d : ℝ) / κ) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ ∧
      ∀ {ξ : ℝ}, 0 < ξ → ξ ≤ 1 → Nat.ceil (κ * Real.log (2 / ξ)) ≤ d →
        ‖WithLp.toLp 2 (chebyshevNormalApprox (s • M) (s • v) κ d - M⁻¹ *ᵥ v)‖ ≤
          ξ * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ := by
  intro s
  have h1le : 1 ≤ M.l2CondNumber := one_le_l2CondNumber hM
  have hM_pos : 0 < ‖M‖ := by
    by_contra hle
    have h0 : ‖M‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg M)
    rw [l2CondNumber_def, h0, zero_mul] at h1le
    linarith
  have hs_ne : s ≠ 0 := inv_ne_zero hM_pos.ne'
  have hs_unit : IsUnit (s • M) := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul]
    exact ((IsUnit.mk0 s hs_ne).pow (Fintype.card (Fin N))).mul
      (M.isUnit_iff_isUnit_det.mp hM)
  have hs_norm : ‖s • M‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
    exact inv_mul_cancel₀ hM_pos.ne'
  have hs_cond : (s • M).l2CondNumber ≤ κ := by
    rwa [l2CondNumber_smul_of_ne_zero M hs_ne]
  have hs_inv_mul : (s • M)⁻¹ *ᵥ (s • v) = M⁻¹ *ᵥ v := by
    have hinv : (s • M)⁻¹ = s⁻¹ • M⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hs_ne, one_smul,
        mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM)]
    rw [hinv, smul_mulVec, mulVec_smul, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  simpa only [hs_inv_mul] using
    chebyshevNormalApprox_err_of_opNorm_eq_one (s • v) hs_unit hs_norm hs_cond

end NormalEquationSolver

/-! ### 3. Line 1435 `Fin 2` Erratum and Unnormalized Conditioning Counterexamples -/

section AppendixBErrataWitnesses

/-- **Counterexample to literal `q(M^2) M v` (`sn-article.tex`, line 1435)**: for the orthogonal
rotation `M = !![0, -1; 1, 0]` and `v = ![1, 0]`, `M` is invertible with `‖M‖ = 1`, `‖M⁻¹‖ = 1`,
`M.l2CondNumber = 1`, and `chebyshevInvApproxPoly 1 1 = 1`. The repaired normal-equation formula
`chebyshevNormalApprox M v 1 1 = q(Mᵀ M) Mᵀ v` equals `M⁻¹ *ᵥ v = ![0, -1]` (error `0`), whereas
the paper's literal formula `q(M^2) M v` produces `![0, 1] ≠ M⁻¹ *ᵥ v` with Euclidean discrepancy
`2`. -/
theorem exists_literal_chebyshev_q_M2_erratum_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      IsUnit M ∧ ‖M‖ = 1 ∧ ‖M⁻¹‖ = 1 ∧ M.l2CondNumber = 1 ∧
      chebyshevInvApproxPoly 1 1 = 1 ∧
      chebyshevNormalApprox M v 1 1 = M⁻¹ *ᵥ v ∧
      (Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) = ![0, 1] ∧
      M⁻¹ *ᵥ v = ![0, -1] ∧
      (Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) ≠ M⁻¹ *ᵥ v ∧
      ‖WithLp.toLp 2
          ((Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) - M⁻¹ *ᵥ v)‖ =
        2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  let v : Fin 2 → ℝ := ![1, 0]
  have hMtM : Mᵀ * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hMMt : M * Mᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  have hM_unit : IsUnit M := isUnit_iff_exists_inv.mpr ⟨Mᵀ, hMMt⟩
  have hM_inv : M⁻¹ = Mᵀ := Matrix.inv_eq_right_inv hMMt
  have hM_norm : ‖M‖ = 1 := by
    have hsq : ‖M‖ ^ 2 = 1 := by
      calc ‖M‖ ^ 2 = ‖M‖ * ‖M‖ := sq _
        _ = ‖Mᴴ * M‖ := (l2_opNorm_conjTranspose_mul_self M).symm
        _ = ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
            rw [conjTranspose_eq_transpose_of_trivial, hMtM]
        _ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg M])
  have hMinv_norm : ‖M⁻¹‖ = 1 := by
    rw [hM_inv]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (l2_opNorm_conjTranspose M).trans hM_norm
  have hcond : M.l2CondNumber = 1 := by
    rw [l2CondNumber_def, hM_norm, hMinv_norm, mul_one]
  have hq : chebyshevInvApproxPoly 1 1 = 1 := chebyshevInvApproxPoly_of_le_one le_rfl 1
  have hgood : chebyshevNormalApprox M v 1 1 = M⁻¹ *ᵥ v := by
    rw [chebyshevNormalApprox_of_le_one M v le_rfl 1, hM_inv]
  have hbad : (Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) = ![0, 1] := by
    rw [hq, map_one, one_mulVec]
    ext i; fin_cases i <;> simp [M, v, mulVec, dotProduct, Fin.sum_univ_two]
  have htrue : M⁻¹ *ᵥ v = ![0, -1] := by
    rw [hM_inv]
    ext i; fin_cases i <;> simp [M, v, mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) ≠ M⁻¹ *ᵥ v := by
    rw [hbad, htrue]
    intro h
    have h1 := congrFun h 1
    norm_num at h1
  have hdist :
      ‖WithLp.toLp 2
          ((Polynomial.aeval (M * M) (chebyshevInvApproxPoly 1 1)) *ᵥ (M *ᵥ v) - M⁻¹ *ᵥ v)‖ =
        2 := by
    rw [hbad, htrue]
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [euclidean_norm_sq_eq_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨M, v, hM_unit, hM_norm, hMinv_norm, hcond, hq, hgood, hbad, htrue, hne, hdist⟩

/-- **Sharpness of `‖M⁻¹‖ ≤ κ` (or `‖M‖ = 1`) in `chebyshevNormalApprox_err`**:
without `‖M⁻¹‖ ≤ κ` or `‖M‖ = 1`, `IsUnit M`, `‖M‖ ≤ 1`, and `M.l2CondNumber ≤ κ` alone allow
`M = (1 / 10 : ℝ) • 1` (`‖M‖ = 1/10 ≤ 1`, `M.l2CondNumber = 1 ≤ 2`) to violate both the eigenvalue
interval `κ⁻² ≤ λ` and the `2 * exp (-d / κ)` relative error bound at `κ = 2`, `d = 2`. -/
theorem exists_chebyshevNormalApprox_err_fails_of_le_one_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      IsUnit M ∧ ‖M‖ ≤ 1 ∧ M.l2CondNumber ≤ 2 ∧
      2 * Real.exp (-(2 : ℝ) / 2) * ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ <
        ‖WithLp.toLp 2 (chebyshevNormalApprox M v 2 2 - M⁻¹ *ᵥ v)‖ := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let v : Fin 2 → ℝ := ![1, 0]
  have hM_unit : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, det_smul, det_one]
    norm_num
  have hM_norm : ‖M‖ = 1 / 10 := by
    have hM_diag : M = diagonal (fun _ : Fin 2 ↦ (1 / 10 : ℝ)) := by
      ext i j
      by_cases hij : i = j <;> simp [M, hij]
    rw [hM_diag, l2_opNorm_diagonal, Pi.norm_def]
    simp only [Finset.sup_const, Finset.univ_nonempty, coe_nnNorm, Real.norm_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  have hM_inv : M⁻¹ = (10 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [M]
  have hcond : M.l2CondNumber = 1 := by
    dsimp [M]
    rw [l2CondNumber_smul_of_ne_zero _ (by norm_num), l2CondNumber_one]
  have hMtM : Mᵀ * M = (1 / 100 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [M, transpose_smul, transpose_one, smul_mul_smul_comm, Matrix.mul_one]
    norm_num
  have haeval_sub :
      Polynomial.aeval (Mᵀ * M) (chebyshevInvApproxPoly 2 2) *ᵥ (Mᵀ *ᵥ v) - M⁻¹ *ᵥ v =
        -((1 - (1 / 100 : ℝ) * (chebyshevInvApproxPoly 2 2).eval (1 / 100 : ℝ)) •
          (M⁻¹ *ᵥ v)) := by
    have h1 : Polynomial.aeval (Mᵀ * M) (chebyshevInvApproxPoly 2 2) =
        ((chebyshevInvApproxPoly 2 2).eval (1 / 100 : ℝ)) •
          (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hMtM, ← Algebra.algebraMap_eq_smul_one,
        Polynomial.aeval_algebraMap_apply (Matrix (Fin 2) (Fin 2) ℝ) (1 / 100 : ℝ),
        Algebra.algebraMap_eq_smul_one, Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range]
      simp
    have hMtv : Mᵀ *ᵥ v = (1 / 100 : ℝ) • (M⁻¹ *ᵥ v) := by
      rw [hM_inv]
      simp only [M, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul]
      norm_num
    calc Polynomial.aeval (Mᵀ * M) (chebyshevInvApproxPoly 2 2) *ᵥ (Mᵀ *ᵥ v) - M⁻¹ *ᵥ v
      _ = ((chebyshevInvApproxPoly 2 2).eval (1 / 100) * (1 / 100)) • (M⁻¹ *ᵥ v) -
            (1 : ℝ) • (M⁻¹ *ᵥ v) := by
          rw [h1, hMtv, smul_mulVec, one_mulVec, smul_smul, one_smul]
      _ = ((chebyshevInvApproxPoly 2 2).eval (1 / 100) * (1 / 100) - 1) • (M⁻¹ *ᵥ v) :=
          (sub_smul _ _ _).symm
      _ = -((1 - (1 / 100 : ℝ) * (chebyshevInvApproxPoly 2 2).eval (1 / 100)) • (M⁻¹ *ᵥ v)) := by
          rw [← neg_smul]
          congr 1
          ring
  have heval_err : 1 - (1 / 100 : ℝ) * (chebyshevInvApproxPoly 2 2).eval (1 / 100 : ℝ) =
      24633 / 25625 := by
    have h1 := congrArg (fun p : ℝ[X] ↦ p.eval (1 / 100 : ℝ))
      (one_sub_mul_chebyshevInvApproxPoly_eq (by norm_num : (1 : ℝ) < 2) 2)
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_X,
      chebyshevRescaledPoly_eval] at h1
    rw [h1]
    have hT2 : Polynomial.Chebyshev.T ℝ (2 : ℕ) = 2 * Polynomial.X ^ 2 - 1 :=
      Polynomial.Chebyshev.T_two ℝ
    simp only [hT2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  have hw_pos : 0 < ‖WithLp.toLp 2 (M⁻¹ *ᵥ v)‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    have hvec := congrArg WithLp.ofLp h0
    simp only [WithLp.ofLp_zero] at hvec
    have h00 := congrFun hvec 0
    simp [hM_inv, v, smul_mulVec, one_mulVec] at h00
  have hexp_lt : 2 * Real.exp (-(2 : ℝ) / 2) < 24633 / 25625 := by
    have hbd := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      one_pow, abs_one, Nat.succ_eq_add_one] at hbd
    norm_num at hbd
    have hlo : (41 / 18 : ℝ) ≤ Real.exp 1 := by linarith [(abs_le.mp hbd).1]
    have hinv : (Real.exp 1)⁻¹ ≤ (41 / 18 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlo
    rw [show -(2 : ℝ) / 2 = -1 by ring, Real.exp_neg]
    linarith
  refine ⟨M, v, hM_unit, by linarith [hM_norm], by linarith [hcond], ?_⟩
  rw [chebyshevNormalApprox_def, haeval_sub, heval_err, WithLp.toLp_neg, norm_neg,
    WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  exact mul_lt_mul_of_pos_right hexp_lt hw_pos

end AppendixBErrataWitnesses

end Papers.arxiv_2312_11253
