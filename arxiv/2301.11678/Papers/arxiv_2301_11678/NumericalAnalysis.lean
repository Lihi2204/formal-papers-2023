module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Welzel, Raphael A. Hauser,
   "Approximating Higher-Order Derivative Tensors Using Secant Updates", arXiv:2301.11678 (v2),
   https://arxiv.org/abs/2301.11678, DOI: https://doi.org/10.1137/23M1549687 (SIAM J. Optim.
   2024). Original paper copyright (c) 2023-2024 Karl Welzel and Raphael A. Hauser, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11678.DerivativeAverages
public import Papers.arxiv_2301_11678.TensorNorms

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Numerical Experiments: Rosenbrock Derivatives, Secant Rounding, and Mixing

Formalization of the mathematical components in Section 6 (`work.tex:889–1020`) of
`arXiv:2301.11678v2`:

- **Two-dimensional Rosenbrock test function**: `rosenbrock`, `rosenbrock_def`,
  `contDiff_rosenbrock`, global minimality at `(1, 1)` (`rosenbrock_nonneg`,
  `rosenbrock_eq_zero_iff`), exact derivatives `iteratedFDeriv_rosenbrock_one`,
  `iteratedFDeriv_rosenbrock_two`, `iteratedFDeriv_rosenbrock_three`,
  `iteratedFDeriv_rosenbrock_three_basis`, and the discrepancy witness
  `rosenbrock_thirdDeriv_erratum_v2`.
- **Higham cancellation and two-error-term secant rounding bounds**:
  `abs_cancellation_error_le`, `abs_sub_perturbed_sub_le`, `frobNorm_entrywise_diff_sub_le`,
  `two_error_terms_secant_bound`, and `stationary_point_cancellation_bound`.
- **Directional mixing identity**: `norm_and_applyVec_orthonormal_mix`.

## Main declarations

- `Papers.«arxiv-2301.11678».rosenbrock`, `Papers.«arxiv-2301.11678».rosenbrock_def`,
  `Papers.«arxiv-2301.11678».contDiff_rosenbrock`,
  `Papers.«arxiv-2301.11678».rosenbrock_nonneg`,
  `Papers.«arxiv-2301.11678».rosenbrock_eq_zero_iff`.
- `Papers.«arxiv-2301.11678».iteratedFDeriv_rosenbrock_one`,
  `Papers.«arxiv-2301.11678».iteratedFDeriv_rosenbrock_two`,
  `Papers.«arxiv-2301.11678».iteratedFDeriv_rosenbrock_three`,
  `Papers.«arxiv-2301.11678».iteratedFDeriv_rosenbrock_three_basis`,
  `Papers.«arxiv-2301.11678».rosenbrock_thirdDeriv_erratum_v2`.
- `Papers.«arxiv-2301.11678».abs_cancellation_error_le`,
  `Papers.«arxiv-2301.11678».abs_sub_perturbed_sub_le`,
  `Papers.«arxiv-2301.11678».frobNorm_entrywise_diff_sub_le`,
  `Papers.«arxiv-2301.11678».two_error_terms_secant_bound`,
  `Papers.«arxiv-2301.11678».stationary_point_cancellation_bound`.
- `Papers.«arxiv-2301.11678».norm_and_applyVec_orthonormal_mix`.

## Source correspondence

- `arXiv:2301.11678v2`, Section 6:
  - Eq. (6.2) (`work.tex:902–915`): `rosenbrock`, `contDiff_rosenbrock`, `rosenbrock_nonneg`,
    `rosenbrock_eq_zero_iff`, `iteratedFDeriv_rosenbrock_one`, `iteratedFDeriv_rosenbrock_two`,
    `iteratedFDeriv_rosenbrock_three`, `iteratedFDeriv_rosenbrock_three_basis`,
    `rosenbrock_thirdDeriv_erratum_v2`.
  - Eq. (6.4) (`work.tex:948–951`): `abs_cancellation_error_le`, `abs_sub_perturbed_sub_le`.
  - Eq. (6.5) (`work.tex:941–959`, `965–967`): `frobNorm_entrywise_diff_sub_le`,
    `two_error_terms_secant_bound`, `stationary_point_cancellation_bound`.
  - Eq. (6.6) (`work.tex:1012–1015`): `norm_and_applyVec_orthonormal_mix`.

## Formalization notes

- `arXiv:2301.11678v2`, Section 6, Eq. (6.2) (`work.tex:906`): in the displayed third-derivative
  tensor `D^3 f(x, y)` for the two-dimensional Rosenbrock function
  `f(x, y) = (1 - x)^2 + 100(y - x^2)^2`, the `(1, 1, 1)` (0-indexed `(0, 0, 0)`) entry is printed
  as `-2400x`; the true third partial derivative is `+2400x` (`iteratedFDeriv_rosenbrock_three`,
  `rosenbrock_thirdDeriv_erratum_v2`).
-/

public section

namespace Papers.arxiv_2301_11678

open scoped Matrix InnerProductSpace

/-! ### Rosenbrock function and exact higher-order derivatives -/

section Rosenbrock

/-- The two-dimensional Rosenbrock function `f(x, y) = (1 - x)^2 + 100(y - x^2)^2` on
`EuclideanSpace ℝ (Fin 2)` (`work.tex:902`). -/
def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x 0) ^ 2 + 100 * (x 1 - x 0 ^ 2) ^ 2

theorem rosenbrock_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = (1 - x 0) ^ 2 + 100 * (x 1 - x 0 ^ 2) ^ 2 := by
  rfl

/-- Nonnegativity of `rosenbrock`. -/
theorem rosenbrock_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_def]; positivity

/-- `rosenbrock` vanishes uniquely at the global minimizer `(1, 1)` (`work.tex:915`). -/
theorem rosenbrock_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = 0 ↔ x = WithLp.toLp 2 ![1, 1] := by
  rw [rosenbrock_def]
  constructor
  · intro h
    have h1 : (1 - x 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - x 0 ^ 2)]
    have h2 : (x 1 - x 0 ^ 2) ^ 2 = 0 := by nlinarith [sq_nonneg (1 - x 0)]
    have hx0 : x 0 = 1 := by nlinarith [sq_eq_zero_iff.mp h1]
    have hx1 : x 1 = 1 := by nlinarith [sq_eq_zero_iff.mp h2, hx0]
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl; norm_num

private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single i 1)

private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := by
  simp [coordCLM, EuclideanSpace.inner_single_left]

private lemma contDiff_coord (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) = ⇑(coordCLM i) from
    funext fun x ↦ (coordCLM_apply i x).symm]
  exact (coordCLM i).contDiff

private lemma hasFDerivAt_coord (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) (coordCLM i) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i) = ⇑(coordCLM i) from
    funext fun y ↦ (coordCLM_apply i y).symm]
  exact (coordCLM i).hasFDerivAt

/-- Smoothness (`ContDiff ℝ ⊤`) of the two-dimensional Rosenbrock function. -/
theorem contDiff_rosenbrock : ContDiff ℝ ⊤ rosenbrock := by
  have hfn : rosenbrock = fun x ↦ (1 - x 0) ^ 2 + 100 * (x 1 - x 0 ^ 2) ^ 2 :=
    funext rosenbrock_def
  rw [hfn]
  exact ((contDiff_const.sub (contDiff_coord 0)).pow 2).add
    (contDiff_const.mul (((contDiff_coord 1).sub ((contDiff_coord 0).pow 2)).pow 2))

private lemma iteratedFDeriv_succ_apply_scalar {k : ℕ} (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ContDiff ℝ ⊤ f) (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin (k + 1) → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ (k + 1) f x u =
      fderiv ℝ (fun y ↦ iteratedFDeriv ℝ k f y (Fin.tail u)) x (u 0) := by
  rw [iteratedFDeriv_succ_apply_left,
    fderiv_continuousMultilinear_apply_const_apply (hf.differentiable_iteratedFDeriv (by simp) x)]

/-- Exact first derivative `D^1 rosenbrock x` (`work.tex:902–915`). -/
theorem iteratedFDeriv_rosenbrock_one (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 1 rosenbrock x u =
      (400 * x 0 ^ 3 - 400 * x 0 * x 1 + 2 * x 0 - 2) * u 0 0 +
        (200 * x 1 - 200 * x 0 ^ 2) * u 0 1 := by
  have hd0 := (hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord 0 x)
  have hd1 := (hasFDerivAt_coord 1 x).sub ((hasFDerivAt_coord 0 x).pow 2)
  have hfd_raw := (hd0.pow 2).add ((hd1.pow 2).const_mul (100 : ℝ))
  rw [iteratedFDeriv_one_apply]
  refine (congrArg (fun L ↦ L (u 0)) hfd_raw.fderiv).trans ?_
  simp [coordCLM_apply]
  ring

/-- Exact second derivative `D^2 rosenbrock x` (`work.tex:902–915`). -/
theorem iteratedFDeriv_rosenbrock_two (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 rosenbrock x u =
      (1200 * x 0 ^ 2 - 400 * x 1 + 2) * (u 0 0 * u 1 0) -
        400 * x 0 * (u 0 0 * u 1 1 + u 0 1 * u 1 0) +
        200 * (u 0 1 * u 1 1) := by
  rw [iteratedFDeriv_succ_apply_scalar rosenbrock contDiff_rosenbrock]
  have heq : (fun y ↦ iteratedFDeriv ℝ 1 rosenbrock y (Fin.tail u)) = fun y ↦
      (400 * y 0 ^ 3 - 400 * y 0 * y 1 + 2 * y 0 - 2) * u 1 0 +
        (200 * y 1 - 200 * y 0 ^ 2) * u 1 1 := funext fun y ↦ by
    rw [iteratedFDeriv_rosenbrock_one y (Fin.tail u)]; rfl
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have ha := ((((h0.pow 3).const_mul 400).sub (((h0.const_mul 400).mul h1))).add
    (h0.const_mul 2)).sub (hasFDerivAt_const 2 x)
  have hb := (h1.const_mul 200).sub ((h0.pow 2).const_mul 200)
  have hfd_raw := (ha.mul_const (u 1 0)).add (hb.mul_const (u 1 1))
  rw [heq]
  refine (congrArg (fun L ↦ L (u 0)) hfd_raw.fderiv).trans ?_
  simp [coordCLM_apply]
  ring

/-- Exact third derivative `D^3 rosenbrock x` for arbitrary directions `u` (`work.tex:904–913`). -/
theorem iteratedFDeriv_rosenbrock_three (x : EuclideanSpace ℝ (Fin 2))
    (u : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 rosenbrock x u =
      2400 * x 0 * (u 0 0 * u 1 0 * u 2 0) -
        400 * (u 0 0 * u 1 0 * u 2 1 + u 0 0 * u 1 1 * u 2 0 + u 0 1 * u 1 0 * u 2 0) := by
  rw [iteratedFDeriv_succ_apply_scalar rosenbrock contDiff_rosenbrock]
  have heq : (fun y ↦ iteratedFDeriv ℝ 2 rosenbrock y (Fin.tail u)) = fun y ↦
      (1200 * y 0 ^ 2 - 400 * y 1 + 2) * (u 1 0 * u 2 0) -
        400 * y 0 * (u 1 0 * u 2 1 + u 1 1 * u 2 0) +
        200 * (u 1 1 * u 2 1) := funext fun y ↦ by
    rw [iteratedFDeriv_rosenbrock_two y (Fin.tail u)]; rfl
  have h0 := hasFDerivAt_coord 0 x
  have h1 := hasFDerivAt_coord 1 x
  have ha := (((h0.pow 2).const_mul 1200).sub (h1.const_mul 400)).add (hasFDerivAt_const 2 x)
  have hb := (h0.const_mul 400).mul_const (u 1 0 * u 2 1 + u 1 1 * u 2 0)
  have hfd_raw := ((ha.mul_const (u 1 0 * u 2 0)).sub hb).add
    (hasFDerivAt_const (200 * (u 1 1 * u 2 1)) x)
  rw [heq]
  refine (congrArg (fun L ↦ L (u 0)) hfd_raw.fderiv).trans ?_
  simp [coordCLM_apply]
  ring

/-- All eight standard-basis entries of `D^3 rosenbrock x` (`work.tex:904–913`). Note that the
`(0, 0, 0)` entry is `+2400 * x 0` (correcting the `-2400x` misprint at `work.tex:906`). -/
theorem iteratedFDeriv_rosenbrock_three_basis (x : EuclideanSpace ℝ (Fin 2)) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    iteratedFDeriv ℝ 3 rosenbrock x ![e₀, e₀, e₀] = 2400 * x 0 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₀, e₀, e₁] = -400 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₀, e₁, e₀] = -400 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₁, e₀, e₀] = -400 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₀, e₁, e₁] = 0 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₁, e₀, e₁] = 0 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₁, e₁, e₀] = 0 ∧
      iteratedFDeriv ℝ 3 rosenbrock x ![e₁, e₁, e₁] = 0 := by
  intro e₀ e₁
  have he00 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
  have he01 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.single]
  have he10 : e₁ 0 = 0 := by simp [e₁, EuclideanSpace.single]
  have he11 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.single]
  simp [iteratedFDeriv_rosenbrock_three, he00, he01, he10, he11]

/-- Discrepancy witness for Section 6, Eq. (6.2) (`work.tex:906`): at `x_star = (1, 1)`, the
`(0, 0, 0)` entry of `D^3 rosenbrock x_star` is `2400 ≠ -2400`. -/
theorem rosenbrock_thirdDeriv_erratum_v2 :
    let x_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    iteratedFDeriv ℝ 3 rosenbrock x_star ![e₀, e₀, e₀] = 2400 ∧
      iteratedFDeriv ℝ 3 rosenbrock x_star ![e₀, e₀, e₀] ≠ -2400 := by
  intro x_star e₀
  have h := (iteratedFDeriv_rosenbrock_three_basis x_star).1
  have hx0 : x_star 0 = 1 := rfl
  rw [hx0, mul_one] at h
  exact ⟨h, by rw [h]; norm_num⟩

end Rosenbrock

/-! ### Higham cancellation and two-error-term secant rounding bounds -/

section SecantRoundingBounds

/-- Higham's scalar subtraction cancellation bound (Eq. (6.4), `work.tex:948–951`):
`|-a Δa + b Δb| ≤ δ (|a| + |b|)` whenever `|Δa| ≤ δ` and `|Δb| ≤ δ`. -/
theorem abs_cancellation_error_le {a b Δa Δb δ : ℝ} (hΔa : |Δa| ≤ δ) (hΔb : |Δb| ≤ δ) :
    |-(a * Δa) + b * Δb| ≤ δ * (|a| + |b|) := by
  calc
    |-(a * Δa) + b * Δb| ≤ |-(a * Δa)| + |b * Δb| := abs_add_le _ _
    _ = |a| * |Δa| + |b| * |Δb| := by rw [abs_neg, abs_mul, abs_mul]
    _ ≤ |a| * δ + |b| * δ := by
      gcongr
    _ = δ * (|a| + |b|) := by ring

/-- Perturbed subtraction bound (Eq. (6.4), `work.tex:948–951`): subtracting
`b * (1 + Δb)` from `a * (1 + Δa)` incurs absolute error at most `δ * (|a| + |b|)`. -/
theorem abs_sub_perturbed_sub_le {a b Δa Δb δ : ℝ} (hΔa : |Δa| ≤ δ) (hΔb : |Δb| ≤ δ) :
    |(a * (1 + Δa) - b * (1 + Δb)) - (a - b)| ≤ δ * (|a| + |b|) := by
  have heq : (a * (1 + Δa) - b * (1 + Δb)) - (a - b) = -(-(a * Δa) + b * Δb) := by ring
  rw [heq, abs_neg]
  exact abs_cancellation_error_le hΔa hΔb

/-- Frobenius norm bound from entrywise cancellation bounds (`work.tex:954–958`): if
`|E_hat e_I| ≤ ε_mach * (|A e_I| + |B e_I|)` for every standard-basis tuple `I`, then
`frobNorm E_hat ≤ √2 * ε_mach * (frobNorm A + frobNorm B)`. -/
theorem frobNorm_entrywise_diff_sub_le {n p : ℕ} (A B E_hat : Tensor n p) {ε_mach : ℝ}
    (hε : 0 ≤ ε_mach)
    (hE : ∀ I : Fin p → Fin n,
      |E_hat (fun j ↦ EuclideanSpace.single (I j) 1)| ≤
        ε_mach * (|A (fun j ↦ EuclideanSpace.single (I j) 1)| +
          |B (fun j ↦ EuclideanSpace.single (I j) 1)|)) :
    frobNorm E_hat ≤ Real.sqrt 2 * ε_mach * (frobNorm A + frobNorm B) := by
  refine (sq_le_sq₀ (frobNorm_nonneg E_hat)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε)
      (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)))).mp ?_
  have hsum_sq :
      frobNorm E_hat ^ 2 ≤ 2 * ε_mach ^ 2 * (frobNorm A ^ 2 + frobNorm B ^ 2) := by
    rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    set e := E_hat (fun j ↦ EuclideanSpace.single (I j) 1)
    set a := A (fun j ↦ EuclideanSpace.single (I j) 1)
    set b := B (fun j ↦ EuclideanSpace.single (I j) 1)
    have hI : |e| ≤ ε_mach * (|a| + |b|) := hE I
    have hsq1 : e ^ 2 ≤ (ε_mach * (|a| + |b|)) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg e) hI 2
    have hsq2 : (|a| + |b|) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    calc
      e ^ 2 ≤ ε_mach ^ 2 * (|a| + |b|) ^ 2 := by simpa [mul_pow] using hsq1
      _ ≤ ε_mach ^ 2 * (2 * (a ^ 2 + b ^ 2)) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
      _ = 2 * ε_mach ^ 2 * (a ^ 2 + b ^ 2) := by ring
  have hnorm_sq : frobNorm A ^ 2 + frobNorm B ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    nlinarith [frobNorm_nonneg A, frobNorm_nonneg B]
  calc
    frobNorm E_hat ^ 2 ≤ 2 * ε_mach ^ 2 * (frobNorm A ^ 2 + frobNorm B ^ 2) := hsum_sq
    _ ≤ 2 * ε_mach ^ 2 * (frobNorm A + frobNorm B) ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    _ = (Real.sqrt 2 * ε_mach * (frobNorm A + frobNorm B)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Two-error-term secant rounding bound (Eq. (6.5), `work.tex:941–959`):
decomposes `(‖s‖⁻¹) • D_hat` into the true directional derivative `D^p f(x)[s_dir]`, secant
truncation error `ΔD` bounded in operator `2`-norm by `(L / 2) * ‖s‖` (and in Frobenius norm by
`√(n^(p-1)) * (L / 2) * ‖s‖`), and finite-precision cancellation error `ΔD_hat` bounded in
Frobenius norm by `√2 * ε_mach * (‖D^{p-1} f(x+s)‖_F + ‖D^{p-1} f(x)‖_F) / ‖s‖`. -/
theorem two_error_terms_secant_bound {n p : ℕ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hf : ContDiff ℝ p f)
    (hlip : Optimization.HasLipschitzIteratedFDeriv f p L)
    (x : EuclideanSpace ℝ (Fin n)) {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0)
    {ε_mach : ℝ} (hε : 0 ≤ ε_mach) (D_hat : Tensor n (p - 1))
    (hD_hat : ∀ I : Fin (p - 1) → Fin n,
      |(D_hat - (iteratedFDeriv ℝ (p - 1) f (x + s) - iteratedFDeriv ℝ (p - 1) f x))
          (fun j ↦ EuclideanSpace.single (I j) 1)| ≤
        ε_mach * (|iteratedFDeriv ℝ (p - 1) f (x + s) (fun j ↦ EuclideanSpace.single (I j) 1)| +
          |iteratedFDeriv ℝ (p - 1) f x (fun j ↦ EuclideanSpace.single (I j) 1)|)) :
    let s_dir : EuclideanSpace ℝ (Fin n) := (‖s‖⁻¹) • s
    let D_exact : Tensor n (p - 1) :=
      iteratedFDeriv ℝ (p - 1) f (x + s) - iteratedFDeriv ℝ (p - 1) f x
    let ΔD : Tensor n (p - 1) :=
      (‖s‖⁻¹) • D_exact -
        applyVec (castOrder (by omega : p = (p - 1) + 1) (iteratedFDeriv ℝ p f x)) s_dir
    let ΔD_hat : Tensor n (p - 1) := (‖s‖⁻¹) • (D_hat - D_exact)
    (‖s‖⁻¹) • D_hat =
        applyVec (castOrder (by omega : p = (p - 1) + 1) (iteratedFDeriv ℝ p f x)) s_dir +
          ΔD + ΔD_hat ∧
      ‖ΔD‖ ≤ (L / 2) * ‖s‖ ∧
      frobNorm ΔD ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * (L / 2) * ‖s‖ ∧
      frobNorm ΔD_hat ≤
        Real.sqrt 2 * ε_mach *
          (frobNorm (iteratedFDeriv ℝ (p - 1) f (x + s)) +
            frobNorm (iteratedFDeriv ℝ (p - 1) f x)) / ‖s‖ := by
  intro s_dir D_exact ΔD ΔD_hat
  have h1 : (‖s‖⁻¹) • D_hat =
      applyVec (castOrder (by omega : p = (p - 1) + 1) (iteratedFDeriv ℝ p f x)) s_dir +
        ΔD + ΔD_hat := by
    simp only [ΔD, ΔD_hat]
    rw [add_assoc, sub_add_eq_add_sub, add_sub_cancel, ← smul_add, add_sub_cancel]
  have h2_op : ‖ΔD‖ ≤ (L / 2) * ‖s‖ := by
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hf_succ : ContDiff ℝ (q + 1) f := by exact_mod_cast hf
    have hftc : applyVec (averagedDerivTensor f (q + 1) x s) s =
        iteratedFDeriv ℝ (q + 1 - 1) f (x + s) - iteratedFDeriv ℝ (q + 1 - 1) f x := by
      simpa [castOrder_rfl] using applyVec_averagedDerivTensor hp hf x s
    have hΔD_eq : ΔD =
        applyVec (averagedDerivTensor f (q + 1) x s - iteratedFDeriv ℝ (q + 1) f x) s_dir := by
      dsimp only [ΔD, D_exact]
      rw [← hftc, ← applyVec_smul_right]
      simp only [castOrder_rfl]
      rw [← applyVec_sub_left]
    rw [hΔD_eq]
    exact norm_applyVec_averagedDerivTensor_sub_unit_le hf_succ hlip x hs
  have h2_frob : frobNorm ΔD ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * (L / 2) * ‖s‖ := by
    calc
      frobNorm ΔD ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * ‖ΔD‖ := frobNorm_le_sqrt_pow_mul_opNorm ΔD
      _ ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * ((L / 2) * ‖s‖) :=
        mul_le_mul_of_nonneg_left h2_op (Real.sqrt_nonneg _)
      _ = Real.sqrt ((n : ℝ) ^ (p - 1)) * (L / 2) * ‖s‖ := by ring
  have h3 : frobNorm ΔD_hat ≤
      Real.sqrt 2 * ε_mach *
        (frobNorm (iteratedFDeriv ℝ (p - 1) f (x + s)) +
          frobNorm (iteratedFDeriv ℝ (p - 1) f x)) / ‖s‖ := by
    dsimp only [ΔD_hat]
    rw [frobNorm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg s)), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (frobNorm_entrywise_diff_sub_le _ _ _ hε hD_hat) (norm_nonneg s)
  exact ⟨h1, h2_op, h2_frob, h3⟩

/-- Stationary-point cancellation exception (`work.tex:965–967`): if `D^{p-1} f(x_*) = 0` and
`D^{p-1} f` is `M`-Lipschitz, then
`‖D^{p-1} f(x + s)‖_F + ‖D^{p-1} f(x)‖_F ≤ √(n^(p-1)) * M * (‖x + s - x_*‖ + ‖x - x_*‖)`. -/
theorem stationary_point_cancellation_bound {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hlip : Optimization.HasLipschitzIteratedFDeriv f (p - 1) M)
    {x_star : EuclideanSpace ℝ (Fin n)} (hx_star : iteratedFDeriv ℝ (p - 1) f x_star = 0)
    (x s : EuclideanSpace ℝ (Fin n)) :
    frobNorm (iteratedFDeriv ℝ (p - 1) f (x + s)) + frobNorm (iteratedFDeriv ℝ (p - 1) f x) ≤
      Real.sqrt ((n : ℝ) ^ (p - 1)) * M * (‖x + s - x_star‖ + ‖x - x_star‖) := by
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n),
      frobNorm (iteratedFDeriv ℝ (p - 1) f z) ≤
        Real.sqrt ((n : ℝ) ^ (p - 1)) * M * ‖z - x_star‖ := fun z ↦ by
    have hop : ‖iteratedFDeriv ℝ (p - 1) f z‖ ≤ M * ‖z - x_star‖ := by
      simpa [hx_star] using hlip.norm_sub_le z x_star
    calc
      frobNorm (iteratedFDeriv ℝ (p - 1) f z)
          ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * ‖iteratedFDeriv ℝ (p - 1) f z‖ :=
            frobNorm_le_sqrt_pow_mul_opNorm _
      _ ≤ Real.sqrt ((n : ℝ) ^ (p - 1)) * (M * ‖z - x_star‖) :=
            mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _)
      _ = Real.sqrt ((n : ℝ) ^ (p - 1)) * M * ‖z - x_star‖ := by ring
  exact (add_le_add (hpt (x + s)) (hpt x)).trans_eq (by ring)

end SecantRoundingBounds

/-! ### Directional mixing identity in an orthonormal two-vector basis -/

section SubspaceMixing

/-- Orthonormal directional mixing identity (`work.tex:1012–1015`): for orthonormal `u₁, u₂` and
`lam₁^2 + lam₂^2 = 1`, `s_dir = lam₁ • u₁ + lam₂ • u₂` has unit norm and satisfies
`C[s_dir] = lam₁ • C[u₁] + lam₂ • C[u₂]`. -/
theorem norm_and_applyVec_orthonormal_mix {n p : ℕ} (C : Tensor n (p + 1))
    {u₁ u₂ : EuclideanSpace ℝ (Fin n)} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0) {lam₁ lam₂ : ℝ} (hlam : lam₁ ^ 2 + lam₂ ^ 2 = 1) :
    let s_dir : EuclideanSpace ℝ (Fin n) := lam₁ • u₁ + lam₂ • u₂
    ‖s_dir‖ = 1 ∧ applyVec C s_dir = lam₁ • applyVec C u₁ + lam₂ • applyVec C u₂ := by
  intro s_dir
  have hnorm : ‖s_dir‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg s_dir) zero_le_one).mp ?_
    dsimp only [s_dir]
    rw [norm_add_sq_real, norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hu₁₂, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    linarith
  have happly : applyVec C s_dir = lam₁ • applyVec C u₁ + lam₂ • applyVec C u₂ := by
    dsimp only [s_dir]
    rw [applyVec_add_right, applyVec_smul_right, applyVec_smul_right]
  exact ⟨hnorm, happly⟩

end SubspaceMixing

end Papers.arxiv_2301_11678
