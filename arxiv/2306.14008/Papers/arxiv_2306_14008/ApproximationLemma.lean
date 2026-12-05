module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu
   Van Nguyen, Qingqing Wu, Antti Tolli, Symeon Chatzinotas, Markku Juntti, "Fairness
   Enhancement of UAV Systems with Hybrid Active-Passive RIS", arXiv:2306.14008 (v1),
   https://arxiv.org/abs/2306.14008. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SuccessiveConvex.Majorants
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First-Order Convex Majorants for Hybrid Active-Passive RIS UAV Optimization

Formalization of Lemma 1 (`\label{lemma_approx}`, lines 201–226 of `arXiv:2306.14008v1`) from
Nhan Thanh Nguyen, Van-Dinh Nguyen, Hieu Van Nguyen, Qingqing Wu, Antti Tölli, Symeon
Chatzinotas, and Markku Juntti, *"Fairness Enhancement of UAV Systems with Hybrid Active-Passive
RIS"*, establishing global convex upper bounds and tightness identities for the five classes of
nonconvex terms appearing in the static and mobile UAV fairness problems:

1. **Concave power term**: `fPow x c = -(x ^ c)` on `ℝ_{++}` for `1 < c` or `c < 0`, majorized by
   the affine tangent bound `FPow x c x₀ = (c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x`.
2. **Concave quadratic term**: `fQua x c = -(‖x - c‖ ^ 2)` on `ℂ^n`, majorized by the
   Hermitian real-part tangent bound `FQua x c x₀ = 2 * Re ⟪c - x₀, x - x₀⟫ - ‖x₀ - c‖ ^ 2`.
3. **Positive bilinear term**: `fBil x y 1 = x * y`, majorized on `ℝ × ℝ` around
   `(x₀, y₀) ∈ ℝ_{++}^2` by `FBilPos x y x₀ y₀ = ((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2`.
4. **Negative bilinear term**: `fBil x y (-1) = -(x * y)`, majorized on `ℝ × ℝ` around `(x₀, y₀)` by
   `FBilNeg x y x₀ y₀ = (x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2`.
5. **Negative quadratic-over-linear term**: `fQol x y C = -(Re (xᴴ C x) / y)` for `C ⪰ 0` and
   `y > 0`, majorized on `ℂ^n × ℝ` around `(x₀, y₀)` (`y₀ > 0`) by the linear tangent bound
   `FQol x y C x₀ y₀ = (Re (x₀ᴴ C x₀) / y₀ ^ 2) * y - 2 * Re (x₀ᴴ C x) / y₀`.

## Main declarations

- **Power majorization**: `Papers.arxiv_2306_14008.fPow`, `Papers.arxiv_2306_14008.fPow_def`,
  `Papers.arxiv_2306_14008.fPow_apply`, `Papers.arxiv_2306_14008.FPow`,
  `Papers.arxiv_2306_14008.FPow_def`, `Papers.arxiv_2306_14008.FPow_apply`,
  `Papers.arxiv_2306_14008.FPow_self`, `Papers.arxiv_2306_14008.lemma_approx_power`,
  `Papers.arxiv_2306_14008.lemma_approx_power_eq_iff`, `Papers.arxiv_2306_14008.convexOn_FPow`.
- **Negative squared-norm majorization and complex transpose erratum**:
  `Papers.arxiv_2306_14008.fQua`, `Papers.arxiv_2306_14008.fQua_def`,
  `Papers.arxiv_2306_14008.fQua_apply`, `Papers.arxiv_2306_14008.FQua`,
  `Papers.arxiv_2306_14008.FQua_def`, `Papers.arxiv_2306_14008.FQua_apply`,
  `Papers.arxiv_2306_14008.FQua_eq_re_sum`, `Papers.arxiv_2306_14008.FQua_self`,
  `Papers.arxiv_2306_14008.lemma_approx_norm_square`,
  `Papers.arxiv_2306_14008.lemma_approx_norm_square_eq_iff`,
  `Papers.arxiv_2306_14008.convexOn_FQua`, `Papers.arxiv_2306_14008.FQuaLiteral`,
  `Papers.arxiv_2306_14008.FQuaLiteral_def`, `Papers.arxiv_2306_14008.FQuaLiteral_apply`,
  `Papers.arxiv_2306_14008.FQuaLiteral_real_eq`,
  `Papers.arxiv_2306_14008.fQuaLiteral_counterexample`.
- **Bilinear majorization**: `Papers.arxiv_2306_14008.fBil`,
  `Papers.arxiv_2306_14008.fBil_def`, `Papers.arxiv_2306_14008.fBil_apply`,
  `Papers.arxiv_2306_14008.FBilPos`, `Papers.arxiv_2306_14008.FBilPos_def`,
  `Papers.arxiv_2306_14008.FBilPos_apply`, `Papers.arxiv_2306_14008.FBilPos_self`,
  `Papers.arxiv_2306_14008.lemma_approx_bil_pos`,
  `Papers.arxiv_2306_14008.lemma_approx_bil_pos_eq_iff`,
  `Papers.arxiv_2306_14008.convexOn_FBilPos`, `Papers.arxiv_2306_14008.FBilNeg`,
  `Papers.arxiv_2306_14008.FBilNeg_def`, `Papers.arxiv_2306_14008.FBilNeg_apply`,
  `Papers.arxiv_2306_14008.FBilNeg_self`, `Papers.arxiv_2306_14008.lemma_approx_bil_neg`,
  `Papers.arxiv_2306_14008.lemma_approx_bil_neg_eq_iff`,
  `Papers.arxiv_2306_14008.convexOn_FBilNeg`.
- **Quadratic-over-linear majorization**: `Papers.arxiv_2306_14008.fQol`,
  `Papers.arxiv_2306_14008.fQol_def`, `Papers.arxiv_2306_14008.fQol_apply`,
  `Papers.arxiv_2306_14008.FQol`, `Papers.arxiv_2306_14008.FQol_def`,
  `Papers.arxiv_2306_14008.FQol_apply`, `Papers.arxiv_2306_14008.FQol_eq_dotProduct`,
  `Papers.arxiv_2306_14008.FQol_self`, `Papers.arxiv_2306_14008.lemma_approx_qol`,
  `Papers.arxiv_2306_14008.convexOn_FQol`,
  `Papers.arxiv_2306_14008.qol_not_psd_counterexample`,
  `Papers.arxiv_2306_14008.lemma_approx_qol_witness`.

## Source correspondence

Corresponds to Section II-C, Lemma 1 (`\label{lemma_approx}`, lines 201–226) and equations
`\eqref{approx_power}`–`\eqref{approx_qol}` of `main.tex`
(`arXiv:2306.14008v1`).

## Formalization Notes

1. **Complex transpose in equation `(7b)` (`\label{approx_norm_square}`, line 216 of
   `arXiv:2306.14008v1`)**: For $\mathbf{x}, \mathbf{c}, \mathbf{x}_0 \in \mathbb{C}^n$, the
   source writes $F_{\mathtt{qua}}(\mathbf{x}; \mathbf{c}, \mathbf{x}_0) \triangleq
   2(\mathbf{c} - \mathbf{x}_0)^\mathsf{T}(\mathbf{x} - \mathbf{x}_0) -
   \|\mathbf{x}_0 - \mathbf{c}\|^2$ (`FQuaLiteral`) using the plain transpose rather than the
   real part of the Hermitian inner product
   $2\mathrm{Re}\{(\mathbf{c} - \mathbf{x}_0)^\mathsf{H}(\mathbf{x} - \mathbf{x}_0)\} -
   \|\mathbf{x}_0 - \mathbf{c}\|^2$ (`FQua`). Over $\mathbb{C}^n$, `FQuaLiteral` can have nonzero
   imaginary part (e.g. $-2$ at $n = 1$, $c = 0$, $x_0 = j$, $x_1 = 1$), and even when real-valued
   it can strictly underestimate $f_{\mathtt{qua}}(\mathbf{x}; \mathbf{c})$ (e.g. $-3 < 0$ at
   $n = 1$, $c = 0$, $x_0 = j$, $x = 0$), as proven in `fQuaLiteral_counterexample`. When all
   vectors have zero imaginary parts, `FQuaLiteral` coincides with `FQua` (`FQuaLiteral_real_eq`).
2. **Positive semidefiniteness hypothesis in equation `(7e)` (`\label{approx_qol}`, lines 211
   and 222 of `arXiv:2306.14008v1`)**: The source states the quadratic-over-linear bound for a
   general matrix $\mathbf{C} \in \mathbb{C}^{n \times n}$ without explicitly listing
   $\mathbf{C} \succeq \mathbf{0}$ in Lemma 1 (though every matrix instance in Sections III–IV
   is Hermitian positive semidefinite). Without `C.PosSemidef`, the bound can fail even for
   Hermitian matrices, as shown in `qol_not_psd_counterexample`. (In addition, the source swaps
   the internal `\label` tags `\label{approx_bil_neg}` and `\label{approx_bil_pos}` on lines 218
   and 220.)
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2306_14008

/-! ### 1. Power function and affine majorant -/

section PowerApproximation

/-- Concave power objective `-(x ^ c)` for `x > 0` and `c > 1` or `c < 0`. -/
noncomputable def fPow (x c : ℝ) : ℝ := -(x ^ c)

lemma fPow_def (x c : ℝ) : fPow x c = -(x ^ c) := rfl

@[simp, grind =]
lemma fPow_apply (x c : ℝ) : fPow x c = -(x ^ c) := rfl

/-- First-order affine upper bound `(c - 1) * x₀ ^ c - c * x₀ ^ (c - 1) * x` for `fPow` around
`x₀`. -/
noncomputable def FPow (x c x₀ : ℝ) : ℝ := Optimization.powerMajorant x x₀ c

lemma FPow_def (x c x₀ : ℝ) : FPow x c x₀ = Optimization.powerMajorant x x₀ c := rfl

@[simp, grind =]
lemma FPow_apply (x c x₀ : ℝ) : FPow x c x₀ = Optimization.powerMajorant x x₀ c := rfl

/-- Tightness of `FPow` at the expansion point `x = x₀` for `0 < x₀`. -/
theorem FPow_self {x₀ : ℝ} (hx₀ : 0 < x₀) (c : ℝ) :
    FPow x₀ c x₀ = fPow x₀ c := by
  rw [FPow_apply, fPow_apply]
  exact Optimization.powerMajorant_self hx₀ c

/-- Global majorization `fPow x c ≤ FPow x c x₀` for `0 < x`, `0 < x₀`, and `1 < c ∨ c < 0`. -/
theorem lemma_approx_power {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀)
    (hc : 1 < c ∨ c < 0) :
    fPow x c ≤ FPow x c x₀ := by
  rw [fPow_apply, FPow_apply]
  exact Optimization.neg_rpow_le_powerMajorant hx hx₀ hc

/-- Equality characterization in `lemma_approx_power`: equality holds iff `x = x₀`. -/
theorem lemma_approx_power_eq_iff {x x₀ c : ℝ} (hx : 0 < x) (hx₀ : 0 < x₀)
    (hc : 1 < c ∨ c < 0) :
    fPow x c = FPow x c x₀ ↔ x = x₀ := by
  rw [fPow_apply, FPow_apply]
  exact Optimization.neg_rpow_eq_powerMajorant_iff hx hx₀ hc

/-- Global convexity of `x ↦ FPow x c x₀` on `ℝ`. -/
theorem convexOn_FPow (c x₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ FPow x c x₀) := by
  simp_rw [FPow_apply]
  exact Optimization.convexOn_powerMajorant x₀ c

end PowerApproximation

/-! ### 2. Negative squared-norm majorant and complex transpose erratum -/

section NormSquareApproximation

/-- Concave negative squared-norm objective `-(‖x - c‖ ^ 2)` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def fQua {n : ℕ} (x c : EuclideanSpace ℂ (Fin n)) : ℝ := -(‖x - c‖ ^ 2)

lemma fQua_def {n : ℕ} (x c : EuclideanSpace ℂ (Fin n)) :
    fQua x c = -(‖x - c‖ ^ 2) := rfl

@[simp, grind =]
lemma fQua_apply {n : ℕ} (x c : EuclideanSpace ℂ (Fin n)) :
    fQua x c = -(‖x - c‖ ^ 2) := rfl

/-- Repaired first-order Hermitian real-part tangent majorant for `fQua` around `x₀`. -/
noncomputable def FQua {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Optimization.negNormSqMajorant (𝕜 := ℂ) x x₀ c

lemma FQua_def {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    FQua x c x₀ = Optimization.negNormSqMajorant (𝕜 := ℂ) x x₀ c := rfl

@[simp, grind =]
lemma FQua_apply {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    FQua x c x₀ = Optimization.negNormSqMajorant (𝕜 := ℂ) x x₀ c := rfl

/-- Coordinate sum formula for `FQua` in terms of conjugate inner-product coordinates. -/
theorem FQua_eq_re_sum {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    FQua x c x₀ = 2 * (∑ i, star (c i - x₀ i) * (x i - x₀ i)).re - ‖x₀ - c‖ ^ 2 := by
  rw [FQua_apply, Optimization.negNormSqMajorant_apply (𝕜 := ℂ)]
  have hinner :
      RCLike.re ⟪c - x₀, x - x₀⟫_ℂ = (∑ i, star (c i - x₀ i) * (x i - x₀ i)).re := by
    have hsum : ⟪c - x₀, x - x₀⟫_ℂ = ∑ i, star (c i - x₀ i) * (x i - x₀ i) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, PiLp.sub_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    rfl
  rw [hinner]

/-- Tightness of `FQua` at the expansion point `x = x₀`. -/
theorem FQua_self {n : ℕ} (x₀ c : EuclideanSpace ℂ (Fin n)) :
    FQua x₀ c x₀ = fQua x₀ c := by
  rw [FQua_apply, fQua_apply]
  exact Optimization.negNormSqMajorant_self (𝕜 := ℂ) x₀ c

/-- Global majorization `fQua x c ≤ FQua x c x₀` on `EuclideanSpace ℂ (Fin n)`. -/
theorem lemma_approx_norm_square {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    fQua x c ≤ FQua x c x₀ := by
  rw [fQua_apply, FQua_apply]
  exact Optimization.neg_norm_sub_sq_le (𝕜 := ℂ) x x₀ c

/-- Equality characterization in `lemma_approx_norm_square`: equality holds iff `x = x₀`. -/
theorem lemma_approx_norm_square_eq_iff {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    fQua x c = FQua x c x₀ ↔ x = x₀ := by
  rw [fQua_apply, FQua_apply]
  exact Optimization.neg_norm_sub_sq_eq_iff (𝕜 := ℂ) x x₀ c

/-- Global convexity of `x ↦ FQua x c x₀` on `EuclideanSpace ℂ (Fin n)`. -/
theorem convexOn_FQua {n : ℕ} (c x₀ : EuclideanSpace ℂ (Fin n)) :
    ConvexOn ℝ Set.univ (fun x ↦ FQua x c x₀) := by
  simp_rw [FQua_apply]
  exact Optimization.convexOn_negNormSqMajorant (𝕜 := ℂ) x₀ c

/-- Literal complex-valued transpose formula
`2 * ∑ i, (c i - x₀ i) * (x i - x₀ i) - ‖x₀ - c‖ ^ 2` printed in the source preprint. -/
noncomputable def FQuaLiteral {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) : ℂ :=
  2 * (∑ i, (c i - x₀ i) * (x i - x₀ i)) - ((‖x₀ - c‖ ^ 2 : ℝ) : ℂ)

lemma FQuaLiteral_def {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    FQuaLiteral x c x₀ =
      2 * (∑ i, (c i - x₀ i) * (x i - x₀ i)) - ((‖x₀ - c‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma FQuaLiteral_apply {n : ℕ} (x c x₀ : EuclideanSpace ℂ (Fin n)) :
    FQuaLiteral x c x₀ =
      2 * (∑ i, (c i - x₀ i) * (x i - x₀ i)) - ((‖x₀ - c‖ ^ 2 : ℝ) : ℂ) := rfl

/-- When `x`, `c`, and `x₀` have real entries, `FQuaLiteral` has zero imaginary part and its
real part equals `FQua`. -/
theorem FQuaLiteral_real_eq {n : ℕ} {x c x₀ : EuclideanSpace ℂ (Fin n)}
    (hx : ∀ i, (x i).im = 0) (hc : ∀ i, (c i).im = 0) (hx₀ : ∀ i, (x₀ i).im = 0) :
    (FQuaLiteral x c x₀).re = FQua x c x₀ ∧ (FQuaLiteral x c x₀).im = 0 := by
  have hstar : ∀ i, star (c i - x₀ i) = c i - x₀ i := fun i ↦ by
    rw [RCLike.star_def, Complex.conj_eq_iff_im]
    simp [hc i, hx₀ i]
  have him : ∀ i, ((c i - x₀ i) * (x i - x₀ i)).im = 0 := fun i ↦ by
    simp [Complex.mul_im, hc i, hx₀ i, hx i]
  constructor
  · rw [FQuaLiteral_apply, FQua_eq_re_sum]
    have hsum : (∑ i, (c i - x₀ i) * (x i - x₀ i)).re =
        (∑ i, star (c i - x₀ i) * (x i - x₀ i)).re := by
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hstar i]
    rw [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      Complex.ofReal_re, hsum]
  · rw [FQuaLiteral_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
    simp [Complex.mul_im, Complex.im_sum, him]

/-- Counterexample showing that over `ℂ^1`, `FQuaLiteral` can take non-real values and can
strictly underestimate `fQua` even at points where `FQuaLiteral` is real-valued. -/
theorem fQuaLiteral_counterexample :
    ∃ x c x₀ x₁ : EuclideanSpace ℂ (Fin 1),
      (FQuaLiteral x c x₀).im = 0 ∧
      (FQuaLiteral x c x₀).re = -3 ∧
      fQua x c = 0 ∧
      (FQuaLiteral x c x₀).re < fQua x c ∧
      (FQuaLiteral x₁ c x₀).im = -2 ∧
      (FQuaLiteral x₁ c x₀).im ≠ 0 := by
  let c : EuclideanSpace ℂ (Fin 1) := 0
  let x₀ : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ Complex.I)
  let x : EuclideanSpace ℂ (Fin 1) := 0
  let x₁ : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ 1)
  have hnorm : ‖x₀ - c‖ ^ 2 = 1 := by
    have hsub : x₀ - c = x₀ := sub_zero x₀
    rw [hsub, EuclideanSpace.norm_sq_eq]
    simp [x₀]
  have hlit0 : FQuaLiteral x c x₀ = -3 := by
    rw [FQuaLiteral_apply, hnorm]
    simp only [Fin.sum_univ_one, PiLp.zero_apply, zero_sub, c, x, x₀]
    change 2 * ((-Complex.I) * (-Complex.I)) - ((1 : ℝ) : ℂ) = -3
    calc 2 * ((-Complex.I) * (-Complex.I)) - ((1 : ℝ) : ℂ)
        = 2 * (Complex.I ^ 2) - 1 := by push_cast; ring
      _ = -3 := by rw [Complex.I_sq]; norm_num
  have hlit1 : FQuaLiteral x₁ c x₀ = -3 - 2 * Complex.I := by
    rw [FQuaLiteral_apply, hnorm]
    simp only [Fin.sum_univ_one, PiLp.zero_apply, zero_sub, c, x₁, x₀]
    change 2 * ((-Complex.I) * (1 - Complex.I)) - ((1 : ℝ) : ℂ) = -3 - 2 * Complex.I
    calc 2 * ((-Complex.I) * (1 - Complex.I)) - ((1 : ℝ) : ℂ)
        = -2 * Complex.I + 2 * (Complex.I ^ 2) - 1 := by push_cast; ring
      _ = -3 - 2 * Complex.I := by rw [Complex.I_sq]; ring
  have hf : fQua x c = 0 := by
    rw [fQua_apply]
    simp [x, c]
  refine ⟨x, c, x₀, x₁, ?_, ?_, hf, ?_, ?_, ?_⟩
  · rw [hlit0]
    norm_num
  · rw [hlit0]
    norm_num
  · rw [hlit0, hf]
    norm_num
  · rw [hlit1]
    simp
  · rw [hlit1]
    simp

end NormSquareApproximation

/-! ### 3. Bilinear majorants -/

section BilinearApproximation

/-- Scaled bilinear objective `δ * x * y`. -/
def fBil (x y δ : ℝ) : ℝ := δ * x * y

lemma fBil_def (x y δ : ℝ) : fBil x y δ = δ * x * y := rfl

@[simp, grind =]
lemma fBil_apply (x y δ : ℝ) : fBil x y δ = δ * x * y := rfl

/-- Separable convex quadratic upper bound `((y₀ / x₀) * x ^ 2 + (x₀ / y₀) * y ^ 2) / 2` for
`fBil x y 1 = x * y` around `(x₀, y₀)`. -/
noncomputable def FBilPos (x y x₀ y₀ : ℝ) : ℝ :=
  Optimization.posBilinearMajorant x y x₀ y₀

lemma FBilPos_def (x y x₀ y₀ : ℝ) :
    FBilPos x y x₀ y₀ = Optimization.posBilinearMajorant x y x₀ y₀ := rfl

@[simp, grind =]
lemma FBilPos_apply (x y x₀ y₀ : ℝ) :
    FBilPos x y x₀ y₀ = Optimization.posBilinearMajorant x y x₀ y₀ := rfl

/-- Tightness of `FBilPos` at `(x, y) = (x₀, y₀)` when `x₀ ≠ 0` and `y₀ ≠ 0`. -/
theorem FBilPos_self {x₀ y₀ : ℝ} (hx₀ : x₀ ≠ 0) (hy₀ : y₀ ≠ 0) :
    FBilPos x₀ y₀ x₀ y₀ = fBil x₀ y₀ 1 := by
  rw [FBilPos_apply, fBil_apply, one_mul]
  exact Optimization.posBilinearMajorant_self hx₀ hy₀

/-- Global majorization `fBil x y 1 ≤ FBilPos x y x₀ y₀` for `0 < x₀` and `0 < y₀`. -/
theorem lemma_approx_bil_pos (x y : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    fBil x y 1 ≤ FBilPos x y x₀ y₀ := by
  rw [fBil_apply, one_mul, FBilPos_apply]
  exact Optimization.mul_le_posBilinearMajorant x y hx₀ hy₀

/-- Equality characterization in `lemma_approx_bil_pos`: equality holds iff `y₀ * x = x₀ * y`. -/
theorem lemma_approx_bil_pos_eq_iff (x y : ℝ) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    fBil x y 1 = FBilPos x y x₀ y₀ ↔ y₀ * x = x₀ * y := by
  rw [fBil_apply, one_mul, FBilPos_apply]
  exact Optimization.mul_eq_posBilinearMajorant_iff x y hx₀ hy₀

/-- Global joint convexity of `(x, y) ↦ FBilPos x y x₀ y₀` on `ℝ × ℝ` for `0 < x₀` and
`0 < y₀`. -/
theorem convexOn_FBilPos {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ FBilPos p.1 p.2 x₀ y₀) := by
  simp_rw [FBilPos_apply]
  exact Optimization.convexOn_posBilinearMajorant hx₀ hy₀

/-- Convex quadratic upper bound
`(x - y) ^ 2 / 4 + (x₀ + y₀) ^ 2 / 4 - (x₀ + y₀) * (x + y) / 2` for `fBil x y (-1) = -(x * y)`
around `(x₀, y₀)`. -/
noncomputable def FBilNeg (x y x₀ y₀ : ℝ) : ℝ :=
  Optimization.negBilinearMajorant x y x₀ y₀

lemma FBilNeg_def (x y x₀ y₀ : ℝ) :
    FBilNeg x y x₀ y₀ = Optimization.negBilinearMajorant x y x₀ y₀ := rfl

@[simp, grind =]
lemma FBilNeg_apply (x y x₀ y₀ : ℝ) :
    FBilNeg x y x₀ y₀ = Optimization.negBilinearMajorant x y x₀ y₀ := rfl

/-- Tightness of `FBilNeg` at `(x, y) = (x₀, y₀)`. -/
theorem FBilNeg_self (x₀ y₀ : ℝ) :
    FBilNeg x₀ y₀ x₀ y₀ = fBil x₀ y₀ (-1) := by
  rw [FBilNeg_apply, fBil_apply, neg_one_mul, neg_mul]
  exact Optimization.negBilinearMajorant_self x₀ y₀

/-- Global majorization `fBil x y (-1) ≤ FBilNeg x y x₀ y₀` on `ℝ × ℝ`. -/
theorem lemma_approx_bil_neg (x y x₀ y₀ : ℝ) :
    fBil x y (-1) ≤ FBilNeg x y x₀ y₀ := by
  rw [fBil_apply, neg_one_mul, neg_mul, FBilNeg_apply]
  exact Optimization.neg_mul_le_negBilinearMajorant x y x₀ y₀

/-- Equality characterization in `lemma_approx_bil_neg`: equality holds iff `x + y = x₀ + y₀`. -/
theorem lemma_approx_bil_neg_eq_iff (x y x₀ y₀ : ℝ) :
    fBil x y (-1) = FBilNeg x y x₀ y₀ ↔ x + y = x₀ + y₀ := by
  rw [fBil_apply, neg_one_mul, neg_mul, FBilNeg_apply]
  exact Optimization.neg_mul_eq_negBilinearMajorant_iff x y x₀ y₀

/-- Global joint convexity of `(x, y) ↦ FBilNeg x y x₀ y₀` on `ℝ × ℝ`. -/
theorem convexOn_FBilNeg (x₀ y₀ : ℝ) :
    ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ FBilNeg p.1 p.2 x₀ y₀) := by
  simp_rw [FBilNeg_apply]
  exact Optimization.convexOn_negBilinearMajorant x₀ y₀

end BilinearApproximation

/-! ### 4. Quadratic-over-linear majorant -/

section QuadOverLinApproximation

/-- Negative quadratic-over-linear objective `-((star x ⬝ᵥ (C *ᵥ x)).re / y)`. -/
noncomputable def fQol {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  -((star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y)

lemma fQol_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    fQol x y C = -((star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y) := rfl

@[simp, grind =]
lemma fQol_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    fQol x y C = -((star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y) := rfl

/-- First-order linear tangent upper bound for `fQol` around `(x₀, y₀)`. -/
noncomputable def FQol {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x₀ : EuclideanSpace ℂ (Fin n)) (y₀ : ℝ) : ℝ :=
  Optimization.quadOverLinMatrixMajorant C x x₀ y y₀

lemma FQol_def {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x₀ : EuclideanSpace ℂ (Fin n)) (y₀ : ℝ) :
    FQol x y C x₀ y₀ = Optimization.quadOverLinMatrixMajorant C x x₀ y y₀ := rfl

@[simp, grind =]
lemma FQol_apply {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x₀ : EuclideanSpace ℂ (Fin n)) (y₀ : ℝ) :
    FQol x y C x₀ y₀ = Optimization.quadOverLinMatrixMajorant C x x₀ y y₀ := rfl

/-- Explicit matrix dot-product formula for `FQol`. -/
theorem FQol_eq_dotProduct {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) (y : ℝ)
    (C : Matrix (Fin n) (Fin n) ℂ) (x₀ : EuclideanSpace ℂ (Fin n)) (y₀ : ℝ) :
    FQol x y C x₀ y₀ =
      ((star x₀.ofLp ⬝ᵥ (C *ᵥ x₀.ofLp)).re / y₀ ^ 2) * y -
        2 * (star x₀.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re / y₀ := by
  rw [FQol_apply, Optimization.quadOverLinMatrixMajorant_eq_dotProduct]

/-- Tightness of `FQol` at `(x, y) = (x₀, y₀)` when `y₀ ≠ 0`. -/
theorem FQol_self {n : ℕ} (x₀ : EuclideanSpace ℂ (Fin n)) {y₀ : ℝ} (hy₀ : y₀ ≠ 0)
    (C : Matrix (Fin n) (Fin n) ℂ) :
    FQol x₀ y₀ C x₀ y₀ = fQol x₀ y₀ C := by
  rw [FQol_apply, fQol_apply]
  exact Optimization.quadOverLinMatrixMajorant_self C x₀ hy₀

/-- Global majorization `fQol x y C ≤ FQol x y C x₀ y₀` for `C.PosSemidef`, `0 < y`, and
`0 < y₀`. -/
theorem lemma_approx_qol {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef)
    (x x₀ : EuclideanSpace ℂ (Fin n)) {y y₀ : ℝ} (hy : 0 < y) (hy₀ : 0 < y₀) :
    fQol x y C ≤ FQol x y C x₀ y₀ := by
  rw [fQol_apply, FQol_apply]
  exact Optimization.neg_re_dotProduct_div_le_quadOverLinMatrixMajorant hC x x₀ hy hy₀

/-- Global joint convexity of `(x, y) ↦ FQol x y C x₀ y₀` on `EuclideanSpace ℂ (Fin n) × ℝ` for
`0 < y₀`. -/
theorem convexOn_FQol {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (x₀ : EuclideanSpace ℂ (Fin n)) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ConvexOn ℝ Set.univ
      (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ FQol p.1 p.2 C x₀ y₀) := by
  simp_rw [FQol_apply]
  exact Optimization.convexOn_quadOverLinMatrixMajorant C x₀ hy₀

/-- Counterexample showing that without `C.PosSemidef`, `fQol x y C ≤ FQol x y C x₀ y₀` can fail
even when `C` is Hermitian and `0 < y, 0 < y₀`. -/
theorem qol_not_psd_counterexample :
    ∃ (C : Matrix (Fin 1) (Fin 1) ℂ) (x x₀ : EuclideanSpace ℂ (Fin 1)) (y y₀ : ℝ),
      C.IsHermitian ∧ ¬ C.PosSemidef ∧ 0 < y ∧ 0 < y₀ ∧
      FQol x y C x₀ y₀ < fQol x y C := by
  let C : Matrix (Fin 1) (Fin 1) ℂ := -1
  let x : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ 2)
  let x₀ : EuclideanSpace ℂ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℂ)).symm (fun _ ↦ 1)
  have hherm : C.IsHermitian := Matrix.isHermitian_one.neg
  have hx₀x₀ : (star x₀.ofLp ⬝ᵥ (C *ᵥ x₀.ofLp)).re = -1 := by
    simp [C, x₀, dotProduct, Matrix.mulVec]
  have hx₀x : (star x₀.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re = -2 := by
    simp [C, x, x₀, dotProduct, Matrix.mulVec]
  have hxx : (star x.ofLp ⬝ᵥ (C *ᵥ x.ofLp)).re = -4 := by
    simp [C, x, dotProduct, Matrix.mulVec]
    norm_num
  have hnpsd : ¬ C.PosSemidef := by
    intro hpsd
    have hnonneg : 0 ≤ (star x₀.ofLp ⬝ᵥ (C *ᵥ x₀.ofLp)).re := hpsd.re_dotProduct_nonneg x₀.ofLp
    linarith
  refine ⟨C, x, x₀, 1, 1, hherm, hnpsd, zero_lt_one, zero_lt_one, ?_⟩
  rw [FQol_eq_dotProduct, fQol_apply, hx₀x₀, hx₀x, hxx]
  norm_num

/-- Non-vacuity benchmark witness for `lemma_approx_qol` on `ℂ^2` with a non-diagonal Hermitian
positive semidefinite matrix `Bᴴ * B` and non-real vectors. -/
theorem lemma_approx_qol_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (x x₀ : EuclideanSpace ℂ (Fin 2)) (y y₀ : ℝ),
      C.PosSemidef ∧ 0 < y ∧ 0 < y₀ ∧ fQol x y C ≤ FQol x y C x₀ y₀ := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, Complex.I], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℂ := Bᴴ * B
  let x : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1 + Complex.I, 2]
  let x₀ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, Complex.I]
  have hC : C.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self B
  refine ⟨C, x, x₀, 2, 1, hC, by norm_num, zero_lt_one, ?_⟩
  exact lemma_approx_qol hC x x₀ (by norm_num) zero_lt_one

end QuadOverLinApproximation

end Papers.arxiv_2306_14008

end
