module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Mozaffari, Sikan Li, Zhao Zhang,
   Maryam Mehri Dehnavi, "MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer Using Rank-1
   Updates", arXiv:2306.01685 (v2), https://arxiv.org/abs/2306.01685. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.UniformQuantization
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2306_01685.PositiveDefinite

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MKOR Quantization Error Analysis

Componentwise, non-asymptotic, and asymptotic quantization error bounds for MKOR's rank-1 inverse
factor updates in *MKOR: Momentum-Enabled Kronecker-Factor-Based Optimizer Using Rank-1 Updates*
(`arXiv:2306.01685v2`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2306_01685` on canonical `Matrix`, `Matrix.maxNorm`, and
`FloatingPoint.uniformQuantize` carriers:

1. **Quantization Error Rate (`src/numerical_stability.tex`, `src/appendix.tex` §8.14)**:
   `mkorQuantRate`, `mkorQuantRate_def`, `mkorQuantRate_zero_eps`, and `mkorQuantRate_nonneg`.
2. **Componentwise Bilinear Perturbation Bounds (`src/appendix.tex` §8.14 Steps 1–3)**:
   scalar product perturbation `abs_mul_sub_le`, vector-vector dot product error
   `abs_dotProduct_sub_le` and `abs_dotProduct_sub_le_of_eps_le_one`, matrix-vector magnitude and
   perturbation bounds `abs_mulVec_apply_le` and `abs_mulVec_sub_le`, vector-vector outer product
   bound `abs_vecMulVec_sub_le`, and composite `(J *ᵥ j)(J *ᵥ j)ᵀ` outer-product bound
   `maxNorm_outer_mulVec_sub_le`.
3. **Positive-Semidefinite Quadratic Cauchy–Schwarz and Rational Denominator Perturbation
   (`src/appendix.tex` §8.14)**:
   diagonal-quadratic bound `sq_mulVec_apply_le_diag_mul_quad`, entrywise outer-product bound
   `abs_mulVec_mul_le_mul_quad`, quadratic-form perturbation `abs_quad_sub_le`, denominator
   perturbation `abs_mkorDenom_sub_le` (reusing `one_le_mkorDenom` from `PositiveDefinite`), and
   explicit non-asymptotic inverse-update bound `maxNorm_mkorInvUpdate_sub_le_of_half_le_denom`.
4. **Asymptotic Quantization Error Theorems and Uniform Quantization Witnesses
   (`src/numerical_stability.tex` Lemma 3.2)**:
   uniform local bound `eventually_maxNorm_mkorInvUpdate_sub_le` with universal constant `4`,
   Landau big-O bound `isBigO_mkorInvUpdate_quantization`, direct trajectory specializations
   `isBigO_mkorInvSeq_quantization` and `isBigO_mkorStabilizedInvSeq_quantization`, general
   uniform-quantizer bound `isBigO_mkorInvUpdate_uniformQuantize`, concrete `Fin 2`
   `FloatingPoint.uniformQuantize` witness `exists_uniformQuantize_mkor_error_bound`, and
   indefinite denominator-singularity and unbounded-error sharpness theorems
   `exists_mkorDenom_eq_zero_of_not_posSemidef` and
   `exists_mkorInvUpdate_quantization_unbounded_of_not_posSemidef`.

## Main declarations

* `Papers.arxiv_2306_01685.mkorQuantRate`,
  `Papers.arxiv_2306_01685.mkorQuantRate_nonneg`
* `Papers.arxiv_2306_01685.abs_mul_sub_le`,
  `Papers.arxiv_2306_01685.abs_dotProduct_sub_le`,
  `Papers.arxiv_2306_01685.abs_dotProduct_sub_le_of_eps_le_one`,
  `Papers.arxiv_2306_01685.abs_mulVec_apply_le`,
  `Papers.arxiv_2306_01685.abs_mulVec_sub_le`,
  `Papers.arxiv_2306_01685.abs_vecMulVec_sub_le`,
  `Papers.arxiv_2306_01685.maxNorm_outer_mulVec_sub_le`
* `Papers.arxiv_2306_01685.sq_mulVec_apply_le_diag_mul_quad`,
  `Papers.arxiv_2306_01685.abs_mulVec_mul_le_mul_quad`,
  `Papers.arxiv_2306_01685.abs_quad_sub_le`,
  `Papers.arxiv_2306_01685.abs_mkorDenom_sub_le`,
  `Papers.arxiv_2306_01685.maxNorm_mkorInvUpdate_sub_le_of_half_le_denom`
* `Papers.arxiv_2306_01685.eventually_maxNorm_mkorInvUpdate_sub_le`,
  `Papers.arxiv_2306_01685.isBigO_mkorInvUpdate_quantization`,
  `Papers.arxiv_2306_01685.isBigO_mkorInvSeq_quantization`,
  `Papers.arxiv_2306_01685.isBigO_mkorStabilizedInvSeq_quantization`,
  `Papers.arxiv_2306_01685.isBigO_mkorInvUpdate_uniformQuantize`,
  `Papers.arxiv_2306_01685.exists_uniformQuantize_mkor_error_bound`,
  `Papers.arxiv_2306_01685.exists_mkorDenom_eq_zero_of_not_posSemidef`,
  `Papers.arxiv_2306_01685.exists_mkorInvUpdate_quantization_unbounded_of_not_posSemidef`

## Source correspondence

Formalizes `arXiv:2306.01685v2`:
* `src/numerical_stability.tex` `\label{lemma:quantization_error}` (lines 35–38), connecting to
  `\label{eq:rank1_left_factor_inversion}`, and
  `\label{leamma:positive_definite}`: `mkorQuantRate`, `mkorQuantRate_nonneg`,
  `eventually_maxNorm_mkorInvUpdate_sub_le`, `isBigO_mkorInvUpdate_quantization`,
  `isBigO_mkorInvSeq_quantization`, `isBigO_mkorStabilizedInvSeq_quantization`,
  `isBigO_mkorInvUpdate_uniformQuantize`, `exists_uniformQuantize_mkor_error_bound`,
  `exists_mkorDenom_eq_zero_of_not_posSemidef`,
  `exists_mkorInvUpdate_quantization_unbounded_of_not_posSemidef`.
* `src/appendix.tex` §8.14 lines 423–441 (`\label{eq:quantization_formula}`, Equation (20)):
  * Step 1 (vector-vector dot product, line 427): `abs_mul_sub_le`, `abs_dotProduct_sub_le`,
    `abs_dotProduct_sub_le_of_eps_le_one`.
  * Step 2 (matrix-vector product, lines 428 and 437): `abs_mulVec_apply_le`, `abs_mulVec_sub_le`.
  * Step 3 (vector-vector outer product, lines 429 and 437): `abs_vecMulVec_sub_le`,
    `maxNorm_outer_mulVec_sub_le`.
  * Rational denominator perturbation and full Equation (20) assembly (lines 432–440):
    `sq_mulVec_apply_le_diag_mul_quad`, `abs_mulVec_mul_le_mul_quad`, `abs_quad_sub_le`,
    `abs_mkorDenom_sub_le`, `maxNorm_mkorInvUpdate_sub_le_of_half_le_denom`.

## Formalization Notes

In `src/numerical_stability.tex` lines 35–38 and
`src/appendix.tex` §8.14 lines 423–441 (`\label{eq:quantization_formula}`, Equation (20)), the
quantization bound is stated for an arbitrary `d × d` matrix `J` bounded entrywise by `m` without
explicitly carrying over from Lemma 3.1 that `J` is positive semidefinite. Without `J.PosSemidef`,
`mkorDenom γ J j` can vanish (`exists_mkorDenom_eq_zero_of_not_posSemidef`) and nearby indefinite
matrices with strictly positive denominators exhibit arbitrarily large quantization amplification
(`exists_mkorInvUpdate_quantization_unbounded_of_not_posSemidef`). Under `J.PosSemidef`,
`1 ≤ mkorDenom γ J j` and the bound holds (`isBigO_mkorInvUpdate_quantization`), and along MKOR
trajectories positive definiteness holds automatically (`isBigO_mkorInvSeq_quantization`,
`isBigO_mkorStabilizedInvSeq_quantization`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_01685

open Filter Matrix Topology

/-! ### 1. Quantization Error Rate Function -/

section QuantizationRate

/-- Asymptotic quantization error rate `(γ + 4 * ((1 - γ) / γ ^ 2) * m ^ 3 * d ^ 2) * ε` for the
MKOR rank-1 inverse-factor update on `d × d` matrices and `d`-vectors with entry bound `m` and
entrywise quantization error bound `ε`. -/
noncomputable def mkorQuantRate (γ m : ℝ) (d : ℕ) (ε : ℝ) : ℝ :=
  (γ + 4 * ((1 - γ) / γ ^ 2) * m ^ 3 * (d : ℝ) ^ 2) * ε

theorem mkorQuantRate_def (γ m : ℝ) (d : ℕ) (ε : ℝ) :
    mkorQuantRate γ m d ε = (γ + 4 * ((1 - γ) / γ ^ 2) * m ^ 3 * (d : ℝ) ^ 2) * ε := by rfl

@[simp, grind =]
theorem mkorQuantRate_zero_eps (γ m : ℝ) (d : ℕ) :
    mkorQuantRate γ m d 0 = 0 := by
  rw [mkorQuantRate_def, mul_zero]

/-- Nonnegativity of `mkorQuantRate γ m d ε` for `0 < γ ≤ 1`, `0 ≤ m`, and `0 ≤ ε`. -/
theorem mkorQuantRate_nonneg {γ m ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hm : 0 ≤ m) (d : ℕ)
    (hε : 0 ≤ ε) :
    0 ≤ mkorQuantRate γ m d ε := by
  rw [mkorQuantRate_def]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ₀
  exact mul_nonneg (add_nonneg hγ₀.le (by positivity)) hε

end QuantizationRate

/-! ### 2. Componentwise Product, Dot-Product, Matrix-Vector, and Outer-Product Bounds -/

section ComponentwiseBounds

private lemma abs_mul_sub_le_of_bounds {x x' y y' B₁ B₂ δ₁ δ₂ : ℝ}
    (hx : |x| ≤ B₁) (hy : |y| ≤ B₂) (hx' : |x' - x| ≤ δ₁) (hy' : |y' - y| ≤ δ₂) :
    |x' * y' - x * y| ≤ B₂ * δ₁ + B₁ * δ₂ + δ₁ * δ₂ := by
  have hid : x' * y' - x * y = y * (x' - x) + x * (y' - y) + (x' - x) * (y' - y) := by ring
  rw [hid]
  have hB₁ : 0 ≤ B₁ := le_trans (abs_nonneg x) hx
  have hB₂ : 0 ≤ B₂ := le_trans (abs_nonneg y) hy
  have hδ₁ : 0 ≤ δ₁ := le_trans (abs_nonneg _) hx'
  have h1 : |y * (x' - x)| ≤ B₂ * δ₁ := by
    rw [abs_mul]; exact mul_le_mul hy hx' (abs_nonneg _) hB₂
  have h2 : |x * (y' - y)| ≤ B₁ * δ₂ := by
    rw [abs_mul]; exact mul_le_mul hx hy' (abs_nonneg _) hB₁
  have h3 : |(x' - x) * (y' - y)| ≤ δ₁ * δ₂ := by
    rw [abs_mul]; exact mul_le_mul hx' hy' (abs_nonneg _) hδ₁
  linarith [abs_add_le (y * (x' - x) + x * (y' - y)) ((x' - x) * (y' - y)),
    abs_add_le (y * (x' - x)) (x * (y' - y))]

/-- Scalar product perturbation bound: for `|x| ≤ m`, `|y| ≤ m`, `|x' - x| ≤ ε`, and
`|y' - y| ≤ ε`, the product error satisfies `|x' * y' - x * y| ≤ 2 * m * ε + ε ^ 2`. -/
theorem abs_mul_sub_le {x x' y y' m ε : ℝ}
    (hx : |x| ≤ m) (hy : |y| ≤ m) (hx' : |x' - x| ≤ ε) (hy' : |y' - y| ≤ ε) :
    |x' * y' - x * y| ≤ 2 * m * ε + ε ^ 2 := by
  calc |x' * y' - x * y|
      ≤ m * ε + m * ε + ε * ε := abs_mul_sub_le_of_bounds hx hy hx' hy'
    _ = 2 * m * ε + ε ^ 2 := by ring

/-- Vector-vector dot product perturbation bound: if `u, v : ι → ℝ` have entries bounded by `m`
and `u', v'` approximate `u, v` within `ε` entrywise, then
`|(u' ⬝ᵥ v') - (u ⬝ᵥ v)| ≤ card ι * (2 * m * ε + ε ^ 2)`. -/
theorem abs_dotProduct_sub_le {ι : Type*} [Fintype ι] {u u' v v' : ι → ℝ} {m ε : ℝ}
    (hu : ∀ i, |u i| ≤ m) (hv : ∀ i, |v i| ≤ m)
    (hu' : ∀ i, |u' i - u i| ≤ ε) (hv' : ∀ i, |v' i - v i| ≤ ε) :
    |(u' ⬝ᵥ v') - (u ⬝ᵥ v)| ≤ (Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2) := by
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  calc |∑ i : ι, (u' i * v' i - u i * v i)|
      ≤ ∑ i : ι, |u' i * v' i - u i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (2 * m * ε + ε ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ abs_mul_sub_le (hu i) (hv i) (hu' i) (hv' i)
    _ = (Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Linearized dot-product perturbation bound `|(u' ⬝ᵥ v') - (u ⬝ᵥ v)| ≤ (2 * m + 1) * card ι * ε`
when `0 ≤ ε ≤ 1`. -/
theorem abs_dotProduct_sub_le_of_eps_le_one {ι : Type*} [Fintype ι] {u u' v v' : ι → ℝ}
    {m ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hu : ∀ i, |u i| ≤ m) (hv : ∀ i, |v i| ≤ m)
    (hu' : ∀ i, |u' i - u i| ≤ ε) (hv' : ∀ i, |v' i - v i| ≤ ε) :
    |(u' ⬝ᵥ v') - (u ⬝ᵥ v)| ≤ (2 * m + 1) * (Fintype.card ι : ℝ) * ε := by
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hd : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  calc |(u' ⬝ᵥ v') - (u ⬝ᵥ v)|
      ≤ (Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2) := abs_dotProduct_sub_le hu hv hu' hv'
    _ ≤ (Fintype.card ι : ℝ) * (2 * m * ε + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) hd
    _ = (2 * m + 1) * (Fintype.card ι : ℝ) * ε := by ring

/-- Entrywise magnitude bound for a matrix-vector product: if `J.maxNorm ≤ m` and `∀ k, |j k| ≤ m`,
then `|(J *ᵥ j) i| ≤ card κ * m ^ 2` for every row `i`. -/
theorem abs_mulVec_apply_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {J : Matrix ι κ ℝ} {j : κ → ℝ} {m : ℝ}
    (hJ : J.maxNorm ≤ m) (hj : ∀ k, |j k| ≤ m) (i : ι) :
    |(J *ᵥ j) i| ≤ (Fintype.card κ : ℝ) * m ^ 2 := by
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  simp only [mulVec, dotProduct]
  calc |∑ k : κ, J i k * j k|
      ≤ ∑ k : κ, |J i k * j k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : κ, m ^ 2 := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (le_trans (Matrix.abs_apply_le_maxNorm J i k) hJ) (hj k) (abs_nonneg _) hm
    _ = (Fintype.card κ : ℝ) * m ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Entrywise perturbation bound for a matrix-vector product: if `J.maxNorm ≤ m`, `∀ k, |j k| ≤ m`,
`(J' - J).maxNorm ≤ ε`, and `∀ k, |j' k - j k| ≤ ε`, then
`|(J' *ᵥ j') i - (J *ᵥ j) i| ≤ card κ * (2 * m * ε + ε ^ 2)` for every row `i`. -/
theorem abs_mulVec_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    {J J' : Matrix ι κ ℝ} {j j' : κ → ℝ} {m ε : ℝ}
    (hJ : J.maxNorm ≤ m) (hj : ∀ k, |j k| ≤ m)
    (hJ' : (J' - J).maxNorm ≤ ε) (hj' : ∀ k, |j' k - j k| ≤ ε) (i : ι) :
    |(J' *ᵥ j') i - (J *ᵥ j) i| ≤ (Fintype.card κ : ℝ) * (2 * m * ε + ε ^ 2) := by
  simp only [mulVec]
  exact abs_dotProduct_sub_le
    (fun k ↦ le_trans (Matrix.abs_apply_le_maxNorm J i k) hJ) hj
    (fun k ↦ le_trans (Matrix.abs_apply_le_maxNorm (J' - J) i k) hJ') hj'

/-- Max-norm perturbation bound for a symmetric rank-1 outer product: if `|u i| ≤ B` and
`|u' i - u i| ≤ δ` (`0 ≤ B`, `0 ≤ δ`), then
`(vecMulVec u' u' - vecMulVec u u).maxNorm ≤ 2 * B * δ + δ ^ 2`. -/
theorem abs_vecMulVec_sub_le {ι : Type*} [Fintype ι] {u u' : ι → ℝ} {B δ : ℝ}
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hu : ∀ i, |u i| ≤ B) (hu' : ∀ i, |u' i - u i| ≤ δ) :
    (vecMulVec u' u' - vecMulVec u u).maxNorm ≤ 2 * B * δ + δ ^ 2 := by
  rw [Matrix.maxNorm_le_iff (by positivity)]
  intro i k
  simp only [Matrix.sub_apply, vecMulVec_apply]
  exact abs_mul_sub_le (hu i) (hu k) (hu' i) (hu' k)

/-- Composite outer-product perturbation bound for `(J *ᵥ j)(J *ᵥ j)ᵀ`: combining matrix-vector
and outer-product error propagation yields leading term `4 * m ^ 3 * (card ι) ^ 2 * ε` plus
explicit higher-order terms in `ε`. -/
theorem maxNorm_outer_mulVec_sub_le {ι : Type*} [Fintype ι]
    {J J' : Matrix ι ι ℝ} {j j' : ι → ℝ} {m ε : ℝ}
    (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m)
    (hJ' : (J' - J).maxNorm ≤ ε) (hj' : ∀ i, |j' i - j i| ≤ ε) :
    (vecMulVec (J' *ᵥ j') (J' *ᵥ j') - vecMulVec (J *ᵥ j) (J *ᵥ j)).maxNorm ≤
      4 * m ^ 3 * (Fintype.card ι : ℝ) ^ 2 * ε +
        2 * m ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ε ^ 2 +
        ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2)) ^ 2 := by
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  have hε : 0 ≤ ε := le_trans (Matrix.maxNorm_nonneg (J' - J)) hJ'
  have hB : 0 ≤ (Fintype.card ι : ℝ) * m ^ 2 := by positivity
  have hδ : 0 ≤ (Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2) := by positivity
  calc (vecMulVec (J' *ᵥ j') (J' *ᵥ j') - vecMulVec (J *ᵥ j) (J *ᵥ j)).maxNorm
      ≤ 2 * ((Fintype.card ι : ℝ) * m ^ 2) * ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2)) +
          ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2)) ^ 2 :=
        abs_vecMulVec_sub_le hB hδ (abs_mulVec_apply_le hJ hj) (abs_mulVec_sub_le hJ hj hJ' hj')
    _ = 4 * m ^ 3 * (Fintype.card ι : ℝ) ^ 2 * ε +
          2 * m ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ε ^ 2 +
          ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2)) ^ 2 := by ring

end ComponentwiseBounds

/-! ### 3. PSD Quadratic Cauchy–Schwarz and Rational Denominator Perturbation -/

section DenominatorAndUpdatePerturbation

/-- Positive-semidefinite quadratic Cauchy–Schwarz inequality: for any real positive-semidefinite
matrix `J`, vector `j`, and index `i`, `((J *ᵥ j) i) ^ 2 ≤ J i i * (j ⬝ᵥ (J *ᵥ j))`. -/
theorem sq_mulVec_apply_le_diag_mul_quad {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJ : J.PosSemidef) (j : ι → ℝ) (i : ι) :
    ((J *ᵥ j) i) ^ 2 ≤ J i i * (j ⬝ᵥ (J *ᵥ j)) := by
  classical
  set s : ℝ := j ⬝ᵥ (J *ᵥ j)
  have hs_nn : 0 ≤ s := by simpa [s] using hJ.dotProduct_mulVec_nonneg j
  by_cases hs0 : s = 0
  · have hJj : J *ᵥ j = 0 := hJ.dotProduct_mulVec_zero_iff.mp (by simpa [s] using hs0)
    simp [hJj, hs0]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
    set e : ι → ℝ := Pi.single i 1
    set t : ℝ := -((J *ᵥ j) i) / s
    have he_dot : ∀ v : ι → ℝ, e ⬝ᵥ v = v i := fun v ↦ by simp [e]
    have heJe : e ⬝ᵥ (J *ᵥ e) = J i i := by
      rw [he_dot]; simp [e, mulVec]
    have hjJe : j ⬝ᵥ (J *ᵥ e) = (J *ᵥ j) i := by
      rw [dotProduct_mulVec, dotProduct_comm, he_dot]
      simp only [vecMul, mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsymm : J k i = J i k := congr_fun₂ hJ.isHermitian.eq i k
      rw [hsymm, mul_comm]
    have hq_nn : 0 ≤ (e + t • j) ⬝ᵥ (J *ᵥ (e + t • j)) := by
      simpa using hJ.dotProduct_mulVec_nonneg (e + t • j)
    have hq_exp : (e + t • j) ⬝ᵥ (J *ᵥ (e + t • j)) =
        J i i + 2 * t * (J *ᵥ j) i + t ^ 2 * s := by
      rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, heJe, hjJe, he_dot]
      simp only [smul_eq_mul, s]
      ring
    rw [hq_exp] at hq_nn
    have hmul : 0 ≤ s * (J i i + 2 * t * (J *ᵥ j) i + t ^ 2 * s) := mul_nonneg hs_pos.le hq_nn
    have hident : s * (J i i + 2 * t * (J *ᵥ j) i + t ^ 2 * s) =
        J i i * s - ((J *ᵥ j) i) ^ 2 := by
      dsimp [t]
      field_simp [hs_pos.ne']
      ring
    linarith

/-- Entrywise outer-product bound controlled by the quadratic form: if `J.PosSemidef` and
`J.maxNorm ≤ m`, then `|(J *ᵥ j) i * (J *ᵥ j) k| ≤ m * (j ⬝ᵥ (J *ᵥ j))` for all `i, k`. -/
theorem abs_mulVec_mul_le_mul_quad {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJ : J.PosSemidef) {m : ℝ} (hJm : J.maxNorm ≤ m)
    (j : ι → ℝ) (i k : ι) :
    |(J *ᵥ j) i * (J *ᵥ j) k| ≤ m * (j ⬝ᵥ (J *ᵥ j)) := by
  set s : ℝ := j ⬝ᵥ (J *ᵥ j)
  have hs_nn : 0 ≤ s := by simpa [s] using hJ.dotProduct_mulVec_nonneg j
  have hJi : J i i ≤ m :=
    le_trans (le_abs_self _) (le_trans (Matrix.abs_apply_le_maxNorm J i i) hJm)
  have hJk : J k k ≤ m :=
    le_trans (le_abs_self _) (le_trans (Matrix.abs_apply_le_maxNorm J k k) hJm)
  have hsq_i : |(J *ᵥ j) i| ^ 2 ≤ m * s := by
    rw [sq_abs]
    exact le_trans (sq_mulVec_apply_le_diag_mul_quad hJ j i) (mul_le_mul_of_nonneg_right hJi hs_nn)
  have hsq_k : |(J *ᵥ j) k| ^ 2 ≤ m * s := by
    rw [sq_abs]
    exact le_trans (sq_mulVec_apply_le_diag_mul_quad hJ j k) (mul_le_mul_of_nonneg_right hJk hs_nn)
  have hamgm : 0 ≤ (|(J *ᵥ j) i| - |(J *ᵥ j) k|) ^ 2 := sq_nonneg _
  rw [abs_mul]
  nlinarith

/-- Perturbation bound for the quadratic form `j ⬝ᵥ (J *ᵥ j)`: if `J.maxNorm ≤ m`, `|j i| ≤ m`,
`(J' - J).maxNorm ≤ ε`, and `|j' i - j i| ≤ ε`, then
`|(j' ⬝ᵥ (J' *ᵥ j')) - (j ⬝ᵥ (J *ᵥ j))| ≤ 3 * m ^ 2 * d ^ 2 * ε + d ^ 2 * (3 * m * ε ^ 2 + ε ^ 3)`
where `d = Fintype.card ι`. -/
theorem abs_quad_sub_le {ι : Type*} [Fintype ι]
    {J J' : Matrix ι ι ℝ} {j j' : ι → ℝ} {m ε : ℝ}
    (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m)
    (hJ' : (J' - J).maxNorm ≤ ε) (hj' : ∀ i, |j' i - j i| ≤ ε) :
    |(j' ⬝ᵥ (J' *ᵥ j')) - (j ⬝ᵥ (J *ᵥ j))| ≤
      3 * m ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ε +
        (Fintype.card ι : ℝ) ^ 2 * (3 * m * ε ^ 2 + ε ^ 3) := by
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  calc |∑ i : ι, (j' i * (J' *ᵥ j') i - j i * (J *ᵥ j) i)|
      ≤ ∑ i : ι, |j' i * (J' *ᵥ j') i - j i * (J *ᵥ j) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, (((Fintype.card ι : ℝ) * m ^ 2) * ε +
          m * ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2)) +
          ε * ((Fintype.card ι : ℝ) * (2 * m * ε + ε ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦
          abs_mul_sub_le_of_bounds (hj i) (abs_mulVec_apply_le hJ hj i)
            (hj' i) (abs_mulVec_sub_le hJ hj hJ' hj' i)
    _ = 3 * m ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ε +
          (Fintype.card ι : ℝ) ^ 2 * (3 * m * ε ^ 2 + ε ^ 3) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

/-- Scalar denominator perturbation bound for `mkorDenom` under entrywise error `ε`. -/
theorem abs_mkorDenom_sub_le {ι : Type*} [Fintype ι]
    {J J' : Matrix ι ι ℝ} {j j' : ι → ℝ} {γ m ε : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m)
    (hJ' : (J' - J).maxNorm ≤ ε) (hj' : ∀ i, |j' i - j i| ≤ ε) :
    |mkorDenom γ J' j' - mkorDenom γ J j| ≤
      γ * (1 - γ) *
        (3 * m ^ 2 * (Fintype.card ι : ℝ) ^ 2 * ε +
          (Fintype.card ι : ℝ) ^ 2 * (3 * m * ε ^ 2 + ε ^ 3)) := by
  have hγ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ₀ (sub_nonneg.mpr hγ₁)
  have hsub : mkorDenom γ J' j' - mkorDenom γ J j =
      (γ * (1 - γ)) * ((j' ⬝ᵥ (J' *ᵥ j')) - (j ⬝ᵥ (J *ᵥ j))) := by
    rw [mkorDenom_def, mkorDenom_def]
    ring
  rw [hsub, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (abs_quad_sub_le hJ hj hJ' hj') hγ

/-- Explicit non-asymptotic max-norm perturbation bound for `mkorInvUpdate` whenever the perturbed
denominator satisfies `1 / 2 ≤ mkorDenom γ J' j'`. Positive semidefiniteness of `J` cancels any
growth in `j ⬝ᵥ (J *ᵥ j)` against `mkorDenom γ J j`, yielding linear coefficient
`γ + 14 * ((1 - γ) / γ ^ 2) * m ^ 3 * d ^ 2` plus an explicit quartic remainder in `ε`. -/
theorem maxNorm_mkorInvUpdate_sub_le_of_half_le_denom {ι : Type*} [Fintype ι]
    {J J' : Matrix ι ι ℝ} (hJpsd : J.PosSemidef) {j j' : ι → ℝ} {γ m ε : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m)
    (hJ' : (J' - J).maxNorm ≤ ε) (hj' : ∀ i, |j' i - j i| ≤ ε)
    (hden' : 1 / 2 ≤ mkorDenom γ J' j') :
    (mkorInvUpdate γ J' j' - mkorInvUpdate γ J j).maxNorm ≤
      (γ + 14 * ((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2) * ε +
        2 * ((1 - γ) / γ ^ 2) * (Fintype.card ι : ℝ) ^ 2 *
          (9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set D : ℝ := mkorDenom γ J j
  set D' : ℝ := mkorDenom γ J' j'
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  have hε : 0 ≤ ε := le_trans (Matrix.maxNorm_nonneg (J' - J)) hJ'
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  have hcoeff : 0 ≤ (1 - γ) / γ ^ 2 := by positivity
  have hD1 : 1 ≤ D := one_le_mkorDenom hJpsd hγ₀.le hγ₁ j
  have hD_pos : 0 < D := by linarith
  have hD'_pos : 0 < D' := by linarith
  have hinvD' : D'⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hD'_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hrhs_nn : 0 ≤ (γ + 14 * ((1 - γ) / γ ^ 2) * m ^ 3 * d ^ 2) * ε +
      2 * ((1 - γ) / γ ^ 2) * d ^ 2 * (9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4) := by
    positivity
  rw [Matrix.maxNorm_le_iff hrhs_nn]
  intro i k
  set M_ik : ℝ := (J *ᵥ j) i * (J *ᵥ j) k
  set M'_ik : ℝ := (J' *ᵥ j') i * (J' *ᵥ j') k
  have hentry : (mkorInvUpdate γ J' j' - mkorInvUpdate γ J j) i k =
      γ * (J' - J) i k +
        ((1 - γ) / γ ^ 2) * (D'⁻¹ * (M'_ik - M_ik) + ((D - D') / (D' * D)) * M_ik) := by
    simp only [Matrix.sub_apply, mkorInvUpdate_apply]
    rw [inv_eq_one_div]
    change γ * J' i k + (1 - γ) / (γ ^ 2 * D') * M'_ik -
        (γ * J i k + (1 - γ) / (γ ^ 2 * D) * M_ik) =
      γ * (J' i k - J i k) +
        ((1 - γ) / γ ^ 2) * (1 / D' * (M'_ik - M_ik) + ((D - D') / (D' * D)) * M_ik)
    field_simp [hγ₀.ne', hD_pos.ne', hD'_pos.ne']
    ring
  rw [hentry]
  have hterm0 : |γ * (J' - J) i k| ≤ γ * ε := by
    rw [abs_mul, abs_of_pos hγ₀]
    exact mul_le_mul_of_nonneg_left (le_trans (Matrix.abs_apply_le_maxNorm (J' - J) i k) hJ') hγ₀.le
  have hMdiff : |M'_ik - M_ik| ≤
      4 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (6 * m ^ 2 * ε ^ 2 + 4 * m * ε ^ 3 + ε ^ 4) := by
    have hout := le_trans
      (Matrix.abs_apply_le_maxNorm
        (vecMulVec (J' *ᵥ j') (J' *ᵥ j') - vecMulVec (J *ᵥ j) (J *ᵥ j)) i k)
      (maxNorm_outer_mulVec_sub_le hJ hj hJ' hj')
    simp only [Matrix.sub_apply, vecMulVec_apply] at hout
    calc |M'_ik - M_ik|
        ≤ 4 * m ^ 3 * d ^ 2 * ε + 2 * m ^ 2 * d ^ 2 * ε ^ 2 + (d * (2 * m * ε + ε ^ 2)) ^ 2 := hout
      _ = 4 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (6 * m ^ 2 * ε ^ 2 + 4 * m * ε ^ 3 + ε ^ 4) := by ring
  have hpart1 : |D'⁻¹ * (M'_ik - M_ik)| ≤
      2 * (4 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (6 * m ^ 2 * ε ^ 2 + 4 * m * ε ^ 3 + ε ^ 4)) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hD'_pos)]
    exact mul_le_mul hinvD' hMdiff (abs_nonneg _) (by norm_num)
  have hpart2 : |((D - D') / (D' * D)) * M_ik| ≤
      2 * (3 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (3 * m ^ 2 * ε ^ 2 + m * ε ^ 3)) := by
    set q : ℝ := j ⬝ᵥ (J *ᵥ j)
    set q' : ℝ := j' ⬝ᵥ (J' *ᵥ j')
    have hq_nn : 0 ≤ q := by simpa [q] using hJpsd.dotProduct_mulVec_nonneg j
    have hDD' : D - D' = γ * (1 - γ) * (q - q') := by
      simp only [D, D', mkorDenom_def, q, q']; ring
    have hMik : |M_ik| ≤ m * q := abs_mulVec_mul_le_mul_quad hJpsd hJ j i k
    have hγ1γ : 0 ≤ γ * (1 - γ) := mul_nonneg hγ₀.le h1γ
    have hγq_le_D : γ * (1 - γ) * q ≤ D := by
      simp only [D, mkorDenom_def, q]; linarith
    have hnum_le : |D - D'| * |M_ik| ≤ (m * |q' - q|) * D := by
      rw [hDD', abs_mul, abs_of_nonneg hγ1γ, abs_sub_comm q q']
      calc γ * (1 - γ) * |q' - q| * |M_ik|
          ≤ γ * (1 - γ) * |q' - q| * (m * q) :=
            mul_le_mul_of_nonneg_left hMik (mul_nonneg hγ1γ (abs_nonneg _))
        _ = (m * |q' - q|) * (γ * (1 - γ) * q) := by ring
        _ ≤ (m * |q' - q|) * D :=
            mul_le_mul_of_nonneg_left hγq_le_D (mul_nonneg hm (abs_nonneg _))
    have hdiv_le : |((D - D') / (D' * D)) * M_ik| ≤ D'⁻¹ * (m * |q' - q|) := by
      rw [div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos (mul_pos hD'_pos hD_pos)]
      calc |D - D'| * |M_ik| / (D' * D)
          ≤ (m * |q' - q|) * D / (D' * D) :=
            div_le_div_of_nonneg_right hnum_le (mul_pos hD'_pos hD_pos).le
        _ = D'⁻¹ * (m * |q' - q|) := by field_simp [hD_pos.ne', hD'_pos.ne']
    have hqdiff : m * |q' - q| ≤
        3 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (3 * m ^ 2 * ε ^ 2 + m * ε ^ 3) := by
      calc m * |q' - q|
          ≤ m * (3 * m ^ 2 * d ^ 2 * ε + d ^ 2 * (3 * m * ε ^ 2 + ε ^ 3)) :=
            mul_le_mul_of_nonneg_left (abs_quad_sub_le hJ hj hJ' hj') hm
        _ = 3 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (3 * m ^ 2 * ε ^ 2 + m * ε ^ 3) := by ring
    calc |((D - D') / (D' * D)) * M_ik|
        ≤ D'⁻¹ * (m * |q' - q|) := hdiv_le
      _ ≤ 2 * (3 * m ^ 3 * d ^ 2 * ε + d ^ 2 * (3 * m ^ 2 * ε ^ 2 + m * ε ^ 3)) :=
          mul_le_mul hinvD' hqdiff (mul_nonneg hm (abs_nonneg _)) (by norm_num)
  have hsum_parts : |((1 - γ) / γ ^ 2) *
        (D'⁻¹ * (M'_ik - M_ik) + ((D - D') / (D' * D)) * M_ik)| ≤
      ((1 - γ) / γ ^ 2) *
        (14 * m ^ 3 * d ^ 2 * ε +
          2 * d ^ 2 * (9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4)) := by
    rw [abs_mul, abs_of_nonneg hcoeff]
    refine mul_le_mul_of_nonneg_left ?_ hcoeff
    linarith [abs_add_le (D'⁻¹ * (M'_ik - M_ik)) (((D - D') / (D' * D)) * M_ik)]
  linarith [abs_add_le (γ * (J' - J) i k)
    (((1 - γ) / γ ^ 2) * (D'⁻¹ * (M'_ik - M_ik) + ((D - D') / (D' * D)) * M_ik))]

end DenominatorAndUpdatePerturbation

/-! ### 4. Asymptotic Quantization Bounds, Trajectory Specializations, and Witnesses -/

section AsymptoticQuantizationBounds

private lemma Icc_zero_mem_nhdsGE {δ : ℝ} (hδ : 0 < δ) : Set.Icc (0 : ℝ) δ ∈ 𝓝[≥] (0 : ℝ) := by
  rw [mem_nhdsWithin]
  refine ⟨Set.Iio δ, isOpen_Iio, hδ, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩

/-- Uniform local quantization error bound for `mkorInvUpdate` with explicit universal constant `4`:
for any positive-semidefinite `J : Matrix ι ι ℝ`, `0 < γ ≤ 1`, `J.maxNorm ≤ m`, and `|j i| ≤ m`,
eventually as `ε → 0⁺` (`𝓝[≥] 0`), every `(J', j')` within `ε` of `(J, j)` satisfies
`(mkorInvUpdate γ J' j' - mkorInvUpdate γ J j).maxNorm ≤ 4 * mkorQuantRate γ m (card ι) ε`. -/
theorem eventually_maxNorm_mkorInvUpdate_sub_le {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJpsd : J.PosSemidef) {j : ι → ℝ} {γ m : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m) :
    ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ (J' : Matrix ι ι ℝ) (j' : ι → ℝ),
      (J' - J).maxNorm ≤ ε → (∀ i, |j' i - j i| ≤ ε) →
        (mkorInvUpdate γ J' j' - mkorInvUpdate γ J j).maxNorm ≤
          4 * mkorQuantRate γ m (Fintype.card ι) ε := by
  set d : ℝ := (Fintype.card ι : ℝ)
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁
  set K₁ : ℝ := γ * (1 - γ) * d ^ 2 * (3 * m ^ 2 + 3 * m + 1)
  set K₂ : ℝ := 2 * ((1 - γ) / γ ^ 2) * d ^ 2 * (9 * m ^ 2 + 5 * m + 1)
  have hK₁_nn : 0 ≤ K₁ := by positivity
  have hK₂_nn : 0 ≤ K₂ := by positivity
  set δ : ℝ := min 1 (min (1 / (2 * (K₁ + 1))) (γ / (2 * (K₂ + 1))))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Icc_zero_mem_nhdsGE hδ_pos] with ε ⟨hε₀, hεδ⟩ J' j' hJ' hj'
  have hε1 : ε ≤ 1 := le_trans hεδ (min_le_left _ _)
  have hεK₁ : ε ≤ 1 / (2 * (K₁ + 1)) :=
    le_trans hεδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεK₂ : ε ≤ γ / (2 * (K₂ + 1)) :=
    le_trans hεδ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hε2_le_ε : ε ^ 2 ≤ ε := by nlinarith
  have hε3_le_ε : ε ^ 3 ≤ ε := by nlinarith
  have hε3_le_ε2 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
  have hε4_le_ε2 : ε ^ 4 ≤ ε ^ 2 := by nlinarith
  have hden' : 1 / 2 ≤ mkorDenom γ J' j' := by
    have hD1 : 1 ≤ mkorDenom γ J j := one_le_mkorDenom hJpsd hγ₀.le hγ₁ j
    have hdiff := abs_mkorDenom_sub_le hγ₀.le hγ₁ hJ hj hJ' hj'
    have hpoly : 3 * m ^ 2 * d ^ 2 * ε + d ^ 2 * (3 * m * ε ^ 2 + ε ^ 3) ≤
        d ^ 2 * (3 * m ^ 2 + 3 * m + 1) * ε := by
      have hlin : 3 * m ^ 2 * ε + 3 * m * ε ^ 2 + ε ^ 3 ≤ (3 * m ^ 2 + 3 * m + 1) * ε := by
        linarith [mul_le_mul_of_nonneg_left hε2_le_ε (by positivity : 0 ≤ 3 * m)]
      calc 3 * m ^ 2 * d ^ 2 * ε + d ^ 2 * (3 * m * ε ^ 2 + ε ^ 3)
          = d ^ 2 * (3 * m ^ 2 * ε + 3 * m * ε ^ 2 + ε ^ 3) := by ring
        _ ≤ d ^ 2 * ((3 * m ^ 2 + 3 * m + 1) * ε) := mul_le_mul_of_nonneg_left hlin (sq_nonneg d)
        _ = d ^ 2 * (3 * m ^ 2 + 3 * m + 1) * ε := by ring
    have hK₁_bound : |mkorDenom γ J' j' - mkorDenom γ J j| ≤ K₁ * ε := by
      calc |mkorDenom γ J' j' - mkorDenom γ J j|
          ≤ γ * (1 - γ) * (d ^ 2 * (3 * m ^ 2 + 3 * m + 1) * ε) :=
            le_trans hdiff (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hγ₀.le h1γ))
        _ = K₁ * ε := by ring
    have hK₁ε : K₁ * ε ≤ 1 / 2 := by
      calc K₁ * ε ≤ (K₁ + 1) * (1 / (2 * (K₁ + 1))) :=
            mul_le_mul (by linarith) hεK₁ hε₀ (by positivity)
        _ = 1 / 2 := by field_simp [show K₁ + 1 ≠ 0 by positivity]
    linarith [(abs_le.mp hK₁_bound).1]
  have hmain := maxNorm_mkorInvUpdate_sub_le_of_half_le_denom hJpsd hγ₀ hγ₁ hJ hj hJ' hj' hden'
  have hrem : 2 * ((1 - γ) / γ ^ 2) * d ^ 2 * (9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4) ≤
      (γ / 2) * ε := by
    have hc : 0 ≤ 2 * ((1 - γ) / γ ^ 2) * d ^ 2 := by positivity
    have hqpoly : 9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4 ≤ (9 * m ^ 2 + 5 * m + 1) * ε ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hε3_le_ε2 (by positivity : 0 ≤ 5 * m)]
    have hK₂_step : K₂ * ε ≤ γ / 2 := by
      calc K₂ * ε ≤ (K₂ + 1) * (γ / (2 * (K₂ + 1))) :=
            mul_le_mul (by linarith) hεK₂ hε₀ (by positivity)
        _ = γ / 2 := by field_simp [show K₂ + 1 ≠ 0 by positivity]
    calc 2 * ((1 - γ) / γ ^ 2) * d ^ 2 * (9 * m ^ 2 * ε ^ 2 + 5 * m * ε ^ 3 + ε ^ 4)
        ≤ 2 * ((1 - γ) / γ ^ 2) * d ^ 2 * ((9 * m ^ 2 + 5 * m + 1) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hqpoly hc
      _ = (K₂ * ε) * ε := by ring
      _ ≤ (γ / 2) * ε := mul_le_mul_of_nonneg_right hK₂_step hε₀
  rw [mkorQuantRate_def]
  dsimp only [d] at hrem
  have hterm_nn : 0 ≤ ((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2 * ε := by positivity
  have hγε : 0 ≤ γ * ε := mul_nonneg hγ₀.le hε₀
  linarith [show (γ + 14 * ((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2) * ε =
      γ * ε + 14 * (((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2 * ε) by ring,
    show 4 * ((γ + 4 * ((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2) * ε) =
      4 * (γ * ε) + 16 * (((1 - γ) / γ ^ 2) * m ^ 3 * (Fintype.card ι : ℝ) ^ 2 * ε) by ring]

/-- Asymptotic big-O quantization error bound for `mkorInvUpdate` as `ε → 0⁺`: for any quantized
matrix-vector family `(J' ε, j' ε)` within entrywise error `ε` of `(J, j)` (`J.PosSemidef`,
`0 < γ ≤ 1`, `J.maxNorm ≤ m`, `|j i| ≤ m`), the update error is
`O((γ + 4 * ((1 - γ) / γ ^ 2) * m ^ 3 * d ^ 2) * ε)`. -/
theorem isBigO_mkorInvUpdate_quantization {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJpsd : J.PosSemidef) {j : ι → ℝ} {γ m : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m)
    {J' : ℝ → Matrix ι ι ℝ} {j' : ℝ → ι → ℝ}
    (hquant : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), (J' ε - J).maxNorm ≤ ε ∧ ∀ i, |j' ε i - j i| ≤ ε) :
    (fun ε : ℝ ↦ (mkorInvUpdate γ (J' ε) (j' ε) - mkorInvUpdate γ J j).maxNorm)
      =O[𝓝[≥] (0 : ℝ)] (fun ε : ℝ ↦ mkorQuantRate γ m (Fintype.card ι) ε) := by
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [eventually_maxNorm_mkorInvUpdate_sub_le hJpsd hγ₀ hγ₁ hJ hj, hquant,
    self_mem_nhdsWithin] with ε hbound hq hε
  have hε₀ : 0 ≤ ε := hε
  rw [Real.norm_of_nonneg (Matrix.maxNorm_nonneg _),
    Real.norm_of_nonneg (mkorQuantRate_nonneg hγ₀ hγ₁ hm _ hε₀)]
  exact hbound (J' ε) (j' ε) hq.1 hq.2

/-- Direct specialization of the asymptotic quantization error bound to the unstabilized MKOR
inverse-factor trajectory `mkorInvSeq γ v t` (positive semidefiniteness discharged automatically).
-/
theorem isBigO_mkorInvSeq_quantization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ m : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : ℕ → ι → ℝ) (t : ℕ)
    (hJ : (mkorInvSeq γ v t).maxNorm ≤ m) (hv : ∀ i, |v t i| ≤ m)
    {J' : ℝ → Matrix ι ι ℝ} {j' : ℝ → ι → ℝ}
    (hquant : ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
      (J' ε - mkorInvSeq γ v t).maxNorm ≤ ε ∧ ∀ i, |j' ε i - v t i| ≤ ε) :
    (fun ε : ℝ ↦ (mkorInvUpdate γ (J' ε) (j' ε) - mkorInvSeq γ v (t + 1)).maxNorm)
      =O[𝓝[≥] (0 : ℝ)] (fun ε : ℝ ↦ mkorQuantRate γ m (Fintype.card ι) ε) := by
  rw [mkorInvSeq_succ]
  exact isBigO_mkorInvUpdate_quantization (mkorInvSeq_posDef hγ₀ hγ₁ v t).posSemidef
    hγ₀ hγ₁ hJ hv hquant

/-- Direct specialization of the asymptotic quantization error bound to the norm-stabilized MKOR
inverse-factor trajectory `mkorStabilizedInvSeq εₛ ζ γ v t` for `0 ≤ ζ ≤ 1` and `0 < γ ≤ 1`. -/
theorem isBigO_mkorStabilizedInvSeq_quantization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (εₛ : ℝ) {ζ γ m : ℝ} (hζ₀ : 0 ≤ ζ) (hζ₁ : ζ ≤ 1) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (v : ℕ → ι → ℝ) (t : ℕ)
    (hJ : (normStabilize εₛ ζ (mkorStabilizedInvSeq εₛ ζ γ v t)).maxNorm ≤ m)
    (hv : ∀ i, |v t i| ≤ m)
    {J' : ℝ → Matrix ι ι ℝ} {j' : ℝ → ι → ℝ}
    (hquant : ∀ᶠ ε in 𝓝[≥] (0 : ℝ),
      (J' ε - normStabilize εₛ ζ (mkorStabilizedInvSeq εₛ ζ γ v t)).maxNorm ≤ ε ∧
        ∀ i, |j' ε i - v t i| ≤ ε) :
    (fun ε : ℝ ↦
      (mkorInvUpdate γ (J' ε) (j' ε) - mkorStabilizedInvSeq εₛ ζ γ v (t + 1)).maxNorm)
      =O[𝓝[≥] (0 : ℝ)] (fun ε : ℝ ↦ mkorQuantRate γ m (Fintype.card ι) ε) := by
  rw [mkorStabilizedInvSeq_succ]
  exact isBigO_mkorInvUpdate_quantization
    (normStabilize_posSemidef
      (mkorStabilizedInvSeq_posDef hγ₀ hγ₁ ⟨hζ₀, hζ₁⟩ εₛ v t).posSemidef ⟨hζ₀, hζ₁⟩ εₛ)
    hγ₀ hγ₁ hJ hv hquant

/-- Entrywise uniform quantization via `FloatingPoint.uniformQuantize (2 * ε)` achieves
`O(mkorQuantRate γ m (card ι) ε)` inverse-factor update error as `ε → 0⁺` (`𝓝[>] 0`). -/
theorem isBigO_mkorInvUpdate_uniformQuantize {ι : Type*} [Fintype ι]
    {J : Matrix ι ι ℝ} (hJpsd : J.PosSemidef) {j : ι → ℝ} {γ m : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hJ : J.maxNorm ≤ m) (hj : ∀ i, |j i| ≤ m) :
    (fun ε : ℝ ↦
      (mkorInvUpdate γ (J.map (FloatingPoint.uniformQuantize (2 * ε)))
          (fun i ↦ FloatingPoint.uniformQuantize (2 * ε) (j i)) -
        mkorInvUpdate γ J j).maxNorm)
      =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ mkorQuantRate γ m (Fintype.card ι) ε) := by
  have hm : 0 ≤ m := le_trans (Matrix.maxNorm_nonneg J) hJ
  have hev := (eventually_maxNorm_mkorInvUpdate_sub_le hJpsd hγ₀ hγ₁ hJ hj).filter_mono
    (nhdsWithin_mono (0 : ℝ) Set.Ioi_subset_Ici_self)
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [hev, self_mem_nhdsWithin] with ε hbound hε
  have hε_pos : 0 < ε := hε
  have h2ε : 0 < 2 * ε := by positivity
  rw [Real.norm_of_nonneg (Matrix.maxNorm_nonneg _),
    Real.norm_of_nonneg (mkorQuantRate_nonneg hγ₀ hγ₁ hm _ hε_pos.le)]
  refine hbound _ _ ?_ ?_
  · rw [Matrix.maxNorm_le_iff hε_pos.le]
    intro i k
    simpa [Matrix.sub_apply] using
      (FloatingPoint.abs_uniformQuantize_sub_le h2ε (J i k)).trans_eq (by ring)
  · intro i
    exact (FloatingPoint.abs_uniformQuantize_sub_le h2ε (j i)).trans_eq (by ring)

/-- Concrete `Fin 2` positive-definite witness (`J = [[2, 1], [1, 2]]`, `j = [1, -1]`,
`γ = 1 / 2`, `m = 2`) showing that entrywise uniform mid-tread quantization
`FloatingPoint.uniformQuantize (2 * ε)` (for `0 < ε`, exact at `ε ≤ 0`) is non-degenerate,
genuinely perturbs `J`, and satisfies all hypotheses and the `=O[𝓝[≥] (0 : ℝ)]` conclusion of
`isBigO_mkorInvUpdate_quantization`. -/
theorem exists_uniformQuantize_mkor_error_bound :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2 → ℝ)
      (J' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (j' : ℝ → Fin 2 → ℝ),
      J.PosDef ∧ j ≠ 0 ∧ J.maxNorm = 2 ∧ (∀ i, |j i| ≤ 2) ∧
        (∀ ε > 0, J' ε = J.map (FloatingPoint.uniformQuantize (2 * ε)) ∧
          j' ε = fun i ↦ FloatingPoint.uniformQuantize (2 * ε) (j i)) ∧
        J' 1 ≠ J ∧
        (∀ ε ≥ 0, (J' ε - J).maxNorm ≤ ε ∧ ∀ i, |j' ε i - j i| ≤ ε) ∧
        ((fun ε : ℝ ↦ (mkorInvUpdate (1 / 2) (J' ε) (j' ε) - mkorInvUpdate (1 / 2) J j).maxNorm)
          =O[𝓝[≥] (0 : ℝ)] (fun ε : ℝ ↦ mkorQuantRate (1 / 2) 2 (Fintype.card (Fin 2)) ε)) := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  set j : Fin 2 → ℝ := ![1, -1]
  set J' : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun ε ↦ if 0 < ε then J.map (FloatingPoint.uniformQuantize (2 * ε)) else J
  set j' : ℝ → Fin 2 → ℝ :=
    fun ε i ↦ if 0 < ε then FloatingPoint.uniformQuantize (2 * ε) (j i) else j i
  have hJpd : J.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i k; fin_cases i <;> fin_cases k <;> simp [J]
    · simp only [star_trivial]
      have hquad : x ⬝ᵥ (J *ᵥ x) = (x 0 + x 1) ^ 2 + (x 0) ^ 2 + (x 1) ^ 2 := by
        simp only [dotProduct, mulVec, Fin.sum_univ_two, J, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hquad]
      by_contra hle
      have h0 : x 0 = 0 := by
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by
        nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  have hj_ne : j ≠ 0 := by
    intro h
    have h0 : j 0 = 0 := congr_fun h 0
    simp [j] at h0
  have hJ_le : J.maxNorm ≤ 2 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i k; fin_cases i <;> fin_cases k <;> simp [J]
  have hJ_eq : J.maxNorm = 2 := by
    refine le_antisymm hJ_le ?_
    have h00 := Matrix.abs_apply_le_maxNorm J 0 0
    simp [J] at h00
    linarith
  have hj_le : ∀ i, |j i| ≤ 2 := by
    intro i; fin_cases i <;> simp [j]
  have hpos_eq : ∀ ε > 0, J' ε = J.map (FloatingPoint.uniformQuantize (2 * ε)) ∧
      j' ε = fun i ↦ FloatingPoint.uniformQuantize (2 * ε) (j i) := by
    intro ε hε
    exact ⟨by simp [J', hε], funext fun i ↦ by simp [j', hε]⟩
  have hne : J' 1 ≠ J := by
    intro heq
    have h01 := congr_fun₂ heq 0 1
    simp only [J', zero_lt_one, ↓reduceIte, Matrix.map_apply, J, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    have hhalf := FloatingPoint.uniformQuantize_half_step (by norm_num : (0 : ℝ) < 2 * 1)
    norm_num at hhalf h01
  have hq_all : ∀ ε ≥ 0, (J' ε - J).maxNorm ≤ ε ∧ ∀ i, |j' ε i - j i| ≤ ε := by
    intro ε hε
    by_cases hε_pos : 0 < ε
    · have h2ε : 0 < 2 * ε := by positivity
      refine ⟨?_, fun i ↦ ?_⟩
      · have hJ'_eq : J' ε = J.map (FloatingPoint.uniformQuantize (2 * ε)) := by simp [J', hε_pos]
        rw [hJ'_eq, Matrix.maxNorm_le_iff hε]
        intro i k
        simpa [Matrix.sub_apply] using
          (FloatingPoint.abs_uniformQuantize_sub_le h2ε (J i k)).trans_eq (by ring)
      · simp only [j', hε_pos, ↓reduceIte]
        exact (FloatingPoint.abs_uniformQuantize_sub_le h2ε (j i)).trans_eq (by ring)
    · have hε0 : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε
      subst hε0
      simp [J', j']
  refine ⟨J, j, J', j', hJpd, hj_ne, hJ_eq, hj_le, hpos_eq, hne, hq_all, ?_⟩
  refine isBigO_mkorInvUpdate_quantization hJpd.posSemidef (by norm_num) (by norm_num)
    hJ_le hj_le ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hq_all ε hε

/-- **Zero-denominator singularity without positive semidefiniteness**: on `Fin 2`, the indefinite
diagonal matrix `J = diagonal ![-4, 1]` with `j = ![1, 0]` and `γ = 1 / 2` satisfies
`J.maxNorm ≤ 4` and `∀ i, |j i| ≤ 4`, yet its MKOR scalar denominator vanishes
(`mkorDenom (1 / 2) J j = 0`), so the rational update formula has a pole without `J.PosSemidef`. -/
theorem exists_mkorDenom_eq_zero_of_not_posSemidef :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2 → ℝ),
      ¬ J.PosSemidef ∧ J.maxNorm ≤ 4 ∧ (∀ i, |j i| ≤ 4) ∧ mkorDenom (1 / 2) J j = 0 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-4, 1]
  set j : Fin 2 → ℝ := ![1, 0]
  have hnot_psd : ¬ J.PosSemidef := by
    intro hpsd
    have hdiag : 0 ≤ J 0 0 := hpsd.diag_nonneg
    simp [J] at hdiag
    norm_num at hdiag
  have hJ_le : J.maxNorm ≤ 4 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i k
    fin_cases i <;> fin_cases k <;> simp [J]
  have hj_le : ∀ i, |j i| ≤ 4 := by
    intro i
    fin_cases i <;> simp [j]
  have hden0 : mkorDenom (1 / 2) J j = 0 := by
    simp [mkorDenom_def, J, j, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨J, j, hnot_psd, hJ_le, hj_le, hden0⟩

/-- **Sharpness of positive semidefiniteness in `isBigO_mkorInvUpdate_quantization` (zero
division by zero)**: for every constant `C : ℝ`, there exist an indefinite `2 × 2` matrix `J`
(`¬ J.PosSemidef`, `J.maxNorm ≤ 4`), a vector `j` (`∀ i, |j i| ≤ 4`), and a perturbation family
`J'` (`∀ ε ≥ 0, (J' ε - J).maxNorm ≤ ε`) with strictly positive denominators
(`0 < mkorDenom (1 / 2) J j` and `∀ ε ≥ 0, 0 < mkorDenom (1 / 2) (J' ε) j`), such that eventually
as `ε → 0⁺` (`𝓝[>] 0`), the quantization error exceeds `C * mkorQuantRate (1 / 2) 4 2 ε`. -/
theorem exists_mkorInvUpdate_quantization_unbounded_of_not_posSemidef (C : ℝ) :
    ∃ (J : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2 → ℝ) (J' : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      ¬ J.PosSemidef ∧ J.maxNorm ≤ 4 ∧ (∀ i, |j i| ≤ 4) ∧
        0 < mkorDenom (1 / 2) J j ∧
        (∀ ε ≥ 0, 0 < mkorDenom (1 / 2) (J' ε) j ∧ (J' ε - J).maxNorm ≤ ε) ∧
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          C * mkorQuantRate (1 / 2) 4 (Fintype.card (Fin 2)) ε <
            (mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j).maxNorm := by
  set M : ℝ := max C 0
  have hC_le_M : C ≤ M := le_max_left C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  set δ : ℝ := 1 / (40 * M + 10)
  have hdenom_pos : 0 < 40 * M + 10 := by linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr hdenom_pos
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hδ_le : δ ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-4 + δ, 1]
  set j : Fin 2 → ℝ := ![1, 0]
  set J' : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ε ↦ Matrix.diagonal ![-4 + δ + ε, 1]
  have hnot_psd : ¬ J.PosSemidef := by
    intro hpsd
    have hdiag : 0 ≤ J 0 0 := hpsd.diag_nonneg
    simp [J] at hdiag
    linarith
  have hJ_le : J.maxNorm ≤ 4 := by
    rw [Matrix.maxNorm_le_iff (by norm_num)]
    intro i k
    fin_cases i <;> fin_cases k
    · simp only [J, Matrix.diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp [J]
    · simp [J]
    · simp [J]
  have hj_le : ∀ i, |j i| ≤ 4 := by
    intro i
    fin_cases i <;> simp [j]
  have hdenJ : mkorDenom (1 / 2) J j = δ / 4 := by
    simp only [mkorDenom_def, J, j, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero]
    ring
  have hdenJ_pos : 0 < mkorDenom (1 / 2) J j := by
    rw [hdenJ]
    linarith
  have hdenJ' : ∀ ε, mkorDenom (1 / 2) (J' ε) j = (δ + ε) / 4 := by
    intro ε
    simp only [mkorDenom_def, J', j, mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, zero_ne_one, one_ne_zero]
    ring
  have hJ'_all : ∀ ε ≥ 0, 0 < mkorDenom (1 / 2) (J' ε) j ∧ (J' ε - J).maxNorm ≤ ε := by
    intro ε hε
    refine ⟨?_, ?_⟩
    · rw [hdenJ']
      linarith
    · rw [Matrix.maxNorm_le_iff hε]
      intro i k
      fin_cases i <;> fin_cases k <;> simp [J', J, abs_of_nonneg hε, hε]
  refine ⟨J, j, J', hnot_psd, hJ_le, hj_le, hdenJ_pos, hJ'_all, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
  obtain ⟨hε_pos, hε_lt⟩ := hε
  have hδε_pos : 0 < δ + ε := add_pos hδ_pos hε_pos
  have hδε_ne : δ + ε ≠ 0 := hδε_pos.ne'
  have hval : (mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j) 0 0 =
      ε / 2 + 8 * ε * (δ ^ 2 + δ * ε - 16) / (δ * (δ + ε)) := by
    simp only [Matrix.sub_apply, mkorInvUpdate_apply, hdenJ', hdenJ, J', J, j, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_ne_one]
    field_simp [hδ_ne, hδε_ne]
    ring
  have hδ_sq_le : δ ^ 2 ≤ 1 / 100 := by nlinarith
  have hδε_le : δ * ε ≤ 1 / 100 := by nlinarith
  have hnum_ge : 120 * ε ≤ 8 * ε * (16 - δ ^ 2 - δ * ε) := by nlinarith
  have hden_le : δ * (δ + ε) ≤ 2 * δ ^ 2 := by nlinarith
  have hquot_ge : (60 / δ ^ 2) * ε ≤ 8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε)) := by
    have hmul_eq : (8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε))) * (δ * (δ + ε)) =
        8 * ε * (16 - δ ^ 2 - δ * ε) :=
      div_mul_cancel₀ _ (mul_ne_zero hδ_ne hδε_ne)
    have hquot_nonneg : 0 ≤ 8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε)) :=
      div_nonneg (by linarith) (mul_nonneg hδ_pos.le hδε_pos.le)
    have hstep1 : 120 * ε ≤ (8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε))) * (2 * δ ^ 2) := by
      calc 120 * ε ≤ 8 * ε * (16 - δ ^ 2 - δ * ε) := hnum_ge
        _ = (8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε))) * (δ * (δ + ε)) := hmul_eq.symm
        _ ≤ (8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε))) * (2 * δ ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le hquot_nonneg
    have h120 : 120 * ε = ((60 / δ ^ 2) * ε) * (2 * δ ^ 2) := by
      field_simp [hδ_ne]
      ring
    rw [h120] at hstep1
    exact le_of_mul_le_mul_right hstep1 (by positivity)
  have h1_le_inv_sq : 1 ≤ 1 / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
    linarith
  have hneg_quot : -(8 * ε * (δ ^ 2 + δ * ε - 16) / (δ * (δ + ε))) =
      8 * ε * (16 - δ ^ 2 - δ * ε) / (δ * (δ + ε)) := by ring
  have hneg_ge : (59 / δ ^ 2) * ε ≤
      -(mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j) 0 0 := by
    rw [hval, neg_add, hneg_quot]
    have h59 : (59 / δ ^ 2) * ε = (60 / δ ^ 2) * ε - (1 / δ ^ 2) * ε := by ring
    nlinarith
  have hrate : mkorQuantRate (1 / 2) 4 (Fintype.card (Fin 2)) ε = (4097 / 2) * ε := by
    rw [mkorQuantRate_def, Fintype.card_fin]
    norm_num
  have hinvδ : 1 / δ = 40 * M + 10 := one_div_one_div (40 * M + 10)
  have hcoeff_gt : C * (4097 / 2) < 59 / δ ^ 2 := by
    have hsq_eq : 59 / δ ^ 2 = 59 * (40 * M + 10) ^ 2 := by
      rw [← hinvδ]
      ring
    rw [hsq_eq]
    nlinarith
  have h00 := Matrix.abs_apply_le_maxNorm
    (mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j) 0 0
  have habs : -(mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j) 0 0 ≤
      |(mkorInvUpdate (1 / 2) (J' ε) j - mkorInvUpdate (1 / 2) J j) 0 0| := neg_le_abs _
  rw [hrate]
  nlinarith

end AsymptoticQuantizationBounds

end Papers.arxiv_2306_01685
