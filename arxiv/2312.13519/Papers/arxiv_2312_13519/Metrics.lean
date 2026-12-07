module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Nokhwal, Manoj Chandrasekharan, Ankit
   Chaudhary, "Secure Information Embedding in Images with Hybrid Firefly Algorithm",
   arXiv:2312.13519, https://arxiv.org/abs/2312.13519. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Evaluation Metrics: MSE, PSNR, UQI, SSIM, and Combined Fitness (§4.3)

Formalizes the image-quality evaluation metrics and multi-objective fitness function from
Section 4.3 (`ssec:metrics`, `main.tex:549-608`) of Sahil Nokhwal, Manoj Chandrasekharan, and
Ankit Chaudhary, *"Secure Information Embedding in Images with Hybrid Firefly Algorithm"*
(`arXiv:2312.13519`), strictly under standard Lean axioms.

## Main definitions

- `windowMean`, `windowVar`, `windowStd`, `windowCov`: empirical mean, variance, standard
  deviation, and covariance over a finite image window `u v : ι → ℝ`.
- `literalSSE` and `imageMSE`: literal sum-of-squared-errors from Eq. (8) (`main.tex:558`) and
  the normalized mean squared error matching the prose definition (`main.tex:554`).
- `psnrRatio`, `psnrDiffSqrt`, `psnr`: the three forms of PSNR in Eq. (9) (`main.tex:565-574`).
- `uqi`, `uqiCorrLit`, `uqiCorr`, `uqiLum`, `uqiContrastLit`, `uqiContrast`: the Universal
  Image Quality Index `Q` (`main.tex:589`) and its literal Eq. (11) (`main.tex:597`) vs.
  repaired Wang–Bovik three-factor decompositions.
- `ssimLit` and `ssim`: literal Eq. (12) (`main.tex:604`) with `+ 1` in the denominator and the
  repaired standard SSIM with `+ c₁`.
- `combinedFitness`, `defaultFitness`, `imageFitness`: the multi-objective fitness function `Z`
  from Eq. (10) (`main.tex:578-584`).

## Main results

- `literalSSE_ne_imageMSE_counterexample`: exhibits a 2×2 image pair where literal Eq. (8) differs
  from the prose mean squared error.
- `psnrRatio_eq_psnrDiffSqrt`, `psnrDiffSqrt_eq_psnr`, `psnrRatio_eq_psnr`, `psnr_strictAnti_mse`,
  `psnr_zero_mse_lt_of_pos_lt_one`: exact algebraic equivalence, monotonicity, and `mse = 0`
  totalization behavior of Eq. (9).
- `uqiCorrLit_exceeds_one_counterexample`, `uqiContrastLit_le_half`: refutes the literal Eq. (11)
  component-range claims (`main.tex:597, 601`).
- `uqi_eq_std_prod`, `uqiCorr_mem_Icc`, `uqiLum_mem_Icc_of_nonneg`, `uqiContrast_mem_Icc`,
  `uqi_mem_Icc`: repaired three-factor bounds and `Q ∈ [-1, 1]` (`main.tex:602`).
- `ssimLit_exceeds_one_counterexample`: refutes `SSIM ∈ [-1, 1]` for literal Eq. (12) when
  `c₁ > 1`.
- `ssim_mem_Ioc`, `ssim_eq_one_iff`, `tendsto_ssim_uqi`: sharp `-1 < SSIM ≤ 1` bound, identity
  of indiscernibles (`SSIM(u, v) = 1 ↔ u = v`), and convergence `SSIM → Q` as `(c₁, c₂) → (0, 0)`.
- `combinedFitness_mono`, `combinedFitness_strictMono`, `combinedFitness_mem_Icc`: monotonicity
  and convex-combination bounds for Eq. (10).
-/

public section

namespace Papers.arxiv_2312_13519

section WindowStats

variable {ι : Type*} [Fintype ι]

/-- Empirical mean `û` of an image window `u : ι → ℝ` (`main.tex:591`). -/
noncomputable def windowMean (u : ι → ℝ) : ℝ :=
  (∑ i : ι, u i) / (Fintype.card ι : ℝ)

/-- Empirical variance `σ_u^2` of an image window `u : ι → ℝ` (`main.tex:592`). -/
noncomputable def windowVar (u : ι → ℝ) : ℝ :=
  (∑ i : ι, (u i - windowMean u) ^ 2) / (Fintype.card ι : ℝ)

/-- Empirical standard deviation `σ_u = √(σ_u^2)` of an image window `u : ι → ℝ`. -/
noncomputable def windowStd (u : ι → ℝ) : ℝ :=
  Real.sqrt (windowVar u)

/-- Empirical covariance `σ_{uv}` of image windows `u, v : ι → ℝ` (`main.tex:592`). -/
noncomputable def windowCov (u v : ι → ℝ) : ℝ :=
  (∑ i : ι, (u i - windowMean u) * (v i - windowMean v)) / (Fintype.card ι : ℝ)

/-- The empirical mean of a non-negative image window is non-negative. -/
theorem windowMean_nonneg {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) : 0 ≤ windowMean u := by
  unfold windowMean
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ hu i) (Nat.cast_nonneg _)

/-- Empirical variance is always non-negative. -/
theorem windowVar_nonneg (u : ι → ℝ) : 0 ≤ windowVar u := by
  unfold windowVar
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Empirical standard deviation is always non-negative. -/
theorem windowStd_nonneg (u : ι → ℝ) : 0 ≤ windowStd u :=
  Real.sqrt_nonneg _

/-- Squaring the empirical standard deviation recovers the empirical variance. -/
theorem windowStd_sq (u : ι → ℝ) : windowStd u ^ 2 = windowVar u :=
  Real.sq_sqrt (windowVar_nonneg u)

/-- Empirical covariance is symmetric in its two window arguments. -/
theorem windowCov_comm (u v : ι → ℝ) : windowCov u v = windowCov v u := by
  unfold windowCov
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Empirical self-covariance equals empirical variance. -/
theorem windowCov_self (u : ι → ℝ) : windowCov u u = windowVar u := by
  unfold windowCov windowVar
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Empirical Cauchy–Schwarz inequality for sample covariance and variances. -/
theorem windowCov_sq_le (u v : ι → ℝ) : windowCov u v ^ 2 ≤ windowVar u * windowVar v := by
  unfold windowCov windowVar
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ u i - windowMean u) (fun i ↦ v i - windowMean v))
    (sq_nonneg _)

/-- Absolute empirical covariance is bounded by the product of empirical standard deviations. -/
theorem abs_windowCov_le (u v : ι → ℝ) : |windowCov u v| ≤ windowStd u * windowStd v := by
  have hsq : |windowCov u v| ^ 2 ≤ (windowStd u * windowStd v) ^ 2 := by
    rw [sq_abs, mul_pow, windowStd_sq, windowStd_sq]
    exact windowCov_sq_le u v
  nlinarith [abs_nonneg (windowCov u v), mul_nonneg (windowStd_nonneg u) (windowStd_nonneg v)]

/-- AM–GM + Cauchy–Schwarz bound `2 |σ_{uv}| ≤ σ_u^2 + σ_v^2`. -/
theorem two_mul_abs_windowCov_le (u v : ι → ℝ) :
    2 * |windowCov u v| ≤ windowVar u + windowVar v := by
  have hcs := abs_windowCov_le u v
  have ham : 2 * (windowStd u * windowStd v) ≤ windowStd u ^ 2 + windowStd v ^ 2 := by
    nlinarith [sq_nonneg (windowStd u - windowStd v)]
  rw [windowStd_sq, windowStd_sq] at ham
  linarith

/-- Variance of the difference of centered windows equals `σ_u^2 - 2 σ_{uv} + σ_v^2`. -/
theorem windowVar_sub_identity (u v : ι → ℝ) :
    windowVar u - 2 * windowCov u v + windowVar v =
      (∑ i : ι, ((u i - windowMean u) - (v i - windowMean v)) ^ 2) / (Fintype.card ι : ℝ) := by
  unfold windowVar windowCov
  have hsum :
      ∑ i : ι, ((u i - windowMean u) - (v i - windowMean v)) ^ 2 =
        ∑ i : ι, (u i - windowMean u) ^ 2 -
          2 * ∑ i : ι, (u i - windowMean u) * (v i - windowMean v) +
          ∑ i : ι, (v i - windowMean v) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- Variance of the sum of centered windows equals `σ_u^2 + 2 σ_{uv} + σ_v^2`. -/
theorem windowVar_add_identity (u v : ι → ℝ) :
    windowVar u + 2 * windowCov u v + windowVar v =
      (∑ i : ι, ((u i - windowMean u) + (v i - windowMean v)) ^ 2) / (Fintype.card ι : ℝ) := by
  unfold windowVar windowCov
  have hsum :
      ∑ i : ι, ((u i - windowMean u) + (v i - windowMean v)) ^ 2 =
        ∑ i : ι, (u i - windowMean u) ^ 2 +
          2 * ∑ i : ι, (u i - windowMean u) * (v i - windowMean v) +
          ∑ i : ι, (v i - windowMean v) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

/-- `σ_u^2 - 2 σ_{uv} + σ_v^2 = 0` iff the centered windows coincide pointwise. -/
theorem windowVar_sub_eq_zero_iff [Nonempty ι] (u v : ι → ℝ) :
    windowVar u - 2 * windowCov u v + windowVar v = 0 ↔
      ∀ i, u i - windowMean u = v i - windowMean v := by
  rw [windowVar_sub_identity]
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_zero_iff]
  constructor
  · intro h
    have hsum : ∑ i : ι, ((u i - windowMean u) - (v i - windowMean v)) ^ 2 = 0 :=
      h.resolve_right hcard.ne'
    intro i
    have hsq :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    left
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, sub_self, sq, mul_zero]

end WindowStats

section MSE

/-- Literal Eq. (8) (`main.tex:558`): unnormalized sum of squared pixel errors
`∑_{i=0}^{m-1} ∑_{j=0}^{n-1} (X_c(i, j) - X_s(i, j))^2`. -/
def literalSSE {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (cover (i, j) - stego (i, j)) ^ 2

/-- Normalized Mean Squared Error matching the prose definition in §4.3 (`main.tex:554`):
average squared difference across all `m * n` pixels. -/
noncomputable def imageMSE {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) : ℝ :=
  literalSSE cover stego / (m * n : ℝ)

/-- Product-index sum representation of `literalSSE`. -/
theorem literalSSE_eq_sum_prod {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    literalSSE cover stego = ∑ p : Fin m × Fin n, (cover p - stego p) ^ 2 := by
  unfold literalSSE
  rw [← Fintype.sum_prod_type']

/-- `literalSSE` is always non-negative. -/
theorem literalSSE_nonneg {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    0 ≤ literalSSE cover stego :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `literalSSE` is symmetric in cover and steganographic images. -/
theorem literalSSE_symm {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    literalSSE cover stego = literalSSE stego cover := by
  unfold literalSSE
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- `literalSSE` vanishes on identical images. -/
@[simp]
theorem literalSSE_self {m n : ℕ} (img : Fin m × Fin n → ℝ) :
    literalSSE img img = 0 := by
  unfold literalSSE
  simp

/-- `literalSSE` equals zero if and only if the two images are equal. -/
theorem literalSSE_eq_zero_iff {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    literalSSE cover stego = 0 ↔ cover = stego := by
  rw [literalSSE_eq_sum_prod]
  constructor
  · intro h
    funext p
    have hp :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦ sq_nonneg _)).mp h p (Finset.mem_univ p)
    linarith [sq_eq_zero_iff.mp hp]
  · rintro rfl
    simp

/-- `imageMSE` is always non-negative. -/
theorem imageMSE_nonneg {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    0 ≤ imageMSE cover stego :=
  div_nonneg (literalSSE_nonneg cover stego) (by positivity)

/-- `imageMSE` is symmetric in cover and steganographic images. -/
theorem imageMSE_symm {m n : ℕ} (cover stego : Fin m × Fin n → ℝ) :
    imageMSE cover stego = imageMSE stego cover := by
  unfold imageMSE
  rw [literalSSE_symm]

/-- `imageMSE` vanishes on identical images. -/
@[simp]
theorem imageMSE_self {m n : ℕ} (img : Fin m × Fin n → ℝ) :
    imageMSE img img = 0 := by
  unfold imageMSE
  simp

/-- Scaling relation `literalSSE = (m * n) * imageMSE` for non-empty dimensions. -/
theorem literalSSE_eq_mul_imageMSE {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cover stego : Fin m × Fin n → ℝ) :
    literalSSE cover stego = (m * n : ℝ) * imageMSE cover stego := by
  unfold imageMSE
  have hmn : (m * n : ℝ) ≠ 0 := by positivity
  field_simp

/-- For positive dimensions, `imageMSE` equals zero iff the two images coincide. -/
theorem imageMSE_eq_zero_iff {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (cover stego : Fin m × Fin n → ℝ) :
    imageMSE cover stego = 0 ↔ cover = stego := by
  unfold imageMSE
  have hmn : (m * n : ℝ) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hmn, literalSSE_eq_zero_iff]

/-- Counterexample showing literal Eq. (8) (`main.tex:558`) differs from the prose mean squared
error (`main.tex:554`) whenever `m * n > 1` and the images differ. -/
theorem literalSSE_ne_imageMSE_counterexample :
    ∃ cover stego : Fin 2 × Fin 2 → ℝ,
      (∀ p, 0 ≤ cover p ∧ cover p ≤ 255) ∧ (∀ p, 0 ≤ stego p ∧ stego p ≤ 255) ∧
      literalSSE cover stego = 4 ∧ imageMSE cover stego = 1 ∧
      literalSSE cover stego ≠ imageMSE cover stego := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · unfold literalSSE
    norm_num
  · unfold imageMSE literalSSE
    norm_num
  · unfold imageMSE literalSSE
    norm_num

end MSE

section PSNR

/-- Ratio form of PSNR from the first display of §4.3 (`main.tex:566`):
`20 * log₁₀(MAX_C / √MSE)`. -/
noncomputable def psnrRatio (maxC mse : ℝ) : ℝ :=
  20 * Real.logb 10 (maxC / Real.sqrt mse)

/-- Difference-of-logs form of PSNR from the second display of §4.3 (`main.tex:569`):
`20 * (log₁₀(MAX_C) - log₁₀(√MSE))`. -/
noncomputable def psnrDiffSqrt (maxC mse : ℝ) : ℝ :=
  20 * (Real.logb 10 maxC - Real.logb 10 (Real.sqrt mse))

/-- Expanded form of PSNR from Eq. (9) (`main.tex:573`):
`20 * log₁₀(MAX_C) - 10 * log₁₀(MSE)`. Only physically meaningful for `0 < mse`, as Mathlib
totalizes `Real.logb 10 0 = 0` (mapping `mse = 0` to `20 * log₁₀(MAX_C) = psnr maxC 1`). -/
noncomputable def psnr (maxC mse : ℝ) : ℝ :=
  20 * Real.logb 10 maxC - 10 * Real.logb 10 mse

/-- First algebraic step in `main.tex:566-569`:
`20 * log₁₀(MAX_C / √MSE) = 20 * (log₁₀(MAX_C) - log₁₀(√MSE))`. -/
theorem psnrRatio_eq_psnrDiffSqrt {maxC mse : ℝ} (hmax : 0 < maxC) (hmse : 0 < mse) :
    psnrRatio maxC mse = psnrDiffSqrt maxC mse := by
  unfold psnrRatio psnrDiffSqrt
  rw [Real.logb_div hmax.ne' (Real.sqrt_pos.mpr hmse).ne']

/-- Second algebraic step in `main.tex:569-573`:
`20 * (log₁₀(MAX_C) - log₁₀(√MSE)) = 20 * log₁₀(MAX_C) - 10 * log₁₀(MSE)`. -/
theorem psnrDiffSqrt_eq_psnr {maxC mse : ℝ} (hmse : 0 < mse) :
    psnrDiffSqrt maxC mse = psnr maxC mse := by
  unfold psnrDiffSqrt psnr
  have hsqrt : Real.logb 10 (Real.sqrt mse) = Real.logb 10 mse / 2 := by
    have hmul : Real.logb 10 mse = Real.logb 10 (Real.sqrt mse * Real.sqrt mse) := by
      rw [Real.mul_self_sqrt hmse.le]
    have hpos : Real.sqrt mse ≠ 0 := (Real.sqrt_pos.mpr hmse).ne'
    rw [hmul, Real.logb_mul hpos hpos]
    ring
  rw [hsqrt]
  ring

/-- End-to-end equivalence of the three PSNR displays in §4.3 (`main.tex:566-573`). -/
theorem psnrRatio_eq_psnr {maxC mse : ℝ} (hmax : 0 < maxC) (hmse : 0 < mse) :
    psnrRatio maxC mse = psnr maxC mse :=
  (psnrRatio_eq_psnrDiffSqrt hmax hmse).trans (psnrDiffSqrt_eq_psnr hmse)

/-- PSNR strictly decreases as MSE increases (`main.tex:550`). -/
theorem psnr_strictAnti_mse {maxC mse₁ mse₂ : ℝ} (hmse₁ : 0 < mse₁) (hlt : mse₁ < mse₂) :
    psnr maxC mse₂ < psnr maxC mse₁ := by
  unfold psnr
  have hlog : Real.logb 10 mse₁ < Real.logb 10 mse₂ :=
    Real.logb_lt_logb (by norm_num) hmse₁ hlt
  linarith

/-- PSNR strictly increases with `MAX_C`. -/
theorem psnr_strictMono_maxC {maxC₁ maxC₂ mse : ℝ} (hmax₁ : 0 < maxC₁) (hlt : maxC₁ < maxC₂) :
    psnr maxC₁ mse < psnr maxC₂ mse := by
  unfold psnr
  have hlog : Real.logb 10 maxC₁ < Real.logb 10 maxC₂ :=
    Real.logb_lt_logb (by norm_num) hmax₁ hlt
  linarith

/-- Whenever `0 < mse ≤ 1`, PSNR is at least `20 * log₁₀(MAX_C)`. -/
theorem psnr_ge_of_mse_le_one {maxC mse : ℝ} (hmse : 0 < mse) (hle : mse ≤ 1) :
    20 * Real.logb 10 maxC ≤ psnr maxC mse := by
  unfold psnr
  have hlog : Real.logb 10 mse ≤ Real.logb 10 1 :=
    Real.logb_le_logb_of_le (by norm_num) hmse hle
  rw [Real.logb_one] at hlog
  linarith

/-- At `mse = 0`, the totalized ratio form `psnrRatio maxC 0` evaluates to `0`. -/
@[simp]
theorem psnrRatio_zero_mse (maxC : ℝ) : psnrRatio maxC 0 = 0 := by
  unfold psnrRatio
  simp

/-- At `mse = 0`, the totalized expanded form `psnr maxC 0` evaluates to `20 * log₁₀(MAX_C)`. -/
@[simp]
theorem psnr_zero_mse (maxC : ℝ) : psnr maxC 0 = 20 * Real.logb 10 maxC := by
  unfold psnr
  simp

/-- Sharpness of `0 < mse` in `psnrRatio_eq_psnr`: at `mse = 0` and `maxC > 1`, the two totalized
forms disagree. -/
theorem psnrRatio_ne_psnr_at_zero_mse {maxC : ℝ} (h1 : 1 < maxC) :
    psnrRatio maxC 0 ≠ psnr maxC 0 := by
  rw [psnrRatio_zero_mse, psnr_zero_mse]
  have hpos : 0 < Real.logb 10 maxC := Real.logb_pos (by norm_num) h1
  linarith

/-- Totalization inversion at `mse = 0`: because Mathlib sets `Real.logb 10 0 = 0`, the totalized
`psnr maxC 0` equals `psnr maxC 1` and is strictly smaller than `psnr maxC mse` for every
`0 < mse < 1` (whereas the true extended-real PSNR at `mse = 0` is `+∞`). -/
theorem psnr_zero_mse_lt_of_pos_lt_one {maxC mse : ℝ} (hpos : 0 < mse) (hlt : mse < 1) :
    psnr maxC 0 < psnr maxC mse := by
  rw [psnr_zero_mse]
  unfold psnr
  have hlog : Real.logb 10 mse < Real.logb 10 1 :=
    Real.logb_lt_logb (by norm_num) hpos hlt
  rw [Real.logb_one] at hlog
  linarith

end PSNR

section UQI

variable {ι : Type*} [Fintype ι]

/-- Universal Image Quality Index `Q` (`main.tex:589`):
`Q = (4 σ_{uv} û v̂) / ((û^2 + v̂^2)(σ_u^2 + σ_v^2))`. -/
noncomputable def uqi (u v : ι → ℝ) : ℝ :=
  (4 * windowCov u v * windowMean u * windowMean v) /
    ((windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v))

/-- Literal first factor of Eq. (11) (`main.tex:597`): `2 σ_{uv} / (σ_u σ_v)` (carries a
misplaced factor of `2` shifted from the contrast component). -/
noncomputable def uqiCorrLit (u v : ι → ℝ) : ℝ :=
  (2 * windowCov u v) / (windowStd u * windowStd v)

/-- Standard Wang–Bovik linear correlation component: `σ_{uv} / (σ_u σ_v)`. -/
noncomputable def uqiCorr (u v : ι → ℝ) : ℝ :=
  windowCov u v / (windowStd u * windowStd v)

/-- Luminance similarity component of Eq. (11) (`main.tex:597`): `2 û v̂ / (û^2 + v̂^2)`. -/
noncomputable def uqiLum (u v : ι → ℝ) : ℝ :=
  (2 * windowMean u * windowMean v) / (windowMean u ^ 2 + windowMean v ^ 2)

/-- Literal third factor of Eq. (11) (`main.tex:597`): `σ_u σ_v / (σ_u^2 + σ_v^2)` (missing the
factor of `2` shifted into `uqiCorrLit`). -/
noncomputable def uqiContrastLit (u v : ι → ℝ) : ℝ :=
  (windowStd u * windowStd v) / (windowVar u + windowVar v)

/-- Standard Wang–Bovik contrast similarity component: `2 σ_u σ_v / (σ_u^2 + σ_v^2)`. -/
noncomputable def uqiContrast (u v : ι → ℝ) : ℝ :=
  (2 * windowStd u * windowStd v) / (windowVar u + windowVar v)

/-- Literal Eq. (11) (`main.tex:597`) multiplies back to `Q` whenever `σ_u ≠ 0` and `σ_v ≠ 0`. -/
theorem uqi_eq_lit_prod {u v : ι → ℝ} (hu : windowStd u ≠ 0) (hv : windowStd v ≠ 0) :
    uqi u v = uqiCorrLit u v * uqiLum u v * uqiContrastLit u v := by
  unfold uqi uqiCorrLit uqiLum uqiContrastLit
  have hprod : windowStd u * windowStd v ≠ 0 := mul_ne_zero hu hv
  field_simp
  ring

/-- Standard Wang–Bovik three-factor decomposition equals `Q` whenever `σ_u ≠ 0` and `σ_v ≠ 0`. -/
theorem uqi_eq_std_prod {u v : ι → ℝ} (hu : windowStd u ≠ 0) (hv : windowStd v ≠ 0) :
    uqi u v = uqiCorr u v * uqiLum u v * uqiContrast u v := by
  unfold uqi uqiCorr uqiLum uqiContrast
  have hprod : windowStd u * windowStd v ≠ 0 := mul_ne_zero hu hv
  field_simp
  ring

/-- Counterexample refuting the prose claim (`main.tex:601`) that the literal first factor of
Eq. (11) (`2 σ_{uv} / (σ_u σ_v)`) ranges in `[-1, 1]`: on `u = v = ![0, 2]` it equals `2`. -/
theorem uqiCorrLit_exceeds_one_counterexample :
    ∃ u v : Fin 2 → ℝ,
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      windowStd u ≠ 0 ∧ windowStd v ≠ 0 ∧
      (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) ≠ 0 ∧
      uqiCorrLit u v = 2 ∧ 1 < uqiCorrLit u v := by
  let u : Fin 2 → ℝ := ![0, 2]
  have hmean : windowMean u = 1 := by
    unfold windowMean
    simp [u, Fin.sum_univ_two]
  have hvar : windowVar u = 1 := by
    unfold windowVar
    simp [u, hmean, Fin.sum_univ_two]
    norm_num
  have hstd : windowStd u = 1 := by
    unfold windowStd
    rw [hvar, Real.sqrt_one]
  have hcov : windowCov u u = 1 := by
    rw [windowCov_self, hvar]
  have hnonneg : ∀ i, 0 ≤ u i := by
    intro i
    fin_cases i <;> simp [u]
  refine ⟨u, u, hnonneg, hnonneg, by rw [hstd]; norm_num, by rw [hstd]; norm_num,
    by rw [hmean, hvar]; norm_num, ?_, ?_⟩
  · unfold uqiCorrLit
    rw [hcov, hstd]
    norm_num
  · unfold uqiCorrLit
    rw [hcov, hstd]
    norm_num

/-- The literal third factor of Eq. (11) (`σ_u σ_v / (σ_u^2 + σ_v^2)`) is bounded above by `1/2`,
so its upper endpoint is `1/2` rather than `1` (`main.tex:597, 601`). -/
theorem uqiContrastLit_le_half (u v : ι → ℝ) : uqiContrastLit u v ≤ 1 / 2 := by
  unfold uqiContrastLit
  refine div_le_of_le_mul₀ (add_nonneg (windowVar_nonneg u) (windowVar_nonneg v)) (by norm_num) ?_
  have hsq : 0 ≤ (windowStd u - windowStd v) ^ 2 := sq_nonneg _
  nlinarith [windowStd_sq u, windowStd_sq v]

/-- Repaired first factor `uqiCorr` lies in `[-1, 1]` (`main.tex:601`). -/
theorem uqiCorr_mem_Icc {u v : ι → ℝ} (hu : windowStd u ≠ 0) (hv : windowStd v ≠ 0) :
    -1 ≤ uqiCorr u v ∧ uqiCorr u v ≤ 1 := by
  unfold uqiCorr
  have hpos : 0 < windowStd u * windowStd v :=
    mul_pos (lt_of_le_of_ne (windowStd_nonneg u) (Ne.symm hu))
      (lt_of_le_of_ne (windowStd_nonneg v) (Ne.symm hv))
  have hcs := abs_windowCov_le u v
  rw [abs_le] at hcs
  exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- Luminance factor `uqiLum` satisfies `|uqiLum u v| ≤ 1` for arbitrary real windows. -/
theorem abs_uqiLum_le_one (u v : ι → ℝ) : |uqiLum u v| ≤ 1 := by
  unfold uqiLum
  rw [abs_div]
  refine div_le_of_le_mul₀ (abs_nonneg _) zero_le_one ?_
  have hden : |windowMean u ^ 2 + windowMean v ^ 2| = windowMean u ^ 2 + windowMean v ^ 2 :=
    abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [one_mul, hden, abs_le]
  constructor <;> nlinarith [sq_nonneg (windowMean u + windowMean v),
    sq_nonneg (windowMean u - windowMean v)]

/-- For non-negative pixel intensities, `uqiLum` lies in `[0, 1]` (`main.tex:601`). -/
theorem uqiLum_mem_Icc_of_nonneg {u v : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    0 ≤ uqiLum u v ∧ uqiLum u v ≤ 1 := by
  refine ⟨?_, (abs_le.mp (abs_uqiLum_le_one u v)).2⟩
  unfold uqiLum
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (windowMean_nonneg hu)) (windowMean_nonneg hv))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Repaired contrast factor `uqiContrast` lies in `[0, 1]` (`main.tex:601`). -/
theorem uqiContrast_mem_Icc (u v : ι → ℝ) : 0 ≤ uqiContrast u v ∧ uqiContrast u v ≤ 1 := by
  unfold uqiContrast
  constructor
  · exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (windowStd_nonneg u)) (windowStd_nonneg v))
      (add_nonneg (windowVar_nonneg u) (windowVar_nonneg v))
  · refine div_le_of_le_mul₀ (add_nonneg (windowVar_nonneg u) (windowVar_nonneg v)) zero_le_one ?_
    nlinarith [sq_nonneg (windowStd u - windowStd v), windowStd_sq u, windowStd_sq v]

/-- `uqi` is symmetric in its two window arguments. -/
theorem uqi_symm (u v : ι → ℝ) : uqi u v = uqi v u := by
  unfold uqi
  rw [windowCov_comm]
  ring

/-- `uqi u u = 1` whenever `û ≠ 0` and `σ_u ≠ 0`. -/
theorem uqi_self {u : ι → ℝ} (hmean : windowMean u ≠ 0) (hstd : windowStd u ≠ 0) :
    uqi u u = 1 := by
  unfold uqi
  rw [windowCov_self]
  have hvar : windowVar u ≠ 0 := by
    intro h
    apply hstd
    unfold windowStd
    rw [h, Real.sqrt_zero]
  have hm2 : windowMean u ^ 2 ≠ 0 := pow_ne_zero 2 hmean
  field_simp
  ring

/-- Main range theorem for Universal Image Quality Index `Q` (`main.tex:602`):
whenever the denominator is nonzero, `Q(u, v) ∈ [-1, 1]`. -/
theorem uqi_mem_Icc {u v : ι → ℝ}
    (hden : (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) ≠ 0) :
    -1 ≤ uqi u v ∧ uqi u v ≤ 1 := by
  unfold uqi
  have hden_nonneg :
      0 ≤ (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) :=
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (add_nonneg (windowVar_nonneg u) (windowVar_nonneg v))
  have hden_pos : 0 < (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) :=
    lt_of_le_of_ne hden_nonneg (Ne.symm hden)
  have h1 : |2 * windowMean u * windowMean v| ≤ windowMean u ^ 2 + windowMean v ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (windowMean u + windowMean v),
      sq_nonneg (windowMean u - windowMean v)]
  have h2 : |2 * windowCov u v| ≤ windowVar u + windowVar v := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact two_mul_abs_windowCov_le u v
  have hprod :
      |4 * windowCov u v * windowMean u * windowMean v| ≤
        (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) := by
    have heq :
        4 * windowCov u v * windowMean u * windowMean v =
          (2 * windowMean u * windowMean v) * (2 * windowCov u v) := by ring
    rw [heq, abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [← abs_le, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  exact hprod

end UQI

section SSIM

variable {ι : Type*} [Fintype ι]

/-- Literal Eq. (12) (`main.tex:604`):
`((2 û v̂ + c₁)(2 σ_{uv} + c₂)) / ((û^2 + v̂^2 + 1)(σ_u^2 + σ_v^2 + c₂))`,
which has `+ 1` instead of `+ c₁` in the first denominator factor. -/
noncomputable def ssimLit (c₁ c₂ : ℝ) (u v : ι → ℝ) : ℝ :=
  ((2 * windowMean u * windowMean v + c₁) * (2 * windowCov u v + c₂)) /
    ((windowMean u ^ 2 + windowMean v ^ 2 + 1) * (windowVar u + windowVar v + c₂))

/-- Standard SSIM (repaired Eq. (12)):
`((2 û v̂ + c₁)(2 σ_{uv} + c₂)) / ((û^2 + v̂^2 + c₁)(σ_u^2 + σ_v^2 + c₂))`. -/
noncomputable def ssim (c₁ c₂ : ℝ) (u v : ι → ℝ) : ℝ :=
  ((2 * windowMean u * windowMean v + c₁) * (2 * windowCov u v + c₂)) /
    ((windowMean u ^ 2 + windowMean v ^ 2 + c₁) * (windowVar u + windowVar v + c₂))

/-- Counterexample refuting `SSIM ∈ [-1, 1]` (`main.tex:552`) for literal Eq. (12)
(`main.tex:604`) whenever `c₁ > 1`: on `u = v = ![0, 2]` with `c₁ = 2, c₂ = 1`,
`ssimLit 2 1 u u = 4 / 3 > 1`. -/
theorem ssimLit_exceeds_one_counterexample :
    ∃ (c₁ c₂ : ℝ) (u v : Fin 2 → ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
      ssimLit c₁ c₂ u v = 4 / 3 ∧ 1 < ssimLit c₁ c₂ u v := by
  let u : Fin 2 → ℝ := ![0, 2]
  have hmean : windowMean u = 1 := by
    unfold windowMean
    simp [u, Fin.sum_univ_two]
  have hvar : windowVar u = 1 := by
    unfold windowVar
    simp [u, hmean, Fin.sum_univ_two]
    norm_num
  have hcov : windowCov u u = 1 := by
    rw [windowCov_self, hvar]
  have hnonneg : ∀ i, 0 ≤ u i := by
    intro i
    fin_cases i <;> simp [u]
  refine ⟨2, 1, u, u, by norm_num, by norm_num, hnonneg, hnonneg, ?_, ?_⟩
  · unfold ssimLit
    rw [hmean, hvar, hcov]
    norm_num
  · unfold ssimLit
    rw [hmean, hvar, hcov]
    norm_num

/-- The repaired SSIM denominator is strictly positive whenever `0 < c₁` and `0 < c₂`
(eliminating the zero-denominator instability of `Q`, `main.tex:602`). -/
theorem ssim_denom_pos {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u v : ι → ℝ) :
    0 < (windowMean u ^ 2 + windowMean v ^ 2 + c₁) * (windowVar u + windowVar v + c₂) :=
  mul_pos (by nlinarith [sq_nonneg (windowMean u), sq_nonneg (windowMean v)])
    (by linarith [windowVar_nonneg u, windowVar_nonneg v])

/-- Repaired SSIM is symmetric in its two window arguments. -/
theorem ssim_symm (c₁ c₂ : ℝ) (u v : ι → ℝ) : ssim c₁ c₂ u v = ssim c₁ c₂ v u := by
  unfold ssim
  rw [windowCov_comm]
  ring

/-- Repaired SSIM equals `1` on identical windows (`main.tex:552`). -/
theorem ssim_self {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u : ι → ℝ) :
    ssim c₁ c₂ u u = 1 := by
  unfold ssim
  rw [windowCov_self]
  have hden := (ssim_denom_pos hc₁ hc₂ u u).ne'
  rw [div_eq_one_iff_eq hden]
  ring

private theorem ssim_factor_bounds {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u v : ι → ℝ) :
    0 < windowMean u ^ 2 + windowMean v ^ 2 + c₁ ∧
      0 < windowVar u + windowVar v + c₂ ∧
      -(windowMean u ^ 2 + windowMean v ^ 2 + c₁) < 2 * windowMean u * windowMean v + c₁ ∧
      2 * windowMean u * windowMean v + c₁ ≤ windowMean u ^ 2 + windowMean v ^ 2 + c₁ ∧
      -(windowVar u + windowVar v + c₂) < 2 * windowCov u v + c₂ ∧
      2 * windowCov u v + c₂ ≤ windowVar u + windowVar v + c₂ := by
  have hcov_abs : |2 * windowCov u v| ≤ windowVar u + windowVar v := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact two_mul_abs_windowCov_le u v
  have hcov := abs_le.mp hcov_abs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (windowMean u), sq_nonneg (windowMean v)]
  · linarith [windowVar_nonneg u, windowVar_nonneg v]
  · nlinarith [sq_nonneg (windowMean u + windowMean v)]
  · nlinarith [sq_nonneg (windowMean u - windowMean v)]
  · linarith [hcov.1]
  · linarith [hcov.2]

/-- Sharp range theorem for repaired SSIM (`main.tex:552`): for `0 < c₁` and `0 < c₂`,
`-1 < ssim c₁ c₂ u v ≤ 1`. -/
theorem ssim_mem_Ioc {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (u v : ι → ℝ) :
    -1 < ssim c₁ c₂ u v ∧ ssim c₁ c₂ u v ≤ 1 := by
  unfold ssim
  obtain ⟨hden₁, hden₂, h1_lower, h1_upper, h2_lower, h2_upper⟩ := ssim_factor_bounds hc₁ hc₂ u v
  have hden : 0 < (windowMean u ^ 2 + windowMean v ^ 2 + c₁) *
      (windowVar u + windowVar v + c₂) := mul_pos hden₁ hden₂
  constructor
  · rw [lt_div_iff₀ hden]
    nlinarith
  · rw [div_le_one hden]
    nlinarith

/-- Identity of indiscernibles for SSIM: for a nonempty window and `c₁, c₂ > 0`,
`ssim c₁ c₂ u v = 1` if and only if `u = v`. -/
theorem ssim_eq_one_iff [Nonempty ι] {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (u v : ι → ℝ) :
    ssim c₁ c₂ u v = 1 ↔ u = v := by
  constructor
  · intro h
    unfold ssim at h
    obtain ⟨hden₁, hden₂, h1_lower, h1_upper, h2_lower, h2_upper⟩ := ssim_factor_bounds hc₁ hc₂ u v
    have hden := (mul_pos hden₁ hden₂).ne'
    have heq := (div_eq_one_iff_eq hden).mp h
    have h1eq : 2 * windowMean u * windowMean v + c₁ =
        windowMean u ^ 2 + windowMean v ^ 2 + c₁ := by
      by_contra hne
      have h1lt : 2 * windowMean u * windowMean v + c₁ <
          windowMean u ^ 2 + windowMean v ^ 2 + c₁ := lt_of_le_of_ne h1_upper hne
      nlinarith
    have h2eq : 2 * windowCov u v + c₂ = windowVar u + windowVar v + c₂ := by
      rw [h1eq] at heq
      exact mul_left_cancel₀ hden₁.ne' heq
    have hmean_eq : windowMean u = windowMean v := by
      have hsq : (windowMean u - windowMean v) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    have hvar_sub : windowVar u - 2 * windowCov u v + windowVar v = 0 := by linarith
    have hcent := (windowVar_sub_eq_zero_iff u v).mp hvar_sub
    funext i
    linarith [hcent i]
  · rintro rfl
    exact ssim_self hc₁ hc₂ u

/-- As `(c₁, c₂) → (0, 0)`, repaired SSIM converges to the Universal Image Quality Index `Q`
whenever the denominator of `Q` is nonzero (`main.tex:602-604`). -/
theorem tendsto_ssim_uqi {u v : ι → ℝ}
    (hden : (windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v) ≠ 0) :
    Filter.Tendsto (fun p : ℝ × ℝ ↦ ssim p.1 p.2 u v) (nhds (0, 0)) (nhds (uqi u v)) := by
  have hnum : Filter.Tendsto
      (fun p : ℝ × ℝ ↦ (2 * windowMean u * windowMean v + p.1) * (2 * windowCov u v + p.2))
      (nhds (0, 0))
      (nhds (4 * windowCov u v * windowMean u * windowMean v)) := by
    have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ 2 * windowMean u * windowMean v + p.1)
        (nhds (0, 0)) (nhds (2 * windowMean u * windowMean v + 0)) :=
      tendsto_const_nhds.add continuous_fst.continuousAt
    have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ 2 * windowCov u v + p.2)
        (nhds (0, 0)) (nhds (2 * windowCov u v + 0)) :=
      tendsto_const_nhds.add continuous_snd.continuousAt
    convert h1.mul h2 using 2
    ring
  have hden_lim : Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        (windowMean u ^ 2 + windowMean v ^ 2 + p.1) * (windowVar u + windowVar v + p.2))
      (nhds (0, 0))
      (nhds ((windowMean u ^ 2 + windowMean v ^ 2) * (windowVar u + windowVar v))) := by
    have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ windowMean u ^ 2 + windowMean v ^ 2 + p.1)
        (nhds (0, 0)) (nhds (windowMean u ^ 2 + windowMean v ^ 2 + 0)) :=
      tendsto_const_nhds.add continuous_fst.continuousAt
    have h2 : Filter.Tendsto (fun p : ℝ × ℝ ↦ windowVar u + windowVar v + p.2)
        (nhds (0, 0)) (nhds (windowVar u + windowVar v + 0)) :=
      tendsto_const_nhds.add continuous_snd.continuousAt
    convert h1.mul h2 using 2
    ring
  exact hnum.div hden_lim hden

end SSIM

section CombinedFitness

/-- Combined multi-objective fitness function `Z` from Eq. (10) (`main.tex:578-583`):
`Z = η * SSIM + (1 - η) * (PSNR / 100)`. -/
noncomputable def combinedFitness (η ssimVal psnrVal : ℝ) : ℝ :=
  η * ssimVal + (1 - η) * (psnrVal / 100)

/-- Default fitness function with `η = 0.5` (`main.tex:584`). -/
noncomputable def defaultFitness (ssimVal psnrVal : ℝ) : ℝ :=
  combinedFitness (1 / 2) ssimVal psnrVal

/-- End-to-end image fitness `Z(S, C)` evaluating repaired SSIM and normalized PSNR on 2D images
(`main.tex:582`). Physically meaningful on positive-MSE pairs `0 < imageMSE cover stego`, where
`psnr` avoids the `Real.logb 10 0 = 0` totalization inversion (`psnr_zero_mse_lt_of_pos_lt_one`).
-/
noncomputable def imageFitness {m n : ℕ} (η c₁ c₂ maxC : ℝ)
    (cover stego : Fin m × Fin n → ℝ) : ℝ :=
  combinedFitness η (ssim c₁ c₂ stego cover) (psnr maxC (imageMSE cover stego))

/-- `combinedFitness` is monotone in both SSIM and PSNR when `η ∈ [0, 1]`. -/
theorem combinedFitness_mono {η s₁ s₂ p₁ p₂ : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hs : s₁ ≤ s₂) (hp : p₁ ≤ p₂) :
    combinedFitness η s₁ p₁ ≤ combinedFitness η s₂ p₂ := by
  unfold combinedFitness
  nlinarith

/-- `combinedFitness` is strictly monotone in both arguments when `0 < η < 1`. -/
theorem combinedFitness_strictMono {η s₁ s₂ p₁ p₂ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hs : s₁ < s₂) (hp : p₁ < p₂) :
    combinedFitness η s₁ p₁ < combinedFitness η s₂ p₂ := by
  unfold combinedFitness
  nlinarith

/-- Convex-combination bounds for `combinedFitness` when `η ∈ [0, 1]`. -/
theorem combinedFitness_mem_Icc {η s p : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    min s (p / 100) ≤ combinedFitness η s p ∧ combinedFitness η s p ≤ max s (p / 100) := by
  unfold combinedFitness
  constructor
  · nlinarith [min_le_left s (p / 100), min_le_right s (p / 100)]
  · nlinarith [le_max_left s (p / 100), le_max_right s (p / 100)]

/-- At `η = 0.5` (`main.tex:584`), `defaultFitness` is the arithmetic midpoint of `SSIM` and
`PSNR / 100`. -/
theorem defaultFitness_eq_midpoint (s p : ℝ) :
    defaultFitness s p = (s + p / 100) / 2 := by
  unfold defaultFitness combinedFitness
  ring

end CombinedFitness

end Papers.arxiv_2312_13519

end
