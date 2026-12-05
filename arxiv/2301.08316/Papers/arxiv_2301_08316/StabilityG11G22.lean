module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bailey Rester, Anzhelika Vasilyeva, James
   V. Lambers, "Convergence Analysis of a Krylov Subspace Spectral Method for the 1-D Wave
   Equation in an Inhomogeneous Medium", arXiv:2301.08316 (v2),
   https://arxiv.org/abs/2301.08316. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08316.NormsAndCarriers
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# DFT Convolution Algebra and Stability Bounds for $G_{11}$ and $G_{22}$

Fourier-basis convolution algebra for bandlimited periodic coefficients $p, q$, wraparound
aliasing bounds on the symmetric Nyquist window, weighted sum reductions for
$\hat{L}_N - \mathrm{diag}(\bar{p}\omega^2 + \bar{q})$, and $\ell^\infty$ row-sum bounds for the
diagonal Gram blocks $\hat{G}_{11}$ and $\hat{G}_{22}$.

## Main declarations

* `freqBand`, `fluctSupNorm`, `norm_fourierCoeff_le_fluctSupNorm`: nonzero coefficient frequency
  band $\{-\omega_{\max}, \ldots, \omega_{\max}\} \setminus \{0\}$ and fluctuation supremum norm
  $\|\tilde{g}\|_\infty$.
* `sum_dftModeMatrix_mul_conj_exp`, `bandlimited_eq_sum_fourier`, `fourierDiagMatrix_entry`,
  `discWaveOpDiffFourier`, `discWaveOpDiffFourier_entry`, `norm_discWaveOpDiffFourier_entry_le`:
  exact DFT orthogonality and Fourier-space representation of $\hat{L}_N - C_N^{\mathrm{diag}}$.
* `abs_abs_waveFreq_sub_le`, `unique_col_of_modEq`, `unique_row_of_modEq`, `sqrt_kssNode_div_le`:
  modular wraparound distance and uniqueness on $\hat{I}_N$, plus uniform $l_{2,\omega}^{1/2}$
  ratio estimates.
* `sum_discWaveOpDiffFourier_weighted_le`, `sum_sum_discWaveOpDiffFourier_weighted_le`:
  reusable weighted single-row and double-row convolution sum bounds.
* `lem31`, `gramFourier22_row_sum_le`: uniform row-sum bounds for $\hat{G}_{11}$ and
  $\hat{G}_{22}$.

## Source correspondence

Corresponds to Section 3 (`lem31`, `G11bound`, and the `G22` bound at lines 776--777) of
`Rester_Vasilyeva_Lambers_ETNA.tex` (`arXiv:2301.08316v2`).

## Formalization notes

* Positive definiteness of $C_N$ and non-vanishing denominators $l_{2,\omega} > 0$ require
  strictly positive mean potential $0 < \bar{q}$.
* The `G22` quadratic slope bound uses $|M_{12,\omega}| \le 2|\Delta t|/l_{2,\omega}$ in place of
  the false $\Delta t / l_{2,\omega}$ bound at line 826, preserving the asymptotic structure.
-/

public section

noncomputable section

open Complex Matrix Real
open scoped BigOperators

namespace Papers.arxiv_2301_08316

local instance instFactTwoPiPosG11 : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### 1. Private Scalar Propagator and Slope Helpers -/

section PrivateKssHelpers

private lemma abs_cos_sub_one_le_sq (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 := by
  have hcos : Real.cos x - 1 = -(2 * Real.sin (x / 2) ^ 2) := by
    have h := Real.cos_two_mul' (x / 2)
    rw [show 2 * (x / 2) = x by ring, Real.cos_sq'] at h; linarith
  rw [hcos, abs_neg, abs_mul, abs_of_pos two_pos, abs_pow]
  have hsin : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  calc 2 * |Real.sin (x / 2)| ^ 2 ≤ 2 * |x / 2| ^ 2 := by gcongr
    _ = x ^ 2 / 2 := by rw [sq_abs]; ring

private lemma abs_kssFun11_le_one {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun11 dt lam| ≤ 1 := by
  rw [kssFun11_of_nonneg hlam]; exact Real.abs_cos_le_one _

private lemma abs_kssFun21_le {dt lam : ℝ} (hlam : 0 ≤ lam) :
    |kssFun21 dt lam| ≤ lam * |dt| := by
  rw [kssFun21_of_nonneg hlam, abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt lam * |Real.sin (Real.sqrt lam * dt)|
      ≤ Real.sqrt lam * |Real.sqrt lam * dt| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.sqrt_nonneg _)
    _ = (Real.sqrt lam * Real.sqrt lam) * |dt| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    _ = lam * |dt| := by rw [Real.mul_self_sqrt hlam]

private lemma abs_kssFun12_le {dt lam : ℝ} (hlam : 0 ≤ lam) : |kssFun12 dt lam| ≤ |dt| := by
  rw [kssFun12_of_nonneg hlam, abs_mul]
  calc |dt| * |Real.sinc (Real.sqrt lam * dt)| ≤ |dt| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sinc_le_one _) (abs_nonneg _)
    _ = |dt| := mul_one _

private lemma abs_kssSlope_kssFun11_le_sq {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l| ≤ dt ^ 2 / 2 := by
  rw [kssSlope_def, kssFun11_zero, kssFun11_of_nonneg hl.le, abs_div, abs_of_pos hl]
  have h1 := abs_cos_sub_one_le_sq (Real.sqrt l * dt)
  rw [mul_pow, Real.sq_sqrt hl.le] at h1
  rw [div_le_iff₀ hl]; linarith

private lemma abs_kssSlope_kssFun11_le_div_sqrt {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun11 dt) l| ≤ |dt| / Real.sqrt l := by
  rw [kssSlope_def, kssFun11_zero, kssFun11_of_nonneg hl.le, abs_div, abs_of_pos hl]
  have h1 : |Real.cos (Real.sqrt l * dt) - 1| ≤ |Real.sqrt l * dt| := by
    simpa using Real.abs_cos_sub_cos_le (Real.sqrt l * dt) 0
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  rw [div_le_div_iff₀ hl hs]
  calc |Real.cos (Real.sqrt l * dt) - 1| * Real.sqrt l
      ≤ (Real.sqrt l * |dt|) * Real.sqrt l := mul_le_mul_of_nonneg_right h1 hs.le
    _ = |dt| * (Real.sqrt l * Real.sqrt l) := by ring
    _ = |dt| * l := by rw [Real.mul_self_sqrt hl.le]

private lemma abs_kssSlope_kssFun21_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun21 dt) l| ≤ |dt| := by
  rw [kssSlope_def, kssFun21_zero, sub_zero, kssFun21_of_nonneg hl.le, abs_div, abs_neg,
    abs_mul, abs_of_pos hl, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ hl]
  calc Real.sqrt l * |Real.sin (Real.sqrt l * dt)|
      ≤ Real.sqrt l * |Real.sqrt l * dt| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.sqrt_nonneg _)
    _ = (Real.sqrt l * Real.sqrt l) * |dt| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
    _ = |dt| * l := by rw [Real.mul_self_sqrt hl.le, mul_comm]

private lemma abs_kssSlope_kssFun12_le {dt l : ℝ} (hl : 0 < l) :
    |kssSlope (kssFun12 dt) l| ≤ 2 * |dt| / l := by
  rw [kssSlope_def, kssFun12_zero, kssFun12_of_nonneg hl.le, abs_div, abs_of_pos hl]
  refine div_le_div_of_nonneg_right ?_ hl.le
  rw [show dt * Real.sinc (Real.sqrt l * dt) - dt =
    dt * (Real.sinc (Real.sqrt l * dt) - 1) by ring, abs_mul]
  have h1 : |(1 : ℝ)| = 1 := by norm_num
  have hsinc : |Real.sinc (Real.sqrt l * dt) - 1| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [Real.abs_sinc_le_one (Real.sqrt l * dt), h1])
  calc |dt| * |Real.sinc (Real.sqrt l * dt) - 1| ≤ |dt| * 2 :=
        mul_le_mul_of_nonneg_left hsinc (abs_nonneg _)
    _ = 2 * |dt| := mul_comm _ _

private lemma kss11_diag_id {dt l : ℝ} (hl : 0 < l) :
    (kssFun11 dt l) ^ 2 * l + (kssFun21 dt l) ^ 2 = l := by
  rw [kssFun11_of_nonneg hl.le, kssFun21_of_nonneg hl.le, neg_sq, mul_pow, Real.sq_sqrt hl.le]
  calc Real.cos (Real.sqrt l * dt) ^ 2 * l + l * Real.sin (Real.sqrt l * dt) ^ 2
      = l * (Real.cos (Real.sqrt l * dt) ^ 2 + Real.sin (Real.sqrt l * dt) ^ 2) := by ring
    _ = l := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma kss22_diag_id {dt l : ℝ} (hl : 0 < l) :
    (kssFun12 dt l) ^ 2 * l + (kssFun22 dt l) ^ 2 = 1 := by
  rw [kssFun12_of_pos hl, kssFun22_def, kssFun11_of_nonneg hl.le, div_pow, Real.sq_sqrt hl.le,
    div_mul_cancel₀ _ hl.ne', Real.sin_sq_add_cos_sq]

private lemma abs_kss11_offdiag_factor_le {dt l : ℝ} (hl : 0 < l) :
    |kssFun11 dt l * l * kssSlope (kssFun11 dt) l +
      kssFun21 dt l * kssSlope (kssFun21 dt) l| ≤ (3 / 2 : ℝ) * l * dt ^ 2 := by
  have h1 := abs_kssFun11_le_one (dt := dt) hl.le
  have h2 := abs_kssSlope_kssFun11_le_sq (dt := dt) hl
  have h3 := abs_kssFun21_le (dt := dt) hl.le
  have h4 := abs_kssSlope_kssFun21_le (dt := dt) hl
  calc |kssFun11 dt l * l * kssSlope (kssFun11 dt) l +
        kssFun21 dt l * kssSlope (kssFun21 dt) l|
      ≤ |kssFun11 dt l| * l * |kssSlope (kssFun11 dt) l| +
          |kssFun21 dt l| * |kssSlope (kssFun21 dt) l| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl]
    _ ≤ 1 * l * (dt ^ 2 / 2) + (l * |dt|) * |dt| := by gcongr
    _ = (3 / 2 : ℝ) * l * dt ^ 2 := by
        rw [mul_assoc l |dt| |dt|, ← sq, sq_abs]; ring

private lemma kss11_quad_factor_le {dt l : ℝ} (hl : 0 < l) :
    (kssSlope (kssFun11 dt) l) ^ 2 * l + (kssSlope (kssFun21 dt) l) ^ 2 ≤ 2 * dt ^ 2 := by
  have h1 := abs_kssSlope_kssFun11_le_div_sqrt (dt := dt) hl
  have h2 := abs_kssSlope_kssFun21_le (dt := dt) hl
  have h1sq : (kssSlope (kssFun11 dt) l) ^ 2 ≤ dt ^ 2 / l := by
    rw [← sq_abs]
    calc |kssSlope (kssFun11 dt) l| ^ 2 ≤ (|dt| / Real.sqrt l) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = dt ^ 2 / l := by rw [div_pow, sq_abs, Real.sq_sqrt hl.le]
  have h2sq : (kssSlope (kssFun21 dt) l) ^ 2 ≤ dt ^ 2 := by
    rw [← sq_abs, ← sq_abs dt]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  calc (kssSlope (kssFun11 dt) l) ^ 2 * l + (kssSlope (kssFun21 dt) l) ^ 2
      ≤ (dt ^ 2 / l) * l + dt ^ 2 := by gcongr
    _ = 2 * dt ^ 2 := by rw [div_mul_cancel₀ _ hl.ne']; ring

private lemma abs_kss22_offdiag_factor_le {dt l : ℝ} (hl : 0 < l) :
    |kssFun12 dt l * l * kssSlope (kssFun12 dt) l +
      kssFun22 dt l * kssSlope (kssFun22 dt) l| ≤ (5 / 2 : ℝ) * dt ^ 2 := by
  have h1 := abs_kssFun12_le (dt := dt) hl.le
  have h2 := abs_kssSlope_kssFun12_le (dt := dt) hl
  have h3 : |kssFun22 dt l| ≤ 1 := by rw [kssFun22_def]; exact abs_kssFun11_le_one hl.le
  have h4 : |kssSlope (kssFun22 dt) l| ≤ dt ^ 2 / 2 := by
    rw [show kssFun22 dt = kssFun11 dt from funext fun _ ↦ kssFun22_def _ _]
    exact abs_kssSlope_kssFun11_le_sq hl
  calc |kssFun12 dt l * l * kssSlope (kssFun12 dt) l +
        kssFun22 dt l * kssSlope (kssFun22 dt) l|
      ≤ |kssFun12 dt l| * l * |kssSlope (kssFun12 dt) l| +
          |kssFun22 dt l| * |kssSlope (kssFun22 dt) l| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hl]
    _ ≤ |dt| * l * (2 * |dt| / l) + 1 * (dt ^ 2 / 2) := by gcongr
    _ = (5 / 2 : ℝ) * dt ^ 2 := by
        rw [mul_assoc |dt| l _, mul_div_cancel₀ _ hl.ne', ← mul_assoc, mul_comm |dt| 2,
          mul_assoc, ← sq, sq_abs]; ring

private lemma kss22_quad_factor_le {dt l : ℝ} (hl : 0 < l) :
    (kssSlope (kssFun12 dt) l) ^ 2 * l + (kssSlope (kssFun22 dt) l) ^ 2 ≤ 5 * dt ^ 2 / l := by
  have h1 := abs_kssSlope_kssFun12_le (dt := dt) hl
  have h2 : |kssSlope (kssFun22 dt) l| ≤ |dt| / Real.sqrt l := by
    rw [show kssFun22 dt = kssFun11 dt from funext fun _ ↦ kssFun22_def _ _]
    exact abs_kssSlope_kssFun11_le_div_sqrt hl
  have h1sq : (kssSlope (kssFun12 dt) l) ^ 2 ≤ 4 * dt ^ 2 / l ^ 2 := by
    rw [← sq_abs]
    calc |kssSlope (kssFun12 dt) l| ^ 2 ≤ (2 * |dt| / l) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 4 * dt ^ 2 / l ^ 2 := by rw [div_pow, mul_pow, sq_abs]; norm_num
  have h2sq : (kssSlope (kssFun22 dt) l) ^ 2 ≤ dt ^ 2 / l := by
    rw [← sq_abs]
    calc |kssSlope (kssFun22 dt) l| ^ 2 ≤ (|dt| / Real.sqrt l) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = dt ^ 2 / l := by rw [div_pow, sq_abs, Real.sq_sqrt hl.le]
  calc (kssSlope (kssFun12 dt) l) ^ 2 * l + (kssSlope (kssFun22 dt) l) ^ 2
      ≤ (4 * dt ^ 2 / l ^ 2) * l + dt ^ 2 / l := by gcongr
    _ = 5 * dt ^ 2 / l := by field_simp [hl.ne']; ring

end PrivateKssHelpers

/-! ### 2. Frequency Band, Fluctuation Sup Norm, and DFT Convolution Algebra -/

section DftConvolutionAlgebra

/-- Nonzero coefficient frequency band $\{-\omega_{\max}, \ldots, \omega_{\max}\} \setminus
\{0\}$. -/
def freqBand (ωmax : ℕ) : Finset ℤ :=
  (Finset.Icc (-(ωmax : ℤ)) ωmax).erase 0

lemma freqBand_def (ωmax : ℕ) :
    freqBand ωmax = (Finset.Icc (-(ωmax : ℤ)) ωmax).erase 0 := by rfl

@[simp] lemma mem_freqBand {ωmax : ℕ} {m : ℤ} :
    m ∈ freqBand ωmax ↔ m ≠ 0 ∧ -(ωmax : ℤ) ≤ m ∧ m ≤ ωmax := by
  rw [freqBand_def]; simp only [Finset.mem_erase, Finset.mem_Icc, ne_eq]

lemma freqBand_card (ωmax : ℕ) : (freqBand ωmax).card = 2 * ωmax := by
  rw [freqBand_def]
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(ωmax : ℤ)) ωmax := by
    rw [Finset.mem_Icc]; constructor <;> omega
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]; omega

/-- Uniform supremum norm $\|\tilde{g}\|_\infty = \sup_{x \in \mathbb{R}/2\pi\mathbb{Z}}
|g(x) - \bar{g}|$ of the mean-zero fluctuation part. -/
def fluctSupNorm (g : AddCircle (2 * π) → ℝ) : ℝ :=
  sSup (Set.range fun x : AddCircle (2 * π) ↦ |fluctPart g x|)

lemma fluctSupNorm_def (g : AddCircle (2 * π) → ℝ) :
    fluctSupNorm g = sSup (Set.range fun x : AddCircle (2 * π) ↦ |fluctPart g x|) := by rfl

lemma fluctSupNorm_nonneg (g : AddCircle (2 * π) → ℝ) : 0 ≤ fluctSupNorm g := by
  rw [fluctSupNorm_def]
  exact Real.sSup_nonneg fun y ⟨_, hx⟩ ↦ hx ▸ abs_nonneg _

lemma abs_fluctPart_le_fluctSupNorm {g : AddCircle (2 * π) → ℝ} (hg : Continuous g)
    (x : AddCircle (2 * π)) : |fluctPart g x| ≤ fluctSupNorm g := by
  rw [fluctSupNorm_def]
  have hcont : Continuous fun y : AddCircle (2 * π) ↦ |fluctPart g y| := by
    refine Continuous.abs ?_; simp only [fluctPart_def]; exact hg.sub continuous_const
  exact le_csSup (isCompact_range hcont).bddAbove ⟨x, rfl⟩

lemma fluctSupNorm_const (c : ℝ) : fluctSupNorm (fun _ ↦ c) = 0 := by
  have h0 : meanCoeff (fun _ : AddCircle (2 * π) ↦ c) = c := by
    rw [meanCoeff_def]
    have hfc : fourierCoeff (fun _ : AddCircle (2 * π) ↦ (c : ℂ)) 0 = (c : ℂ) := by
      simp [fourierCoeff_const]
    rw [hfc, Complex.ofReal_re]
  rw [fluctSupNorm_def]
  have hrange : (Set.range fun x : AddCircle (2 * π) ↦ |fluctPart (fun _ ↦ c) x|) = {0} := by
    ext y; simp [fluctPart_apply, h0]
  rw [hrange, csSup_singleton]

/-- Every nonzero Fourier coefficient of a continuous periodic function is bounded in magnitude by
$\|\tilde{g}\|_\infty$. -/
theorem norm_fourierCoeff_le_fluctSupNorm {g : AddCircle (2 * π) → ℝ} (hg : Continuous g)
    {m : ℤ} (hm : m ≠ 0) :
    ‖fourierCoeff (fun x : AddCircle (2 * π) ↦ (g x : ℂ)) m‖ ≤ fluctSupNorm g := by
  rw [← fourierCoeff_fluctPart_of_ne_zero g hg hm, fourierCoeff]
  have hcont_f : Continuous fun t : AddCircle (2 * π) ↦ |fluctPart g t| := by
    refine Continuous.abs ?_; simp only [fluctPart_def]; exact hg.sub continuous_const
  have hint : MeasureTheory.Integrable (fun t : AddCircle (2 * π) ↦ |fluctPart g t|)
      AddCircle.haarAddCircle :=
    hcont_f.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_const : MeasureTheory.Integrable (fun _ : AddCircle (2 * π) ↦ fluctSupNorm g)
      AddCircle.haarAddCircle :=
    continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ‖∫ t : AddCircle (2 * π),
        fourier (T := 2 * π) (-m) t • (fluctPart g t : ℂ) ∂AddCircle.haarAddCircle‖
      ≤ ∫ t : AddCircle (2 * π),
          ‖fourier (T := 2 * π) (-m) t • (fluctPart g t : ℂ)‖ ∂AddCircle.haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t : AddCircle (2 * π), |fluctPart g t| ∂AddCircle.haarAddCircle := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
    _ ≤ ∫ _ : AddCircle (2 * π), fluctSupNorm g ∂AddCircle.haarAddCircle :=
        MeasureTheory.integral_mono hint hint_const (abs_fluctPart_le_fluctSupNorm hg)
    _ = fluctSupNorm g := by
        rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]

/-- Exact DFT character orthogonality on the uniform $2M$-point spatial grid. -/
theorem sum_dftModeMatrix_mul_conj_exp (M : ℕ) [NeZero M] (k : ℤ) :
    ((gridSize M : ℂ)⁻¹) *
        ∑ j : Fin (gridSize M), fourier (T := 2 * π) k (gridPoint M j) =
      if k % (gridSize M : ℤ) = 0 then 1 else 0 := by
  set N : ℕ := gridSize M
  have hNpos : 0 < N := Nat.pos_of_ne_zero (neZero_gridSize M).ne
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  set ζ : ℂ := Complex.exp (2 * π * Complex.I * (k : ℂ) / (N : ℂ))
  have hpow : ∀ j : Fin N, fourier (T := 2 * π) k (gridPoint M j) = ζ ^ (j : ℕ) := fun j ↦ by
    rw [fourier_gridPoint, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ζ ^ j)]
  by_cases hmod : k % (N : ℤ) = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hmod).elim]
    obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
    have hζ : ζ = 1 := by
      dsimp [ζ]; rw [hq]; push_cast
      rw [show 2 * (π : ℂ) * Complex.I * ((N : ℂ) * (q : ℂ)) / (N : ℂ) =
          (q : ℂ) * (2 * (π : ℂ) * Complex.I) by field_simp [hN0],
        Complex.exp_int_mul_two_pi_mul_I]
    simp only [hζ, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN0
  · rw [ite_eq_right_iff.mpr fun h ↦ (hmod h).elim]
    have hζne : ζ ≠ 1 := by
      intro hζ; dsimp [ζ] at hζ; rw [Complex.exp_eq_one_iff] at hζ
      obtain ⟨q, hq⟩ := hζ
      have h2piI : (2 * (π : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
      have hdiv : (k : ℂ) / (N : ℂ) = (q : ℂ) := mul_left_cancel₀ h2piI (by
        calc (2 * (π : ℂ) * Complex.I) * ((k : ℂ) / (N : ℂ))
            = 2 * (π : ℂ) * Complex.I * (k : ℂ) / (N : ℂ) := by ring
          _ = (2 * (π : ℂ) * Complex.I) * (q : ℂ) := by rw [hq]; ring)
      have hk : (k : ℂ) = ((N : ℤ) * q : ℤ) := by
        push_cast
        calc (k : ℂ) = ((k : ℂ) / (N : ℂ)) * (N : ℂ) := (div_mul_cancel₀ _ hN0).symm
          _ = (N : ℂ) * (q : ℂ) := by rw [hdiv, mul_comm]
      exact hmod (Int.emod_eq_zero_of_dvd ⟨q, Int.cast_injective hk⟩)
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (2 * (π : ℂ) * Complex.I * (k : ℂ) / (N : ℂ)) =
          (k : ℂ) * (2 * (π : ℂ) * Complex.I) by field_simp [hN0],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζne N, hζN, sub_self, zero_div, mul_zero]

/-- Finite Fourier expansion of a continuous bandlimited periodic function. -/
theorem bandlimited_eq_sum_fourier {ωmax : ℕ} {f : AddCircle (2 * π) → ℝ}
    (hf_cont : Continuous f) (hf_bl : IsBandLimited ωmax f) (x : AddCircle (2 * π)) :
    (f x : ℂ) = ∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax,
      fourierCoeff (fun y : AddCircle (2 * π) ↦ (f y : ℂ)) m * fourier (T := 2 * π) m x := by
  let g : C(AddCircle (2 * π), ℂ) := ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp hf_cont⟩
  have hsupp : ∀ m : ℤ, m ∉ Finset.Icc (-(ωmax : ℤ)) ωmax → fourierCoeff g m = 0 := fun m hm ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
    have hlt : (ωmax : ℤ) < |m| := by
      rcases hm with hm1 | hm2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_nonneg (by omega)]; omega
    exact (isBandLimited_def ωmax f).mp hf_bl m hlt
  have hsumm : Summable (fourierCoeff g) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(ωmax : ℤ)) ωmax) hsupp
  have hhas := has_pointwise_sum_fourier_series_of_summable hsumm x
  have hhas_fin : HasSum (fun m : ℤ ↦ fourierCoeff g m * fourier (T := 2 * π) m x)
      (∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax, fourierCoeff g m * fourier (T := 2 * π) m x) :=
    hasSum_sum_of_ne_finset_zero fun m hm ↦ by rw [hsupp m hm, zero_mul]
  exact hhas.unique hhas_fin

/-- Exact Fourier matrix entry formula for $U_N \mathrm{diag}(f(x_j)) U_N^H$ when $f$ is
continuous and bandlimited. -/
theorem fourierDiagMatrix_entry {ωmax : ℕ} (M : ℕ) [NeZero M] {f : AddCircle (2 * π) → ℝ}
    (hf_cont : Continuous f) (hf_bl : IsBandLimited ωmax f) (i k : Fin (gridSize M)) :
    (dftModeMatrix M * diagGridMatrix f M * (dftModeMatrix M)ᴴ) i k =
      ∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax,
        if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          fourierCoeff (fun y : AddCircle (2 * π) ↦ (f y : ℂ)) m
        else 0 := by
  have hNpos : (0 : ℝ) < gridSize M := by
    exact_mod_cast Nat.pos_of_ne_zero (neZero_gridSize M).ne
  have hinv_sqrt :
      ((Real.sqrt (gridSize M) : ℂ)⁻¹) * ((Real.sqrt (gridSize M) : ℂ)⁻¹) =
        ((gridSize M : ℂ)⁻¹) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le]; push_cast; rfl
  rw [diagGridMatrix_def, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
    RCLike.star_def, dftModeMatrix_apply_eq_fourier, map_mul, map_inv₀, Complex.conj_ofReal,
    ← fourier_neg, neg_neg]
  have hstep : ∀ j : Fin (gridSize M),
      ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
          fourier (T := 2 * π) (-(waveFreq M i)) (gridPoint M j) *
          (f (gridPoint M j) : ℂ) *
          (((Real.sqrt (gridSize M) : ℂ)⁻¹) *
            fourier (T := 2 * π) (waveFreq M k) (gridPoint M j)) =
        ∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax,
          fourierCoeff (fun y : AddCircle (2 * π) ↦ (f y : ℂ)) m *
            (((gridSize M : ℂ)⁻¹) *
              fourier (T := 2 * π) (m - (waveFreq M i - waveFreq M k))
                (gridPoint M j)) := fun j ↦ by
    rw [bandlimited_eq_sum_fourier hf_cont hf_bl (gridPoint M j), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hfour :
        fourier (T := 2 * π) (-(waveFreq M i)) (gridPoint M j) *
          fourier (T := 2 * π) m (gridPoint M j) *
          fourier (T := 2 * π) (waveFreq M k) (gridPoint M j) =
        fourier (T := 2 * π) (m - (waveFreq M i - waveFreq M k)) (gridPoint M j) := by
      rw [← fourier_add, ← fourier_add,
        show -(waveFreq M i) + m + waveFreq M k = m - (waveFreq M i - waveFreq M k) by ring]
    calc ((Real.sqrt (gridSize M) : ℂ)⁻¹) *
            fourier (T := 2 * π) (-(waveFreq M i)) (gridPoint M j) *
            (fourierCoeff (fun y ↦ (f y : ℂ)) m * fourier (T := 2 * π) m (gridPoint M j)) *
            (((Real.sqrt (gridSize M) : ℂ)⁻¹) *
              fourier (T := 2 * π) (waveFreq M k) (gridPoint M j))
        = fourierCoeff (fun y ↦ (f y : ℂ)) m *
            ((((Real.sqrt (gridSize M) : ℂ)⁻¹) * ((Real.sqrt (gridSize M) : ℂ)⁻¹)) *
              (fourier (T := 2 * π) (-(waveFreq M i)) (gridPoint M j) *
                fourier (T := 2 * π) m (gridPoint M j) *
                fourier (T := 2 * π) (waveFreq M k) (gridPoint M j))) := by ring
      _ = fourierCoeff (fun y ↦ (f y : ℂ)) m *
            (((gridSize M : ℂ)⁻¹) *
              fourier (T := 2 * π) (m - (waveFreq M i - waveFreq M k))
                (gridPoint M j)) := by rw [hinv_sqrt, hfour]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_dftModeMatrix_mul_conj_exp M (m - (waveFreq M i - waveFreq M k))]
  split_ifs <;> simp

/-- Spectral diagonalization of the discrete first-derivative matrix $D_N$. -/
theorem derivMatrix_fourier_eq (M : ℕ) [NeZero M] :
    dftModeMatrix M * derivMatrix M * (dftModeMatrix M)ᴴ =
      diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) := by
  rw [derivMatrix_def]
  have h1 : dftModeMatrix M * (dftModeMatrix M)ᴴ = 1 := dftModeMatrix_mul_conjTranspose M
  calc dftModeMatrix M * ((dftModeMatrix M)ᴴ * diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) *
          dftModeMatrix M) * (dftModeMatrix M)ᴴ
      = (dftModeMatrix M * (dftModeMatrix M)ᴴ) *
          diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) *
          (dftModeMatrix M * (dftModeMatrix M)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]

/-- Spectral diagonalization of $D_N^H = -D_N$. -/
theorem derivMatrix_conjTranspose_fourier_eq (M : ℕ) [NeZero M] :
    dftModeMatrix M * (derivMatrix M)ᴴ * (dftModeMatrix M)ᴴ =
      -diagonal (fun i ↦ Complex.I * (waveFreq M i : ℂ)) := by
  rw [derivMatrix_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, derivMatrix_fourier_eq]

/-- Off-mean perturbation matrix $\hat{K}_N = \hat{L}_N - \mathrm{diag}(\bar{p}\omega^2 +
\bar{q})$ in Fourier space. -/
def discWaveOpDiffFourier (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ :=
  discWaveOpFourier p q M - constWaveDiag (meanCoeff p) (meanCoeff q) M

lemma discWaveOpDiffFourier_def (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    discWaveOpDiffFourier p q M =
      discWaveOpFourier p q M - constWaveDiag (meanCoeff p) (meanCoeff q) M := by rfl

lemma discWaveOpDiffFourier_isHermitian (p q : AddCircle (2 * π) → ℝ) (M : ℕ) :
    (discWaveOpDiffFourier p q M).IsHermitian := by
  rw [discWaveOpDiffFourier_def, Matrix.IsHermitian, Matrix.conjTranspose_sub]
  have hL : (discWaveOpFourier p q M)ᴴ = discWaveOpFourier p q M := by
    rw [discWaveOpFourier_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (discWaveOp_isHermitian p q M).eq, Matrix.mul_assoc]
  have hC : (constWaveDiag (meanCoeff p) (meanCoeff q) M)ᴴ =
      constWaveDiag (meanCoeff p) (meanCoeff q) M := by
    rw [constWaveDiag_def, diagonal_conjTranspose]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hL, hC]

lemma discWaveOpDiffFourier_conjTranspose_apply (p q : AddCircle (2 * π) → ℝ)
    (M : ℕ) (i k : Fin (gridSize M)) :
    (discWaveOpDiffFourier p q M)ᴴ i k = discWaveOpDiffFourier p q M i k := by
  rw [(discWaveOpDiffFourier_isHermitian p q M).eq]

end DftConvolutionAlgebra

/-! ### 3. Modular Frequency Uniqueness, Ratio Bounds, and Convolution Sums -/

section FrequencyAndWeightBounds

/-- Wraparound distance bound on the symmetric Nyquist grid:
if $(m - (\omega_i - \omega_k)) \equiv 0 \pmod{2M}$, then $||\omega_i| - |\omega_k|| \le |m|$. -/
theorem abs_abs_waveFreq_sub_le (M : ℕ) [NeZero M] (i k : Fin (gridSize M)) (m : ℤ)
    (hm : (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0) :
    |(|waveFreq M i| - |waveFreq M k|)| ≤ |m| := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hm
  have hi := Finset.mem_Icc.mp (mem_Icc_waveFreq M i)
  have hk := Finset.mem_Icc.mp (mem_Icc_waveFreq M k)
  rw [gridSize_eq] at hq; push_cast at hq
  have hi_abs : |waveFreq M i| ≤ (M : ℤ) := abs_waveFreq_le M i
  have hk_abs : |waveFreq M k| ≤ (M : ℤ) := abs_waveFreq_le M k
  by_cases hmM : (M : ℤ) ≤ |m|
  · have hsub : |(|waveFreq M i| - |waveFreq M k|)| ≤ (M : ℤ) := by
      rw [abs_le]; constructor <;> linarith [abs_nonneg (waveFreq M i), abs_nonneg (waveFreq M k)]
    exact hsub.trans hmM
  · have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have hm_bd : -(M : ℤ) < m ∧ m < (M : ℤ) := abs_lt.mp (not_le.mp hmM)
    have hprod : |(2 * (M : ℤ)) * q| < 3 * (M : ℤ) := by rw [← hq, abs_lt]; constructor <;> omega
    rw [abs_mul, abs_of_pos (by omega : 0 < 2 * (M : ℤ))] at hprod
    have hq_abs : |q| ≤ 1 := by
      by_contra hgt; have h2 : 2 ≤ |q| := by omega
      nlinarith
    obtain ⟨hq1, hq2⟩ := abs_le.mp hq_abs
    interval_cases q
    · have hsub : waveFreq M i - waveFreq M k = m + 2 * (M : ℤ) := by linarith
      have hi_nn : 0 ≤ waveFreq M i := by omega
      have hk_np : waveFreq M k ≤ 0 := by omega
      have hm_np : m ≤ 0 := by omega
      rw [abs_of_nonneg hi_nn, abs_of_nonpos hk_np, abs_of_nonpos hm_np, abs_le]
      constructor <;> omega
    · rw [← show waveFreq M i - waveFreq M k = m by linarith]
      exact abs_abs_sub_abs_le_abs_sub _ _
    · have hsub : waveFreq M i - waveFreq M k = m - 2 * (M : ℤ) := by linarith
      have hi_np : waveFreq M i ≤ 0 := by omega
      have hk_nn : 0 ≤ waveFreq M k := by omega
      have hm_nn : 0 ≤ m := by omega
      rw [abs_of_nonpos hi_np, abs_of_nonneg hk_nn, abs_of_nonneg hm_nn, abs_le]
      constructor <;> omega

lemma abs_abs_waveFreq_sub_le_of_freqBand {ωmax : ℕ} (M : ℕ) [NeZero M]
    {a b : Fin (gridSize M)} {m : ℤ} (hm : m ∈ freqBand ωmax)
    (hmod : (m - (waveFreq M a - waveFreq M b)) % (gridSize M : ℤ) = 0) :
    |(|(waveFreq M a : ℝ)| - |(waveFreq M b : ℝ)|)| ≤ (ωmax : ℝ) := by
  have hz := abs_abs_waveFreq_sub_le M a b m hmod
  have hm_le : |m| ≤ (ωmax : ℤ) := by
    have := mem_freqBand.mp hm; exact abs_le.mpr ⟨this.2.1, this.2.2⟩
  exact_mod_cast hz.trans hm_le

lemma abs_waveFreq_le_gridSize (M : ℕ) (i : Fin (gridSize M)) :
    |(waveFreq M i : ℝ)| ≤ (gridSize M : ℝ) := by
  have hz := abs_waveFreq_le M i
  rw [gridSize_eq]; exact_mod_cast hz.trans (by omega)

/-- Column uniqueness on $\hat{I}_N$ for fixed row index $i$ and frequency shift $m$. -/
lemma unique_col_of_modEq (M : ℕ) [NeZero M] (i : Fin (gridSize M)) (m : ℤ)
    {k₁ k₂ : Fin (gridSize M)}
    (h1 : (m - (waveFreq M i - waveFreq M k₁)) % (gridSize M : ℤ) = 0)
    (h2 : (m - (waveFreq M i - waveFreq M k₂)) % (gridSize M : ℤ) = 0) : k₁ = k₂ := by
  obtain ⟨q₁, hq1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨q₂, hq2⟩ := Int.dvd_of_emod_eq_zero h2
  have hk1 := Finset.mem_Icc.mp (mem_Icc_waveFreq M k₁)
  have hk2 := Finset.mem_Icc.mp (mem_Icc_waveFreq M k₂)
  rw [gridSize_eq] at hq1 hq2; push_cast at hq1 hq2
  have hdiff : waveFreq M k₁ - waveFreq M k₂ = 2 * (M : ℤ) * (q₁ - q₂) := by linarith
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hqeq : q₁ = q₂ := by
    by_contra hne
    rcases (by omega : 1 ≤ q₁ - q₂ ∨ q₁ - q₂ ≤ -1) with h | h <;> nlinarith
  rw [hqeq, sub_self, mul_zero] at hdiff
  exact waveFreq_inj M (sub_eq_zero.mp hdiff)

/-- Row uniqueness on $\hat{I}_N$ for fixed column index $k$ and frequency shift $m$. -/
lemma unique_row_of_modEq (M : ℕ) [NeZero M] (k : Fin (gridSize M)) (m : ℤ)
    {i₁ i₂ : Fin (gridSize M)}
    (h1 : (m - (waveFreq M i₁ - waveFreq M k)) % (gridSize M : ℤ) = 0)
    (h2 : (m - (waveFreq M i₂ - waveFreq M k)) % (gridSize M : ℤ) = 0) : i₁ = i₂ := by
  obtain ⟨q₁, hq1⟩ := Int.dvd_of_emod_eq_zero h1
  obtain ⟨q₂, hq2⟩ := Int.dvd_of_emod_eq_zero h2
  have hi1 := Finset.mem_Icc.mp (mem_Icc_waveFreq M i₁)
  have hi2 := Finset.mem_Icc.mp (mem_Icc_waveFreq M i₂)
  rw [gridSize_eq] at hq1 hq2; push_cast at hq1 hq2
  have hdiff : waveFreq M i₁ - waveFreq M i₂ = 2 * (M : ℤ) * (q₂ - q₁) := by linarith
  have hM : (0 : ℤ) < (M : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hqeq : q₁ = q₂ := by
    by_contra hne
    rcases (by omega : 1 ≤ q₂ - q₁ ∨ q₂ - q₁ ≤ -1) with h | h <;> nlinarith
  rw [hqeq, sub_self, mul_zero] at hdiff
  exact waveFreq_inj M (sub_eq_zero.mp hdiff)

/-- Exact entry formula for $\hat{L}_N - \mathrm{diag}(\bar{p}\omega^2 + \bar{q})$ in Fourier
coordinates. -/
theorem discWaveOpDiffFourier_entry {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) (i k : Fin (gridSize M)) :
    discWaveOpDiffFourier p q M i k =
      ∑ m ∈ freqBand ωmax,
        if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          (waveFreq M i : ℂ) * (waveFreq M k : ℂ) *
              fourierCoeff (fun y : AddCircle (2 * π) ↦ (p y : ℂ)) m +
            fourierCoeff (fun y : AddCircle (2 * π) ↦ (q y : ℂ)) m
        else 0 := by
  have hL : discWaveOpFourier p q M =
      -(diagonal (fun r ↦ Complex.I * (waveFreq M r : ℂ)) *
          (dftModeMatrix M * diagGridMatrix p M * (dftModeMatrix M)ᴴ) *
          diagonal (fun r ↦ Complex.I * (waveFreq M r : ℂ))) +
        (dftModeMatrix M * diagGridMatrix q M * (dftModeMatrix M)ᴴ) := by
    rw [discWaveOpFourier_def, discWaveOp_def, Matrix.mul_add, Matrix.add_mul]
    congr 1
    have hU : (dftModeMatrix M)ᴴ * dftModeMatrix M = 1 :=
      dftModeMatrix_conjTranspose_mul_self M
    have h1 : dftModeMatrix M * ((derivMatrix M)ᴴ * diagGridMatrix p M * derivMatrix M) *
        (dftModeMatrix M)ᴴ =
        (dftModeMatrix M * (derivMatrix M)ᴴ * (dftModeMatrix M)ᴴ) *
          (dftModeMatrix M * diagGridMatrix p M * (dftModeMatrix M)ᴴ) *
          (dftModeMatrix M * derivMatrix M * (dftModeMatrix M)ᴴ) := by
      simp only [Matrix.mul_assoc]
      calc dftModeMatrix M * ((derivMatrix M)ᴴ * (diagGridMatrix p M *
              (derivMatrix M * (dftModeMatrix M)ᴴ)))
          = dftModeMatrix M * ((derivMatrix M)ᴴ *
              (((dftModeMatrix M)ᴴ * dftModeMatrix M) * (diagGridMatrix p M *
                (((dftModeMatrix M)ᴴ * dftModeMatrix M) *
                  (derivMatrix M * (dftModeMatrix M)ᴴ))))) := by
            rw [hU, Matrix.one_mul, Matrix.one_mul]
        _ = dftModeMatrix M * ((derivMatrix M)ᴴ * ((dftModeMatrix M)ᴴ *
              (dftModeMatrix M * (diagGridMatrix p M * ((dftModeMatrix M)ᴴ *
                (dftModeMatrix M * (derivMatrix M * (dftModeMatrix M)ᴴ))))))) := by
            simp only [Matrix.mul_assoc]
    rw [h1, derivMatrix_conjTranspose_fourier_eq, derivMatrix_fourier_eq, Matrix.neg_mul,
      Matrix.neg_mul]
  rw [discWaveOpDiffFourier_def, Matrix.sub_apply, hL, Matrix.add_apply, Matrix.neg_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul,
    fourierDiagMatrix_entry M hp_cont hp_bl, fourierDiagMatrix_entry M hq_cont hq_bl]
  have hmul :
      -(Complex.I * (waveFreq M i : ℂ) *
        (∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax,
          if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
            fourierCoeff (fun y ↦ (p y : ℂ)) m
          else 0) * (Complex.I * (waveFreq M k : ℂ))) =
        ∑ m ∈ Finset.Icc (-(ωmax : ℤ)) ωmax,
          if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
            (waveFreq M i : ℂ) * (waveFreq M k : ℂ) * fourierCoeff (fun y ↦ (p y : ℂ)) m
          else 0 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · rw [show -(Complex.I * (waveFreq M i : ℂ) *
            fourierCoeff (fun y ↦ (p y : ℂ)) m * (Complex.I * (waveFreq M k : ℂ))) =
          -(Complex.I ^ 2) * ((waveFreq M i : ℂ) * (waveFreq M k : ℂ) *
            fourierCoeff (fun y ↦ (p y : ℂ)) m) by ring,
        Complex.I_sq, neg_neg, one_mul]
    · simp
  rw [hmul, ← Finset.sum_add_distrib]
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(ωmax : ℤ)) ωmax := by
    rw [Finset.mem_Icc]; constructor <;> omega
  rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _), ← freqBand_def]
  have hsum_tail :
      ∑ m ∈ freqBand ωmax,
        ((if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
            (waveFreq M i : ℂ) * (waveFreq M k : ℂ) * fourierCoeff (fun y ↦ (p y : ℂ)) m
          else 0) +
         (if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
            fourierCoeff (fun y ↦ (q y : ℂ)) m
          else 0)) =
      ∑ m ∈ freqBand ωmax,
        if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          (waveFreq M i : ℂ) * (waveFreq M k : ℂ) * fourierCoeff (fun y ↦ (p y : ℂ)) m +
            fourierCoeff (fun y ↦ (q y : ℂ)) m
        else 0 := Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
  have hp0 := ofReal_meanCoeff_eq_fourierCoeff_zero p
    (hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hq0 := ofReal_meanCoeff_eq_fourierCoeff_zero q
    (hq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hzero_cond :
      (0 - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 ↔ i = k :=
    ⟨fun h ↦ unique_col_of_modEq M i 0 (by simp) h, fun h ↦ by subst h; simp⟩
  have hzero_term :
      (if (0 - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          (waveFreq M i : ℂ) * (waveFreq M k : ℂ) * fourierCoeff (fun y ↦ (p y : ℂ)) 0
        else 0) +
      (if (0 - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          fourierCoeff (fun y ↦ (q y : ℂ)) 0
        else 0) = constWaveDiag (meanCoeff p) (meanCoeff q) M i k := by
    rw [constWaveDiag_def]
    by_cases hik : i = k
    · subst hik; simp [kssNode_def, hp0, hq0]; ring
    · have hne : ¬ (0 - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 :=
        mt hzero_cond.mp hik
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, add_zero, diagonal_apply_ne _ hik]
  rw [hzero_term, add_sub_cancel_left, hsum_tail]

/-- Entrywise magnitude bound on $\hat{L}_N - \mathrm{diag}(\bar{p}\omega^2 + \bar{q})$. -/
theorem norm_discWaveOpDiffFourier_entry_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) (i k : Fin (gridSize M)) :
    ‖discWaveOpDiffFourier p q M i k‖ ≤
      ∑ m ∈ freqBand ωmax,
        if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
          |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q
        else 0 := by
  rw [discWaveOpDiffFourier_entry M hp_cont hq_cont hp_bl hq_bl i k]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  have hm0 : m ≠ 0 := (mem_freqBand.mp hm).1
  split_ifs
  · have hp_c := norm_fourierCoeff_le_fluctSupNorm hp_cont hm0
    have hq_c := norm_fourierCoeff_le_fluctSupNorm hq_cont hm0
    calc ‖(waveFreq M i : ℂ) * (waveFreq M k : ℂ) *
            fourierCoeff (fun y ↦ (p y : ℂ)) m + fourierCoeff (fun y ↦ (q y : ℂ)) m‖
        ≤ ‖(waveFreq M i : ℂ) * (waveFreq M k : ℂ) *
            fourierCoeff (fun y ↦ (p y : ℂ)) m‖ +
            ‖fourierCoeff (fun y ↦ (q y : ℂ)) m‖ := norm_add_le _ _
      _ = |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| *
            ‖fourierCoeff (fun y ↦ (p y : ℂ)) m‖ +
            ‖fourierCoeff (fun y ↦ (q y : ℂ)) m‖ := by
          simp only [norm_mul, Complex.norm_intCast]
      _ ≤ |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q := by
          gcongr
  · simp

/-- Uniform ratio bound for $\sqrt{l_{2,a}} / \sqrt{l_{2,b}}$ when $||a| - |b|| \le w$. -/
lemma sqrt_kssNode_div_le {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar) {a b : ℤ} {w : ℝ}
    (hw : |(|(a : ℝ)| - |(b : ℝ)|)| ≤ w) :
    Real.sqrt (kssNode pbar qbar a) / Real.sqrt (kssNode pbar qbar b) ≤
      1 + (Real.sqrt pbar * w + Real.sqrt qbar) / Real.sqrt qbar := by
  have hsb : 0 < Real.sqrt (kssNode pbar qbar b) := Real.sqrt_pos.mpr (kssNode_pos hp.le hq b)
  have hsq : Real.sqrt qbar ≤ Real.sqrt (kssNode pbar qbar b) := by
    refine Real.sqrt_le_sqrt ?_; rw [kssNode_def]; linarith [mul_nonneg hp.le (sq_nonneg (b : ℝ))]
  have hpb : Real.sqrt pbar * |(b : ℝ)| ≤ Real.sqrt (kssNode pbar qbar b) := by
    rw [← Real.sqrt_sq (abs_nonneg (b : ℝ)), ← Real.sqrt_mul hp.le]
    refine Real.sqrt_le_sqrt ?_; rw [kssNode_def, sq_abs]; linarith
  have hab : |(a : ℝ)| ≤ |(b : ℝ)| + w := by linarith [(abs_le.mp hw).2]
  have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y :=
    fun x y hx hy ↦ by
      rw [Real.sqrt_le_iff]
      refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y, Real.sq_sqrt hx, Real.sq_sqrt hy]
  have hnum : Real.sqrt (kssNode pbar qbar a) ≤
      Real.sqrt (kssNode pbar qbar b) + (Real.sqrt pbar * w + Real.sqrt qbar) := by
    have h1 : Real.sqrt (kssNode pbar qbar a) ≤ Real.sqrt pbar * |(a : ℝ)| + Real.sqrt qbar := by
      rw [kssNode_def]
      calc Real.sqrt (pbar * (a : ℝ) ^ 2 + qbar)
          ≤ Real.sqrt (pbar * (a : ℝ) ^ 2) + Real.sqrt qbar :=
            hsqrt_add _ _ (mul_nonneg hp.le (sq_nonneg _)) hq.le
        _ = Real.sqrt pbar * |(a : ℝ)| + Real.sqrt qbar := by
            rw [Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs]
    have h2 : Real.sqrt pbar * |(a : ℝ)| ≤ Real.sqrt pbar * (|(b : ℝ)| + w) :=
      mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)
    linarith
  have hw0 : 0 ≤ Real.sqrt pbar * w + Real.sqrt qbar := by
    have hw_nn : 0 ≤ w := (abs_nonneg _).trans hw; positivity
  calc Real.sqrt (kssNode pbar qbar a) / Real.sqrt (kssNode pbar qbar b)
      ≤ (Real.sqrt (kssNode pbar qbar b) + (Real.sqrt pbar * w + Real.sqrt qbar)) /
          Real.sqrt (kssNode pbar qbar b) := div_le_div_of_nonneg_right hnum hsb.le
    _ = 1 + (Real.sqrt pbar * w + Real.sqrt qbar) / Real.sqrt (kssNode pbar qbar b) := by
        rw [add_div, div_self hsb.ne']
    _ ≤ 1 + (Real.sqrt pbar * w + Real.sqrt qbar) / Real.sqrt qbar := by gcongr

lemma abs_mul_inv_sqrt_kssNode_le {pbar qbar : ℝ} (hp : 0 < pbar) (hq : 0 < qbar) (ω : ℤ) :
    |(ω : ℝ)| / Real.sqrt (kssNode pbar qbar ω) ≤ (Real.sqrt pbar)⁻¹ := by
  have hs : 0 < Real.sqrt (kssNode pbar qbar ω) := Real.sqrt_pos.mpr (kssNode_pos hp.le hq ω)
  have hsp : 0 < Real.sqrt pbar := Real.sqrt_pos.mpr hp
  have hle : Real.sqrt pbar * |(ω : ℝ)| ≤ Real.sqrt (kssNode pbar qbar ω) := by
    rw [← Real.sqrt_sq (abs_nonneg (ω : ℝ)), ← Real.sqrt_mul hp.le]
    refine Real.sqrt_le_sqrt ?_; rw [kssNode_def, sq_abs]; linarith
  rw [div_le_iff₀ hs, inv_mul_eq_div, le_div_iff₀ hsp, mul_comm]; exact hle

lemma inv_sqrt_kssNode_le {pbar qbar : ℝ} (hp : 0 ≤ pbar) (hq : 0 < qbar) (ω : ℤ) :
    (Real.sqrt (kssNode pbar qbar ω))⁻¹ ≤ (Real.sqrt qbar)⁻¹ := by
  refine inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt ?_)
  rw [kssNode_def]; linarith [mul_nonneg hp (sq_nonneg (ω : ℝ))]

lemma abs_waveFreq_mul_inv_sqrt_of_abs_sub {ωmax : ℕ} {pbar qbar : ℝ}
    (hp : 0 < pbar) (hq : 0 < qbar) {a b : ℤ}
    (hw : |(|(a : ℝ)| - |(b : ℝ)|)| ≤ (ωmax : ℝ)) :
    |(a : ℝ)| * (Real.sqrt (kssNode pbar qbar b))⁻¹ ≤
      (Real.sqrt pbar)⁻¹ *
        (1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar) := by
  have hsa : 0 < Real.sqrt (kssNode pbar qbar a) := Real.sqrt_pos.mpr (kssNode_pos hp.le hq a)
  have hsb : 0 < Real.sqrt (kssNode pbar qbar b) := Real.sqrt_pos.mpr (kssNode_pos hp.le hq b)
  calc |(a : ℝ)| * (Real.sqrt (kssNode pbar qbar b))⁻¹
      = (|(a : ℝ)| / Real.sqrt (kssNode pbar qbar a)) *
          (Real.sqrt (kssNode pbar qbar a) / Real.sqrt (kssNode pbar qbar b)) := by
        field_simp [hsa.ne', hsb.ne']
    _ ≤ (Real.sqrt pbar)⁻¹ *
          (1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar) :=
        mul_le_mul (abs_mul_inv_sqrt_kssNode_le hp hq a) (sqrt_kssNode_div_le hp hq hw)
          (div_nonneg hsa.le hsb.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))

private lemma sum_ite_modEq_le {M : ℕ} [NeZero M] (i : Fin (gridSize M)) (m : ℤ)
    {C : ℝ} (hC : 0 ≤ C) :
    (∑ k : Fin (gridSize M),
      if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0) ≤ C := by
  by_cases hex : ∃ k₀ : Fin (gridSize M),
      (m - (waveFreq M i - waveFreq M k₀)) % (gridSize M : ℤ) = 0
  · obtain ⟨k₀, hk0⟩ := hex
    have huniq : ∑ k : Fin (gridSize M),
        (if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0) = C := by
      rw [Finset.sum_eq_single k₀]
      · exact ite_eq_left_iff.mpr fun h ↦ (h hk0).elim
      · intro k _ hkne
        have hneg : ¬ (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 :=
          fun h ↦ hkne (unique_col_of_modEq M i m h hk0)
        exact ite_eq_right_iff.mpr fun h ↦ (hneg h).elim
      · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
    exact huniq.le
  · have hzero : ∑ k : Fin (gridSize M),
        (if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ (hex ⟨k, h⟩).elim
    rw [hzero]; exact hC

/-- Reusable single-row weighted convolution sum bound for `discWaveOpDiffFourier`. -/
theorem sum_discWaveOpDiffFourier_weighted_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q)
    {W : Fin (gridSize M) → Fin (gridSize M) → ℝ} (hW_nn : ∀ i k, 0 ≤ W i k)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hWA : ∀ i k, ∀ m ∈ freqBand ωmax,
      (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 →
      W i k * |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| ≤ A)
    (hWB : ∀ i k, ∀ m ∈ freqBand ωmax,
      (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 → W i k ≤ B)
    (i : Fin (gridSize M)) :
    ∑ k : Fin (gridSize M), W i k * ‖discWaveOpDiffFourier p q M i k‖ ≤
      2 * (ωmax : ℝ) * (A * fluctSupNorm p + B * fluctSupNorm q) := by
  have hp_nn : 0 ≤ fluctSupNorm p := fluctSupNorm_nonneg p
  have hq_nn : 0 ≤ fluctSupNorm q := fluctSupNorm_nonneg q
  set C : ℝ := A * fluctSupNorm p + B * fluctSupNorm q
  have hC : 0 ≤ C := by positivity
  have hterm : ∀ k : Fin (gridSize M),
      W i k * ‖discWaveOpDiffFourier p q M i k‖ ≤ ∑ m ∈ freqBand ωmax,
        if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0 := fun k ↦ by
    calc W i k * ‖discWaveOpDiffFourier p q M i k‖
        ≤ W i k * ∑ m ∈ freqBand ωmax,
            if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
              |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q
            else 0 :=
          mul_le_mul_of_nonneg_left (norm_discWaveOpDiffFourier_entry_le M hp_cont hq_cont
            hp_bl hq_bl i k) (hW_nn i k)
      _ = ∑ m ∈ freqBand ωmax,
            if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then
              W i k * |(waveFreq M i : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p +
                W i k * fluctSupNorm q
            else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> ring
      _ ≤ ∑ m ∈ freqBand ωmax,
            if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0 := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          split_ifs with hmod
          · dsimp [C]; have ha := hWA i k m hm hmod; have hb := hWB i k m hm hmod; gcongr
          · rfl
  calc ∑ k : Fin (gridSize M), W i k * ‖discWaveOpDiffFourier p q M i k‖
      ≤ ∑ k : Fin (gridSize M), ∑ m ∈ freqBand ωmax,
          if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0 :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∑ m ∈ freqBand ωmax, ∑ k : Fin (gridSize M),
          if (m - (waveFreq M i - waveFreq M k)) % (gridSize M : ℤ) = 0 then C else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _m ∈ freqBand ωmax, C := Finset.sum_le_sum fun m _ ↦ sum_ite_modEq_le i m hC
    _ = 2 * (ωmax : ℝ) * C := by
        rw [Finset.sum_const, nsmul_eq_mul, freqBand_card]; push_cast; ring

/-- Reusable double-row weighted convolution sum bound for products of two
`discWaveOpDiffFourier` entries. -/
theorem sum_sum_discWaveOpDiffFourier_weighted_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q)
    {W : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M) → ℝ}
    (hW_nn : ∀ i r k, 0 ≤ W i r k)
    {App Apq Aqp Aqq : ℝ} (hApp : 0 ≤ App) (hApq : 0 ≤ Apq) (hAqp : 0 ≤ Aqp) (hAqq : 0 ≤ Aqq)
    (hWpp : ∀ i r k, ∀ m₁ ∈ freqBand ωmax, ∀ m₂ ∈ freqBand ωmax,
      (m₁ - (waveFreq M i - waveFreq M r)) % (gridSize M : ℤ) = 0 →
      (m₂ - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 →
      W i r k * (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)|) *
        (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) ≤ App)
    (hWpq : ∀ i r k, ∀ m₁ ∈ freqBand ωmax, ∀ m₂ ∈ freqBand ωmax,
      (m₁ - (waveFreq M i - waveFreq M r)) % (gridSize M : ℤ) = 0 →
      (m₂ - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 →
      W i r k * (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)|) ≤ Apq)
    (hWqp : ∀ i r k, ∀ m₁ ∈ freqBand ωmax, ∀ m₂ ∈ freqBand ωmax,
      (m₁ - (waveFreq M i - waveFreq M r)) % (gridSize M : ℤ) = 0 →
      (m₂ - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 →
      W i r k * (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) ≤ Aqp)
    (hWqq : ∀ i r k, ∀ m₁ ∈ freqBand ωmax, ∀ m₂ ∈ freqBand ωmax,
      (m₁ - (waveFreq M i - waveFreq M r)) % (gridSize M : ℤ) = 0 →
      (m₂ - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 → W i r k ≤ Aqq)
    (i : Fin (gridSize M)) :
    ∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M),
        W i r k * ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖ ≤
      (2 * (ωmax : ℝ)) ^ 2 *
        (App * (fluctSupNorm p) ^ 2 + (Apq + Aqp) * fluctSupNorm p * fluctSupNorm q +
          Aqq * (fluctSupNorm q) ^ 2) := by
  have hp_nn : 0 ≤ fluctSupNorm p := fluctSupNorm_nonneg p
  have hq_nn : 0 ≤ fluctSupNorm q := fluctSupNorm_nonneg q
  set D : ℝ := App * (fluctSupNorm p) ^ 2 + (Apq + Aqp) * fluctSupNorm p * fluctSupNorm q +
    Aqq * (fluctSupNorm q) ^ 2
  have hD : 0 ≤ D := by positivity
  let φ : Fin (gridSize M) → Fin (gridSize M) → ℤ → Prop := fun a b m ↦
    (m - (waveFreq M a - waveFreq M b)) % (gridSize M : ℤ) = 0
  have hterm : ∀ k r : Fin (gridSize M),
      W i r k * ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖ ≤
        ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax,
          if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := fun k r ↦ by
    have h1 := norm_discWaveOpDiffFourier_entry_le M hp_cont hq_cont hp_bl hq_bl i r
    have h2 := norm_discWaveOpDiffFourier_entry_le M hp_cont hq_cont hp_bl hq_bl r k
    have h12 : ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖ ≤
        (∑ m₁ ∈ freqBand ωmax, if φ i r m₁ then
            |(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)| * fluctSupNorm p + fluctSupNorm q
          else 0) *
        (∑ m₂ ∈ freqBand ωmax, if φ r k m₂ then
            |(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q
          else 0) :=
      mul_le_mul h1 h2 (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    calc W i r k * ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖
        = W i r k * (‖discWaveOpDiffFourier p q M i r‖ *
            ‖discWaveOpDiffFourier p q M r k‖) := mul_assoc _ _ _
      _ ≤ W i r k * ((∑ m₁ ∈ freqBand ωmax, if φ i r m₁ then
              |(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)| * fluctSupNorm p + fluctSupNorm q
            else 0) *
            (∑ m₂ ∈ freqBand ωmax, if φ r k m₂ then
              |(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q
            else 0)) := mul_le_mul_of_nonneg_left h12 (hW_nn i r k)
      _ = ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax,
            if φ i r m₁ then (if φ r k m₂ then
              W i r k *
                (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)| * fluctSupNorm p + fluctSupNorm q) *
                (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q)
            else 0) else 0 := by
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          by_cases hm1 : φ i r m₁ <;> by_cases hm2 : φ r k m₂ <;> simp [hm1, hm2]; ring
      _ ≤ ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax,
            if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := by
          refine Finset.sum_le_sum fun m₁ hm1 ↦ Finset.sum_le_sum fun m₂ hm2 ↦ ?_
          split_ifs with hφ1 hφ2
          · have hpp := hWpp i r k m₁ hm1 m₂ hm2 hφ1 hφ2
            have hpq := hWpq i r k m₁ hm1 m₂ hm2 hφ1 hφ2
            have hqp := hWqp i r k m₁ hm1 m₂ hm2 hφ1 hφ2
            have hqq := hWqq i r k m₁ hm1 m₂ hm2 hφ1 hφ2
            rw [show W i r k *
                (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)| * fluctSupNorm p + fluctSupNorm q) *
                (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)| * fluctSupNorm p + fluctSupNorm q) =
                (W i r k * (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)|) *
                    (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)) * (fluctSupNorm p) ^ 2 +
                  (W i r k * (|(waveFreq M i : ℝ)| * |(waveFreq M r : ℝ)|)) *
                    fluctSupNorm p * fluctSupNorm q +
                  (W i r k * (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)) *
                    fluctSupNorm p * fluctSupNorm q +
                  W i r k * (fluctSupNorm q) ^ 2 by ring]
            dsimp [D]
            rw [show (Apq + Aqp) * fluctSupNorm p * fluctSupNorm q =
                Apq * fluctSupNorm p * fluctSupNorm q +
                  Aqp * fluctSupNorm p * fluctSupNorm q by ring]
            linarith [mul_le_mul_of_nonneg_right hpp (sq_nonneg (fluctSupNorm p)),
              mul_le_mul_of_nonneg_right hpq (mul_nonneg hp_nn hq_nn),
              mul_le_mul_of_nonneg_right hqp (mul_nonneg hp_nn hq_nn),
              mul_le_mul_of_nonneg_right hqq (sq_nonneg (fluctSupNorm q))]
          · rfl
          · rfl
  have hswap :
      (∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M), ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax,
          if φ i r m₁ then (if φ r k m₂ then D else 0) else 0) =
      ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax, ∑ r : Fin (gridSize M), ∑ k : Fin (gridSize M),
          if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := by
    calc (∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M), ∑ m₁ ∈ freqBand ωmax,
            ∑ m₂ ∈ freqBand ωmax, if φ i r m₁ then (if φ r k m₂ then D else 0) else 0)
        = ∑ k : Fin (gridSize M), ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax,
            ∑ r : Fin (gridSize M), if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax, ∑ r : Fin (gridSize M),
            ∑ k : Fin (gridSize M), if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hinner : ∀ m₁ m₂ : ℤ,
      (∑ r : Fin (gridSize M), ∑ k : Fin (gridSize M),
        if φ i r m₁ then (if φ r k m₂ then D else 0) else 0) ≤ D := fun m₁ m₂ ↦ by
    have hk_le : ∀ r : Fin (gridSize M),
        (∑ k : Fin (gridSize M), if φ i r m₁ then (if φ r k m₂ then D else 0) else 0) ≤
          if φ i r m₁ then D else 0 := fun r ↦ by
      split_ifs with hφ1
      · exact sum_ite_modEq_le r m₂ hD
      · simp
    calc (∑ r : Fin (gridSize M), ∑ k : Fin (gridSize M),
            if φ i r m₁ then (if φ r k m₂ then D else 0) else 0)
        ≤ ∑ r : Fin (gridSize M), if φ i r m₁ then D else 0 := Finset.sum_le_sum fun r _ ↦ hk_le r
      _ ≤ D := sum_ite_modEq_le i m₁ hD
  calc ∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M),
        W i r k * ‖discWaveOpDiffFourier p q M i r‖ * ‖discWaveOpDiffFourier p q M r k‖
      ≤ ∑ k : Fin (gridSize M), ∑ r : Fin (gridSize M), ∑ m₁ ∈ freqBand ωmax,
          ∑ m₂ ∈ freqBand ωmax, if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun r _ ↦ hterm k r
    _ = ∑ m₁ ∈ freqBand ωmax, ∑ m₂ ∈ freqBand ωmax, ∑ r : Fin (gridSize M),
          ∑ k : Fin (gridSize M), if φ i r m₁ then (if φ r k m₂ then D else 0) else 0 := hswap
    _ ≤ ∑ _m₁ ∈ freqBand ωmax, ∑ _m₂ ∈ freqBand ωmax, D :=
        Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hinner m₁ m₂
    _ = (2 * (ωmax : ℝ)) ^ 2 * D := by
        simp only [Finset.sum_const, nsmul_eq_mul, freqBand_card]; push_cast; ring

end FrequencyAndWeightBounds

/-! ### 4. Gram Block Expansions and Uniform Row-Sum Bounds ($G_{11}$ and $G_{22}$) -/

section Gram11And22Bounds

private lemma diag_conj_self {n : Type*} [DecidableEq n] (f : n → ℝ) :
    (diagonal (fun i ↦ (f i : ℂ)))ᴴ = diagonal (fun i ↦ (f i : ℂ)) := by
  rw [diagonal_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]

private lemma gram_diag_expand {n : Type*} [Fintype n] [DecidableEq n]
    (s w d1 m1 d2 m2 : n → ℝ) {K : Matrix n n ℂ} (hK : K.IsHermitian) :
    diagonal (fun i ↦ (s i : ℂ)) *
        ((diagonal (fun i ↦ (d1 i : ℂ)) + diagonal (fun i ↦ (m1 i : ℂ)) * K)ᴴ *
          diagonal (fun i ↦ (w i : ℂ)) *
          (diagonal (fun i ↦ (d1 i : ℂ)) + diagonal (fun i ↦ (m1 i : ℂ)) * K) +
         (diagonal (fun i ↦ (d2 i : ℂ)) + diagonal (fun i ↦ (m2 i : ℂ)) * K)ᴴ *
          (diagonal (fun i ↦ (d2 i : ℂ)) + diagonal (fun i ↦ (m2 i : ℂ)) * K)) *
        diagonal (fun i ↦ (s i : ℂ)) =
      diagonal (fun i ↦ ((s i ^ 2 * (d1 i ^ 2 * w i + d2 i ^ 2) : ℝ) : ℂ)) +
        diagonal (fun i ↦ ((s i * (d1 i * w i * m1 i + d2 i * m2 i) : ℝ) : ℂ)) *
          K * diagonal (fun i ↦ (s i : ℂ)) +
        diagonal (fun i ↦ (s i : ℂ)) * K *
          diagonal (fun i ↦ (((d1 i * w i * m1 i + d2 i * m2 i) * s i : ℝ) : ℂ)) +
        diagonal (fun i ↦ (s i : ℂ)) * K *
          diagonal (fun i ↦ ((m1 i ^ 2 * w i + m2 i ^ 2 : ℝ) : ℂ)) * K *
          diagonal (fun i ↦ (s i : ℂ)) := by
  let S := diagonal fun i ↦ (s i : ℂ)
  let W := diagonal fun i ↦ (w i : ℂ)
  let D1 := diagonal fun i ↦ (d1 i : ℂ)
  let M1 := diagonal fun i ↦ (m1 i : ℂ)
  let D2 := diagonal fun i ↦ (d2 i : ℂ)
  let M2 := diagonal fun i ↦ (m2 i : ℂ)
  have halg : S * ((D1 + M1 * K)ᴴ * W * (D1 + M1 * K) + (D2 + M2 * K)ᴴ * (D2 + M2 * K)) * S =
      S * (D1 * W * D1 + D2 * D2) * S + (S * (D1 * W * M1 + D2 * M2)) * K * S +
        S * K * ((M1 * W * D1 + M2 * D2) * S) + S * K * (M1 * W * M1 + M2 * M2) * K * S := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, diag_conj_self, diag_conj_self, diag_conj_self, diag_conj_self,
      hK.eq]
    noncomm_ring
  have hd0 : S * (D1 * W * D1 + D2 * D2) * S =
      diagonal (fun i ↦ ((s i ^ 2 * (d1 i ^ 2 * w i + d2 i ^ 2) : ℝ) : ℂ)) := by
    simp only [S, W, D1, D2, diagonal_mul_diagonal, diagonal_add]; congr 1; ext i; push_cast; ring
  have hd1 : S * (D1 * W * M1 + D2 * M2) =
      diagonal (fun i ↦ ((s i * (d1 i * w i * m1 i + d2 i * m2 i) : ℝ) : ℂ)) := by
    simp only [S, W, D1, M1, D2, M2, diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  have hd2 : (M1 * W * D1 + M2 * D2) * S =
      diagonal (fun i ↦ (((d1 i * w i * m1 i + d2 i * m2 i) * s i : ℝ) : ℂ)) := by
    simp only [S, W, D1, M1, D2, M2, diagonal_mul_diagonal, diagonal_add]
    congr 1; ext i; push_cast; ring
  have hd3 : M1 * W * M1 + M2 * M2 =
      diagonal (fun i ↦ ((m1 i ^ 2 * w i + m2 i ^ 2 : ℝ) : ℂ)) := by
    simp only [W, M1, M2, diagonal_mul_diagonal, diagonal_add]; congr 1; ext i; push_cast; ring
  rw [halg, hd0, hd1, hd2, hd3]

lemma norm_diag_mul_mat_mul_diag {n : Type*} [Fintype n] [DecidableEq n]
    (a b : n → ℝ) (K : Matrix n n ℂ) (i k : n) :
    ‖(diagonal (fun r ↦ (a r : ℂ)) * K * diagonal (fun r ↦ (b r : ℂ))) i k‖ =
      |a i| * |b k| * ‖K i k‖ := by
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  ring

lemma norm_diag_mul_mat_diag_mat_diag_le {n : Type*} [Fintype n] [DecidableEq n]
    (a mid b : n → ℝ) (K : Matrix n n ℂ) (i k : n) :
    ‖(diagonal (fun r ↦ (a r : ℂ)) * K * diagonal (fun r ↦ (mid r : ℂ)) * K *
        diagonal (fun r ↦ (b r : ℂ))) i k‖ ≤
      ∑ r : n, (|a i| * |mid r| * |b k|) * ‖K i r‖ * ‖K r k‖ := by
  have hentry :
      (diagonal (fun r ↦ (a r : ℂ)) * K * diagonal (fun r ↦ (mid r : ℂ)) * K *
        diagonal (fun r ↦ (b r : ℂ))) i k =
      ∑ r : n, (a i : ℂ) * (mid r : ℂ) * (b k : ℂ) * K i r * K r k := by
    simp only [Matrix.mul_assoc, Matrix.diagonal_mul]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring
  rw [hentry]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact le_rfl

private lemma gram_row_sum_split {n : Type*} [Fintype n] [DecidableEq n]
    (G B C D : Matrix n n ℂ) (i : n) {RB RC RD : ℝ} (hG : G = 1 + B + C + D)
    (hB : ∑ k : n, ‖B i k‖ ≤ RB) (hC : ∑ k : n, ‖C i k‖ ≤ RC)
    (hD : ∑ k : n, ‖D i k‖ ≤ RD) : ∑ k : n, ‖G i k‖ ≤ 1 + RB + RC + RD := by
  have h1 : ∑ k : n, ‖(1 : Matrix n n ℂ) i k‖ = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki.symm]
    · intro hmem; exact (hmem (Finset.mem_univ i)).elim
  have hrow : ∀ k : n, ‖G i k‖ ≤ ‖(1 : Matrix n n ℂ) i k‖ + ‖B i k‖ + ‖C i k‖ + ‖D i k‖ :=
    fun k ↦ by
      rw [hG]; simp only [Matrix.add_apply]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  calc ∑ k : n, ‖G i k‖
      ≤ ∑ k : n, (‖(1 : Matrix n n ℂ) i k‖ + ‖B i k‖ + ‖C i k‖ + ‖D i k‖) :=
        Finset.sum_le_sum fun k _ ↦ hrow k
    _ = (∑ k, ‖(1 : Matrix n n ℂ) i k‖) + (∑ k, ‖B i k‖) + (∑ k, ‖C i k‖) +
          (∑ k, ‖D i k‖) := by simp only [Finset.sum_add_distrib]
    _ ≤ 1 + RB + RC + RD := by linarith

private lemma gram_offdiag_row_sum_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q)
    (a b : Fin (gridSize M) → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hbound : ∀ r k, ∀ m ∈ freqBand ωmax,
      (m - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 → |a r| * |b k| ≤ C₀)
    (i : Fin (gridSize M)) :
    ∑ k : Fin (gridSize M),
      ‖(diagonal (fun r ↦ (a r : ℂ)) * discWaveOpDiffFourier p q M *
          diagonal (fun r ↦ (b r : ℂ))) i k‖ ≤
      2 * (ωmax : ℝ) * C₀ * fluctSupNorm p * (gridSize M : ℝ) ^ 2 +
        2 * (ωmax : ℝ) * C₀ * fluctSupNorm q := by
  let W : Fin (gridSize M) → Fin (gridSize M) → ℝ := fun r k ↦ |a r| * |b k|
  simp_rw [norm_diag_mul_mat_mul_diag a b (discWaveOpDiffFourier p q M) i]
  refine (sum_discWaveOpDiffFourier_weighted_le M hp_cont hq_cont hp_bl hq_bl
    (W := W) (fun r k ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (A := C₀ * (gridSize M : ℝ) ^ 2) (B := C₀) (by positivity) hC₀
    (fun r k m hm hmod ↦ by
      have hW := hbound r k m hm hmod
      have hr := abs_waveFreq_le_gridSize M r
      have hk := abs_waveFreq_le_gridSize M k
      calc W r k * |(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|
          ≤ C₀ * (gridSize M : ℝ) * (gridSize M : ℝ) := by dsimp [W]; gcongr
        _ = C₀ * (gridSize M : ℝ) ^ 2 := by ring)
    hbound i).trans_eq (by ring)

private lemma gram11_quad_row_sum_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) (dt : ℝ)
    (i : Fin (gridSize M)) :
    let pbar := meanCoeff p
    let qbar := meanCoeff q
    let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
    let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
    let s : Fin (gridSize M) → ℝ := fun r ↦ (Real.sqrt (l r))⁻¹
    let β : Fin (gridSize M) → ℝ := fun r ↦
      (kssSlope (kssFun11 dt) (l r)) ^ 2 * l r + (kssSlope (kssFun21 dt) (l r)) ^ 2
    ∑ k : Fin (gridSize M), ‖(diagonal (fun r ↦ (s r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (β r : ℂ)) * discWaveOpDiffFourier p q M *
        diagonal (fun r ↦ (s r : ℂ))) i k‖ ≤
      8 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * (fluctSupNorm p) ^ 2 * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
        16 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw * fluctSupNorm p * fluctSupNorm q * dt ^ 2 +
        8 * (ωmax : ℝ) ^ 2 * qbar⁻¹ * (fluctSupNorm q) ^ 2 * dt ^ 2 := by
  intro pbar qbar Cw l s β
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let W : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M) → ℝ :=
    fun a r k ↦ s a * |β r| * s k
  have hW_le : ∀ a r k, W a r k ≤ 2 * dt ^ 2 * s a * s k := fun a r k ↦ by
    have hmid : |β r| ≤ 2 * dt ^ 2 := by
      dsimp only [β]
      rw [abs_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (hl_pos r).le) (sq_nonneg _))]
      exact kss11_quad_factor_le (hl_pos r)
    have ha : 0 ≤ s a := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hk : 0 ≤ s k := inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc W a r k = s a * |β r| * s k := rfl
      _ ≤ s a * (2 * dt ^ 2) * s k := by gcongr
      _ = 2 * dt ^ 2 * s a * s k := by ring
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  have hp_inv_sq : (Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹ = pbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
  have hq_inv_sq : (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ = qbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
  have hsum_abs : ∀ a r k, |s a| * |β r| * |s k| = W a r k := fun a r k ↦ by
    dsimp only [W]
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    norm_diag_mul_mat_diag_mat_diag_le s β s (discWaveOpDiffFourier p q M) i k
  simp_rw [hsum_abs] at h1
  refine (h1.trans (sum_sum_discWaveOpDiffFourier_weighted_le M hp_cont hq_cont hp_bl hq_bl
    (W := W) (fun a r k ↦ by dsimp only [W, s]; positivity)
    (App := 2 * dt ^ 2 * pbar⁻¹ * (gridSize M : ℝ) ^ 2)
    (Apq := 2 * dt ^ 2 * pbar⁻¹ * Cw) (Aqp := 2 * dt ^ 2 * pbar⁻¹ * Cw)
    (Aqq := 2 * dt ^ 2 * qbar⁻¹)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun a r k m₁ _ m₂ _ _ _ ↦ by
      have ha := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M a)
      have hk := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M k)
      have hr := abs_waveFreq_le_gridSize M r
      calc W a r k * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) *
            (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)
          ≤ (2 * dt ^ 2 * s a * s k) * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) *
              (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 2 * dt ^ 2 * ((|(waveFreq M a : ℝ)| / Real.sqrt (l a)) *
              (|(waveFreq M k : ℝ)| / Real.sqrt (l k))) * |(waveFreq M r : ℝ)| ^ 2 := by
            dsimp only [s]; simp only [div_eq_mul_inv]; ring
        _ ≤ 2 * dt ^ 2 * ((Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹) *
              (gridSize M : ℝ) ^ 2 := by gcongr
        _ = 2 * dt ^ 2 * pbar⁻¹ * (gridSize M : ℝ) ^ 2 := by rw [hp_inv_sq])
    (fun a r k m₁ _ m₂ hm2 _ hφ2 ↦ by
      have ha := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M a)
      have hrk := abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos
        (abs_abs_waveFreq_sub_le_of_freqBand M hm2 hφ2)
      calc W a r k * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|)
          ≤ (2 * dt ^ 2 * s a * s k) * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 2 * dt ^ 2 * ((|(waveFreq M a : ℝ)| / Real.sqrt (l a)) *
              (|(waveFreq M r : ℝ)| * (Real.sqrt (l k))⁻¹)) := by
            dsimp only [s]; simp only [div_eq_mul_inv]; ring
        _ ≤ 2 * dt ^ 2 * ((Real.sqrt pbar)⁻¹ * ((Real.sqrt pbar)⁻¹ * Cw)) := by gcongr
        _ = 2 * dt ^ 2 * pbar⁻¹ * Cw := by
            rw [← mul_assoc ((Real.sqrt pbar)⁻¹), hp_inv_sq]; ring)
    (fun a r k m₁ hm1 m₂ _ hφ1 _ ↦ by
      have hk := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M k)
      have hwb : |(|(waveFreq M r : ℝ)| - |(waveFreq M a : ℝ)|)| ≤ (ωmax : ℝ) := by
        simpa [abs_sub_comm] using abs_abs_waveFreq_sub_le_of_freqBand M hm1 hφ1
      have hra := abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos hwb
      calc W a r k * (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)
          ≤ (2 * dt ^ 2 * s a * s k) * (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 2 * dt ^ 2 * ((|(waveFreq M r : ℝ)| * (Real.sqrt (l a))⁻¹) *
              (|(waveFreq M k : ℝ)| / Real.sqrt (l k))) := by
            dsimp only [s]; simp only [div_eq_mul_inv]; ring
        _ ≤ 2 * dt ^ 2 * (((Real.sqrt pbar)⁻¹ * Cw) * (Real.sqrt pbar)⁻¹) := by gcongr
        _ = 2 * dt ^ 2 * pbar⁻¹ * Cw := by
            rw [mul_comm ((Real.sqrt pbar)⁻¹ * Cw), ← mul_assoc ((Real.sqrt pbar)⁻¹), hp_inv_sq]
            ring)
    (fun a r k _ _ _ _ _ _ ↦ by
      have ha := inv_sqrt_kssNode_le hp_pos.le hq_pos (waveFreq M a)
      have hk := inv_sqrt_kssNode_le hp_pos.le hq_pos (waveFreq M k)
      calc W a r k ≤ 2 * dt ^ 2 * s a * s k := hW_le a r k
        _ ≤ 2 * dt ^ 2 * (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ := by dsimp only [s]; gcongr
        _ = 2 * dt ^ 2 * qbar⁻¹ := by rw [mul_assoc, hq_inv_sq]) i)).trans_eq (by ring)

/-- Uniform $\ell^\infty$ row-sum bound for $\hat{G}_{11}$ for bandlimited $p, q$. -/
theorem lem31 (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) :
    ∃ C₁₁p C₁₁q C₁₁p2 C₁₁pq C₁₁q2 : ℝ,
      0 ≤ C₁₁p ∧ 0 ≤ C₁₁q ∧ 0 ≤ C₁₁p2 ∧ 0 ≤ C₁₁pq ∧ 0 ≤ C₁₁q2 ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ) (i : Fin (gridSize M)),
        ∑ k : Fin (gridSize M), ‖gramFourier11 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
          1 + C₁₁p * fluctSupNorm p * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
            C₁₁q * fluctSupNorm q * dt ^ 2 +
            C₁₁p2 * (fluctSupNorm p) ^ 2 * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
            C₁₁pq * fluctSupNorm p * fluctSupNorm q * dt ^ 2 +
            C₁₁q2 * (fluctSupNorm q) ^ 2 * dt ^ 2 := by
  let pbar := meanCoeff p
  let qbar := meanCoeff q
  let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  refine ⟨6 * (ωmax : ℝ) * Cw, 6 * (ωmax : ℝ) * Cw,
    8 * (ωmax : ℝ) ^ 2 * pbar⁻¹, 16 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw,
    8 * (ωmax : ℝ) ^ 2 * qbar⁻¹, by positivity, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro M _ dt i
  let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let s : Fin (gridSize M) → ℝ := fun r ↦ (Real.sqrt (l r))⁻¹
  let d1 : Fin (gridSize M) → ℝ := fun r ↦ kssFun11 dt (l r)
  let m1 : Fin (gridSize M) → ℝ := fun r ↦ kssSlope (kssFun11 dt) (l r)
  let d2 : Fin (gridSize M) → ℝ := fun r ↦ kssFun21 dt (l r)
  let m2 : Fin (gridSize M) → ℝ := fun r ↦ kssSlope (kssFun21 dt) (l r)
  let α : Fin (gridSize M) → ℝ := fun r ↦ d1 r * l r * m1 r + d2 r * m2 r
  let β : Fin (gridSize M) → ℝ := fun r ↦ m1 r ^ 2 * l r + m2 r ^ 2
  let K := discWaveOpDiffFourier p q M
  have hexp : gramFourier11 p q pbar qbar M dt =
      (1 : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) +
      diagonal (fun r ↦ ((s r * α r : ℝ) : ℂ)) * K * diagonal (fun r ↦ (s r : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * K * diagonal (fun r ↦ ((α r * s r : ℝ) : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * K * diagonal (fun r ↦ (β r : ℂ)) * K *
        diagonal (fun r ↦ (s r : ℂ)) := by
    have hpre : gramFourier11 p q pbar qbar M dt =
        diagonal (fun r ↦ (s r : ℂ)) *
          ((diagonal (fun r ↦ (d1 r : ℂ)) + diagonal (fun r ↦ (m1 r : ℂ)) * K)ᴴ *
            diagonal (fun r ↦ (l r : ℂ)) *
            (diagonal (fun r ↦ (d1 r : ℂ)) + diagonal (fun r ↦ (m1 r : ℂ)) * K) +
           (diagonal (fun r ↦ (d2 r : ℂ)) + diagonal (fun r ↦ (m2 r : ℂ)) * K)ᴴ *
            (diagonal (fun r ↦ (d2 r : ℂ)) + diagonal (fun r ↦ (m2 r : ℂ)) * K)) *
          diagonal (fun r ↦ (s r : ℂ)) := by
      rw [gramFourier11_def, kssSubBlockFourier_def, kssSubBlockFourier_def,
        ← discWaveOpDiffFourier_def, constWaveDiag_def]
      dsimp only [s]; simp only [Complex.ofReal_inv]; rfl
    rw [hpre, gram_diag_expand s l d1 m1 d2 m2 (discWaveOpDiffFourier_isHermitian p q M)]
    have hdiag_id :
        diagonal (fun r ↦ ((s r ^ 2 * (d1 r ^ 2 * l r + d2 r ^ 2) : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one (n := Fin (gridSize M)) (α := ℂ)]
      congr 1; ext r; dsimp only [s, d1, d2]
      rw [kss11_diag_id (hl_pos r), inv_pow, Real.sq_sqrt (hl_pos r).le,
        inv_mul_cancel₀ (hl_pos r).ne', Complex.ofReal_one]
    rw [hdiag_id]
  have hW_off : ∀ r k m, m ∈ freqBand ωmax →
      (m - (waveFreq M r - waveFreq M k)) % (gridSize M : ℤ) = 0 →
      ∀ u v : Fin (gridSize M), (u = r ∧ v = k ∨ u = k ∧ v = r) →
      (Real.sqrt (l r))⁻¹ * |α u| * (Real.sqrt (l k))⁻¹ ≤ (3 / 2 : ℝ) * dt ^ 2 * Cw := by
    intro r k m hm hmod u v huv
    have hwb : |(|(waveFreq M u : ℝ)| - |(waveFreq M v : ℝ)|)| ≤ (ωmax : ℝ) := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact abs_abs_waveFreq_sub_le_of_freqBand M hm hmod
      · simpa [abs_sub_comm] using abs_abs_waveFreq_sub_le_of_freqBand M hm hmod
    have hrat := sqrt_kssNode_div_le hp_pos hq_pos hwb
    have hα : |α u| ≤ (3 / 2 : ℝ) * l u * dt ^ 2 := abs_kss11_offdiag_factor_le (hl_pos u)
    have hsu : 0 < Real.sqrt (l u) := Real.sqrt_pos.mpr (hl_pos u)
    have hsv : 0 < Real.sqrt (l v) := Real.sqrt_pos.mpr (hl_pos v)
    have hmul_eq : (Real.sqrt (l r))⁻¹ * (Real.sqrt (l k))⁻¹ =
        (Real.sqrt (l u))⁻¹ * (Real.sqrt (l v))⁻¹ := by
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact mul_comm _ _]
    have hlu_div : l u * (Real.sqrt (l u))⁻¹ = Real.sqrt (l u) := by
      rw [mul_inv_eq_iff_eq_mul₀ hsu.ne', Real.mul_self_sqrt (hl_pos u).le]
    rw [mul_assoc, mul_comm |α u|, ← mul_assoc, hmul_eq]
    calc (Real.sqrt (l u))⁻¹ * (Real.sqrt (l v))⁻¹ * |α u|
        ≤ (Real.sqrt (l u))⁻¹ * (Real.sqrt (l v))⁻¹ * ((3 / 2 : ℝ) * l u * dt ^ 2) := by gcongr
      _ = (3 / 2 : ℝ) * dt ^ 2 * ((l u * (Real.sqrt (l u))⁻¹) / Real.sqrt (l v)) := by
          rw [div_eq_mul_inv]; ring
      _ = (3 / 2 : ℝ) * dt ^ 2 * (Real.sqrt (l u) / Real.sqrt (l v)) := by rw [hlu_div]
      _ ≤ (3 / 2 : ℝ) * dt ^ 2 * Cw := by gcongr
  have hB := gram_offdiag_row_sum_le M hp_cont hq_cont hp_bl hq_bl
    (fun r ↦ s r * α r) s (C₀ := (3 / 2 : ℝ) * dt ^ 2 * Cw) (by positivity)
    (fun r k m hm hmod ↦ by
      dsimp only [s]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact hW_off r k m hm hmod r k (Or.inl ⟨rfl, rfl⟩)) i
  have hC := gram_offdiag_row_sum_le M hp_cont hq_cont hp_bl hq_bl
    s (fun r ↦ α r * s r) (C₀ := (3 / 2 : ℝ) * dt ^ 2 * Cw) (by positivity)
    (fun r k m hm hmod ↦ by
      dsimp only [s]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), ← mul_assoc]
      exact hW_off r k m hm hmod k r (Or.inr ⟨rfl, rfl⟩)) i
  have hD := gram11_quad_row_sum_le (ωmax := ωmax) M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    dt i
  exact (gram_row_sum_split _ _ _ _ i hexp hB hC hD).trans_eq (by ring)

private lemma gram22_quad_row_sum_le {ωmax : ℕ} (M : ℕ) [NeZero M]
    {p q : AddCircle (2 * π) → ℝ} (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) (dt : ℝ)
    (i : Fin (gridSize M)) :
    let pbar := meanCoeff p
    let qbar := meanCoeff q
    let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
    let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
    let β : Fin (gridSize M) → ℝ := fun r ↦
      (kssSlope (kssFun12 dt) (l r)) ^ 2 * l r + (kssSlope (kssFun22 dt) (l r)) ^ 2
    ∑ k : Fin (gridSize M), ‖(diagonal (fun _ : Fin (gridSize M) ↦ (1 : ℂ)) *
        discWaveOpDiffFourier p q M * diagonal (fun r ↦ (β r : ℂ)) *
        discWaveOpDiffFourier p q M * diagonal (fun _ : Fin (gridSize M) ↦ (1 : ℂ))) i k‖ ≤
      20 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * (fluctSupNorm p) ^ 2 * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
        40 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw * fluctSupNorm p * fluctSupNorm q * dt ^ 2 +
        20 * (ωmax : ℝ) ^ 2 * qbar⁻¹ * (fluctSupNorm q) ^ 2 * dt ^ 2 := by
  intro pbar qbar Cw l β
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let W : Fin (gridSize M) → Fin (gridSize M) → Fin (gridSize M) → ℝ := fun _ r _ ↦ |β r|
  have hW_le : ∀ a r k, W a r k ≤ 5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹ :=
    fun a r k ↦ by
      have hmid : |β r| ≤ 5 * dt ^ 2 / l r := by
        dsimp only [β]
        rw [abs_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (hl_pos r).le) (sq_nonneg _))]
        exact kss22_quad_factor_le (hl_pos r)
      calc W a r k ≤ 5 * dt ^ 2 / l r := hmid
        _ = 5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹ := by
          rw [div_eq_mul_inv, mul_assoc, mul_assoc, ← mul_inv, Real.mul_self_sqrt (hl_pos r).le]
          ring
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  have hp_inv_sq : (Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹ = pbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
  have hq_inv_sq : (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ = qbar⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hq_pos.le]
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
    norm_diag_mul_mat_diag_mat_diag_le (fun _ ↦ 1) β (fun _ ↦ 1)
      (discWaveOpDiffFourier p q M) i k
  simp only [abs_one, one_mul, mul_one] at h1
  refine (h1.trans (sum_sum_discWaveOpDiffFourier_weighted_le M hp_cont hq_cont hp_bl hq_bl
    (W := W) (fun _ r _ ↦ abs_nonneg _)
    (App := 5 * dt ^ 2 * pbar⁻¹ * (gridSize M : ℝ) ^ 2)
    (Apq := 5 * dt ^ 2 * pbar⁻¹ * Cw) (Aqp := 5 * dt ^ 2 * pbar⁻¹ * Cw)
    (Aqq := 5 * dt ^ 2 * qbar⁻¹)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (fun a r k m₁ _ m₂ _ _ _ ↦ by
      have hr := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M r)
      have ha_le := abs_waveFreq_le_gridSize M a
      have hk_le := abs_waveFreq_le_gridSize M k
      calc W a r k * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) *
            (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)
          ≤ (5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹) *
              (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) *
              (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 5 * dt ^ 2 * ((|(waveFreq M r : ℝ)| / Real.sqrt (l r)) *
              (|(waveFreq M r : ℝ)| / Real.sqrt (l r))) *
              (|(waveFreq M a : ℝ)| * |(waveFreq M k : ℝ)|) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ 5 * dt ^ 2 * ((Real.sqrt pbar)⁻¹ * (Real.sqrt pbar)⁻¹) *
              ((gridSize M : ℝ) * (gridSize M : ℝ)) := by gcongr
        _ = 5 * dt ^ 2 * pbar⁻¹ * (gridSize M : ℝ) ^ 2 := by rw [hp_inv_sq, ← sq])
    (fun a r k m₁ hm1 _ _ hφ1 _ ↦ by
      have hr := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M r)
      have har := abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos
        (abs_abs_waveFreq_sub_le_of_freqBand M hm1 hφ1)
      calc W a r k * (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|)
          ≤ (5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹) *
              (|(waveFreq M a : ℝ)| * |(waveFreq M r : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 5 * dt ^ 2 * ((|(waveFreq M a : ℝ)| * (Real.sqrt (l r))⁻¹) *
              (|(waveFreq M r : ℝ)| / Real.sqrt (l r))) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ 5 * dt ^ 2 * (((Real.sqrt pbar)⁻¹ * Cw) * (Real.sqrt pbar)⁻¹) := by gcongr
        _ = 5 * dt ^ 2 * pbar⁻¹ * Cw := by
            rw [mul_comm ((Real.sqrt pbar)⁻¹ * Cw), ← mul_assoc ((Real.sqrt pbar)⁻¹), hp_inv_sq]
            ring)
    (fun a r k _ _ m₂ hm2 _ hφ2 ↦ by
      have hr := abs_mul_inv_sqrt_kssNode_le hp_pos hq_pos (waveFreq M r)
      have hwb : |(|(waveFreq M k : ℝ)| - |(waveFreq M r : ℝ)|)| ≤ (ωmax : ℝ) := by
        simpa [abs_sub_comm] using abs_abs_waveFreq_sub_le_of_freqBand M hm2 hφ2
      have hkr := abs_waveFreq_mul_inv_sqrt_of_abs_sub hp_pos hq_pos hwb
      calc W a r k * (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|)
          ≤ (5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹) *
              (|(waveFreq M r : ℝ)| * |(waveFreq M k : ℝ)|) := by
            gcongr; exact hW_le a r k
        _ = 5 * dt ^ 2 * ((|(waveFreq M r : ℝ)| / Real.sqrt (l r)) *
              (|(waveFreq M k : ℝ)| * (Real.sqrt (l r))⁻¹)) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ 5 * dt ^ 2 * ((Real.sqrt pbar)⁻¹ * ((Real.sqrt pbar)⁻¹ * Cw)) := by gcongr
        _ = 5 * dt ^ 2 * pbar⁻¹ * Cw := by
            rw [← mul_assoc ((Real.sqrt pbar)⁻¹), hp_inv_sq]; ring)
    (fun a r k _ _ _ _ _ _ ↦ by
      have hr := inv_sqrt_kssNode_le hp_pos.le hq_pos (waveFreq M r)
      calc W a r k ≤ 5 * dt ^ 2 * (Real.sqrt (l r))⁻¹ * (Real.sqrt (l r))⁻¹ := hW_le a r k
        _ ≤ 5 * dt ^ 2 * (Real.sqrt qbar)⁻¹ * (Real.sqrt qbar)⁻¹ := by gcongr
        _ = 5 * dt ^ 2 * qbar⁻¹ := by rw [mul_assoc, hq_inv_sq]) i)).trans_eq (by ring)

/-- Uniform $\ell^\infty$ row-sum bound for $\hat{G}_{22}$ for bandlimited $p, q$. -/
theorem gramFourier22_row_sum_le (ωmax : ℕ) {p q : AddCircle (2 * π) → ℝ}
    (hp_cont : Continuous p) (hq_cont : Continuous q)
    (hp_pos : 0 < meanCoeff p) (hq_pos : 0 < meanCoeff q)
    (hp_bl : IsBandLimited ωmax p) (hq_bl : IsBandLimited ωmax q) :
    ∃ C₂₂p C₂₂q C₂₂p2 C₂₂pq C₂₂q2 : ℝ,
      0 ≤ C₂₂p ∧ 0 ≤ C₂₂q ∧ 0 ≤ C₂₂p2 ∧ 0 ≤ C₂₂pq ∧ 0 ≤ C₂₂q2 ∧
      ∀ (M : ℕ) [NeZero M] (dt : ℝ) (i : Fin (gridSize M)),
        ∑ k : Fin (gridSize M), ‖gramFourier22 p q (meanCoeff p) (meanCoeff q) M dt i k‖ ≤
          1 + C₂₂p * fluctSupNorm p * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
            C₂₂q * fluctSupNorm q * dt ^ 2 +
            C₂₂p2 * (fluctSupNorm p) ^ 2 * dt ^ 2 * (gridSize M : ℝ) ^ 2 +
            C₂₂pq * fluctSupNorm p * fluctSupNorm q * dt ^ 2 +
            C₂₂q2 * (fluctSupNorm q) ^ 2 * dt ^ 2 := by
  let pbar := meanCoeff p
  let qbar := meanCoeff q
  let Cw : ℝ := 1 + (Real.sqrt pbar * (ωmax : ℝ) + Real.sqrt qbar) / Real.sqrt qbar
  have hCw_nn : 0 ≤ Cw := by dsimp only [Cw]; positivity
  refine ⟨10 * (ωmax : ℝ), 10 * (ωmax : ℝ),
    20 * (ωmax : ℝ) ^ 2 * pbar⁻¹, 40 * (ωmax : ℝ) ^ 2 * pbar⁻¹ * Cw,
    20 * (ωmax : ℝ) ^ 2 * qbar⁻¹, by positivity, by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro M _ dt i
  let l : Fin (gridSize M) → ℝ := fun r ↦ kssNode pbar qbar (waveFreq M r)
  have hl_pos : ∀ r, 0 < l r := fun r ↦ kssNode_pos hp_pos.le hq_pos _
  let s : Fin (gridSize M) → ℝ := fun _ ↦ 1
  let d1 : Fin (gridSize M) → ℝ := fun r ↦ kssFun12 dt (l r)
  let m1 : Fin (gridSize M) → ℝ := fun r ↦ kssSlope (kssFun12 dt) (l r)
  let d2 : Fin (gridSize M) → ℝ := fun r ↦ kssFun22 dt (l r)
  let m2 : Fin (gridSize M) → ℝ := fun r ↦ kssSlope (kssFun22 dt) (l r)
  let α : Fin (gridSize M) → ℝ := fun r ↦ d1 r * l r * m1 r + d2 r * m2 r
  let β : Fin (gridSize M) → ℝ := fun r ↦ m1 r ^ 2 * l r + m2 r ^ 2
  let K := discWaveOpDiffFourier p q M
  have hexp : gramFourier22 p q pbar qbar M dt =
      (1 : Matrix (Fin (gridSize M)) (Fin (gridSize M)) ℂ) +
      diagonal (fun r ↦ ((s r * α r : ℝ) : ℂ)) * K * diagonal (fun r ↦ (s r : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * K * diagonal (fun r ↦ ((α r * s r : ℝ) : ℂ)) +
      diagonal (fun r ↦ (s r : ℂ)) * K * diagonal (fun r ↦ (β r : ℂ)) * K *
        diagonal (fun r ↦ (s r : ℂ)) := by
    have hdiag1 : diagonal (fun r : Fin (gridSize M) ↦ (s r : ℂ)) = 1 := by
      dsimp only [s]; simp only [Complex.ofReal_one]; exact Matrix.diagonal_one
    have hpre : gramFourier22 p q pbar qbar M dt =
        diagonal (fun r ↦ (s r : ℂ)) *
          ((diagonal (fun r ↦ (d1 r : ℂ)) + diagonal (fun r ↦ (m1 r : ℂ)) * K)ᴴ *
            diagonal (fun r ↦ (l r : ℂ)) *
            (diagonal (fun r ↦ (d1 r : ℂ)) + diagonal (fun r ↦ (m1 r : ℂ)) * K) +
           (diagonal (fun r ↦ (d2 r : ℂ)) + diagonal (fun r ↦ (m2 r : ℂ)) * K)ᴴ *
            (diagonal (fun r ↦ (d2 r : ℂ)) + diagonal (fun r ↦ (m2 r : ℂ)) * K)) *
          diagonal (fun r ↦ (s r : ℂ)) := by
      rw [hdiag1, Matrix.one_mul, Matrix.mul_one, gramFourier22_def, kssSubBlockFourier_def,
        kssSubBlockFourier_def, ← discWaveOpDiffFourier_def, constWaveDiag_def]
    rw [hpre, gram_diag_expand s l d1 m1 d2 m2 (discWaveOpDiffFourier_isHermitian p q M)]
    have hdiag_id :
        diagonal (fun r ↦ ((s r ^ 2 * (d1 r ^ 2 * l r + d2 r ^ 2) : ℝ) : ℂ)) = 1 := by
      rw [← Matrix.diagonal_one (n := Fin (gridSize M)) (α := ℂ)]
      congr 1; ext r; dsimp only [s, d1, d2]
      rw [one_pow, one_mul, kss22_diag_id (hl_pos r), Complex.ofReal_one]
    rw [hdiag_id]
  have hB := gram_offdiag_row_sum_le M hp_cont hq_cont hp_bl hq_bl
    (fun r ↦ s r * α r) s (C₀ := (5 / 2 : ℝ) * dt ^ 2) (by positivity)
    (fun r _ _ _ _ ↦ by
      dsimp only [s, α, d1, m1, d2, m2]
      simpa using abs_kss22_offdiag_factor_le (hl_pos r)) i
  have hC := gram_offdiag_row_sum_le M hp_cont hq_cont hp_bl hq_bl
    s (fun r ↦ α r * s r) (C₀ := (5 / 2 : ℝ) * dt ^ 2) (by positivity)
    (fun _ k _ _ _ ↦ by
      dsimp only [s, α, d1, m1, d2, m2]
      simpa using abs_kss22_offdiag_factor_le (hl_pos k)) i
  have hD := gram22_quad_row_sum_le (ωmax := ωmax) M hp_cont hq_cont hp_pos hq_pos hp_bl hq_bl
    dt i
  exact (gram_row_sum_split _ _ _ _ i hexp hB hC hD).trans_eq (by ring)

end Gram11And22Bounds

end Papers.arxiv_2301_08316
