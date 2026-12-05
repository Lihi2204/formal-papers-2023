module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092 (v1),
   https://arxiv.org/abs/2302.12092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2302_12092.Operators
/-!
# Linearized Inverse Operator `L_{ω, α}^{-1}` and Frequency-Band Estimates
Construction, left/right inverse identities, global and high-mode Sobolev bounds, Diophantine
small-frequency inverse estimates `Q(n, k)`/`R(n, k)`, joint `(ω, α)` operator-norm continuity,
and parameter derivative `∂_α L_{ω, α}^{-1}` for the linearized damped wave operator on `WaveV`
(`revision_2023.tex`).
## Main declarations
* **Fourier inverse symbol & operator**: `Papers.arxiv_2302_12092.denomReal`,
  `Papers.arxiv_2302_12092.linWaveSymbol_ne_zero`, `Papers.arxiv_2302_12092.invSymbol`,
  `Papers.arxiv_2302_12092.invGlobalBound`, `Papers.arxiv_2302_12092.linWaveInv`,
  `Papers.arxiv_2302_12092.linWaveInv_coeff`,
  `Papers.arxiv_2302_12092.norm_linWaveInv_le`,
  `Papers.arxiv_2302_12092.linWaveOpV_linWaveInv`,
  `Papers.arxiv_2302_12092.linWaveInv_linWaveOpV`,
  `Papers.arxiv_2302_12092.linWaveInvPred`,
  `Papers.arxiv_2302_12092.linWaveInvPred_coeff`,
  `Papers.arxiv_2302_12092.norm_linWaveInvPred_le`,
  `Papers.arxiv_2302_12092.linWaveOpV_linWaveInvPred`.
* **High-mode and global `ρ`-dependent bounds**:
  `Papers.arxiv_2302_12092.thetaNorm_le_one`, `Papers.arxiv_2302_12092.invlemma_global`,
  `Papers.arxiv_2302_12092.invlemma_high`.
* **Small-`k` Diophantine bounds (`Q`, `R`, and `Π_{k ≤ K}`)**:
  `Papers.arxiv_2302_12092.invQ`, `Papers.arxiv_2302_12092.invR`,
  `Papers.arxiv_2302_12092.qrBound_small_k`, `Papers.arxiv_2302_12092.small_inv_lemma`,
  `Papers.arxiv_2302_12092.small_inv_dAlpha_lemma`.
* **Parameter regularity and `α`-derivative**:
  `Papers.arxiv_2302_12092.invDAlphaSymbol`,
  `Papers.arxiv_2302_12092.invDAlphaGlobalBound`,
  `Papers.arxiv_2302_12092.linWaveInvDAlpha`,
  `Papers.arxiv_2302_12092.linWaveInvDAlphaPred`,
  `Papers.arxiv_2302_12092.norm_linWaveInvDAlpha_le`,
  `Papers.arxiv_2302_12092.norm_linWaveInvDAlpha_assumption`,
  `Papers.arxiv_2302_12092.continuousOn_linWaveInv`,
  `Papers.arxiv_2302_12092.continuousOn_linWaveInvPred`,
  `Papers.arxiv_2302_12092.hasDerivAt_linWaveInv`,
  `Papers.arxiv_2302_12092.hasDerivAt_linWaveInvPred`.
* **Witnesses**: `Papers.arxiv_2302_12092.linWaveInv_sinSinMode_two_one_ne_zero`,
  `Papers.arxiv_2302_12092.linWaveInvDAlpha_sinSinMode_two_one_ne_zero`.
## Source correspondence
* Section 3 (, , ,
  `\eqref{invlemmaeq2}`–`\eqref{invlemmaeq4}`): `Papers.arxiv_2302_12092.linWaveInv`,
  `Papers.arxiv_2302_12092.invlemma_global`, `Papers.arxiv_2302_12092.invlemma_high`.
* Section 4.1 (`\eqref{rational_exp}`, , ,
  ): `Papers.arxiv_2302_12092.invQ`,
  `Papers.arxiv_2302_12092.invR`, `Papers.arxiv_2302_12092.qrBound_small_k`,
  `Papers.arxiv_2302_12092.small_inv_lemma`, `Papers.arxiv_2302_12092.linWaveInvDAlpha`,
  `Papers.arxiv_2302_12092.norm_linWaveInvDAlpha_assumption`,
  `Papers.arxiv_2302_12092.small_inv_dAlpha_lemma`,
  `Papers.arxiv_2302_12092.continuousOn_linWaveInv`,
  `Papers.arxiv_2302_12092.hasDerivAt_linWaveInv`.
## Formalization notes
* `invlemma_global` (`\eqref{invlemmaeq3}`) and `invlemma_high` (`\eqref{invlemmaeq4}`) prove the
  exact `ρ^{-2p}` and `K^{-2} ρ^{-2p} + 2` estimates without using the redundant `Irrational m`
  assumption (which enters only in `qrBound_small_k` / `small_inv_lemma`), and `invlemma_global`
  holds uniformly on `(0, 1]` using the sharp normalized lower bound `thetaNorm p ≤ 1`.
* In  (line 680), `k^2 * ω^2 n^2 k^4 / ‖ϑ‖^4 ≤ D(p, m) R(n, k)^2`
  fails as `|n| → ∞`; `small_inv_dAlpha_lemma` establishes the sharp bound via
  `ω^2 K^4 (Q(n, k) + 2 R(n, k)) Q(n, k)` (see `Papers/arxiv_2302_12092/README.md`).
-/
@[expose] public section
noncomputable section
open Filter MeasureTheory Set Topology
open scoped Real
namespace Papers.arxiv_2302_12092

/-! ### 1. Linearized Inverse Symbol, Global Inverse Operator, and Inverse Identities -/
section InverseOperator
/-- Real part `k² + m - ω² n²` of `linWaveSymbol m ω α μ`. -/
def denomReal (m ω : ℝ) (μ : Fin 2 → ℤ) : ℝ :=
  (μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2

theorem denomReal_def (m ω : ℝ) (μ : Fin 2 → ℤ) :
    denomReal m ω μ = (μ 1 : ℝ) ^ 2 + m - ω ^ 2 * (μ 0 : ℝ) ^ 2 := rfl

@[simp] theorem denomReal_neg (m ω : ℝ) (μ : Fin 2 → ℤ) :
    denomReal m ω (-μ) = denomReal m ω μ := by
  simp [denomReal_def]

@[simp] theorem denomReal_neg_snd (m ω : ℝ) (n k : ℤ) :
    denomReal m ω ![n, -k] = denomReal m ω ![n, k] := by
  simp [denomReal_def]

private lemma normSq_linWaveSymbol_eq (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    ‖linWaveSymbol m ω α μ‖ ^ 2 =
      denomReal m ω μ ^ 2 + (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
  simpa [denomReal_def] using normSq_linWaveSymbol m ω α μ

private lemma one_le_sq_of_ne_zero (k : ℤ) (hk : k ≠ 0) : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
  simpa [sq_abs] using sq_le_sq' (by linarith) h2

private lemma norm_linWaveSymbol_sq_pos {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) : 0 < ‖linWaveSymbol m ω α μ‖ ^ 2 := by
  rw [normSq_linWaveSymbol_eq]
  have hk1 : (1 : ℝ) ≤ (μ 1 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 1) hk
  by_cases hn : μ 0 = 0
  · rw [denomReal_def, hn]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, add_zero]
    exact sq_pos_of_pos (by linarith)
  · have hn1 : (1 : ℝ) ≤ (μ 0 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 0) hn
    have hpos : 0 < (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
      have : (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 =
          ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * ((μ 1 : ℝ) ^ 2) ^ 2 := by ring
      rw [this]; positivity
    linarith [sq_nonneg (denomReal m ω μ)]

/-- Non-vanishing of `linWaveSymbol m ω α μ` whenever `m, ω, α > 0` and `μ 1 ≠ 0`. -/
theorem linWaveSymbol_ne_zero {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) : linWaveSymbol m ω α μ ≠ 0 := by
  have h := norm_linWaveSymbol_sq_pos hm hω hα hk
  intro hz
  rw [hz, norm_zero, zero_pow two_ne_zero] at h
  exact lt_irrefl 0 h

/-- Fourier multiplier symbol `(ϑ(n, k, m, ω, α))⁻¹` on active `WaveV` modes
(`¬ isKernelMode μ ∧ μ 1 ≠ 0`), vanishing elsewhere. -/
def invSymbol (m ω α : ℝ) (μ : Fin 2 → ℤ) : ℂ :=
  if isKernelMode μ ∨ μ 1 = 0 then 0 else (linWaveSymbol m ω α μ)⁻¹

theorem invSymbol_def (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    invSymbol m ω α μ = if isKernelMode μ ∨ μ 1 = 0 then 0 else (linWaveSymbol m ω α μ)⁻¹ := rfl

@[simp] theorem invSymbol_neg (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    starRingEnd ℂ (invSymbol m ω α (-μ)) = invSymbol m ω α μ := by
  rw [invSymbol_def, invSymbol_def]
  have heq : (isKernelMode (-μ) ∨ (-μ) 1 = 0) ↔ (isKernelMode μ ∨ μ 1 = 0) := by
    simp [isKernelMode_neg]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · rw [map_inv₀, linWaveSymbol_neg]

@[simp] theorem invSymbol_neg_snd (m ω α : ℝ) (n k : ℤ) :
    invSymbol m ω α ![n, -k] = invSymbol m ω α ![n, k] := by
  rw [invSymbol_def, invSymbol_def]
  have heq : (isKernelMode ![n, -k] ∨ (![n, -k] : Fin 2 → ℤ) 1 = 0) ↔
      (isKernelMode ![n, k] ∨ (![n, k] : Fin 2 → ℤ) 1 = 0) := by
    simp [isKernelMode_neg_snd]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · rw [linWaveSymbol_neg_snd]

private lemma fst_sq_div_normSq_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) {K : ℝ} (hK : 0 < K) (hμk : K ≤ |(μ 1 : ℝ)|) :
    (μ 0 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤ 1 / (ω ^ 2 * α ^ 2 * K ^ 4) := by
  have hden := norm_linWaveSymbol_sq_pos hm hω hα hk
  by_cases hn : μ 0 = 0
  · rw [hn]; simp only [Int.cast_zero, zero_pow two_ne_zero, zero_div]; positivity
  · have hn1 : 0 < (μ 0 : ℝ) ^ 2 := by positivity
    have hk4 : K ^ 4 ≤ ((μ 1 : ℝ) ^ 2) ^ 2 := by
      have hsq : K ^ 2 ≤ (μ 1 : ℝ) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith) hμk
      rw [show K ^ 4 = (K ^ 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (sq_nonneg _) hsq 2
    have hlow : ω ^ 2 * α ^ 2 * K ^ 4 * (μ 0 : ℝ) ^ 2 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
      rw [normSq_linWaveSymbol_eq]
      have htim : (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 =
          ω ^ 2 * α ^ 2 * ((μ 1 : ℝ) ^ 2) ^ 2 * (μ 0 : ℝ) ^ 2 := by ring
      rw [htim]
      calc ω ^ 2 * α ^ 2 * K ^ 4 * (μ 0 : ℝ) ^ 2
          ≤ ω ^ 2 * α ^ 2 * ((μ 1 : ℝ) ^ 2) ^ 2 * (μ 0 : ℝ) ^ 2 := by gcongr
        _ ≤ denomReal m ω μ ^ 2 + ω ^ 2 * α ^ 2 * ((μ 1 : ℝ) ^ 2) ^ 2 * (μ 0 : ℝ) ^ 2 :=
            le_add_of_nonneg_left (sq_nonneg _)
    rw [div_le_div_iff₀ hden (by positivity), one_mul]
    linarith

private lemma snd_sq_div_normSq_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) {K : ℝ} (hK : 0 < K) (hμk : K ≤ |(μ 1 : ℝ)|) :
    (μ 1 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤ max 4 (2 / (α ^ 2 * K ^ 4)) := by
  have hk1 : (1 : ℝ) ≤ (μ 1 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 1) hk
  have hden := norm_linWaveSymbol_sq_pos hm hω hα hk
  by_cases hcase : (μ 1 : ℝ) ^ 4 ≤ 4 * denomReal m ω μ ^ 2
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_iff₀ hden]
    have hd : denomReal m ω μ ^ 2 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
      rw [normSq_linWaveSymbol_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
    calc (μ 1 : ℝ) ^ 2 = 1 * (μ 1 : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ (μ 1 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 2 := by gcongr
      _ = (μ 1 : ℝ) ^ 4 := by ring
      _ ≤ 4 * denomReal m ω μ ^ 2 := hcase
      _ ≤ 4 * ‖linWaveSymbol m ω α μ‖ ^ 2 := by gcongr
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hcase
    have hsqrt : 2 * |denomReal m ω μ| < (μ 1 : ℝ) ^ 2 := by
      have hsq : (2 * |denomReal m ω μ|) ^ 2 < ((μ 1 : ℝ) ^ 2) ^ 2 := by
        calc (2 * |denomReal m ω μ|) ^ 2 = 4 * denomReal m ω μ ^ 2 := by rw [mul_pow, sq_abs]; ring
          _ < (μ 1 : ℝ) ^ 4 := hcase
          _ = ((μ 1 : ℝ) ^ 2) ^ 2 := by ring
      nlinarith [sq_abs (denomReal m ω μ), abs_nonneg (denomReal m ω μ)]
    have hre : 2 * denomReal m ω μ < (μ 1 : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans_lt hsqrt
    rw [denomReal_def] at hre
    have hk_lt : (μ 1 : ℝ) ^ 2 < 2 * ω ^ 2 * (μ 0 : ℝ) ^ 2 := by linarith
    have hfst := fst_sq_div_normSq_le hm hω hα hk hK hμk
    calc (μ 1 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2
        ≤ (2 * ω ^ 2 * (μ 0 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 := by gcongr
      _ = 2 * ω ^ 2 * ((μ 0 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2) := by ring
      _ ≤ 2 * ω ^ 2 * (1 / (ω ^ 2 * α ^ 2 * K ^ 4)) := by gcongr
      _ = 2 / (α ^ 2 * K ^ 4) := by field_simp [hω.ne']

private lemma normWeight_step_of_sq_le_pt {φ : (Fin 2 → ℤ) → ℂ} {s C : ℝ} (hC : 0 ≤ C)
    (μ : Fin 2 → ℤ) (hsq : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖φ μ‖ ^ 2 ≤ C ^ 2) :
    PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖φ μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ := by
  have h1 : 0 < 1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2 := by positivity
  have hrt : Real.sqrt (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖φ μ‖ ≤ C := by
    refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hC
      two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt h1.le]
    exact hsq
  calc PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖φ μ‖
      = (2 * Real.pi * (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ (s / 2)) *
          (Real.sqrt (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖φ μ‖) := by
        simp only [normWeight_box2PiLen]
        rw [show (s + 1) / 2 = s / 2 + (1 : ℝ) / 2 by ring, Real.rpow_add h1, Real.sqrt_eq_rpow]
        ring
    _ ≤ (2 * Real.pi * (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) ^ (s / 2)) * C := by
        gcongr
    _ = C * PeriodicBox.normWeight box2PiLen s μ := by
        simp only [normWeight_box2PiLen]; ring

/-- Pointwise Sobolev weight-step estimate for `invSymbol m ω α μ`. -/
theorem normWeight_step_invSymbol_pt {m ω α s C : ℝ} (hC : 0 ≤ C) (μ : Fin 2 → ℤ)
    (hsq : ¬ isKernelMode μ → μ 1 ≠ 0 →
      (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤ C ^ 2)
    (hker : ¬ isKernelMode μ) :
    PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖invSymbol m ω α μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ := by
  refine normWeight_step_of_sq_le_pt hC μ ?_
  rw [invSymbol_def]
  split_ifs with h0
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact sq_nonneg C
  · push Not at h0
    rw [norm_inv, inv_pow, ← div_eq_mul_inv]
    exact hsq hker h0.2

/-- Weighted inverse-square bound `(1 + n² + k²) / ‖linWaveSymbol m ω α μ‖²` for `K ≤ |k|`. -/
theorem one_add_sq_div_normSq_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) {K : ℝ} (hK : 0 < K) (hμk : K ≤ |(μ 1 : ℝ)|) :
    (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤
      1 / (ω ^ 2 * α ^ 2 * K ^ 4) + 2 * max 4 (2 / (α ^ 2 * K ^ 4)) := by
  have hk1 : 1 ≤ |μ 1| := Int.one_le_abs hk
  have hwt := one_add_sq_le_sq_add_two_mul_sq (μ 0) hk1
  have hden := norm_linWaveSymbol_sq_pos hm hω hα hk
  calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2
      ≤ ((μ 0 : ℝ) ^ 2 + 2 * (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 := by gcongr
    _ = (μ 0 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2 +
          2 * ((μ 1 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ^ 2) := by ring
    _ ≤ 1 / (ω ^ 2 * α ^ 2 * K ^ 4) + 2 * max 4 (2 / (α ^ 2 * K ^ 4)) :=
        add_le_add (fst_sq_div_normSq_le hm hω hα hk hK hμk)
          (mul_le_mul_of_nonneg_left (snd_sq_div_normSq_le hm hω hα hk hK hμk) zero_le_two)

/-- Explicit global operator-norm bound `√(1/(ω² α²) + 2 max(4, 2/α²))` for
`linWaveInv m ω α s`. -/
def invGlobalBound (ω α : ℝ) : ℝ :=
  Real.sqrt (1 / (ω ^ 2 * α ^ 2) + 2 * max 4 (2 / α ^ 2))

theorem invGlobalBound_def (ω α : ℝ) :
    invGlobalBound ω α = Real.sqrt (1 / (ω ^ 2 * α ^ 2) + 2 * max 4 (2 / α ^ 2)) := rfl

theorem invGlobalBound_nonneg (ω α : ℝ) : 0 ≤ invGlobalBound ω α := Real.sqrt_nonneg _

private lemma invGlobalBound_antitone {ω₀ ω α₀ α : ℝ} (hω₀ : 0 < ω₀) (hα₀ : 0 < α₀)
    (hω : ω₀ ≤ ω) (hα : α₀ ≤ α) : invGlobalBound ω α ≤ invGlobalBound ω₀ α₀ := by
  rw [invGlobalBound_def, invGlobalBound_def]
  refine Real.sqrt_le_sqrt ?_
  have hωα : ω₀ ^ 2 * α₀ ^ 2 ≤ ω ^ 2 * α ^ 2 := by gcongr
  have hα2 : α₀ ^ 2 ≤ α ^ 2 := by gcongr
  have h1 : 1 / (ω ^ 2 * α ^ 2) ≤ 1 / (ω₀ ^ 2 * α₀ ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hωα
  have h2 : 2 / α ^ 2 ≤ 2 / α₀ ^ 2 := div_le_div_of_nonneg_left zero_le_two (by positivity) hα2
  have hmx : max 4 (2 / α ^ 2) ≤ max 4 (2 / α₀ ^ 2) :=
    max_le (le_max_left _ _) (h2.trans (le_max_right _ _))
  linarith

/-- Regularizing inverse operator `L_{ω, α}^{-1} : WaveV s →L[ℝ] WaveV (s + 1)` defined on
positive `(m, ω, α)`. -/
def linWaveInv (m ω α s : ℝ) : WaveV s →L[ℝ] WaveV (s + 1) :=
  if h : 0 < m ∧ 0 < ω ∧ 0 < α then
    waveVMultiplier (invSymbol m ω α) s (s + 1) (invGlobalBound ω α)
      (invGlobalBound_nonneg ω α) (invSymbol_neg m ω α) (invSymbol_neg_snd m ω α)
      fun μ hker ↦ normWeight_step_invSymbol_pt (invGlobalBound_nonneg ω α) μ (fun _ hk ↦ by
        rw [invGlobalBound_def, Real.sq_sqrt (by positivity)]
        have hk1 : (1 : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        simpa using one_add_sq_div_normSq_le h.1 h.2.1 h.2.2 hk zero_lt_one hk1) hker
  else 0

@[simp] theorem linWaveInv_coeff {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV s) (μ : Fin 2 → ℤ) :
    (linWaveInv m ω α s v).1.coeff μ = invSymbol m ω α μ * v.1.coeff μ := by
  rw [linWaveInv, dite_eq_left ⟨hm, hω, hα⟩]; rfl

private lemma coeff_eq_zero_of_snd_zero {s : ℝ} (v : WaveV s) {μ : Fin 2 → ℤ} (h1 : μ 1 = 0) :
    v.1.coeff μ = 0 := by
  have hm : μ = ![μ 0, 0] := by ext i; fin_cases i <;> [rfl; exact h1]
  rw [hm]
  exact isOddInX_coeff_zero v.2.2.1 (μ 0)

private lemma weighted_linWaveInv_le {m ω α s C : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (hC : 0 ≤ C) (v : WaveV s)
    (hbd : ∀ μ, ¬ isKernelMode μ → μ 1 ≠ 0 →
      PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖invSymbol m ω α μ * v.1.coeff μ‖ ≤
        C * (PeriodicBox.normWeight box2PiLen s μ * ‖v.1.coeff μ‖)) :
    ‖linWaveInv m ω α s v‖ ≤ C * ‖v‖ := by
  refine norm_le_of_weighted_bound hC v.1 (linWaveInv m ω α s v).1 fun μ ↦ ?_
  by_cases hker : isKernelMode μ
  · simp [v.2.2.2 μ hker, (linWaveInv m ω α s v).2.2.2 μ hker]
  · by_cases hk : μ 1 = 0
    · simp [coeff_eq_zero_of_snd_zero v hk, coeff_eq_zero_of_snd_zero (linWaveInv m ω α s v) hk]
    · rw [linWaveInv_coeff hm hω hα]
      exact hbd μ hker hk

/-- Global operator-norm bound `‖linWaveInv m ω α s v‖ ≤ invGlobalBound ω α * ‖v‖`. -/
theorem norm_linWaveInv_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV s) : ‖linWaveInv m ω α s v‖ ≤ invGlobalBound ω α * ‖v‖ := by
  refine weighted_linWaveInv_le hm hω hα (invGlobalBound_nonneg ω α) v fun μ hker _ ↦ ?_
  have hb := normWeight_step_invSymbol_pt (s := s) (invGlobalBound_nonneg ω α) μ (fun _ hk' ↦ by
    rw [invGlobalBound_def, Real.sq_sqrt (by positivity)]
    have hk1 : (1 : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
    simpa using one_add_sq_div_normSq_le hm hω hα hk' zero_lt_one hk1) hker
  rw [norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

/-- Right inverse property `L_{ω, α}(L_{ω, α}^{-1} v) = ι v` on `WaveV`. -/
theorem linWaveOpV_linWaveInv {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV s) :
    linWaveOpV m ω α (s + 1) (linWaveInv m ω α s v) =
      waveVInclusion (by linarith : (s + 1) - 3 ≤ s) v := by
  ext μ
  rw [linWaveOpV_coeff, linWaveInv_coeff hm hω hα, waveVInclusion_coeff, invSymbol_def]
  split_ifs with h0
  · rcases h0 with hker | hk0
    · simp [v.2.2.2 μ hker]
    · simp [coeff_eq_zero_of_snd_zero v hk0]
  · push Not at h0
    rw [← mul_assoc, mul_inv_cancel₀ (linWaveSymbol_ne_zero hm hω hα h0.2), one_mul]

/-- Left inverse property `L_{ω, α}^{-1}(L_{ω, α} v) = ι v` on `WaveV`. -/
theorem linWaveInv_linWaveOpV {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV s) :
    linWaveInv m ω α (s - 3) (linWaveOpV m ω α s v) =
      waveVInclusion (by linarith : (s - 3) + 1 ≤ s) v := by
  ext μ
  rw [linWaveInv_coeff hm hω hα, linWaveOpV_coeff, waveVInclusion_coeff, invSymbol_def]
  split_ifs with h0
  · rcases h0 with hker | hk0
    · simp [v.2.2.2 μ hker]
    · simp [coeff_eq_zero_of_snd_zero v hk0]
  · push Not at h0
    rw [← mul_assoc, inv_mul_cancel₀ (linWaveSymbol_ne_zero hm hω hα h0.2), one_mul]

@[simp] theorem projSpatialLe_linWaveInv {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialLe K (s + 1) (linWaveInv m ω α s v) =
      linWaveInv m ω α s (projSpatialLe K s v) := by
  ext μ; simp only [projSpatialLe_coeff, linWaveInv_coeff hm hω hα]; split_ifs <;> ring

@[simp] theorem projSpatialGt_linWaveInv {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialGt K (s + 1) (linWaveInv m ω α s v) =
      linWaveInv m ω α s (projSpatialGt K s v) := by
  ext μ; simp only [projSpatialGt_coeff, linWaveInv_coeff hm hω hα]; split_ifs <;> ring

/-- Shifted inverse operator `WaveV (s - 1) →L[ℝ] WaveV s` used in the Lyapunov--Schmidt range
equation. -/
def linWaveInvPred (m ω α s : ℝ) : WaveV (s - 1) →L[ℝ] WaveV s :=
  (waveVInclusion (by linarith : s ≤ (s - 1) + 1)).comp (linWaveInv m ω α (s - 1))

theorem linWaveInvPred_def (m ω α s : ℝ) :
    linWaveInvPred m ω α s =
      (waveVInclusion (by linarith : s ≤ (s - 1) + 1)).comp (linWaveInv m ω α (s - 1)) := rfl

@[simp] theorem linWaveInvPred_coeff {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (s : ℝ) (v : WaveV (s - 1)) (μ : Fin 2 → ℤ) :
    (linWaveInvPred m ω α s v).1.coeff μ = invSymbol m ω α μ * v.1.coeff μ := by
  rw [linWaveInvPred_def, ContinuousLinearMap.comp_apply, waveVInclusion_coeff,
    linWaveInv_coeff hm hω hα]

/-- Operator-norm bound for `linWaveInvPred m ω α s` inherited from `linWaveInv`. -/
theorem norm_linWaveInvPred_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV (s - 1)) : ‖linWaveInvPred m ω α s v‖ ≤ invGlobalBound ω α * ‖v‖ :=
  (norm_waveVInclusion_le _ _).trans (norm_linWaveInv_le hm hω hα (s - 1) v)

/-- Right inverse identity `L_{ω, α}(linWaveInvPred m ω α s w) = ι w` for `w : WaveV (s - 1)`. -/
theorem linWaveOpV_linWaveInvPred {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (w : WaveV (s - 1)) :
    linWaveOpV m ω α s (linWaveInvPred m ω α s w) =
      waveVInclusion (by linarith : s - 3 ≤ s - 1) w := by
  ext μ
  rw [linWaveOpV_coeff, linWaveInvPred_coeff hm hω hα, waveVInclusion_coeff, invSymbol_def]
  split_ifs with h0
  · rcases h0 with hker | hk0
    · simp [w.2.2.2 μ hker]
    · simp [coeff_eq_zero_of_snd_zero w hk0]
  · push Not at h0
    rw [← mul_assoc, mul_inv_cancel₀ (linWaveSymbol_ne_zero hm hω hα h0.2), one_mul]
end InverseOperator
/-! ### 2. `ρ`-Dependent Global and High-Mode Bounds -/
section InvLemma
/-- Upper bound `thetaNorm p ≤ 1` for all `p : ℕ`. -/
theorem thetaNorm_le_one (p : ℕ) : thetaNorm p ≤ 1 := by
  rw [thetaNorm_def, thetaUnnorm_def, div_le_one (sq_pos_of_pos Real.pi_pos)]
  have h1 : 0 ≤ ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2) :=
    intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ by
      rw [show 2 * p + 2 = 2 * (p + 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
  have h2 : ∫ x in (0 : ℝ)..(2 * π), Real.sin x ^ (2 * p + 2) ≤ Real.pi := by
    conv_rhs => rw [← integral_two_pi_sin_sq]
    have hfi : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ (2 * p + 2)) volume 0 (2 * π) :=
      (Real.continuous_sin.pow _).intervalIntegrable _ _
    have hgi : IntervalIntegrable (fun x : ℝ ↦ Real.sin x ^ 2) volume 0 (2 * π) :=
      (Real.continuous_sin.pow 2).intervalIntegrable _ _
    refine intervalIntegral.integral_mono_on (by positivity) hfi hgi fun x _ ↦ ?_
    calc Real.sin x ^ (2 * p + 2) = Real.sin x ^ 2 * (Real.sin x ^ 2) ^ p := by ring
      _ ≤ Real.sin x ^ 2 * 1 ^ p := by
          gcongr; exact (sq_le_one_iff_abs_le_one _).2 (Real.abs_sin_le_one x)
      _ = Real.sin x ^ 2 := by ring
  nlinarith

private lemma lower_alpha_of_assumption {W₀ ω α ρ : ℝ} {p : ℕ} (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hω : W₀ ≤ ω)
    (hα : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α) (hρ : 0 < ρ) :
    1 ≤ ω ∧ thetaNorm p * ρ ^ (2 * p) / 4 ≤ α ∧
      1 / α ^ 2 ≤ (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p) := by
  have hW1 : 1 < W₀ := by nlinarith
  have hWp : 1 ≤ W₀ ^ (2 * p) := one_le_pow₀ hW1.le
  have hρp : 0 ≤ ρ ^ (2 * p) := pow_nonneg hρ.le _
  have hth_pos : 0 < thetaNorm p := thetaNorm_pos p
  have hle : thetaNorm p * ρ ^ (2 * p) / 4 ≤ W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 := by
    have : 1 * (thetaNorm p * ρ ^ (2 * p)) ≤ W₀ ^ (2 * p) * (thetaNorm p * ρ ^ (2 * p)) :=
      mul_le_mul_of_nonneg_right hWp (mul_nonneg hth_pos.le hρp)
    linarith
  have hα_lb : thetaNorm p * ρ ^ (2 * p) / 4 ≤ α := hle.trans hα
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hinv_a : 1 / α ≤ 4 / (thetaNorm p * ρ ^ (2 * p)) := by
    rw [one_div, inv_le_iff_one_le_mul₀ hα_pos]
    calc 1 = 4 / (thetaNorm p * ρ ^ (2 * p)) * (thetaNorm p * ρ ^ (2 * p) / 4) := by
          field_simp [hth_pos.ne', (pow_pos hρ (2 * p)).ne']
      _ ≤ 4 / (thetaNorm p * ρ ^ (2 * p)) * α := by gcongr
  have hinv_sq : 1 / α ^ 2 ≤ (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p) := by
    have hsq := pow_le_pow_left₀ (by positivity) hinv_a 2
    rw [one_div, inv_pow, ← one_div] at hsq
    refine hsq.trans_eq ?_
    rw [show 4 * p = 2 * p + 2 * p by ring, pow_add]; ring
  exact ⟨hW1.le.trans hω, hα_lb, hinv_sq⟩

/-- Global `ρ`-dependent operator bound: for `0 < m`, `0 < W₀`, `1 < W₀²`, `W₀ ≤ ω`, `ρ ∈ (0, 1]`,
and `W₀^{2p} thetaNorm p ρ^{2p} / 4 ≤ α`,
`‖linWaveInv m ω α s v‖ ≤ (4 √5 / thetaNorm p / ρ^{2p}) * ‖v‖`. -/
theorem invlemma_global {m ω α W₀ ρ s : ℝ} {p : ℕ} (hm : 0 < m) (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hω : W₀ ≤ ω) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hα : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α) (v : WaveV s) :
    ‖linWaveInv m ω α s v‖ ≤ (4 * Real.sqrt 5 / thetaNorm p / ρ ^ (2 * p)) * ‖v‖ := by
  obtain ⟨hω1, hα_lb, hinv_sq⟩ := lower_alpha_of_assumption hW₀ hW₀_gt hω hα hρ0
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
  have hth_pos : 0 < thetaNorm p := thetaNorm_pos p
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  set C : ℝ := 4 * Real.sqrt 5 / thetaNorm p / ρ ^ (2 * p)
  have hC : 0 ≤ C := by positivity
  refine weighted_linWaveInv_le hm hω_pos hα_pos hC v fun μ hker _ ↦ ?_
  have hb := normWeight_step_invSymbol_pt (s := s) hC μ (fun _ hk' ↦ by
    have hk1 : (1 : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
    have hone := one_add_sq_div_normSq_le hm hω_pos hα_pos hk' zero_lt_one hk1
    have hth_le : thetaNorm p ≤ 1 := thetaNorm_le_one p
    have h4_le : (4 : ℝ) ≤ 2 * (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p) := by
      have h4th : 4 ≤ 4 / thetaNorm p := by rw [le_div_iff₀ hth_pos]; nlinarith
      have hρp_le : ρ ^ (4 * p) ≤ 1 := pow_le_one₀ hρ0.le hρ1
      have hnum : (32 : ℝ) ≤ 2 * (4 / thetaNorm p) ^ 2 := by nlinarith
      have h32 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 32)
        (pow_pos hρ0 (4 * p)) hρp_le
      have hnumd := div_le_div_of_nonneg_right hnum (pow_pos hρ0 (4 * p)).le
      linarith
    have h2div : 2 / (α ^ 2 * 1 ^ 4) ≤ 2 * (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p) := by
      rw [one_pow, mul_one, div_eq_mul_inv, ← one_div]
      exact (mul_le_mul_of_nonneg_left hinv_sq zero_le_two).trans_eq (by ring)
    have hω_le : 1 / (ω ^ 2 * α ^ 2 * 1 ^ 4) ≤ 1 / α ^ 2 := by
      have h1 : α ^ 2 ≤ ω ^ 2 * α ^ 2 * 1 ^ 4 := by
        have : 1 ≤ ω ^ 2 := one_le_pow₀ hω1
        nlinarith [sq_pos_of_pos hα_pos]
      exact one_div_le_one_div_of_le (sq_pos_of_pos hα_pos) h1
    calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2
        ≤ 1 / (ω ^ 2 * α ^ 2 * 1 ^ 4) + 2 * max 4 (2 / (α ^ 2 * 1 ^ 4)) := hone
      _ ≤ 1 / α ^ 2 + 2 * (2 * (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p)) := by
          gcongr; exact max_le h4_le h2div
      _ ≤ (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p) +
            2 * (2 * (4 / thetaNorm p) ^ 2 / ρ ^ (4 * p)) := by gcongr
      _ = C ^ 2 := by
          dsimp [C]
          field_simp [hth_pos.ne', (pow_pos hρ0 (2 * p)).ne', (pow_pos hρ0 (4 * p)).ne']
          rw [Real.sq_sqrt (by norm_num),
            show ρ ^ (4 * p) = (ρ ^ (2 * p)) ^ 2 by rw [← pow_mul]; congr 1; ring]
          ring) hker
  rw [norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

/-- High-spatial-frequency `ρ`-dependent operator bound: for `0 < m`, `0 < W₀`, `1 < W₀²`,
`W₀ ≤ ω`, `0 < ρ`, `1 ≤ K`, and `W₀^{2p} thetaNorm p ρ^{2p} / 4 ≤ α`,
`‖linWaveInv m ω α s (projSpatialGt K s v)‖ ≤ (4 √5 / thetaNorm p) * (1 / (K² ρ^{2p}) + 2) *
‖projSpatialGt K s v‖`. -/
theorem invlemma_high {m ω α W₀ ρ s : ℝ} {p K : ℕ} (hm : 0 < m) (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hω : W₀ ≤ ω) (hρ0 : 0 < ρ) (hK : 1 ≤ K)
    (hα : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α) (v : WaveV s) :
    ‖linWaveInv m ω α s (projSpatialGt K s v)‖ ≤
      (4 * Real.sqrt 5 / thetaNorm p) * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2) *
        ‖projSpatialGt K s v‖ := by
  obtain ⟨hω1, hα_lb, hinv_sq⟩ := lower_alpha_of_assumption hW₀ hW₀_gt hω hα hρ0
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one hω1
  have hth_pos : 0 < thetaNorm p := thetaNorm_pos p
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set c₁ : ℝ := 4 * Real.sqrt 5 / thetaNorm p
  set C : ℝ := c₁ * (1 / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2)
  have hc₁ : 8 ≤ c₁ := by
    have hs5 : 2 ≤ Real.sqrt 5 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hth1 : thetaNorm p ≤ 1 := thetaNorm_le_one p
    have hc : 8 * thetaNorm p ≤ 4 * Real.sqrt 5 := by nlinarith
    exact (le_div_iff₀ hth_pos).2 hc
  have hC : 0 ≤ C := by positivity
  refine weighted_linWaveInv_le hm hω_pos hα_pos hC (projSpatialGt K s v) fun μ hker _ ↦ ?_
  by_cases hgt : (K : ℤ) < |μ 1|
  · have hb := normWeight_step_invSymbol_pt (s := s) hC μ (fun _ hk' ↦ by
      have hμk : (K : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast hgt.le
      have hone := one_add_sq_div_normSq_le hm hω_pos hα_pos hk' hK_pos hμk
      have hterm1 : 1 / (ω ^ 2 * α ^ 2 * (K : ℝ) ^ 4) ≤
          (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) := by
        have hωK : α ^ 2 * (K : ℝ) ^ 4 ≤ ω ^ 2 * α ^ 2 * (K : ℝ) ^ 4 := by
          have : 1 ≤ ω ^ 2 := one_le_pow₀ hω1
          nlinarith [mul_pos (sq_pos_of_pos hα_pos) (pow_pos hK_pos 4)]
        calc 1 / (ω ^ 2 * α ^ 2 * (K : ℝ) ^ 4)
            ≤ 1 / (α ^ 2 * (K : ℝ) ^ 4) := one_div_le_one_div_of_le (by positivity) hωK
          _ = (1 / α ^ 2) / (K : ℝ) ^ 4 := by ring
          _ ≤ ((4 / thetaNorm p) ^ 2 / ρ ^ (4 * p)) / (K : ℝ) ^ 4 := by gcongr
          _ = (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) := by ring
      have hterm2 : 2 / (α ^ 2 * (K : ℝ) ^ 4) ≤
          2 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) := by
        calc 2 / (α ^ 2 * (K : ℝ) ^ 4) = 2 * (1 / α ^ 2) / (K : ℝ) ^ 4 := by ring
          _ ≤ 2 * ((4 / thetaNorm p) ^ 2 / ρ ^ (4 * p)) / (K : ℝ) ^ 4 := by gcongr
          _ = 2 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) := by ring
      have hmax : max 4 (2 / (α ^ 2 * (K : ℝ) ^ 4)) ≤
          4 + 2 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) :=
        max_le (le_add_of_nonneg_right (by positivity))
          ((le_add_of_nonneg_left zero_le_four).trans' hterm2)
      have hcomb : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤
          5 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) + 8 := by
        calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2
            ≤ 1 / (ω ^ 2 * α ^ 2 * (K : ℝ) ^ 4) +
                2 * max 4 (2 / (α ^ 2 * (K : ℝ) ^ 4)) := hone
          _ ≤ (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) +
                2 * (4 + 2 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p))) :=
              add_le_add hterm1 (mul_le_mul_of_nonneg_left hmax zero_le_two)
          _ = 5 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) + 8 := by ring
      have hpart1 : 5 * (4 / thetaNorm p) ^ 2 / ((K : ℝ) ^ 4 * ρ ^ (4 * p)) =
          (c₁ / ((K : ℝ) ^ 2 * ρ ^ (2 * p))) ^ 2 := by
        dsimp [c₁]
        field_simp [hth_pos.ne', hK_pos.ne', (pow_pos hρ0 (2 * p)).ne', (pow_pos hρ0 (4 * p)).ne']
        rw [Real.sq_sqrt (by norm_num),
          show ρ ^ (4 * p) = (ρ ^ (2 * p)) ^ 2 by rw [← pow_mul]; congr 1; ring]
        ring
      have hpart2 : (8 : ℝ) ≤ (2 * c₁) ^ 2 := by nlinarith
      have hC_eq : C = c₁ / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) + 2 * c₁ := by dsimp [C]; ring
      refine hcomb.trans ?_
      rw [hpart1, hC_eq, add_sq]
      nlinarith [mul_nonneg (show 0 ≤ c₁ / ((K : ℝ) ^ 2 * ρ ^ (2 * p)) by positivity)
        (show 0 ≤ 2 * c₁ by positivity)]) hker
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)
  · simp [hgt]
end InvLemma
/-! ### 3. Small-`k` Diophantine Bounds (`Q`, `R`, and ) -/
section SmallKBounds
/-- Rational multiplier ratio `Q(n, k) = n² / (k² + m - ω² n²)²`. -/
def invQ (m ω : ℝ) (μ : Fin 2 → ℤ) : ℝ :=
  (μ 0 : ℝ) ^ 2 / denomReal m ω μ ^ 2

theorem invQ_def (m ω : ℝ) (μ : Fin 2 → ℤ) :
    invQ m ω μ = (μ 0 : ℝ) ^ 2 / denomReal m ω μ ^ 2 := rfl

/-- Rational multiplier ratio `R(n, k) = k² / (k² + m - ω² n²)²`. -/
def invR (m ω : ℝ) (μ : Fin 2 → ℤ) : ℝ :=
  (μ 1 : ℝ) ^ 2 / denomReal m ω μ ^ 2

theorem invR_def (m ω : ℝ) (μ : Fin 2 → ℤ) :
    invR m ω μ = (μ 1 : ℝ) ^ 2 / denomReal m ω μ ^ 2 := rfl

private lemma crit_gap_pos {m : ℝ} (hm_irr : Irrational m) {n k : ℤ}
    (hker : ¬ isKernelMode ![n, k]) :
    0 < |(k : ℝ) ^ 2 + m - (1 + m) * (n : ℝ) ^ 2| := by
  rw [abs_pos]
  intro h0
  by_cases hn1 : n ^ 2 = 1
  · have hnsq : (n : ℝ) ^ 2 = 1 := by exact_mod_cast hn1
    rw [hnsq, mul_one] at h0
    have hksq : (k : ℝ) ^ 2 = 1 := by linarith
    have hk1 : k ^ 2 = 1 := by exact_mod_cast hksq
    exact hker ⟨sq_eq_one_iff.1 hn1, sq_eq_one_iff.1 hk1⟩
  · have hne' : (n : ℝ) ^ 2 - 1 ≠ 0 := by exact_mod_cast sub_ne_zero.2 hn1
    have hm_eq : ((((k ^ 2 - n ^ 2 : ℤ) : ℚ) / ((n ^ 2 - 1 : ℤ) : ℚ) : ℚ) : ℝ) = m := by
      push_cast
      rw [div_eq_iff hne']
      linear_combination h0
    exact hm_irr ⟨_, hm_eq⟩

/-- Diophantine small-`k` uniform denominator and `Q, R` estimates: for irrational `m > 0` and
any spatial frequency cutoff `K`, whenever `ω ∈ [W₀, W₁]` lies in a sufficiently small interval
straddling `√(1 + m)` with `0 < W₀` and `1 < W₀²`, `denomReal m ω μ ≠ 0` and both `invQ m ω μ`
and `invR m ω μ` are uniformly bounded for all non-kernel modes `¬ isKernelMode μ` with
`μ 1 ≠ 0` and `|μ 1| ≤ K`, independently of `ω, W₀, W₁`. -/
theorem qrBound_small_k {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) (K : ℕ) :
    ∃ δ > 0, ∃ C > 0, ∀ {ω W₀ W₁ : ℝ}, 0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m →
      1 + m < W₁ ^ 2 → W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ →
      ∀ μ : Fin 2 → ℤ, ¬ isKernelMode μ → μ 1 ≠ 0 → |μ 1| ≤ (K : ℤ) →
        denomReal m ω μ ≠ 0 ∧ invQ m ω μ ≤ C ∧ invR m ω μ ≤ C := by
  let N : ℤ := ⌈(K : ℝ) ^ 2 + 1 + m⌉
  have hN_ge : (K : ℝ) ^ 2 + 1 + m ≤ (N : ℝ) := Int.le_ceil _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let S : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-(K : ℤ)) (K : ℤ))).filter
      fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ¬ isKernelMode ![p.1, p.2]
  let gap : (ℤ × ℤ) → ℝ := fun p ↦ |(p.2 : ℝ) ^ 2 + m - (1 + m) * (p.1 : ℝ) ^ 2|
  let δ : ℝ := if hS : S.Nonempty then S.inf' hS fun p ↦ gap p / (2 * (p.1 : ℝ) ^ 2) else 1
  let c₀ : ℝ := if hS : S.Nonempty then S.inf' hS fun p ↦ gap p / 2 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro p hp
      have hpS := (Finset.mem_filter.1 hp).2
      have h1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hpS.1
      exact div_pos (crit_gap_pos hm_irr hpS.2.2) (by positivity)
    · exact zero_lt_one
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro p hp
      exact half_pos (crit_gap_pos hm_irr (Finset.mem_filter.1 hp).2.2.2)
    · exact zero_lt_one
  let c_den : ℝ := min 1 c₀
  have hcden_pos : 0 < c_den := lt_min zero_lt_one hc₀_pos
  let C : ℝ := max (max 1 ((K : ℝ) ^ 2)) (max ((N : ℝ) ^ 2) ((K : ℝ) ^ 2) / c_den ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans (le_max_left _ _))
  refine ⟨δ, hδ_pos, C, hC_pos, fun {ω W₀ W₁} hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 μ hker hk hK ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (μ 1 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 1) hk
  have hkK : (μ 1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
    have : |(μ 1 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hK
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2
  by_cases hn0 : μ 0 = 0
  · have hden_ge : 1 + m ≤ denomReal m ω μ := by
      rw [denomReal_def, hn0]; simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
      linarith
    have hden_pos : 0 < denomReal m ω μ := by linarith
    refine ⟨hden_pos.ne', ?_, ?_⟩
    · rw [invQ_def, hn0]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
      exact hC_pos.le
    · rw [invR_def]
      have hd : (μ 1 : ℝ) ^ 2 ≤ denomReal m ω μ := by
        rw [denomReal_def, hn0]; simp only [Int.cast_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
        linarith
      have hr : (μ 1 : ℝ) ^ 2 / denomReal m ω μ ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hden_pos)]
        nlinarith [sq_pos_of_pos hden_pos]
      exact hr.trans ((le_max_left 1 _).trans (le_max_left _ _))
  · have hW₀_sq_le : W₀ ^ 2 ≤ ω ^ 2 := sq_le_sq' (by linarith) hω0
    have hω_sq_le : ω ^ 2 ≤ W₁ ^ 2 := sq_le_sq' (by linarith) hω1
    have hn_abs : (1 : ℝ) ≤ |(μ 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    by_cases hn_big : (K : ℝ) ^ 2 + 1 + m ≤ W₀ ^ 2 * |(μ 0 : ℝ)|
    · have h1 : (μ 1 : ℝ) ^ 2 + m ≤ ((K : ℝ) ^ 2 + m) * |(μ 0 : ℝ)| := by
        have hkm : (μ 1 : ℝ) ^ 2 + m ≤ (K : ℝ) ^ 2 + m := by linarith
        exact hkm.trans (le_mul_of_one_le_right (by positivity) hn_abs)
      have h2 : ω ^ 2 * (μ 0 : ℝ) ^ 2 = (ω ^ 2 * |(μ 0 : ℝ)|) * |(μ 0 : ℝ)| := by
        rw [← sq_abs (μ 0 : ℝ)]; ring
      have hlow : |(μ 0 : ℝ)| ≤ -denomReal m ω μ := by
        rw [denomReal_def, neg_sub]
        have hbig : ((K : ℝ) ^ 2 + 1 + m) * |(μ 0 : ℝ)| ≤ ω ^ 2 * (μ 0 : ℝ) ^ 2 := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right (hn_big.trans (mul_le_mul_of_nonneg_right hW₀_sq_le
            (abs_nonneg _))) (abs_nonneg _)
        linarith
      have hden_ge_n : |(μ 0 : ℝ)| ≤ |denomReal m ω μ| := hlow.trans (neg_le_abs _)
      have hden_ge1 : (1 : ℝ) ≤ |denomReal m ω μ| := hn_abs.trans hden_ge_n
      have hden_ne : denomReal m ω μ ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hden_ge1; linarith
      refine ⟨hden_ne, ?_, ?_⟩
      · refine le_trans ?_ ((le_max_left 1 _).trans (le_max_left _ _))
        rw [invQ_def, div_le_one (sq_pos_of_ne_zero hden_ne)]
        calc (μ 0 : ℝ) ^ 2 = |(μ 0 : ℝ)| ^ 2 := (sq_abs _).symm
          _ ≤ |denomReal m ω μ| ^ 2 := sq_le_sq' (by linarith) hden_ge_n
          _ = denomReal m ω μ ^ 2 := sq_abs _
      · rw [invR_def]
        have hdsq : (1 : ℝ) ≤ denomReal m ω μ ^ 2 := by
          simpa [sq_abs] using sq_le_sq' (by linarith) hden_ge1
        calc (μ 1 : ℝ) ^ 2 / denomReal m ω μ ^ 2 ≤ (K : ℝ) ^ 2 / 1 :=
              div_le_div₀ (by positivity) hkK zero_lt_one hdsq
          _ = (K : ℝ) ^ 2 := div_one _
          _ ≤ C := (le_max_right 1 _).trans (le_max_left _ _)
    · push Not at hn_big
      have hlt_N : |(μ 0 : ℝ)| < (N : ℝ) := by
        have h1 : |(μ 0 : ℝ)| < ((K : ℝ) ^ 2 + 1 + m) / W₀ ^ 2 := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        have h2 : ((K : ℝ) ^ 2 + 1 + m) / W₀ ^ 2 < (K : ℝ) ^ 2 + 1 + m :=
          div_lt_self (by positivity) hW₀_gt
        linarith
      have hn_le_N : |μ 0| ≤ N := by exact_mod_cast hlt_N.le
      have hpS : (μ 0, μ 1) ∈ S := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have hm_eq : ![μ 0, μ 1] = μ := by ext i; fin_cases i <;> rfl
        refine ⟨⟨abs_le.1 hn_le_N, abs_le.1 hK⟩, hn0, hk, by rwa [hm_eq]⟩
      have hS : S.Nonempty := ⟨(μ 0, μ 1), hpS⟩
      have hδ_le : δ ≤ gap (μ 0, μ 1) / (2 * (μ 0 : ℝ) ^ 2) := by
        dsimp [δ]; split_ifs; exact Finset.inf'_le _ hpS
      have hc₀_le : c₀ ≤ gap (μ 0, μ 1) / 2 := by
        dsimp [c₀]; split_ifs; exact Finset.inf'_le _ hpS
      have hdiff_ω : |ω ^ 2 - (1 + m)| < W₁ ^ 2 - W₀ ^ 2 := by
        rw [abs_sub_lt_iff]; constructor <;> linarith
      have hpert : |ω ^ 2 - (1 + m)| * (μ 0 : ℝ) ^ 2 < gap (μ 0, μ 1) / 2 := by
        have h1 : |ω ^ 2 - (1 + m)| < gap (μ 0, μ 1) / (2 * (μ 0 : ℝ) ^ 2) :=
          hdiff_ω.trans (hδ.trans_le hδ_le)
        have hn_pos : 0 < (μ 0 : ℝ) ^ 2 := by positivity
        calc |ω ^ 2 - (1 + m)| * (μ 0 : ℝ) ^ 2
            < (gap (μ 0, μ 1) / (2 * (μ 0 : ℝ) ^ 2)) * (μ 0 : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right h1 hn_pos
          _ = gap (μ 0, μ 1) / 2 := by field_simp [hn_pos.ne']
      have hden_ge_c : c_den ≤ |denomReal m ω μ| := by
        have hsplit : denomReal m ω μ =
            ((μ 1 : ℝ) ^ 2 + m - (1 + m) * (μ 0 : ℝ) ^ 2) -
              (ω ^ 2 - (1 + m)) * (μ 0 : ℝ) ^ 2 := by
          rw [denomReal_def]; ring
        have htri : gap (μ 0, μ 1) - |(ω ^ 2 - (1 + m)) * (μ 0 : ℝ) ^ 2| ≤ |denomReal m ω μ| := by
          rw [hsplit]
          exact (abs_sub_abs_le_abs_sub
            ((μ 1 : ℝ) ^ 2 + m - (1 + m) * (μ 0 : ℝ) ^ 2)
            ((ω ^ 2 - (1 + m)) * (μ 0 : ℝ) ^ 2))
        rw [abs_mul, abs_of_nonneg (sq_nonneg (μ 0 : ℝ))] at htri
        linarith [min_le_right (1 : ℝ) c₀]
      have hden_ne : denomReal m ω μ ≠ 0 := fun hz ↦ by rw [hz, abs_zero] at hden_ge_c; linarith
      have hdsq : c_den ^ 2 ≤ denomReal m ω μ ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (by linarith) hden_ge_c
      have hn_sq : (μ 0 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
        have : |(μ 0 : ℝ)| ≤ (N : ℝ) := hlt_N.le
        simpa [sq_abs] using sq_le_sq' (by linarith) this
      refine ⟨hden_ne, ?_, ?_⟩
      · rw [invQ_def]
        calc (μ 0 : ℝ) ^ 2 / denomReal m ω μ ^ 2 ≤ (N : ℝ) ^ 2 / c_den ^ 2 :=
              div_le_div₀ (by positivity) hn_sq (sq_pos_of_pos hcden_pos) hdsq
          _ ≤ max ((N : ℝ) ^ 2) ((K : ℝ) ^ 2) / c_den ^ 2 := by
              gcongr; exact le_max_left _ _
          _ ≤ C := le_max_right _ _
      · rw [invR_def]
        calc (μ 1 : ℝ) ^ 2 / denomReal m ω μ ^ 2 ≤ (K : ℝ) ^ 2 / c_den ^ 2 :=
              div_le_div₀ (by positivity) hkK (sq_pos_of_pos hcden_pos) hdsq
          _ ≤ max ((N : ℝ) ^ 2) ((K : ℝ) ^ 2) / c_den ^ 2 := by
              gcongr; exact le_max_right _ _
          _ ≤ C := le_max_right _ _

/-- Small-frequency spatial inverse bound: for irrational `m > 0` and any spatial cutoff `K`,
there exist `δ > 0` and `C > 0` (depending only on `K, m`) such that
`‖linWaveInv m ω α s (projSpatialLe K s v)‖ ≤ C * ‖projSpatialLe K s v‖` uniformly for all
`s : ℝ`, `α > 0`, and `ω ∈ [W₀, W₁]` in a `δ`-narrow interval straddling `√(1 + m)` with
`1 < W₀²`. -/
theorem small_inv_lemma {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) (K : ℕ) :
    ∃ δ > 0, ∃ C > 0, ∀ {ω W₀ W₁ α : ℝ} (s : ℝ), 0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m →
      1 + m < W₁ ^ 2 → W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < α →
      ∀ v : WaveV s,
        ‖linWaveInv m ω α s (projSpatialLe K s v)‖ ≤ C * ‖projSpatialLe K s v‖ := by
  obtain ⟨δ, hδ_pos, C₀, hC₀_pos, hqr⟩ := qrBound_small_k hm hm_irr K
  refine ⟨δ, hδ_pos, Real.sqrt (3 * C₀), by positivity, ?_⟩
  intro ω W₀ W₁ α s hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 hα v
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hC_pos : 0 ≤ Real.sqrt (3 * C₀) := Real.sqrt_nonneg _
  refine weighted_linWaveInv_le hm hω_pos hα hC_pos (projSpatialLe K s v) fun μ hker _ ↦ ?_
  by_cases hle : |μ 1| ≤ (K : ℤ)
  · have hb := normWeight_step_invSymbol_pt (s := s) hC_pos μ (fun _ hk' ↦ by
      obtain ⟨hden_ne, hQ, hR⟩ := hqr hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 μ hker hk' hle
      have hden_pos : 0 < denomReal m ω μ ^ 2 := sq_pos_of_ne_zero hden_ne
      have hdn : denomReal m ω μ ^ 2 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
        rw [normSq_linWaveSymbol_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
      have hwt := one_add_sq_le_sq_add_two_mul_sq (μ 0) (Int.one_le_abs hk')
      rw [Real.sq_sqrt (by positivity)]
      calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2
          ≤ ((μ 0 : ℝ) ^ 2 + 2 * (μ 1 : ℝ) ^ 2) / denomReal m ω μ ^ 2 :=
            div_le_div₀ (by positivity) hwt hden_pos hdn
        _ = invQ m ω μ + 2 * invR m ω μ := by rw [invQ_def, invR_def]; ring
        _ ≤ C₀ + 2 * C₀ := add_le_add hQ (mul_le_mul_of_nonneg_left hR zero_le_two)
        _ = 3 * C₀ := by ring) hker
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)
  · simp [hle]
end SmallKBounds
/-! ### 4. Parameter Derivative `∂_α L_{ω, α}^{-1}` and Joint `(ω, α)` Continuity -/
section ParameterRegularity
/-- Fourier multiplier symbol `-i ω n k² / ϑ(n, k, m, ω, α)²` of `∂_α L_{ω, α}^{-1}` on active
`WaveV` modes (`¬ isKernelMode μ ∧ μ 1 ≠ 0`). -/
def invDAlphaSymbol (m ω α : ℝ) (μ : Fin 2 → ℤ) : ℂ :=
  if isKernelMode μ ∨ μ 1 = 0 then 0
  else -Complex.I * ((ω * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 : ℝ) : ℂ) / (linWaveSymbol m ω α μ) ^ 2

theorem invDAlphaSymbol_def (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    invDAlphaSymbol m ω α μ = if isKernelMode μ ∨ μ 1 = 0 then 0
      else -Complex.I * ((ω * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 : ℝ) : ℂ) / (linWaveSymbol m ω α μ) ^ 2 :=
  rfl

@[simp] theorem invDAlphaSymbol_neg (m ω α : ℝ) (μ : Fin 2 → ℤ) :
    starRingEnd ℂ (invDAlphaSymbol m ω α (-μ)) = invDAlphaSymbol m ω α μ := by
  rw [invDAlphaSymbol_def, invDAlphaSymbol_def]
  have heq : (isKernelMode (-μ) ∨ (-μ) 1 = 0) ↔ (isKernelMode μ ∨ μ 1 = 0) := by
    simp [isKernelMode_neg]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_pow,
      Pi.neg_apply, Int.cast_neg, neg_sq, linWaveSymbol_neg, neg_neg]
    push_cast; ring

@[simp] theorem invDAlphaSymbol_neg_snd (m ω α : ℝ) (n k : ℤ) :
    invDAlphaSymbol m ω α ![n, -k] = invDAlphaSymbol m ω α ![n, k] := by
  rw [invDAlphaSymbol_def, invDAlphaSymbol_def]
  have heq : (isKernelMode ![n, -k] ∨ (![n, -k] : Fin 2 → ℤ) 1 = 0) ↔
      (isKernelMode ![n, k] ∨ (![n, k] : Fin 2 → ℤ) 1 = 0) := by
    simp [isKernelMode_neg_snd]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (heq.1 h1) h2
  · exact absurd (heq.2 h2) h1
  · simp [linWaveSymbol_neg_snd]

private lemma norm_invDAlphaSymbol_sq {m ω α : ℝ} (μ : Fin 2 → ℤ) (hker : ¬ isKernelMode μ)
    (hk : μ 1 ≠ 0) :
    ‖invDAlphaSymbol m ω α μ‖ ^ 2 =
      ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 / (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2 := by
  have h0 : ¬ (isKernelMode μ ∨ μ 1 = 0) := by tauto
  rw [invDAlphaSymbol_def, ite_eq_right h0, norm_div, norm_mul, norm_neg,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, div_pow,
    sq_abs, ← pow_mul]
  congr 1
  ring

/-- Global weighted bound `(1 + n² + k²) ‖invDAlphaSymbol m ω α μ‖² ≤ (√3 / (ω α²))²`. -/
theorem one_add_sq_mul_invDAlphaSymbol_sq_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) {μ : Fin 2 → ℤ} (hker : ¬ isKernelMode μ) (hk : μ 1 ≠ 0) :
    (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖invDAlphaSymbol m ω α μ‖ ^ 2 ≤
      (Real.sqrt 3 / (ω * α ^ 2)) ^ 2 := by
  rw [norm_invDAlphaSymbol_sq μ hker hk]
  have hden := norm_linWaveSymbol_sq_pos hm hω hα hk
  by_cases hn0 : μ 0 = 0
  · rw [hn0]
    simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Fin.isValue, mul_zero, zero_mul, zero_div]
    positivity
  · have hn1 : (1 : ℝ) ≤ (μ 0 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 0) hn0
    have hk1 : (1 : ℝ) ≤ (μ 1 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 1) hk
    have hwt := one_add_sq_le_sq_add_two_mul_sq (μ 0) (Int.one_le_abs hk)
    have hlow : ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
      rw [normSq_linWaveSymbol_eq]
      have htim : (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 =
          ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 := by ring
      rw [htim]; exact le_add_of_nonneg_left (sq_nonneg _)
    have hlow2 : ω ^ 4 * α ^ 4 * (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8 ≤
        (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      refine this.trans_eq' ?_; ring
    have hnum : ((μ 0 : ℝ) ^ 2 + 2 * (μ 1 : ℝ) ^ 2) * (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4) ≤
        3 * (ω ^ 2 * (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8) := by
      have hk24 : (μ 1 : ℝ) ^ 2 ≤ (μ 1 : ℝ) ^ 4 := by nlinarith [hk1]
      have hk48 : (μ 1 : ℝ) ^ 4 ≤ (μ 1 : ℝ) ^ 8 := by nlinarith [hk24]
      have hk68 : (μ 1 : ℝ) ^ 6 ≤ (μ 1 : ℝ) ^ 8 := by nlinarith [hk24, hk48]
      have hle1 : (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 4 ≤ (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_left hk48 (by positivity)
      have hle2 : (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 6 ≤ (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8 := by
        have hn24 : (μ 0 : ℝ) ^ 2 ≤ (μ 0 : ℝ) ^ 4 := by nlinarith [hn1]
        exact mul_le_mul hn24 hk68 (by positivity) (by positivity)
      nlinarith [sq_pos_of_pos hω]
    have hrhs : (Real.sqrt 3 / (ω * α ^ 2)) ^ 2 = 3 / (ω ^ 2 * α ^ 4) := by
      rw [div_pow, Real.sq_sqrt (by norm_num), mul_pow, ← pow_mul]
    rw [← mul_div_assoc, hrhs, div_le_div_iff₀ (pow_pos hden 2) (by positivity)]
    calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4) *
          (ω ^ 2 * α ^ 4)
        ≤ ((μ 0 : ℝ) ^ 2 + 2 * (μ 1 : ℝ) ^ 2) * (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4) *
            (ω ^ 2 * α ^ 4) := by gcongr
      _ ≤ 3 * (ω ^ 2 * (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8) * (ω ^ 2 * α ^ 4) := by gcongr
      _ = 3 * (ω ^ 4 * α ^ 4 * (μ 0 : ℝ) ^ 4 * (μ 1 : ℝ) ^ 8) := by ring
      _ ≤ 3 * (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2 := by gcongr

/-- Explicit global operator-norm bound `√3 / (ω α²)` for `linWaveInvDAlpha m ω α s`. -/
def invDAlphaGlobalBound (ω α : ℝ) : ℝ := Real.sqrt 3 / (ω * α ^ 2)

theorem invDAlphaGlobalBound_def (ω α : ℝ) :
    invDAlphaGlobalBound ω α = Real.sqrt 3 / (ω * α ^ 2) := rfl

theorem invDAlphaGlobalBound_nonneg {ω : ℝ} (hω : 0 ≤ ω) (α : ℝ) :
    0 ≤ invDAlphaGlobalBound ω α := by
  rw [invDAlphaGlobalBound_def]; positivity

/-- Pointwise Sobolev weight-step estimate for `invDAlphaSymbol m ω α μ`. -/
theorem normWeight_step_invDAlphaSymbol_pt {m ω α s C : ℝ} (hC : 0 ≤ C) (μ : Fin 2 → ℤ)
    (hsq : ¬ isKernelMode μ → μ 1 ≠ 0 →
      (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖invDAlphaSymbol m ω α μ‖ ^ 2 ≤ C ^ 2)
    (hker : ¬ isKernelMode μ) :
    PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖invDAlphaSymbol m ω α μ‖ ≤
      C * PeriodicBox.normWeight box2PiLen s μ := by
  refine normWeight_step_of_sq_le_pt hC μ ?_
  by_cases hk : μ 1 = 0
  · simp only [invDAlphaSymbol_def, hk, or_true, ↓reduceIte, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact sq_nonneg C
  · exact hsq hker hk

/-- Derivative operator `∂_α L_{ω, α}^{-1} : WaveV s →L[ℝ] WaveV (s + 1)` defined on
positive `(m, ω, α)`. -/
def linWaveInvDAlpha (m ω α s : ℝ) : WaveV s →L[ℝ] WaveV (s + 1) :=
  if h : 0 < m ∧ 0 < ω ∧ 0 < α then
    waveVMultiplier (invDAlphaSymbol m ω α) s (s + 1) (invDAlphaGlobalBound ω α)
      (invDAlphaGlobalBound_nonneg h.2.1.le α) (invDAlphaSymbol_neg m ω α)
      (invDAlphaSymbol_neg_snd m ω α)
      fun μ hker ↦ normWeight_step_invDAlphaSymbol_pt (invDAlphaGlobalBound_nonneg h.2.1.le α) μ
        (fun hker' hk ↦ one_add_sq_mul_invDAlphaSymbol_sq_le h.1 h.2.1 h.2.2 hker' hk) hker
  else 0

@[simp] theorem linWaveInvDAlpha_coeff {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (s : ℝ) (v : WaveV s) (μ : Fin 2 → ℤ) :
    (linWaveInvDAlpha m ω α s v).1.coeff μ = invDAlphaSymbol m ω α μ * v.1.coeff μ := by
  rw [linWaveInvDAlpha, dite_eq_left ⟨hm, hω, hα⟩]; rfl

private lemma weighted_linWaveInvDAlpha_le {m ω α s C : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) (hC : 0 ≤ C) (v : WaveV s)
    (hbd : ∀ μ, ¬ isKernelMode μ → μ 1 ≠ 0 →
      PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖invDAlphaSymbol m ω α μ * v.1.coeff μ‖ ≤
        C * (PeriodicBox.normWeight box2PiLen s μ * ‖v.1.coeff μ‖)) :
    ‖linWaveInvDAlpha m ω α s v‖ ≤ C * ‖v‖ := by
  refine norm_le_of_weighted_bound hC v.1 (linWaveInvDAlpha m ω α s v).1 fun μ ↦ ?_
  by_cases hker : isKernelMode μ
  · simp [v.2.2.2 μ hker, (linWaveInvDAlpha m ω α s v).2.2.2 μ hker]
  · by_cases hk : μ 1 = 0
    · simp [coeff_eq_zero_of_snd_zero v hk,
        coeff_eq_zero_of_snd_zero (linWaveInvDAlpha m ω α s v) hk]
    · rw [linWaveInvDAlpha_coeff hm hω hα]; exact hbd μ hker hk

/-- Global bound `‖linWaveInvDAlpha m ω α s v‖ ≤ (√3 / (ω α²)) * ‖v‖`. -/
theorem norm_linWaveInvDAlpha_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α) (s : ℝ)
    (v : WaveV s) : ‖linWaveInvDAlpha m ω α s v‖ ≤ (Real.sqrt 3 / (ω * α ^ 2)) * ‖v‖ := by
  refine weighted_linWaveInvDAlpha_le hm hω hα (invDAlphaGlobalBound_nonneg hω.le α) v
    fun μ hker _ ↦ ?_
  have hb := normWeight_step_invDAlphaSymbol_pt (s := s) (invDAlphaGlobalBound_nonneg hω.le α) μ
    (fun hker' hk' ↦ one_add_sq_mul_invDAlphaSymbol_sq_le hm hω hα hker' hk') hker
  rw [norm_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)

/-- Damping-lower-bound operator estimate: when `0 < m`, `0 < W₀`, `1 < W₀²`, `W₀ ≤ ω`, `0 < ρ`,
and `W₀^{2p} thetaNorm p ρ^{2p} / 4 ≤ α`,
`‖linWaveInvDAlpha m ω α s v‖ ≤ (16 √3 / thetaNorm p ^ 2 / (W₀ ρ^{4p})) * ‖v‖`. -/
theorem norm_linWaveInvDAlpha_assumption {m ω α W₀ ρ s : ℝ} {p : ℕ} (hm : 0 < m) (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hω : W₀ ≤ ω) (hρ0 : 0 < ρ)
    (hα : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α) (v : WaveV s) :
    ‖linWaveInvDAlpha m ω α s v‖ ≤
      (16 * Real.sqrt 3 / thetaNorm p ^ 2 / (W₀ * ρ ^ (4 * p))) * ‖v‖ := by
  obtain ⟨_, hα_lb, _⟩ := lower_alpha_of_assumption hW₀ hW₀_gt hω hα hρ0
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω
  have hth_pos : 0 < thetaNorm p := thetaNorm_pos p
  have hα_pos : 0 < α := lt_of_lt_of_le (by positivity) hα_lb
  have hden_le : W₀ * (thetaNorm p * ρ ^ (2 * p) / 4) ^ 2 ≤ ω * α ^ 2 := by
    have ha2 : (thetaNorm p * ρ ^ (2 * p) / 4) ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (by positivity) hα_lb 2
    exact mul_le_mul hω ha2 (by positivity) hω_pos.le
  have hinv_le : Real.sqrt 3 / (ω * α ^ 2) ≤
      16 * Real.sqrt 3 / thetaNorm p ^ 2 / (W₀ * ρ ^ (4 * p)) := by
    have hpow : ρ ^ (4 * p) = (ρ ^ (2 * p)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    have hrhs_eq : 16 * Real.sqrt 3 / thetaNorm p ^ 2 / (W₀ * ρ ^ (4 * p)) =
        Real.sqrt 3 / (W₀ * (thetaNorm p * ρ ^ (2 * p) / 4) ^ 2) := by
      rw [hpow]
      field_simp [hW₀.ne', hth_pos.ne', (pow_pos hρ0 (2 * p)).ne']
      ring
    rw [hrhs_eq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  exact (norm_linWaveInvDAlpha_le hm hω_pos hα_pos s v).trans
    (mul_le_mul_of_nonneg_right hinv_le (norm_nonneg v))

/-- Repaired small-`k` operator bound for `∂_α L_{ω, α}^{-1}`: for irrational `m > 0` and any
spatial cutoff `K`, there exist `δ > 0` and `C > 0` (depending only on `K, m`) such that
`‖linWaveInvDAlpha m ω α s (projSpatialLe K s v)‖ ≤ C * ω * ‖projSpatialLe K s v‖` uniformly for
all `s : ℝ`, `α > 0`, and `ω ∈ [W₀, W₁]` in a `δ`-narrow interval straddling `√(1 + m)` with
`1 < W₀²`. -/
theorem small_inv_dAlpha_lemma {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) (K : ℕ) :
    ∃ δ > 0, ∃ C > 0, ∀ {ω W₀ W₁ α : ℝ} (s : ℝ), 0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m →
      1 + m < W₁ ^ 2 → W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < α →
      ∀ v : WaveV s,
        ‖linWaveInvDAlpha m ω α s (projSpatialLe K s v)‖ ≤ C * ω * ‖projSpatialLe K s v‖ := by
  obtain ⟨δ, hδ_pos, C₀, hC₀_pos, hqr⟩ := qrBound_small_k hm hm_irr K
  refine ⟨δ, hδ_pos, Real.sqrt 3 * (K : ℝ) ^ 2 * C₀ + 1, by positivity, ?_⟩
  intro ω W₀ W₁ α s hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 hα v
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  set C : ℝ := (Real.sqrt 3 * (K : ℝ) ^ 2 * C₀ + 1) * ω
  have hC_pos : 0 ≤ C := by positivity
  refine weighted_linWaveInvDAlpha_le hm hω_pos hα hC_pos (projSpatialLe K s v) fun μ hker _ ↦ ?_
  by_cases hle : |μ 1| ≤ (K : ℤ)
  · have hpt : ¬ isKernelMode μ → μ 1 ≠ 0 →
        (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) * ‖invDAlphaSymbol m ω α μ‖ ^ 2 ≤ C ^ 2 := by
      intro hker' hk'
      obtain ⟨hden_ne, hQ, hR⟩ := hqr hW₀ hW₀_gt hW₀_sq hW₁_sq hδ hω0 hω1 μ hker' hk' hle
      have hden_pos : 0 < denomReal m ω μ ^ 2 := sq_pos_of_ne_zero hden_ne
      have hdn : denomReal m ω μ ^ 2 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
        rw [normSq_linWaveSymbol_eq]; exact le_add_of_nonneg_right (sq_nonneg _)
      have hdn2 : (denomReal m ω μ ^ 2) ^ 2 ≤ (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hdn 2
      have hwt := one_add_sq_le_sq_add_two_mul_sq (μ 0) (Int.one_le_abs hk')
      have hk4 : (μ 1 : ℝ) ^ 4 ≤ (K : ℝ) ^ 4 := by
        have hkK : |(μ 1 : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hle
        have hk2 : (μ 1 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hkK 2
        rw [show (μ 1 : ℝ) ^ 4 = ((μ 1 : ℝ) ^ 2) ^ 2 by ring,
          show (K : ℝ) ^ 4 = ((K : ℝ) ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg _) hk2 2
      rw [norm_invDAlphaSymbol_sq μ hker' hk']
      have hnum_le : ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 ≤
          ω ^ 2 * (μ 0 : ℝ) ^ 2 * (K : ℝ) ^ 4 := by gcongr
      have hrat_le : ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 / (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2 ≤
          ω ^ 2 * (μ 0 : ℝ) ^ 2 * (K : ℝ) ^ 4 / (denomReal m ω μ ^ 2) ^ 2 :=
        div_le_div₀ (by positivity) hnum_le (pow_pos hden_pos 2) hdn2
      have hmul : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) *
            (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 / (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2) ≤
          ω ^ 2 * (K : ℝ) ^ 4 * ((invQ m ω μ + 2 * invR m ω μ) * invQ m ω μ) := by
        calc (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) *
              (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (μ 1 : ℝ) ^ 4 / (‖linWaveSymbol m ω α μ‖ ^ 2) ^ 2)
            ≤ ((μ 0 : ℝ) ^ 2 + 2 * (μ 1 : ℝ) ^ 2) *
                (ω ^ 2 * (μ 0 : ℝ) ^ 2 * (K : ℝ) ^ 4 / (denomReal m ω μ ^ 2) ^ 2) :=
              mul_le_mul hwt hrat_le (by positivity) (by positivity)
          _ = ω ^ 2 * (K : ℝ) ^ 4 * ((invQ m ω μ + 2 * invR m ω μ) * invQ m ω μ) := by
              rw [invQ_def, invR_def]; ring
      have hbd1 : (invQ m ω μ + 2 * invR m ω μ) * invQ m ω μ ≤ 3 * C₀ ^ 2 := by
        have hqnn : 0 ≤ invQ m ω μ := by rw [invQ_def]; positivity
        have hrnn : 0 ≤ invR m ω μ := by rw [invR_def]; positivity
        calc (invQ m ω μ + 2 * invR m ω μ) * invQ m ω μ
            ≤ (C₀ + 2 * C₀) * C₀ := by gcongr
          _ = 3 * C₀ ^ 2 := by ring
      have hfin : ω ^ 2 * (K : ℝ) ^ 4 * (3 * C₀ ^ 2) ≤ C ^ 2 := by
        have hsub : (Real.sqrt 3 * (K : ℝ) ^ 2 * C₀ * ω) ^ 2 =
            ω ^ 2 * (K : ℝ) ^ 4 * (3 * C₀ ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← pow_mul]; ring
        rw [← hsub]
        have hle_c : Real.sqrt 3 * (K : ℝ) ^ 2 * C₀ * ω ≤ C := by dsimp [C]; nlinarith
        exact pow_le_pow_left₀ (by positivity) hle_c 2
      exact hmul.trans ((mul_le_mul_of_nonneg_left hbd1 (by positivity)).trans hfin)
    have hb := normWeight_step_invDAlphaSymbol_pt (s := s) hC_pos μ hpt hker
    rw [norm_mul, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (by ring)
  · simp [hle]

/-- Shifted derivative operator `∂_α L_{ω, α}^{-1} : WaveV (s - 1) →L[ℝ] WaveV s`. -/
def linWaveInvDAlphaPred (m ω α s : ℝ) : WaveV (s - 1) →L[ℝ] WaveV s :=
  (waveVInclusion (by linarith : s ≤ (s - 1) + 1)).comp (linWaveInvDAlpha m ω α (s - 1))

theorem linWaveInvDAlphaPred_def (m ω α s : ℝ) :
    linWaveInvDAlphaPred m ω α s =
      (waveVInclusion (by linarith : s ≤ (s - 1) + 1)).comp (linWaveInvDAlpha m ω α (s - 1)) :=
  rfl

@[simp] theorem linWaveInvDAlphaPred_coeff {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα : 0 < α)
    (s : ℝ) (v : WaveV (s - 1)) (μ : Fin 2 → ℤ) :
    (linWaveInvDAlphaPred m ω α s v).1.coeff μ = invDAlphaSymbol m ω α μ * v.1.coeff μ := by
  rw [linWaveInvDAlphaPred_def, ContinuousLinearMap.comp_apply, waveVInclusion_coeff,
    linWaveInvDAlpha_coeff hm hω hα]

private lemma fst_sq_div_norm_linWaveSymbol_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) {μ : Fin 2 → ℤ} (hk : μ 1 ≠ 0) :
    (μ 0 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ≤
      max (2 / ω ^ 2) (Real.sqrt (2 * (1 + m)) / (ω ^ 2 * α)) := by
  have hk1 : (1 : ℝ) ≤ (μ 1 : ℝ) ^ 2 := one_le_sq_of_ne_zero (μ 1) hk
  have hnorm_pos : 0 < ‖linWaveSymbol m ω α μ‖ := norm_pos_iff.2 (linWaveSymbol_ne_zero hm hω hα hk)
  by_cases hreg : 2 * ((μ 1 : ℝ) ^ 2 + m) ≤ ω ^ 2 * (μ 0 : ℝ) ^ 2
  · refine le_trans ?_ (le_max_left _ _)
    have hlow : ω ^ 2 * (μ 0 : ℝ) ^ 2 ≤ 2 * |denomReal m ω μ| := by
      have hkmp : 0 < (μ 1 : ℝ) ^ 2 + m := by positivity
      have hre : -denomReal m ω μ = ω ^ 2 * (μ 0 : ℝ) ^ 2 - ((μ 1 : ℝ) ^ 2 + m) := by
        rw [denomReal_def]; ring
      have : ω ^ 2 * (μ 0 : ℝ) ^ 2 ≤ 2 * (-denomReal m ω μ) := by linarith
      exact this.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) zero_le_two)
    have hnd : |denomReal m ω μ| ≤ ‖linWaveSymbol m ω α μ‖ := by
      refine (pow_le_pow_iff_left₀ (abs_nonneg _) hnorm_pos.le two_ne_zero).1 ?_
      rw [sq_abs, normSq_linWaveSymbol_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rw [div_le_div_iff₀ hnorm_pos (by positivity)]
    nlinarith [sq_pos_of_pos hω]
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hreg
    have hkmp : (μ 1 : ℝ) ^ 2 + m ≤ (1 + m) * (μ 1 : ℝ) ^ 2 := by nlinarith [hk1, hm]
    have hnk : ω ^ 2 * (μ 0 : ℝ) ^ 2 ≤ 2 * (1 + m) * (μ 1 : ℝ) ^ 2 := by linarith
    have hk4 : (μ 1 : ℝ) ^ 2 ≤ (μ 1 : ℝ) ^ 4 := by nlinarith [hk1]
    have hsq_bd : (ω ^ 2 * α * (μ 0 : ℝ) ^ 2) ^ 2 ≤
        2 * (1 + m) * (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
      calc (ω ^ 2 * α * (μ 0 : ℝ) ^ 2) ^ 2
          = ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * (ω ^ 2 * (μ 0 : ℝ) ^ 2) := by ring
        _ ≤ ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * (2 * (1 + m) * (μ 1 : ℝ) ^ 2) := by gcongr
        _ ≤ ω ^ 2 * α ^ 2 * (μ 0 : ℝ) ^ 2 * (2 * (1 + m) * (μ 1 : ℝ) ^ 4) := by
            have : (0 : ℝ) ≤ 2 * (1 + m) := by linarith
            gcongr
        _ = 2 * (1 + m) * (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by ring
    have hnorm_bd : (ω ^ 2 * α * (μ 0 : ℝ) ^ 2) ^ 2 ≤
        (Real.sqrt (2 * (1 + m)) * ‖linWaveSymbol m ω α μ‖) ^ 2 := by
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by linarith), normSq_linWaveSymbol_eq]
      exact hsq_bd.trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by linarith))
    have hlin : ω ^ 2 * α * (μ 0 : ℝ) ^ 2 ≤
        Real.sqrt (2 * (1 + m)) * ‖linWaveSymbol m ω α μ‖ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hnorm_bd
    rw [div_le_div_iff₀ hnorm_pos (by positivity)]
    linarith

private lemma abs_fst_mul_snd_sq_div_norm_linWaveSymbol_le {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) (μ : Fin 2 → ℤ) (hk : μ 1 ≠ 0) :
    |(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2 / ‖linWaveSymbol m ω α μ‖ ≤ 1 / (ω * α) := by
  have hnorm_pos : 0 < ‖linWaveSymbol m ω α μ‖ := norm_pos_iff.2 (linWaveSymbol_ne_zero hm hω hα hk)
  have him : ω * α * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2) ≤ ‖linWaveSymbol m ω α μ‖ := by
    have hsq : (ω * α * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2)) ^ 2 ≤ ‖linWaveSymbol m ω α μ‖ ^ 2 := by
      rw [normSq_linWaveSymbol_eq]
      have heq : (ω * α * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2)) ^ 2 =
          (ω * α * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
      rw [heq]; exact le_add_of_nonneg_left (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by positivity) hnorm_pos.le two_ne_zero).1 hsq
  rw [div_le_div_iff₀ hnorm_pos (by positivity), one_mul]
  linarith

/-- Joint continuity of `(ω, α) ↦ linWaveInv m ω α s` in operator norm on
`(0, ∞) × (0, ∞)`. -/
theorem continuousOn_linWaveInv {m : ℝ} (hm : 0 < m) (s : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ linWaveInv m q.1 q.2 s) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  rintro ⟨ω₀, α₀⟩ ⟨hω₀, hα₀⟩
  rw [Set.mem_Ioi] at hω₀ hα₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let A : ℝ := max (2 / ω₀ ^ 2) (Real.sqrt (2 * (1 + m)) / (ω₀ ^ 2 * α₀))
  let B : ℝ := invGlobalBound (ω₀ / 2) (α₀ / 2)
  let Cω : ℝ := B * (3 * ω₀ * A + 1 / ω₀)
  let Cα : ℝ := B * (2 / α₀)
  have hA : 0 ≤ A := le_trans (by positivity) (le_max_left _ _)
  have hB : 0 ≤ B := invGlobalBound_nonneg _ _
  have hCω : 0 ≤ Cω := by positivity
  have hCα : 0 ≤ Cα := by positivity
  let U : Set (ℝ × ℝ) := Set.Ioo (ω₀ / 2) (2 * ω₀) ×ˢ Set.Ioo (α₀ / 2) (2 * α₀)
  have hU : U ∈ 𝓝 (ω₀, α₀) := IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_Ioo)
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlim : Tendsto (fun q : ℝ × ℝ ↦ Cω * |q.1 - ω₀| + Cα * |q.2 - α₀|) (𝓝 (ω₀, α₀)) (𝓝 0) := by
    have ht1 : Tendsto (fun q : ℝ × ℝ ↦ Cω * |q.1 - ω₀|) (𝓝 (ω₀, α₀)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Cω)).mul
        ((continuous_abs.comp (continuous_fst.sub (continuous_const (y := ω₀)))).tendsto (ω₀, α₀))
    have ht2 : Tendsto (fun q : ℝ × ℝ ↦ Cα * |q.2 - α₀|) (𝓝 (ω₀, α₀)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Cα)).mul
        ((continuous_abs.comp (continuous_snd.sub (continuous_const (y := α₀)))).tendsto (ω₀, α₀))
    simpa using ht1.add ht2
  filter_upwards [hU, hlim.eventually (gt_mem_nhds hε)] with ⟨ω, α⟩ hqU hbd_ε
  rcases hqU with ⟨⟨hωl, hωu⟩, ⟨hαl, hαu⟩⟩
  have hω : 0 < ω := by linarith
  have hα : 0 < α := by linarith
  change dist (linWaveInv m ω α s) (linWaveInv m ω₀ α₀ s) < ε
  rw [dist_eq_norm]
  have hop : ‖linWaveInv m ω α s - linWaveInv m ω₀ α₀ s‖ ≤ Cω * |ω - ω₀| + Cα * |α - α₀| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine norm_le_of_weighted_bound (by positivity) v.1
      ((linWaveInv m ω α s - linWaveInv m ω₀ α₀ s) v).1 fun μ ↦ ?_
    change PeriodicBox.normWeight box2PiLen (s + 1) μ *
        ‖(linWaveInv m ω α s v).1.coeff μ - (linWaveInv m ω₀ α₀ s v).1.coeff μ‖ ≤
      (Cω * |ω - ω₀| + Cα * |α - α₀|) * (PeriodicBox.normWeight box2PiLen s μ * ‖v.1.coeff μ‖)
    rw [linWaveInv_coeff hm hω hα, linWaveInv_coeff hm hω₀ hα₀, ← sub_mul, norm_mul]
    suffices hsym : PeriodicBox.normWeight box2PiLen (s + 1) μ *
        ‖invSymbol m ω α μ - invSymbol m ω₀ α₀ μ‖ ≤
        (Cω * |ω - ω₀| + Cα * |α - α₀|) * PeriodicBox.normWeight box2PiLen s μ by
      calc PeriodicBox.normWeight box2PiLen (s + 1) μ *
            (‖invSymbol m ω α μ - invSymbol m ω₀ α₀ μ‖ * ‖v.1.coeff μ‖)
          = (PeriodicBox.normWeight box2PiLen (s + 1) μ *
              ‖invSymbol m ω α μ - invSymbol m ω₀ α₀ μ‖) * ‖v.1.coeff μ‖ := by ring
        _ ≤ ((Cω * |ω - ω₀| + Cα * |α - α₀|) * PeriodicBox.normWeight box2PiLen s μ) *
              ‖v.1.coeff μ‖ := mul_le_mul_of_nonneg_right hsym (norm_nonneg _)
        _ = (Cω * |ω - ω₀| + Cα * |α - α₀|) *
              (PeriodicBox.normWeight box2PiLen s μ * ‖v.1.coeff μ‖) := by ring
    by_cases hker : isKernelMode μ
    · simp only [invSymbol_def, hker, true_or, ↓reduceIte, sub_self, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) (PeriodicBox.normWeight_nonneg _ _ _)
    · by_cases hk : μ 1 = 0
      · simp only [invSymbol_def, hk, or_true, ↓reduceIte, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (by positivity) (PeriodicBox.normWeight_nonneg _ _ _)
      · have hne : linWaveSymbol m ω α μ ≠ 0 := linWaveSymbol_ne_zero hm hω hα hk
        have hne₀ : linWaveSymbol m ω₀ α₀ μ ≠ 0 := linWaveSymbol_ne_zero hm hω₀ hα₀ hk
        have hsym_eq : invSymbol m ω α μ - invSymbol m ω₀ α₀ μ =
            (linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ) /
              (linWaveSymbol m ω α μ * linWaveSymbol m ω₀ α₀ μ) := by
          have h0 : ¬ (isKernelMode μ ∨ μ 1 = 0) := by tauto
          simp only [invSymbol_def, ite_eq_right h0, inv_sub_inv hne hne₀]
        have hdiff_sym : linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ =
            (((ω ^ 2 - ω₀ ^ 2) * (μ 0 : ℝ) ^ 2 : ℝ) : ℂ) +
              Complex.I * ((((ω₀ - ω) * α₀ + ω * (α₀ - α)) * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 : ℝ) :
                ℂ) := by
          rw [linWaveSymbol_def, linWaveSymbol_def]
          push_cast; ring
        have hdiff_norm : ‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ ≤
            |ω - ω₀| * (3 * ω₀) * (μ 0 : ℝ) ^ 2 +
              (|ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀|) * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2) := by
          have hn1 : ‖(((ω ^ 2 - ω₀ ^ 2) * (μ 0 : ℝ) ^ 2 : ℝ) : ℂ)‖ ≤
              |ω - ω₀| * (3 * ω₀) * (μ 0 : ℝ) ^ 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (sq_nonneg (μ 0 : ℝ)),
              show ω ^ 2 - ω₀ ^ 2 = (ω - ω₀) * (ω + ω₀) by ring, abs_mul]
            have hadd : |ω + ω₀| ≤ 3 * ω₀ := by
              rw [abs_of_pos (by linarith)]; linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hadd (abs_nonneg _))
              (sq_nonneg _)
          have hn2 : ‖Complex.I * ((((ω₀ - ω) * α₀ + ω * (α₀ - α)) * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2 :
              ℝ) : ℂ)‖ ≤ (|ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀|) * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (μ 1 : ℝ)), mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc |(ω₀ - ω) * α₀ + ω * (α₀ - α)|
                ≤ |(ω₀ - ω) * α₀| + |ω * (α₀ - α)| := abs_add_le _ _
              _ = |ω - ω₀| * α₀ + ω * |α - α₀| := by
                  rw [abs_mul, abs_mul, abs_sub_comm ω₀ ω, abs_sub_comm α₀ α,
                    abs_of_pos hα₀, abs_of_pos hω]
              _ ≤ |ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀| := by gcongr
          rw [hdiff_sym]
          exact (norm_add_le _ _).trans (add_le_add hn1 hn2)
        have hstep1 : PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖linWaveSymbol m ω α μ‖⁻¹ ≤
            B * PeriodicBox.normWeight box2PiLen s μ := by
          have hb := normWeight_step_invSymbol_pt (s := s) hB μ (fun _ hk' ↦ by
            have h1 : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) / ‖linWaveSymbol m ω α μ‖ ^ 2 ≤
                (invGlobalBound ω α) ^ 2 := by
              rw [invGlobalBound_def, Real.sq_sqrt (by positivity)]
              have hk1 : (1 : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
              simpa using one_add_sq_div_normSq_le hm hω hα hk' zero_lt_one hk1
            have h2 := invGlobalBound_antitone (half_pos hω₀) (half_pos hα₀) hωl.le hαl.le
            exact h1.trans (pow_le_pow_left₀ (invGlobalBound_nonneg _ _) h2 2)) hker
          have h0 : ¬ (isKernelMode μ ∨ μ 1 = 0) := by tauto
          simpa [invSymbol_def, h0] using hb
        have hstep2 : ‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ /
            ‖linWaveSymbol m ω₀ α₀ μ‖ ≤ (3 * ω₀ * A + 1 / ω₀) * |ω - ω₀| + (2 / α₀) * |α - α₀| := by
          have hnorm₀_pos : 0 < ‖linWaveSymbol m ω₀ α₀ μ‖ := norm_pos_iff.2 hne₀
          have hq1 := fst_sq_div_norm_linWaveSymbol_le hm hω₀ hα₀ hk
          have hq2 := abs_fst_mul_snd_sq_div_norm_linWaveSymbol_le hm hω₀ hα₀ μ hk
          calc ‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ / ‖linWaveSymbol m ω₀ α₀ μ‖
              ≤ (|ω - ω₀| * (3 * ω₀) * (μ 0 : ℝ) ^ 2 +
                  (|ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀|) * (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2)) /
                    ‖linWaveSymbol m ω₀ α₀ μ‖ := div_le_div_of_nonneg_right hdiff_norm hnorm₀_pos.le
            _ = |ω - ω₀| * (3 * ω₀) * ((μ 0 : ℝ) ^ 2 / ‖linWaveSymbol m ω₀ α₀ μ‖) +
                  (|ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀|) *
                    (|(μ 0 : ℝ)| * (μ 1 : ℝ) ^ 2 / ‖linWaveSymbol m ω₀ α₀ μ‖) := by ring
            _ ≤ |ω - ω₀| * (3 * ω₀) * A +
                  (|ω - ω₀| * α₀ + 2 * ω₀ * |α - α₀|) * (1 / (ω₀ * α₀)) := by gcongr
            _ = (3 * ω₀ * A + 1 / ω₀) * |ω - ω₀| + (2 / α₀) * |α - α₀| := by
                field_simp [hω₀.ne', hα₀.ne']; ring
        rw [hsym_eq, norm_div, norm_mul, div_eq_mul_inv, mul_inv,
          show PeriodicBox.normWeight box2PiLen (s + 1) μ *
              (‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ *
                (‖linWaveSymbol m ω α μ‖⁻¹ * ‖linWaveSymbol m ω₀ α₀ μ‖⁻¹)) =
            (PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖linWaveSymbol m ω α μ‖⁻¹) *
              (‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ /
                ‖linWaveSymbol m ω₀ α₀ μ‖) by rw [div_eq_mul_inv]; ring]
        calc (PeriodicBox.normWeight box2PiLen (s + 1) μ * ‖linWaveSymbol m ω α μ‖⁻¹) *
              (‖linWaveSymbol m ω₀ α₀ μ - linWaveSymbol m ω α μ‖ / ‖linWaveSymbol m ω₀ α₀ μ‖)
            ≤ (B * PeriodicBox.normWeight box2PiLen s μ) *
                ((3 * ω₀ * A + 1 / ω₀) * |ω - ω₀| + (2 / α₀) * |α - α₀|) :=
              mul_le_mul hstep1 hstep2 (by positivity)
                (mul_nonneg hB (PeriodicBox.normWeight_nonneg _ _ _))
          _ = (Cω * |ω - ω₀| + Cα * |α - α₀|) * PeriodicBox.normWeight box2PiLen s μ := by
              dsimp [Cω, Cα]; ring
  exact hop.trans_lt hbd_ε

/-- Joint continuity of `(ω, α) ↦ linWaveInvPred m ω α s` in operator norm on
`(0, ∞) × (0, ∞)`. -/
theorem continuousOn_linWaveInvPred {m : ℝ} (hm : 0 < m) (s : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ ↦ linWaveInvPred m q.1 q.2 s) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have hcomp : (fun q : ℝ × ℝ ↦ linWaveInvPred m q.1 q.2 s) =
      (ContinuousLinearMap.compL ℝ (WaveV (s - 1)) (WaveV ((s - 1) + 1)) (WaveV s)
        (waveVInclusion (by linarith : s ≤ (s - 1) + 1))) ∘
          (fun q : ℝ × ℝ ↦ linWaveInv m q.1 q.2 (s - 1)) := by
    ext q v μ; simp [linWaveInvPred_def]
  rw [hcomp]
  exact ((ContinuousLinearMap.compL ℝ (WaveV (s - 1)) (WaveV ((s - 1) + 1)) (WaveV s)
    (waveVInclusion (by linarith : s ≤ (s - 1) + 1))).continuous).comp_continuousOn
      (continuousOn_linWaveInv hm (s - 1))

/-- Operator-norm Fréchet differentiability of `α ↦ linWaveInv m ω α s` at any `α₀ > 0`
with exact derivative `linWaveInvDAlpha m ω α₀ s`. -/
theorem hasDerivAt_linWaveInv {m ω α₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα₀ : 0 < α₀) (s : ℝ) :
    HasDerivAt (fun α ↦ linWaveInv m ω α s) (linWaveInvDAlpha m ω α₀ s) α₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (1 / α₀) ^ 2 * invGlobalBound ω (α₀ / 2)
  have hM_nn : 0 ≤ M := mul_nonneg (sq_nonneg _) (invGlobalBound_nonneg _ _)
  let δ : ℝ := if hM : 0 < M then min (α₀ / 2) (ε / M) else α₀ / 2
  have hδ : 0 < δ := by
    dsimp [δ]; split_ifs with hM
    · exact lt_min (half_pos hα₀) (div_pos hε hM)
    · exact half_pos hα₀
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
  have hlt_half : |h| < α₀ / 2 := by
    refine hh.trans_le ?_
    dsimp [δ]; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hα : 0 < α₀ + h := by linarith [(abs_lt.1 hlt_half).1]
  have hα_half : α₀ / 2 < α₀ + h := by linarith [(abs_lt.1 hlt_half).1]
  have hnorm_le : ‖linWaveInv m ω (α₀ + h) s - linWaveInv m ω α₀ s -
      h • linWaveInvDAlpha m ω α₀ s‖ ≤ M * |h| ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    refine norm_le_of_weighted_bound (by positivity) v.1
      ((linWaveInv m ω (α₀ + h) s - linWaveInv m ω α₀ s -
        h • linWaveInvDAlpha m ω α₀ s) v).1 fun μ ↦ ?_
    change PeriodicBox.normWeight box2PiLen (s + 1) μ *
        ‖(linWaveInv m ω (α₀ + h) s v).1.coeff μ - (linWaveInv m ω α₀ s v).1.coeff μ -
          h * (linWaveInvDAlpha m ω α₀ s v).1.coeff μ‖ ≤ _
    rw [linWaveInv_coeff hm hω hα, linWaveInv_coeff hm hω hα₀,
      linWaveInvDAlpha_coeff hm hω hα₀]
    have hcoeff : invSymbol m ω (α₀ + h) μ * v.1.coeff μ - invSymbol m ω α₀ μ * v.1.coeff μ -
        (h : ℂ) * (invDAlphaSymbol m ω α₀ μ * v.1.coeff μ) =
        (invSymbol m ω (α₀ + h) μ - invSymbol m ω α₀ μ -
          (h : ℂ) * invDAlphaSymbol m ω α₀ μ) * v.1.coeff μ := by ring
    rw [hcoeff, norm_mul, ← mul_assoc]
    have hsym_bd : PeriodicBox.normWeight box2PiLen (s + 1) μ *
        ‖invSymbol m ω (α₀ + h) μ - invSymbol m ω α₀ μ -
          (h : ℂ) * invDAlphaSymbol m ω α₀ μ‖ ≤
          M * |h| ^ 2 * PeriodicBox.normWeight box2PiLen s μ := by
      by_cases hker : isKernelMode μ
      · simp only [invSymbol_def, invDAlphaSymbol_def, hker, true_or, ↓reduceIte, sub_self,
          mul_zero, norm_zero]
        exact mul_nonneg (mul_nonneg hM_nn (sq_nonneg _)) (PeriodicBox.normWeight_nonneg _ _ _)
      · by_cases hk : μ 1 = 0
        · simp only [invSymbol_def, invDAlphaSymbol_def, hk, or_true, ↓reduceIte, sub_self,
            mul_zero, norm_zero]
          exact mul_nonneg (mul_nonneg hM_nn (sq_nonneg _)) (PeriodicBox.normWeight_nonneg _ _ _)
        · have h0 : ¬ (isKernelMode μ ∨ μ 1 = 0) := by tauto
          have hne : linWaveSymbol m ω (α₀ + h) μ ≠ 0 := linWaveSymbol_ne_zero hm hω hα hk
          have hne₀ : linWaveSymbol m ω α₀ μ ≠ 0 := linWaveSymbol_ne_zero hm hω hα₀ hk
          let z : ℝ := ω * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2
          have hdiff : linWaveSymbol m ω (α₀ + h) μ - linWaveSymbol m ω α₀ μ =
              (h : ℂ) * Complex.I * (z : ℂ) := by
            rw [linWaveSymbol_def, linWaveSymbol_def]
            dsimp [z]; push_cast; ring
          have hsym_rem : invSymbol m ω (α₀ + h) μ - invSymbol m ω α₀ μ -
              (h : ℂ) * invDAlphaSymbol m ω α₀ μ =
              (h : ℂ) ^ 2 * (Complex.I * (z : ℂ)) ^ 2 /
                (linWaveSymbol m ω (α₀ + h) μ * linWaveSymbol m ω α₀ μ ^ 2) := by
            simp only [invSymbol_def, invDAlphaSymbol_def, ite_eq_right h0]
            have hadd : linWaveSymbol m ω (α₀ + h) μ =
                linWaveSymbol m ω α₀ μ + (h : ℂ) * Complex.I * (z : ℂ) := by
              linear_combination hdiff
            dsimp [z] at hadd ⊢
            rw [hadd] at hne ⊢
            field_simp [hne, hne₀]
            ring
          have hz_le : |z| / ‖linWaveSymbol m ω α₀ μ‖ ≤ 1 / α₀ := by
            have hnorm₀_pos : 0 < ‖linWaveSymbol m ω α₀ μ‖ := norm_pos_iff.2 hne₀
            have hsq : (α₀ * |z|) ^ 2 ≤ ‖linWaveSymbol m ω α₀ μ‖ ^ 2 := by
              rw [normSq_linWaveSymbol_eq]
              have heq : (α₀ * |z|) ^ 2 = (ω * α₀ * (μ 0 : ℝ) * (μ 1 : ℝ) ^ 2) ^ 2 := by
                dsimp [z]; rw [mul_pow, sq_abs]; ring
              rw [heq]; exact le_add_of_nonneg_left (sq_nonneg _)
            have hlin : α₀ * |z| ≤ ‖linWaveSymbol m ω α₀ μ‖ :=
              (pow_le_pow_iff_left₀ (by positivity) hnorm₀_pos.le two_ne_zero).1 hsq
            rw [div_le_div_iff₀ hnorm₀_pos hα₀, one_mul]
            linarith
          have hstep1 : PeriodicBox.normWeight box2PiLen (s + 1) μ *
              ‖linWaveSymbol m ω (α₀ + h) μ‖⁻¹ ≤
                invGlobalBound ω (α₀ / 2) * PeriodicBox.normWeight box2PiLen s μ := by
            have hBnn := invGlobalBound_nonneg ω (α₀ / 2)
            have hb := normWeight_step_invSymbol_pt (s := s) hBnn μ (fun _ hk' ↦ by
              have h1 : (1 + (μ 0 : ℝ) ^ 2 + (μ 1 : ℝ) ^ 2) /
                  ‖linWaveSymbol m ω (α₀ + h) μ‖ ^ 2 ≤ (invGlobalBound ω (α₀ + h)) ^ 2 := by
                rw [invGlobalBound_def, Real.sq_sqrt (by positivity)]
                have hk1 : (1 : ℝ) ≤ |(μ 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk'
                simpa using one_add_sq_div_normSq_le hm hω hα hk' zero_lt_one hk1
              have h2 := invGlobalBound_antitone hω (half_pos hα₀) le_rfl hα_half.le
              exact h1.trans (pow_le_pow_left₀ (invGlobalBound_nonneg _ _) h2 2)) hker
            simpa [invSymbol_def, h0] using hb
          have hrem_norm : ‖invSymbol m ω (α₀ + h) μ - invSymbol m ω α₀ μ -
              (h : ℂ) * invDAlphaSymbol m ω α₀ μ‖ ≤
              |h| ^ 2 * (1 / α₀) ^ 2 * ‖linWaveSymbol m ω (α₀ + h) μ‖⁻¹ := by
            rw [hsym_rem]
            simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, one_mul,
              Real.norm_eq_abs]
            have hnorm₀_pos : 0 < ‖linWaveSymbol m ω α₀ μ‖ := norm_pos_iff.2 hne₀
            have hnorm_pos : 0 < ‖linWaveSymbol m ω (α₀ + h) μ‖ := norm_pos_iff.2 hne
            rw [show |h| ^ 2 * |z| ^ 2 / (‖linWaveSymbol m ω (α₀ + h) μ‖ *
                ‖linWaveSymbol m ω α₀ μ‖ ^ 2) =
              |h| ^ 2 * (|z| / ‖linWaveSymbol m ω α₀ μ‖) ^ 2 *
                ‖linWaveSymbol m ω (α₀ + h) μ‖⁻¹ by
                rw [div_pow]; field_simp [hnorm_pos.ne', hnorm₀_pos.ne']]
            gcongr
          have hwnn : 0 ≤ PeriodicBox.normWeight box2PiLen (s + 1) μ :=
            PeriodicBox.normWeight_nonneg _ _ _
          calc PeriodicBox.normWeight box2PiLen (s + 1) μ *
                ‖invSymbol m ω (α₀ + h) μ - invSymbol m ω α₀ μ -
                  (h : ℂ) * invDAlphaSymbol m ω α₀ μ‖
              ≤ PeriodicBox.normWeight box2PiLen (s + 1) μ *
                  (|h| ^ 2 * (1 / α₀) ^ 2 * ‖linWaveSymbol m ω (α₀ + h) μ‖⁻¹) :=
                mul_le_mul_of_nonneg_left hrem_norm hwnn
            _ = |h| ^ 2 * (1 / α₀) ^ 2 *
                  (PeriodicBox.normWeight box2PiLen (s + 1) μ *
                    ‖linWaveSymbol m ω (α₀ + h) μ‖⁻¹) := by ring
            _ ≤ |h| ^ 2 * (1 / α₀) ^ 2 *
                  (invGlobalBound ω (α₀ / 2) * PeriodicBox.normWeight box2PiLen s μ) := by
                gcongr
            _ = M * |h| ^ 2 * PeriodicBox.normWeight box2PiLen s μ := by dsimp [M]; ring
    exact (mul_le_mul_of_nonneg_right hsym_bd (norm_nonneg _)).trans_eq (by ring)
  have hle_eps : M * |h| ^ 2 ≤ ε * ‖h‖ := by
    rw [Real.norm_eq_abs]
    by_cases hM : 0 < M
    · have hlt_e : |h| < ε / M := by
        refine hh.trans_le ?_
        dsimp [δ]; split_ifs; exact min_le_right _ _
      have hm_le : M * |h| ≤ ε := (lt_div_iff₀' hM).1 hlt_e |>.le
      calc M * |h| ^ 2 = (M * |h|) * |h| := by ring
        _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hm_le (abs_nonneg h)
    · have hM0 : M = 0 := le_antisymm (not_lt.1 hM) hM_nn
      rw [hM0, zero_mul]
      exact mul_nonneg hε.le (abs_nonneg h)
  exact (hnorm_le.trans hle_eps).trans_eq' (by simp [sub_eq_add_neg])

/-- Operator-norm Fréchet differentiability of `α ↦ linWaveInvPred m ω α s` at any `α₀ > 0`
with exact derivative `linWaveInvDAlphaPred m ω α₀ s`. -/
theorem hasDerivAt_linWaveInvPred {m ω α₀ : ℝ} (hm : 0 < m) (hω : 0 < ω) (hα₀ : 0 < α₀)
    (s : ℝ) :
    HasDerivAt (fun α ↦ linWaveInvPred m ω α s) (linWaveInvDAlphaPred m ω α₀ s) α₀ := by
  let L : (WaveV (s - 1) →L[ℝ] WaveV ((s - 1) + 1)) →L[ℝ] (WaveV (s - 1) →L[ℝ] WaveV s) :=
    ContinuousLinearMap.compL ℝ (WaveV (s - 1)) (WaveV ((s - 1) + 1)) (WaveV s)
      (waveVInclusion (by linarith : s ≤ (s - 1) + 1))
  have h := L.hasFDerivAt.comp_hasDerivAt α₀ (hasDerivAt_linWaveInv hm hω hα₀ (s - 1))
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun α ↦ ?_)).congr_deriv ?_
  · ext v μ; simp [L, linWaveInvPred_def]
  · ext v μ; simp [L, linWaveInvDAlphaPred_def]
end ParameterRegularity
/-! ### 5. Concrete `[Nontrivial]` Witnesses -/
section Witnesses
/-- Non-degeneracy witness: `linWaveInv m ω α s` acts non-trivially on the `WaveV` mode
`sin(2t) sin(x)` whenever `m, ω, α > 0`. -/
theorem linWaveInv_sinSinMode_two_one_ne_zero {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) (s : ℝ) :
    linWaveInv m ω α s ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩ ≠ 0 := by
  intro h
  have hc := congrArg (fun w : WaveV (s + 1) ↦ w.1.coeff ![2, 1]) h
  rw [linWaveInv_coeff hm hω hα, invSymbol_def] at hc
  have h0 : ¬ (isKernelMode ![2, 1] ∨ (![2, 1] : Fin 2 → ℤ) 1 = 0) := by
    simp [isKernelMode_def]
  rw [ite_eq_right h0] at hc
  simp only [sinSinMode_coeff, Submodule.coe_zero, PeriodicBox.zero_coeff, mul_eq_zero,
    inv_eq_zero] at hc
  rcases hc with hsym | hmod
  · exact linWaveSymbol_ne_zero hm hω hα (by simp) hsym
  · revert hmod; simp [funext_iff, Fin.forall_fin_two]

/-- Non-degeneracy witness for `∂_α L_{ω, α}^{-1}` on `sin(2t) sin(x)` when `m, ω, α > 0`. -/
theorem linWaveInvDAlpha_sinSinMode_two_one_ne_zero {m ω α : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (hα : 0 < α) (s : ℝ) :
    linWaveInvDAlpha m ω α s ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩ ≠
      0 := by
  intro h
  have hc := congrArg (fun w : WaveV (s + 1) ↦ w.1.coeff ![2, 1]) h
  rw [linWaveInvDAlpha_coeff hm hω hα, invDAlphaSymbol_def] at hc
  have h0 : ¬ (isKernelMode ![2, 1] ∨ (![2, 1] : Fin 2 → ℤ) 1 = 0) := by
    simp [isKernelMode_def]
  rw [ite_eq_right h0] at hc
  simp only [sinSinMode_coeff, Submodule.coe_zero, PeriodicBox.zero_coeff, mul_eq_zero,
    div_eq_zero_iff, neg_eq_zero, Complex.I_ne_zero, false_or, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff] at hc
  rcases hc with (hnum | hsym) | hmod
  · have hnum' : (ω * 2 * 1 ^ 2 : ℝ) = 0 := by exact_mod_cast hnum
    linarith
  · exact linWaveSymbol_ne_zero hm hω hα (by simp) hsym
  · revert hmod; simp [funext_iff, Fin.forall_fin_two]
end Witnesses
end Papers.arxiv_2302_12092
end
