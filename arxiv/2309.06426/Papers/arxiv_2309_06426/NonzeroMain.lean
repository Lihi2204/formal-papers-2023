module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.NonzeroModes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Return to Original Variables and Main Theorem 1 (`thm:enhancelin`)

Pointwise enhanced dissipation bounds for the physical-frame Fourier variables
$(u^1, u^2, u^3, \theta)$ in terms of initial $H^3$ weights (`lines 322–338` and `395–399`) and
the main linear enhanced dissipation theorem (Theorem 1, `thm:enhancelin`, eq. (1.10)).

## Main declarations

* `Papers.«arxiv-2309.06426».pointwise_U2_sq_le`,
  `Papers.«arxiv-2309.06426».pointwise_Theta_sq_le`,
  `Papers.«arxiv-2309.06426».pointwise_U1_sq_le`,
  `Papers.«arxiv-2309.06426».pointwise_U3_sq_le`: return estimates to original variables
  in terms of initial $H^3$ weights (`lines 322–338` and `395–399`).
* `Papers.«arxiv-2309.06426».thm_enhancelin_sq`,
  `Papers.«arxiv-2309.06426».thm_enhancelin`: Theorem 1 (`thm:enhancelin`, eq. (1.10)),
  linear enhanced dissipation on time-scales $O(\min\{\nu,\kappa\}^{-1/3})$.

## Source correspondence

* Section 1.2 (`thm:enhancelin`, eq. (1.10)), Section 2.3 (`lines 319–340`), and Section 2.4
  (`lines 392–400`) of `CZDZ-Linear3DBoussinesq.tex` (`arXiv:2309.06426`).

## Formalization notes

* Uses `repairedBetaConst` inside `nonzeroEnhanceConst`; Theorem 1 (`thm_enhancelin`) holds with
  a constant depending only on $\beta$; see `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace Papers.arxiv_2309_06426

/-! ### Return to original variables and Main Theorem 1 (`thm:enhancelin`) -/

private lemma one_le_horizNorm_of_ne_zero {k : ℤ} (hk : k ≠ 0) (l : ℤ) :
    1 ≤ horizNorm k l := by
  have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
  have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  rw [horizNorm_def, horizNormSq_def]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (l : ℝ)])

private lemma horizNorm_le_freqBracket (k : ℤ) (η : ℝ) (l : ℤ) :
    horizNorm k l ≤ freqBracket k η l := by
  rw [horizNorm_def, horizNormSq_def, freqBracket_def, freqNormSq_def]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])

private lemma exp_enhancedRate_k_sq_le {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {k : ℤ} (hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2) :
    Real.exp (-(1 / 12 : ℝ) * lam * (k : ℝ) ^ 2 * t ^ 3) ≤
      Real.exp (-(1 / 12 : ℝ) * lam * t ^ 3) := by
  apply Real.exp_le_exp.mpr
  have ht3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have hlt3 : 0 ≤ lam * t ^ 3 := mul_nonneg hlam ht3
  calc
    -(1 / 12 : ℝ) * lam * (k : ℝ) ^ 2 * t ^ 3
      = -(1 / 12 : ℝ) * (lam * t ^ 3) * (k : ℝ) ^ 2 := by ring
    _ ≤ -(1 / 12 : ℝ) * (lam * t ^ 3) * 1 := by nlinarith
    _ = -(1 / 12 : ℝ) * lam * t ^ 3 := by ring

/-- Initial symmetrized energy bound in terms of $H^3$ Fourier weights (line 326):
$\|G(0)\|^2 + \|\Gamma(0)\|^2 \le |k, l|^{-1} \langle (k,\eta,l) \rangle^3 \|U^2(0)\|^2 +
|k, l| \langle (k,\eta,l) \rangle \|\Theta(0)\|^2$. -/
theorem initial_sym_norm_sq_le {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    {U2 Q Θ : ℝ → ℂ} (hQ0 : Q 0 = -(movingSymbol 0 k η l : ℂ) * U2 0) :
    ‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2 ≤
      (horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
        horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp0 : movingSymbol 0 k η l = freqNormSq k η l := by
    rw [movingSymbol_def, freqNormSq_def]
    ring
  have hp0_pos : 0 < movingSymbol 0 k η l := movingSymbol_pos_of_ne_zero 0 hk η l
  have hG0 : ‖symG k η l Q 0‖ ^ 2 ≤
      (horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 := by
    rw [norm_sq_symG hk, hQ0, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hp0_pos.le, mul_pow]
    have hp_rpow : (movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) * (movingSymbol 0 k η l) ^ 2 =
        (movingSymbol 0 k η l) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_natCast (movingSymbol 0 k η l) 2]
      rw [← Real.rpow_add hp0_pos]
      norm_num
    have hbr : (movingSymbol 0 k η l) ^ (3 / 2 : ℝ) ≤ freqBracket k η l ^ 3 := by
      rw [hp0]
      have hle : freqNormSq k η l ≤ freqBracket k η l ^ 2 := by
        rw [freqBracket_sq]
        linarith
      calc
        (freqNormSq k η l) ^ (3 / 2 : ℝ)
          ≤ (freqBracket k η l ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (freqNormSq_nonneg k η l) hle (by norm_num)
        _ = freqBracket k η l ^ 3 := by
            rw [← Real.rpow_natCast (freqBracket k η l) 2,
              ← Real.rpow_mul (freqBracket_pos k η l).le]
            norm_num [Real.rpow_natCast]
    calc
      (horizNorm k l)⁻¹ * (movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) *
          (movingSymbol 0 k η l ^ 2 * ‖U2 0‖ ^ 2)
        = (horizNorm k l)⁻¹ *
            ((movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) * movingSymbol 0 k η l ^ 2) *
            ‖U2 0‖ ^ 2 := by ring
      _ = (horizNorm k l)⁻¹ * (movingSymbol 0 k η l) ^ (3 / 2 : ℝ) * ‖U2 0‖ ^ 2 := by
          rw [hp_rpow]
      _ ≤ (horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 := by gcongr
  have hΓ0 : ‖symGamma k η l Θ 0‖ ^ 2 ≤
      horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
    rw [norm_sq_symGamma hk]
    have hbr : (movingSymbol 0 k η l) ^ (1 / 2 : ℝ) ≤ freqBracket k η l := by
      rw [hp0]
      have hle : freqNormSq k η l ≤ freqBracket k η l ^ 2 := by
        rw [freqBracket_sq]
        linarith
      calc
        (freqNormSq k η l) ^ (1 / 2 : ℝ)
          ≤ (freqBracket k η l ^ 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (freqNormSq_nonneg k η l) hle (by norm_num)
        _ = freqBracket k η l := by
            rw [← Real.rpow_natCast (freqBracket k η l) 2,
              ← Real.rpow_mul (freqBracket_pos k η l).le]
            norm_num
    gcongr
  linarith

/-- Key symbol-bracket comparison for $k \neq 0$ (line 329):
$\langle t \rangle^2 p(t, k, \eta, l)^{-1} \le 4 \langle (k, \eta, l) \rangle^2$. -/
theorem japaneseBracket_sq_mul_movingSymbol_inv_le (t : ℝ) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ) :
    japaneseBracket t ^ 2 * (movingSymbol t k η l)⁻¹ ≤ 4 * freqBracket k η l ^ 2 := by
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (k : ℝ)]
  have hp_ge_one : 1 ≤ movingSymbol t k η l := by
    rw [movingSymbol_def]
    linarith [sq_nonneg (η - (k : ℝ) * t), sq_nonneg (l : ℝ)]
  have hbr_ge_one : 1 ≤ freqBracket k η l ^ 2 := by
    rw [freqBracket_sq]
    linarith [freqNormSq_nonneg k η l]
  have hsum_le_prod : movingSymbol t k η l + freqBracket k η l ^ 2 ≤
      2 * (movingSymbol t k η l * freqBracket k η l ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp_ge_one) (sub_nonneg.mpr hbr_ge_one)]
  have ht_le : japaneseBracket t ^ 2 ≤ 4 * (movingSymbol t k η l * freqBracket k η l ^ 2) := by
    have hsum_expanded :
        ((k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2) +
          (1 + ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2)) ≤
          2 * (movingSymbol t k η l * freqBracket k η l ^ 2) := by
      calc
        ((k : ℝ) ^ 2 + (η - (k : ℝ) * t) ^ 2 + (l : ℝ) ^ 2) +
            (1 + ((k : ℝ) ^ 2 + η ^ 2 + (l : ℝ) ^ 2))
          = movingSymbol t k η l + freqBracket k η l ^ 2 := by
            rw [movingSymbol_def, freqBracket_sq, freqNormSq_def]
        _ ≤ 2 * (movingSymbol t k η l * freqBracket k η l ^ 2) := hsum_le_prod
    rw [japaneseBracket_sq]
    have ht_kt : t ^ 2 ≤ (k : ℝ) ^ 2 * t ^ 2 := by nlinarith [sq_nonneg t]
    have hkt_split : (k : ℝ) ^ 2 * t ^ 2 ≤ 2 * η ^ 2 + 2 * (η - (k : ℝ) * t) ^ 2 := by
      nlinarith [sq_nonneg (2 * η - (k : ℝ) * t)]
    linarith [sq_nonneg (k : ℝ), sq_nonneg (l : ℝ)]
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

/-- Pointwise enhanced dissipation bound for $\|U^2(t)\|^2$ (line 327):
$\langle t \rangle^3 \|U^2(t)\|^2 \le 8 (C_\beta^{\mathrm{rep}})^2
\exp\left(-\frac{1}{12}\lambda_{\nu,\kappa} t^3\right)
\left(\langle (k,\eta,l) \rangle^6 \|U^2(0)\|^2 +
\langle (k,\eta,l) \rangle^6 \|\Theta(0)\|^2\right)$. -/
theorem pointwise_U2_sq_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    japaneseBracket t ^ 3 * ‖U2 t‖ ^ 2 ≤
      8 * repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2) := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hlam : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (k : ℝ)]
  have hkl_ge_one : 1 ≤ horizNorm k l := one_le_horizNorm_of_ne_zero hk l
  have hkl_le_br : horizNorm k l ≤ freqBracket k η l := horizNorm_le_freqBracket k η l
  have hbr_nonneg : 0 ≤ freqBracket k η l := (freqBracket_pos k η l).le
  have hU2_G : ‖U2 t‖ ^ 2 = horizNorm k l * (movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) *
      ‖symG k η l Q t‖ ^ 2 := by
    have hQt := hsol.1 t ht
    rw [norm_sq_symG hk, hQt, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hp.le, mul_pow]
    have hp_rpow : (movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) *
        ((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * movingSymbol t k η l ^ 2) = 1 := by
      conv_lhs =>
        rw [← Real.rpow_natCast (movingSymbol t k η l) 2, ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num
    calc
      ‖U2 t‖ ^ 2 = (horizNorm k l * (horizNorm k l)⁻¹) *
          ((movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) *
            ((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * movingSymbol t k η l ^ 2)) *
          ‖U2 t‖ ^ 2 := by
        rw [mul_inv_cancel₀ (ne_of_gt hkl), hp_rpow, one_mul, one_mul]
      _ = horizNorm k l * (movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) *
            ((horizNorm k l)⁻¹ * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
              (movingSymbol t k η l ^ 2 * ‖U2 t‖ ^ 2)) := by ring
  have hjt_p : japaneseBracket t ^ 3 * (movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) ≤
      8 * freqBracket k η l ^ 3 := by
    have hbase := japaneseBracket_sq_mul_movingSymbol_inv_le t hk η l
    have hjt_pos : 0 < japaneseBracket t := japaneseBracket_pos t
    have hbr_pos : 0 < freqBracket k η l := freqBracket_pos k η l
    have hrp := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    have h1 : (japaneseBracket t ^ 2 * (movingSymbol t k η l)⁻¹) ^ (3 / 2 : ℝ) =
        japaneseBracket t ^ 3 * (movingSymbol t k η l) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (japaneseBracket t) 2, ← Real.rpow_mul hjt_pos.le,
        ← Real.rpow_neg_one, ← Real.rpow_mul hp.le]
      norm_num [Real.rpow_natCast]
    have h2 : (4 * freqBracket k η l ^ 2) ^ (3 / 2 : ℝ) = 8 * freqBracket k η l ^ 3 := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (freqBracket k η l) 2, ← Real.rpow_mul hbr_pos.le]
      have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4eq, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      norm_num [Real.rpow_natCast]
    linarith
  have hQT := prop_enhancedQT hβ hν hκ hratio hk hsol ht
  have hG_le : ‖symG k η l Q t‖ ^ 2 ≤
      repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
    have hexp_k := exp_enhancedRate_k_sq_le hlam.le ht hk1
    have hle1 : ‖symG k η l Q t‖ ^ 2 ≤ ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 := by
      linarith [sq_nonneg ‖symGamma k η l Θ t‖]
    calc
      ‖symG k η l Q t‖ ^ 2
        ≤ ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 := hle1
      _ ≤ repairedBetaConst β ^ 2 *
            Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
            (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := hQT
      _ ≤ repairedBetaConst β ^ 2 *
            Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
            (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by gcongr
  have hinit := initial_sym_norm_sq_le (Θ := Θ) hk η l (hsol.1 0 le_rfl)
  have hkl_init : horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) ≤
      freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by
    have hmul : horizNorm k l *
        ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
          horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) =
        freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
          horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
      calc
        horizNorm k l *
            ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2)
          = (horizNorm k l * (horizNorm k l)⁻¹) * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by ring
        _ = freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
            rw [mul_inv_cancel₀ (ne_of_gt hkl), one_mul]
    have hkl2 : horizNorm k l ^ 2 ≤ freqBracket k η l ^ 2 := by gcongr
    have h2 : horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 ≤
        freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by
      calc
        horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2
          ≤ freqBracket k η l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by gcongr
        _ = freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by ring
    calc
      horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)
        ≤ horizNorm k l *
            ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) := by gcongr
      _ = freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
            horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := hmul
      _ ≤ freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by linarith
  calc
    japaneseBracket t ^ 3 * ‖U2 t‖ ^ 2
      = (japaneseBracket t ^ 3 * (movingSymbol t k η l) ^ (-(3 / 2 : ℝ))) *
          (horizNorm k l * ‖symG k η l Q t‖ ^ 2) := by
        rw [hU2_G]
        ring
    _ ≤ (8 * freqBracket k η l ^ 3) *
          (horizNorm k l *
            (repairedBetaConst β ^ 2 *
              Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2))) := by gcongr
    _ = 8 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          freqBracket k η l ^ 3 *
          (horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by ring
    _ ≤ 8 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          freqBracket k η l ^ 3 *
          (freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by gcongr
    _ = 8 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          (freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2) := by ring

/-- Pointwise enhanced dissipation bound for $\|\Theta(t)\|^2$ (line 337):
$\langle t \rangle \|\Theta(t)\|^2 \le 2 (C_\beta^{\mathrm{rep}})^2
\exp\left(-\frac{1}{12}\lambda_{\nu,\kappa} t^3\right)
\left(\langle (k,\eta,l) \rangle^4 \|U^2(0)\|^2 +
\langle (k,\eta,l) \rangle^2 \|\Theta(0)\|^2\right)$. -/
theorem pointwise_Theta_sq_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    japaneseBracket t * ‖Θ t‖ ^ 2 ≤
      2 * repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2) := by
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hp : 0 < movingSymbol t k η l := movingSymbol_pos_of_ne_zero t hk η l
  have hlam : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hbr_nonneg : 0 ≤ freqBracket k η l := (freqBracket_pos k η l).le
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast h1
    nlinarith [sq_abs (k : ℝ)]
  have hkl_ge_one : 1 ≤ horizNorm k l := one_le_horizNorm_of_ne_zero hk l
  have hΘ_Γ : ‖Θ t‖ ^ 2 = (horizNorm k l)⁻¹ * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
      ‖symGamma k η l Θ t‖ ^ 2 := by
    rw [norm_sq_symGamma hk]
    have hp_rpow : (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
        (movingSymbol t k η l) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
    calc
      ‖Θ t‖ ^ 2 = ((horizNorm k l)⁻¹ * horizNorm k l) *
          ((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) * (movingSymbol t k η l) ^ (1 / 2 : ℝ)) *
          ‖Θ t‖ ^ 2 := by
        rw [inv_mul_cancel₀ (ne_of_gt hkl), hp_rpow, one_mul, one_mul]
      _ = (horizNorm k l)⁻¹ * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) *
            (horizNorm k l * (movingSymbol t k η l) ^ (1 / 2 : ℝ) * ‖Θ t‖ ^ 2) := by ring
  have hjt_p : japaneseBracket t * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) ≤
      2 * freqBracket k η l := by
    have hbase := japaneseBracket_sq_mul_movingSymbol_inv_le t hk η l
    have hjt_pos : 0 < japaneseBracket t := japaneseBracket_pos t
    have hbr_pos : 0 < freqBracket k η l := freqBracket_pos k η l
    have hrp := Real.rpow_le_rpow (by positivity) hbase (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    have h1 : (japaneseBracket t ^ 2 * (movingSymbol t k η l)⁻¹) ^ (1 / 2 : ℝ) =
        japaneseBracket t * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (japaneseBracket t) 2, ← Real.rpow_mul hjt_pos.le,
        ← Real.rpow_neg_one, ← Real.rpow_mul hp.le]
      norm_num
    have h2 : (4 * freqBracket k η l ^ 2) ^ (1 / 2 : ℝ) = 2 * freqBracket k η l := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (freqBracket k η l) 2, ← Real.rpow_mul hbr_pos.le]
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4eq, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]
      norm_num
    linarith
  have hQT := prop_enhancedQT hβ hν hκ hratio hk hsol ht
  have hΓ_le : ‖symGamma k η l Θ t‖ ^ 2 ≤
      repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
    have hexp_k := exp_enhancedRate_k_sq_le hlam.le ht hk1
    have hle1 : ‖symGamma k η l Θ t‖ ^ 2 ≤ ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 := by
      linarith [sq_nonneg ‖symG k η l Q t‖]
    calc
      ‖symGamma k η l Θ t‖ ^ 2
        ≤ ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 := hle1
      _ ≤ repairedBetaConst β ^ 2 *
            Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
            (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := hQT
      _ ≤ repairedBetaConst β ^ 2 *
            Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
            (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by gcongr
  have hinit := initial_sym_norm_sq_le (Θ := Θ) hk η l (hsol.1 0 le_rfl)
  have hkl_inv_le : (horizNorm k l)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkl_ge_one
  have hkl_init : (horizNorm k l)⁻¹ * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) ≤
      freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l * ‖Θ 0‖ ^ 2 := by
    have hmul : (horizNorm k l)⁻¹ *
        ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
          horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) =
        ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
          freqBracket k η l * ‖Θ 0‖ ^ 2 := by
      calc
        (horizNorm k l)⁻¹ *
            ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2)
          = ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              ((horizNorm k l)⁻¹ * horizNorm k l) * freqBracket k η l * ‖Θ 0‖ ^ 2 := by ring
        _ = ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              freqBracket k η l * ‖Θ 0‖ ^ 2 := by
            rw [inv_mul_cancel₀ (ne_of_gt hkl), one_mul]
    have hkl_inv_sq : ((horizNorm k l)⁻¹) ^ 2 ≤ 1 := by nlinarith [inv_nonneg.mpr hkl.le]
    have h1 : ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 ≤
        freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 := by
      calc
        ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2
          ≤ 1 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 := by gcongr
        _ = freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 := by ring
    calc
      (horizNorm k l)⁻¹ * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)
        ≤ (horizNorm k l)⁻¹ *
            ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) := by gcongr
      _ = ((horizNorm k l)⁻¹) ^ 2 * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
            freqBracket k η l * ‖Θ 0‖ ^ 2 := hmul
      _ ≤ freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l * ‖Θ 0‖ ^ 2 := by linarith
  calc
    japaneseBracket t * ‖Θ t‖ ^ 2
      = (japaneseBracket t * (movingSymbol t k η l) ^ (-(1 / 2 : ℝ))) *
          ((horizNorm k l)⁻¹ * ‖symGamma k η l Θ t‖ ^ 2) := by
        rw [hΘ_Γ]
        ring
    _ ≤ (2 * freqBracket k η l) *
          ((horizNorm k l)⁻¹ *
            (repairedBetaConst β ^ 2 *
              Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2))) := by gcongr
    _ = 2 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          freqBracket k η l *
          ((horizNorm k l)⁻¹ * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by ring
    _ ≤ 2 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          freqBracket k η l *
          (freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l * ‖Θ 0‖ ^ 2) := by gcongr
    _ = 2 * repairedBetaConst β ^ 2 *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          (freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2) := by ring

/-- Squaring helper for Proposition 2.2 (`line 396`): turns the pointwise norm bound on $U$ into
a quadratic $H^3$-weighted bound. -/
theorem norm_sq_horizontal_of_prop22 {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U U2 Q Θ : ℝ → ℂ} (hQ0 : Q 0 = -(movingSymbol 0 k η l : ℂ) * U2 0)
    (hU_bound : ∀ {t : ℝ}, 0 ≤ t → ‖U t‖ ≤
      Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖U 0‖ +
          6 * repairedBetaConst β * (3 + β) *
            (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U t‖ ^ 2 ≤
      (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (‖U 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by
  have hβ_pos : 0 < β := by linarith
  have hlam : 0 < enhancedRate β ν κ := enhancedRate_pos hβ hν hκ hratio
  have hC_nonneg : 0 ≤ repairedBetaConst β := Real.sqrt_nonneg _
  have hkl : 0 < horizNorm k l := horizNorm_pos_of_ne_zero hk l
  have hk_abs_ge : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
    exact_mod_cast h1
  have hk_abs_pos : 0 < |(k : ℝ)| := by linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith [sq_abs (k : ℝ)]
  have hkl_ge_one : 1 ≤ horizNorm k l := one_le_horizNorm_of_ne_zero hk l
  have hkl_le_br : horizNorm k l ≤ freqBracket k η l := horizNorm_le_freqBracket k η l
  have hbr_ge_one : 1 ≤ freqBracket k η l := one_le_freqBracket k η l
  set C0 : ℝ := 6 * repairedBetaConst β * (3 + β) *
    (horizNorm k l) ^ (1 / 2 : ℝ) * |(k : ℝ)| ^ (-(3 / 2 : ℝ)) *
    Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)
  have hC0_nonneg : 0 ≤ C0 := by positivity
  have hsq1 : ‖U t‖ ^ 2 ≤
      Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (2 * ‖U 0‖ ^ 2 + 2 * C0 ^ 2) := by
    have h1 := hU_bound ht
    have h2 : ‖U t‖ ^ 2 ≤
        (Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
          (‖U 0‖ + C0)) ^ 2 := by gcongr
    have hexp_sq :
        (Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3)) ^ 2 =
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hab : (‖U 0‖ + C0) ^ 2 ≤ 2 * ‖U 0‖ ^ 2 + 2 * C0 ^ 2 := by
      nlinarith [sq_nonneg (‖U 0‖ - C0)]
    rw [mul_pow, hexp_sq] at h2
    calc
      ‖U t‖ ^ 2
        ≤ Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
            (‖U 0‖ + C0) ^ 2 := h2
      _ ≤ Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
            (2 * ‖U 0‖ ^ 2 + 2 * C0 ^ 2) := by gcongr
  have hC0_sq : C0 ^ 2 ≤
      36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
        (freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by
    have hkl_rpow : ((horizNorm k l) ^ (1 / 2 : ℝ)) ^ 2 = horizNorm k l := by
      rw [← Real.rpow_natCast ((horizNorm k l) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hkl.le]
      norm_num
    have hk_rpow : (|(k : ℝ)| ^ (-(3 / 2 : ℝ))) ^ 2 = |(k : ℝ)| ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast (|(k : ℝ)| ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hk_abs_pos.le]
      norm_num
    have hk_inv_le : |(k : ℝ)| ^ (-3 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hk_abs_ge (by norm_num)
    have hS0_sq : (Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) ^ 2 =
        ‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hinit := initial_sym_norm_sq_le (Θ := Θ) hk η l hQ0
    have hkl_init : horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) ≤
        freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by
      have hmul : horizNorm k l *
          ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
            horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) =
          freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
            horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
        calc
          horizNorm k l *
              ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
                horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2)
            = (horizNorm k l * (horizNorm k l)⁻¹) * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
                horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by ring
          _ = freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
                horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by
              rw [mul_inv_cancel₀ (ne_of_gt hkl), one_mul]
      have hkl2 : horizNorm k l ^ 2 ≤ freqBracket k η l ^ 2 := by gcongr
      have h2 : horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 ≤
          freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by
        calc
          horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2
            ≤ freqBracket k η l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := by gcongr
          _ = freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by ring
      calc
        horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)
          ≤ horizNorm k l *
              ((horizNorm k l)⁻¹ * freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
                horizNorm k l * freqBracket k η l * ‖Θ 0‖ ^ 2) := by gcongr
        _ = freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              horizNorm k l ^ 2 * freqBracket k η l * ‖Θ 0‖ ^ 2 := hmul
        _ ≤ freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 := by linarith
    calc
      C0 ^ 2 = 36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
          (((horizNorm k l) ^ (1 / 2 : ℝ)) ^ 2 * (|(k : ℝ)| ^ (-(3 / 2 : ℝ))) ^ 2 *
            (Real.sqrt (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) ^ 2) := by
          dsimp only [C0]
          ring
      _ = 36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
            (horizNorm k l * |(k : ℝ)| ^ (-3 : ℝ) *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by
          rw [hkl_rpow, hk_rpow, hS0_sq]
      _ ≤ 36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
            (horizNorm k l * 1 *
              (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by gcongr
      _ = 36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
            (horizNorm k l * (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2)) := by ring
      _ ≤ 36 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 *
            (freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by
          gcongr
  have hexp_k := exp_enhancedRate_k_sq_le hlam.le ht hk1
  have hcomb : 2 * ‖U 0‖ ^ 2 + 2 * C0 ^ 2 ≤
      (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
        (‖U 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by
    have hnonneg_U : 0 ≤ 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * ‖U 0‖ ^ 2 := by positivity
    have hnonneg_2 : 0 ≤ 2 * (freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
        freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by positivity
    linarith [hC0_sq]
  calc
    ‖U t‖ ^ 2
      ≤ Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
          (2 * ‖U 0‖ ^ 2 + 2 * C0 ^ 2) := hsq1
    _ ≤ Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          ((2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
            (‖U 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2)) := by gcongr
    _ = (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
          Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          (‖U 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
            freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := by ring

/-- Pointwise quadratic enhanced dissipation bound for $U^1$ (`line 397`). -/
theorem pointwise_U1_sq_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U1 t‖ ^ 2 ≤
      (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (‖U1 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) :=
  norm_sq_horizontal_of_prop22 hβ hν hκ hratio hk (hsol.1 0 le_rfl)
    (fun hs ↦ prop_enhancedu1u3_U1 hβ hν hκ hratio hk hsol hs) ht

/-- Pointwise quadratic enhanced dissipation bound for $U^3$ (`line 397`). -/
theorem pointwise_U3_sq_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U3 t‖ ^ 2 ≤
      (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (‖U3 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) :=
  norm_sq_horizontal_of_prop22 hβ hν hκ hratio hk (hsol.1 0 le_rfl)
    (fun hs ↦ prop_enhancedu1u3_U3 hβ hν hκ hratio hk hsol hs) ht

/-- Combined $\beta$-dependent constant in Theorem 1 (`thm:enhancelin`, eq. (1.10)). -/
noncomputable def nonzeroEnhanceConst (β : ℝ) : ℝ :=
  4 + 154 * repairedBetaConst β ^ 2 * (3 + β) ^ 2

/-- Combined pointwise $H^3$-weighted enhanced dissipation bound across all four components
$(U^1, U^2, U^3, \Theta)$ at every mode $(k, \eta, l)$ with $k \neq 0$. -/
theorem nonzero_mode_combined_sq_le {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) {η : ℝ} {l : ℤ}
    {U1 U2 U3 Q Θ : ℝ → ℂ} (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖U1 t‖ ^ 2 + ‖U3 t‖ ^ 2 + japaneseBracket t ^ 3 * ‖U2 t‖ ^ 2 +
        japaneseBracket t * ‖Θ t‖ ^ 2 ≤
      nonzeroEnhanceConst β *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (freqBracket k η l ^ 6 *
          (‖U1 0‖ ^ 2 + ‖U2 0‖ ^ 2 + ‖U3 0‖ ^ 2 + ‖Θ 0‖ ^ 2)) := by
  have hβ_pos : 0 < β := by linarith
  have hbr1 : 1 ≤ freqBracket k η l := one_le_freqBracket k η l
  have hbr2 : 1 ≤ freqBracket k η l ^ 2 := one_le_pow₀ hbr1
  have hbr3 : 1 ≤ freqBracket k η l ^ 3 := one_le_pow₀ hbr1
  have hbr4 : 1 ≤ freqBracket k η l ^ 4 := one_le_pow₀ hbr1
  have hbr6 : 1 ≤ freqBracket k η l ^ 6 := one_le_pow₀ hbr1
  have hbr2_le_6 : freqBracket k η l ^ 2 ≤ freqBracket k η l ^ 6 :=
    pow_le_pow_right₀ hbr1 (by norm_num)
  have hbr3_le_6 : freqBracket k η l ^ 3 ≤ freqBracket k η l ^ 6 :=
    pow_le_pow_right₀ hbr1 (by norm_num)
  have hbr4_le_6 : freqBracket k η l ^ 4 ≤ freqBracket k η l ^ 6 :=
    pow_le_pow_right₀ hbr1 (by norm_num)
  have h1 := pointwise_U1_sq_le hβ hν hκ hratio hk hsol ht
  have h3 := pointwise_U3_sq_le hβ hν hκ hratio hk hsol ht
  have h2 := pointwise_U2_sq_le hβ hν hκ hratio hk hsol ht
  have h4 := pointwise_Theta_sq_le hβ hν hκ hratio hk hsol ht
  have h3p : 1 ≤ (3 + β) ^ 2 := by nlinarith
  have hw_U1 : ‖U1 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖U1 0‖ ^ 2 := by nlinarith [sq_nonneg ‖U1 0‖]
  have hw_U3 : ‖U3 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖U3 0‖ ^ 2 := by nlinarith [sq_nonneg ‖U3 0‖]
  have hw_U2_3 : freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 := by
    gcongr
  have hw_U2_4 : freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 := by
    gcongr
  have hw_Θ_2 : freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2 := by
    gcongr
  have hw_Θ_3 : freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2 ≤ freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2 := by
    gcongr
  set E : ℝ := Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3)
  set S : ℝ := freqBracket k η l ^ 6 * (‖U1 0‖ ^ 2 + ‖U2 0‖ ^ 2 + ‖U3 0‖ ^ 2 + ‖Θ 0‖ ^ 2)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hS : 0 ≤ S := by positivity
  have hC_pos : 0 ≤ repairedBetaConst β ^ 2 := sq_nonneg _
  have hb1 : ‖U1 t‖ ^ 2 ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E * S := by
    calc
      ‖U1 t‖ ^ 2
        ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E *
            (‖U1 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := h1
      _ ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E * S := by
          gcongr
          dsimp only [S]
          linarith [sq_nonneg ‖U3 0‖, freqBracket_pos k η l]
  have hb3 : ‖U3 t‖ ^ 2 ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E * S := by
    calc
      ‖U3 t‖ ^ 2
        ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E *
            (‖U3 0‖ ^ 2 + freqBracket k η l ^ 3 * ‖U2 0‖ ^ 2 +
              freqBracket k η l ^ 3 * ‖Θ 0‖ ^ 2) := h3
      _ ≤ (2 + 72 * repairedBetaConst β ^ 2 * (3 + β) ^ 2) * E * S := by
          gcongr
          dsimp only [S]
          linarith [sq_nonneg ‖U1 0‖, freqBracket_pos k η l]
  have hb2 : japaneseBracket t ^ 3 * ‖U2 t‖ ^ 2 ≤
      8 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by
    calc
      japaneseBracket t ^ 3 * ‖U2 t‖ ^ 2
        ≤ 8 * repairedBetaConst β ^ 2 * E *
            (freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2) := h2
      _ ≤ 8 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by
          have h1' : 8 * repairedBetaConst β ^ 2 * E *
              (freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2) ≤
              8 * repairedBetaConst β ^ 2 * E * S := by
            gcongr
            dsimp only [S]
            linarith [sq_nonneg ‖U1 0‖, sq_nonneg ‖U3 0‖, freqBracket_pos k η l]
          calc
            8 * repairedBetaConst β ^ 2 * E *
                (freqBracket k η l ^ 6 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 6 * ‖Θ 0‖ ^ 2)
              ≤ 8 * repairedBetaConst β ^ 2 * E * S := h1'
            _ = (8 * repairedBetaConst β ^ 2 * E * S) * 1 := by ring
            _ ≤ (8 * repairedBetaConst β ^ 2 * E * S) * (3 + β) ^ 2 := by gcongr
            _ = 8 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by ring
  have hb4 : japaneseBracket t * ‖Θ t‖ ^ 2 ≤
      2 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by
    calc
      japaneseBracket t * ‖Θ t‖ ^ 2
        ≤ 2 * repairedBetaConst β ^ 2 * E *
            (freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2) := h4
      _ ≤ 2 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by
          have h1' : 2 * repairedBetaConst β ^ 2 * E *
              (freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2) ≤
              2 * repairedBetaConst β ^ 2 * E * S := by
            gcongr
            dsimp only [S]
            linarith [sq_nonneg ‖U1 0‖, sq_nonneg ‖U3 0‖, freqBracket_pos k η l]
          calc
            2 * repairedBetaConst β ^ 2 * E *
                (freqBracket k η l ^ 4 * ‖U2 0‖ ^ 2 + freqBracket k η l ^ 2 * ‖Θ 0‖ ^ 2)
              ≤ 2 * repairedBetaConst β ^ 2 * E * S := h1'
            _ = (2 * repairedBetaConst β ^ 2 * E * S) * 1 := by ring
            _ ≤ (2 * repairedBetaConst β ^ 2 * E * S) * (3 + β) ^ 2 := by gcongr
            _ = 2 * repairedBetaConst β ^ 2 * (3 + β) ^ 2 * E * S := by ring
  unfold nonzeroEnhanceConst
  linarith

/-- Theorem 1 (`thm:enhancelin`, eq. (1.10) of `CZDZ-Linear3DBoussinesq.tex`, quadratic $L^2$/$H^3$
form): for $\beta > 1/2$, $\nu, \kappa > 0$ satisfying
$\max\{\nu,\kappa\}/\min\{\nu,\kappa\} < 4\beta - 1$, and any physical-frame solution
$(u^1, u^2, u^3, \theta)$ whose moving-frame Fourier modes
$U^j_{k,l}(t,\eta) = u^j_{k,l}(t,\eta + kt)$, $\Theta_{k,l}(t,\eta) = \theta_{k,l}(t,\eta + kt)$
solve `IsNonzeroFourierSol` for every $k \neq 0$, there holds for all $t \ge 0$:
$$\|u^1_{\neq}(t)\|_{L^2}^2 + \|u^3_{\neq}(t)\|_{L^2}^2 +
\langle t \rangle^3 \|u^2_{\neq}(t)\|_{L^2}^2 +
\langle t \rangle \|\theta_{\neq}(t)\|_{L^2}^2 \le
C(\beta) \exp\left(-\frac{1}{12}\lambda_{\nu,\kappa} t^3\right)
\left(\|u_{\neq}(0)\|_{H^3}^2 + \|\theta_{\neq}(0)\|_{H^3}^2\right).$$ -/
theorem thm_enhancelin_sq {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1)
    {u1 u2 u3 θ q : ℝ → ℤ → ℝ → ℤ → ℂ}
    (hsol_η : ∀ {k : ℤ}, k ≠ 0 → ∀ (η : ℝ) (l : ℤ),
      IsNonzeroFourierSol β ν κ k η l
        (fun t ↦ u1 t k (η + (k : ℝ) * t) l)
        (fun t ↦ u2 t k (η + (k : ℝ) * t) l)
        (fun t ↦ u3 t k (η + (k : ℝ) * t) l)
        (fun t ↦ q t k (η + (k : ℝ) * t) l)
        (fun t ↦ θ t k (η + (k : ℝ) * t) l))
    (hint_u1 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2))
    (hint_u2 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2))
    (hint_u3 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2))
    (hint_θ : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2))
    (hint_t_u1 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_u2 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_u3 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_θ : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hsum_u1 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u1 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_u2 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u2 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_u3 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u3 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_θ : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖θ 0 kl.1.1 η kl.1.2‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    nonzeroL2NormSq (u1 t) + nonzeroL2NormSq (u3 t) +
        japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t) +
        japaneseBracket t * nonzeroL2NormSq (θ t) ≤
      nonzeroEnhanceConst β *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0) + nonzeroSobolevNormSq 3 (θ 0)) := by
  have hβ_pos : 0 < β := by linarith
  set C : ℝ := nonzeroEnhanceConst β * Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3)
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C, nonzeroEnhanceConst]
    positivity
  have hmode_int : ∀ kl : {kl : ℤ × ℤ // kl.1 ≠ 0},
      (∫ η : ℝ, ‖u1 t kl.1.1 η kl.1.2‖ ^ 2) +
        (∫ η : ℝ, ‖u3 t kl.1.1 η kl.1.2‖ ^ 2) +
        japaneseBracket t ^ 3 * (∫ η : ℝ, ‖u2 t kl.1.1 η kl.1.2‖ ^ 2) +
        japaneseBracket t * (∫ η : ℝ, ‖θ t kl.1.1 η kl.1.2‖ ^ 2) ≤
      C *
        ((∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u1 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u2 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u3 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖θ 0 kl.1.1 η kl.1.2‖ ^ 2)) := by
    intro kl
    rcases kl with ⟨⟨k, l⟩, hk⟩
    rw [← integral_norm_sq_shift_y (fun η ↦ u1 t k η l) ((k : ℝ) * t),
      ← integral_norm_sq_shift_y (fun η ↦ u3 t k η l) ((k : ℝ) * t),
      ← integral_norm_sq_shift_y (fun η ↦ u2 t k η l) ((k : ℝ) * t),
      ← integral_norm_sq_shift_y (fun η ↦ θ t k η l) ((k : ℝ) * t)]
    have hi1 := hint_t_u1 t k l ht
    have hi3 := hint_t_u3 t k l ht
    have hi2c : Integrable (fun η ↦ japaneseBracket t ^ 3 * ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2) :=
      (hint_t_u2 t k l ht).const_mul _
    have hi4c : Integrable (fun η ↦ japaneseBracket t * ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) :=
      (hint_t_θ t k l ht).const_mul _
    have hj1 := hint_u1 k l
    have hj2 := hint_u2 k l
    have hj3 := hint_u3 k l
    have hj4 := hint_θ k l
    have hlhs :
        (∫ η : ℝ, ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2) +
          (∫ η : ℝ, ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2) +
          japaneseBracket t ^ 3 * (∫ η : ℝ, ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2) +
          japaneseBracket t * (∫ η : ℝ, ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) =
        ∫ η : ℝ, (‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2 +
          ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2 +
          japaneseBracket t ^ 3 * ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2 +
          japaneseBracket t * ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) := by
      calc
        (∫ η : ℝ, ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2) +
            (∫ η : ℝ, ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2) +
            japaneseBracket t ^ 3 * (∫ η : ℝ, ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2) +
            japaneseBracket t * (∫ η : ℝ, ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2)
          = (∫ η : ℝ, ((fun η ↦ ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2) +
              (fun η ↦ ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2)) η) +
            (∫ η : ℝ, japaneseBracket t ^ 3 * ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2) +
            (∫ η : ℝ, japaneseBracket t * ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) := by
              rw [← integral_add hi1 hi3, ← integral_const_mul, ← integral_const_mul]
              rfl
        _ = (∫ η : ℝ, (((fun η ↦ ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2) +
              (fun η ↦ ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2)) +
              (fun η ↦ japaneseBracket t ^ 3 * ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2)) η) +
            (∫ η : ℝ, japaneseBracket t * ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) := by
              rw [← integral_add (hi1.add hi3) hi2c]
              rfl
        _ = ∫ η : ℝ, (‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2 +
              ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2 +
              japaneseBracket t ^ 3 * ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2 +
              japaneseBracket t * ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2) := by
              rw [← integral_add ((hi1.add hi3).add hi2c) hi4c]
              rfl
    have hrhs :
        C *
          ((∫ η : ℝ, freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2) +
            (∫ η : ℝ, freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2) +
            (∫ η : ℝ, freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2) +
            (∫ η : ℝ, freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2)) =
        ∫ η : ℝ, C * (freqBracket k η l ^ 6 *
          (‖u1 0 k η l‖ ^ 2 + ‖u2 0 k η l‖ ^ 2 + ‖u3 0 k η l‖ ^ 2 + ‖θ 0 k η l‖ ^ 2)) := by
      calc
        C *
            ((∫ η : ℝ, freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2))
          = C * ((∫ η : ℝ, ((fun η ↦ freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2) +
              (fun η ↦ freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2)) η) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2)) := by
            rw [← integral_add hj1 hj2]
            rfl
        _ = C * ((∫ η : ℝ, (((fun η ↦ freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2) +
              (fun η ↦ freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2)) +
              (fun η ↦ freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2)) η) +
              (∫ η : ℝ, freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2)) := by
            rw [← integral_add (hj1.add hj2) hj3]
            rfl
        _ = C * (∫ η : ℝ, (freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2)) := by
            rw [← integral_add ((hj1.add hj2).add hj3) hj4]
            rfl
        _ = ∫ η : ℝ, C * (freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2 +
              freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2) := by
            rw [integral_const_mul]
        _ = ∫ η : ℝ, C * (freqBracket k η l ^ 6 *
              (‖u1 0 k η l‖ ^ 2 + ‖u2 0 k η l‖ ^ 2 + ‖u3 0 k η l‖ ^ 2 + ‖θ 0 k η l‖ ^ 2)) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
            ring
    rw [hlhs, hrhs]
    have hj_all : Integrable (fun η ↦ C * (freqBracket k η l ^ 6 *
        (‖u1 0 k η l‖ ^ 2 + ‖u2 0 k η l‖ ^ 2 + ‖u3 0 k η l‖ ^ 2 + ‖θ 0 k η l‖ ^ 2))) := by
      have h1234 := (((hj1.add hj2).add hj3).add hj4).const_mul C
      refine h1234.congr (Filter.Eventually.of_forall fun η ↦ ?_)
      dsimp only [Pi.add_apply]
      ring
    refine integral_mono (((hi1.add hi3).add hi2c).add hi4c) hj_all fun η ↦ ?_
    have hpt := nonzero_mode_combined_sq_le hβ hν hκ hratio hk (hsol_η hk η l) ht
    simpa [C] using hpt
  have hsum_R : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      C *
        ((∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u1 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u2 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u3 0 kl.1.1 η kl.1.2‖ ^ 2) +
          (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖θ 0 kl.1.1 η kl.1.2‖ ^ 2))) :=
    (((hsum_u1.add hsum_u2).add hsum_u3).add hsum_θ).mul_left C
  have hsum_L1 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, ‖u1 t kl.1.1 η kl.1.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun kl ↦ ?_) hsum_R
    have hm := hmode_int kl
    have hnn2 : 0 ≤ japaneseBracket t ^ 3 * ∫ η : ℝ, ‖u2 t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (pow_nonneg (japaneseBracket_pos t).le 3) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnn3 : 0 ≤ ∫ η : ℝ, ‖u3 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn4 : 0 ≤ japaneseBracket t * ∫ η : ℝ, ‖θ t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (japaneseBracket_pos t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hsum_L3 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, ‖u3 t kl.1.1 η kl.1.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun kl ↦ ?_) hsum_R
    have hm := hmode_int kl
    have hnn1 : 0 ≤ ∫ η : ℝ, ‖u1 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ japaneseBracket t ^ 3 * ∫ η : ℝ, ‖u2 t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (pow_nonneg (japaneseBracket_pos t).le 3) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnn4 : 0 ≤ japaneseBracket t * ∫ η : ℝ, ‖θ t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (japaneseBracket_pos t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hsum_L2 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      japaneseBracket t ^ 3 * ∫ η : ℝ, ‖u2 t kl.1.1 η kl.1.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos t).le 3)
        (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun kl ↦ ?_) hsum_R
    have hm := hmode_int kl
    have hnn1 : 0 ≤ ∫ η : ℝ, ‖u1 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn3 : 0 ≤ ∫ η : ℝ, ‖u3 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn4 : 0 ≤ japaneseBracket t * ∫ η : ℝ, ‖θ t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (japaneseBracket_pos t).le (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hsum_L4 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      japaneseBracket t * ∫ η : ℝ, ‖θ t kl.1.1 η kl.1.2‖ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ mul_nonneg (japaneseBracket_pos t).le (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun kl ↦ ?_) hsum_R
    have hm := hmode_int kl
    have hnn1 : 0 ≤ ∫ η : ℝ, ‖u1 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ japaneseBracket t ^ 3 * ∫ η : ℝ, ‖u2 t kl.1.1 η kl.1.2‖ ^ 2 :=
      mul_nonneg (pow_nonneg (japaneseBracket_pos t).le 3) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hnn3 : 0 ≤ ∫ η : ℝ, ‖u3 t kl.1.1 η kl.1.2‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have htsum_le := (((hsum_L1.add hsum_L3).add hsum_L2).add hsum_L4).tsum_le_tsum hmode_int hsum_R
  have h2_3 : (2 : ℝ) * (3 : ℝ) = 6 := by norm_num
  have hbr_rw : ∀ (φ : ℤ → ℝ → ℤ → ℂ) (kl : {kl : ℤ × ℤ // kl.1 ≠ 0}),
      (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ ((2 : ℝ) * (3 : ℝ)) * ‖φ kl.1.1 η kl.1.2‖ ^ 2) =
      (∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖φ kl.1.1 η kl.1.2‖ ^ 2) := by
    intro φ kl
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [h2_3]
    norm_cast
  calc
    nonzeroL2NormSq (u1 t) + nonzeroL2NormSq (u3 t) +
        japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t) +
        japaneseBracket t * nonzeroL2NormSq (θ t)
      = ∑' i : {kl : ℤ × ℤ // kl.1 ≠ 0},
          ((∫ η : ℝ, ‖u1 t i.1.1 η i.1.2‖ ^ 2) +
            (∫ η : ℝ, ‖u3 t i.1.1 η i.1.2‖ ^ 2) +
            japaneseBracket t ^ 3 * (∫ η : ℝ, ‖u2 t i.1.1 η i.1.2‖ ^ 2) +
            japaneseBracket t * (∫ η : ℝ, ‖θ t i.1.1 η i.1.2‖ ^ 2)) := by
          rw [nonzeroL2NormSq_def, nonzeroL2NormSq_def, nonzeroL2NormSq_def, nonzeroL2NormSq_def,
            ((hsum_L1.add hsum_L3).add hsum_L2).tsum_add hsum_L4,
            (hsum_L1.add hsum_L3).tsum_add hsum_L2,
            hsum_L1.tsum_add hsum_L3,
            tsum_mul_left, tsum_mul_left]
    _ ≤ ∑' i : {kl : ℤ × ℤ // kl.1 ≠ 0},
          C * ((∫ η : ℝ, freqBracket i.1.1 η i.1.2 ^ 6 * ‖u1 0 i.1.1 η i.1.2‖ ^ 2) +
            (∫ η : ℝ, freqBracket i.1.1 η i.1.2 ^ 6 * ‖u2 0 i.1.1 η i.1.2‖ ^ 2) +
            (∫ η : ℝ, freqBracket i.1.1 η i.1.2 ^ 6 * ‖u3 0 i.1.1 η i.1.2‖ ^ 2) +
            (∫ η : ℝ, freqBracket i.1.1 η i.1.2 ^ 6 * ‖θ 0 i.1.1 η i.1.2‖ ^ 2)) := htsum_le
    _ = C * (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0) + nonzeroSobolevNormSq 3 (θ 0)) := by
          rw [nonzeroSobolevNormSq_def, nonzeroSobolevNormSq_def,
            nonzeroSobolevNormSq_def, nonzeroSobolevNormSq_def]
          simp_rw [hbr_rw]
          rw [tsum_mul_left,
            ((hsum_u1.add hsum_u2).add hsum_u3).tsum_add hsum_θ,
            (hsum_u1.add hsum_u2).tsum_add hsum_u3,
            hsum_u1.tsum_add hsum_u2]

/-- Theorem 1 (`thm:enhancelin`, eq. (1.10) of `CZDZ-Linear3DBoussinesq.tex`):
linear enhanced dissipation on time-scales $O(\min\{\nu,\kappa\}^{-1/3})$:
$$\|u^1_{\neq}(t)\|_{L^2} + \|u^3_{\neq}(t)\|_{L^2} +
\langle t \rangle^{3/2} \|u^2_{\neq}(t)\|_{L^2} + \langle t \rangle^{1/2} \|\theta_{\neq}(t)\|_{L^2}
\le 2 \sqrt{C(\beta)} \exp\left(-\frac{1}{24}\lambda_{\nu,\kappa} t^3\right)
\left(\sqrt{\|u^1_{\neq}(0)\|_{H^3}^2 + \|u^2_{\neq}(0)\|_{H^3}^2 + \|u^3_{\neq}(0)\|_{H^3}^2} +
\sqrt{\|\theta_{\neq}(0)\|_{H^3}^2}\right).$$ -/
theorem thm_enhancelin {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1)
    {u1 u2 u3 θ q : ℝ → ℤ → ℝ → ℤ → ℂ}
    (hsol_η : ∀ {k : ℤ}, k ≠ 0 → ∀ (η : ℝ) (l : ℤ),
      IsNonzeroFourierSol β ν κ k η l
        (fun t ↦ u1 t k (η + (k : ℝ) * t) l)
        (fun t ↦ u2 t k (η + (k : ℝ) * t) l)
        (fun t ↦ u3 t k (η + (k : ℝ) * t) l)
        (fun t ↦ q t k (η + (k : ℝ) * t) l)
        (fun t ↦ θ t k (η + (k : ℝ) * t) l))
    (hint_u1 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u1 0 k η l‖ ^ 2))
    (hint_u2 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u2 0 k η l‖ ^ 2))
    (hint_u3 : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖u3 0 k η l‖ ^ 2))
    (hint_θ : ∀ k l, Integrable (fun η ↦ freqBracket k η l ^ 6 * ‖θ 0 k η l‖ ^ 2))
    (hint_t_u1 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u1 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_u2 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u2 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_u3 : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖u3 t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hint_t_θ : ∀ t k l, 0 ≤ t → Integrable (fun η ↦ ‖θ t k (η + (k : ℝ) * t) l‖ ^ 2))
    (hsum_u1 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u1 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_u2 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u2 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_u3 : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖u3 0 kl.1.1 η kl.1.2‖ ^ 2))
    (hsum_θ : Summable (fun kl : {kl : ℤ × ℤ // kl.1 ≠ 0} ↦
      ∫ η : ℝ, freqBracket kl.1.1 η kl.1.2 ^ 6 * ‖θ 0 kl.1.1 η kl.1.2‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (nonzeroL2NormSq (u1 t)) + Real.sqrt (nonzeroL2NormSq (u3 t)) +
        japaneseBracket t ^ (3 / 2 : ℝ) * Real.sqrt (nonzeroL2NormSq (u2 t)) +
        japaneseBracket t ^ (1 / 2 : ℝ) * Real.sqrt (nonzeroL2NormSq (θ t)) ≤
      2 * Real.sqrt (nonzeroEnhanceConst β) *
        Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (Real.sqrt (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0)) + Real.sqrt (nonzeroSobolevNormSq 3 (θ 0))) := by
  have hβ_pos : 0 < β := by linarith
  have hsq := thm_enhancelin_sq hβ hν hκ hratio hsol_η
    hint_u1 hint_u2 hint_u3 hint_θ hint_t_u1 hint_t_u2 hint_t_u3 hint_t_θ
    hsum_u1 hsum_u2 hsum_u3 hsum_θ ht
  have hL1 : 0 ≤ nonzeroL2NormSq (u1 t) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL2 : 0 ≤ nonzeroL2NormSq (u2 t) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL3 : 0 ≤ nonzeroL2NormSq (u3 t) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hL4 : 0 ≤ nonzeroL2NormSq (θ t) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hS1 : 0 ≤ nonzeroSobolevNormSq 3 (u1 0) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (freqBracket_pos _ _ _).le _) (sq_nonneg _)
  have hS2 : 0 ≤ nonzeroSobolevNormSq 3 (u2 0) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (freqBracket_pos _ _ _).le _) (sq_nonneg _)
  have hS3 : 0 ≤ nonzeroSobolevNormSq 3 (u3 0) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (freqBracket_pos _ _ _).le _) (sq_nonneg _)
  have hS4 : 0 ≤ nonzeroSobolevNormSq 3 (θ 0) :=
    tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg (freqBracket_pos _ _ _).le _) (sq_nonneg _)
  have hC_pos : 0 ≤ nonzeroEnhanceConst β := by
    unfold nonzeroEnhanceConst
    positivity
  set R : ℝ := nonzeroEnhanceConst β *
    Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * t ^ 3) *
    (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
      nonzeroSobolevNormSq 3 (u3 0) + nonzeroSobolevNormSq 3 (θ 0))
  have hR_nonneg : 0 ≤ R := by
    dsimp only [R]
    positivity
  have hjt_pos : 0 < japaneseBracket t := japaneseBracket_pos t
  have h2_eq : japaneseBracket t ^ (3 / 2 : ℝ) * Real.sqrt (nonzeroL2NormSq (u2 t)) =
      Real.sqrt (japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t)) := by
    conv_rhs =>
      rw [Real.sqrt_mul (pow_nonneg hjt_pos.le 3),
        ← Real.rpow_natCast (japaneseBracket t) 3, Real.sqrt_eq_rpow,
        ← Real.rpow_mul hjt_pos.le]
    norm_num
  have h4_eq : japaneseBracket t ^ (1 / 2 : ℝ) * Real.sqrt (nonzeroL2NormSq (θ t)) =
      Real.sqrt (japaneseBracket t * nonzeroL2NormSq (θ t)) := by
    rw [Real.sqrt_mul hjt_pos.le]
    congr 1
    exact (Real.sqrt_eq_rpow _).symm
  have hL2_w : 0 ≤ japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t) :=
    mul_nonneg (pow_nonneg hjt_pos.le 3) hL2
  have hL4_w : 0 ≤ japaneseBracket t * nonzeroL2NormSq (θ t) :=
    mul_nonneg hjt_pos.le hL4
  have hcs4 :
      Real.sqrt (nonzeroL2NormSq (u1 t)) + Real.sqrt (nonzeroL2NormSq (u3 t)) +
        Real.sqrt (japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t)) +
        Real.sqrt (japaneseBracket t * nonzeroL2NormSq (θ t)) ≤
      2 * Real.sqrt R := by
    set s1 := Real.sqrt (nonzeroL2NormSq (u1 t))
    set s3 := Real.sqrt (nonzeroL2NormSq (u3 t))
    set s2 := Real.sqrt (japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t))
    set s4 := Real.sqrt (japaneseBracket t * nonzeroL2NormSq (θ t))
    have hsq_sum : (s1 + s3 + s2 + s4) ^ 2 ≤ (2 * Real.sqrt R) ^ 2 := by
      have h1 : s1 ^ 2 = nonzeroL2NormSq (u1 t) := Real.sq_sqrt hL1
      have h3 : s3 ^ 2 = nonzeroL2NormSq (u3 t) := Real.sq_sqrt hL3
      have h2 : s2 ^ 2 = japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t) := Real.sq_sqrt hL2_w
      have h4 : s4 ^ 2 = japaneseBracket t * nonzeroL2NormSq (θ t) := Real.sq_sqrt hL4_w
      have hR : (2 * Real.sqrt R) ^ 2 = 4 * R := by
        rw [mul_pow, Real.sq_sqrt hR_nonneg]
        norm_num
      nlinarith [sq_nonneg (s1 - s3), sq_nonneg (s1 - s2), sq_nonneg (s1 - s4),
        sq_nonneg (s3 - s2), sq_nonneg (s3 - s4), sq_nonneg (s2 - s4)]
    nlinarith [Real.sqrt_nonneg R, Real.sqrt_nonneg (nonzeroL2NormSq (u1 t)),
      Real.sqrt_nonneg (nonzeroL2NormSq (u3 t)),
      Real.sqrt_nonneg (japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t)),
      Real.sqrt_nonneg (japaneseBracket t * nonzeroL2NormSq (θ t))]
  have hR_sqrt : Real.sqrt R ≤
      Real.sqrt (nonzeroEnhanceConst β) *
        Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * t ^ 3) *
        (Real.sqrt (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0)) + Real.sqrt (nonzeroSobolevNormSq 3 (θ 0))) := by
    have hsplit : Real.sqrt R =
        Real.sqrt (nonzeroEnhanceConst β) *
          Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          Real.sqrt ((nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
            nonzeroSobolevNormSq 3 (u3 0)) + nonzeroSobolevNormSq 3 (θ 0)) := by
      dsimp only [R]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hC_pos]
      conv_lhs =>
        enter [1, 2]
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
      congr 2
      congr 1
      ring
    have hadd_sqrt :
        Real.sqrt ((nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0)) + nonzeroSobolevNormSq 3 (θ 0)) ≤
        Real.sqrt (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
          nonzeroSobolevNormSq 3 (u3 0)) + Real.sqrt (nonzeroSobolevNormSq 3 (θ 0)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      set A := nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
        nonzeroSobolevNormSq 3 (u3 0)
      set B := nonzeroSobolevNormSq 3 (θ 0)
      have hA : 0 ≤ A := by linarith
      nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hS4, Real.sqrt_nonneg A, Real.sqrt_nonneg B]
    rw [hsplit]
    gcongr
  rw [h2_eq, h4_eq]
  calc
    Real.sqrt (nonzeroL2NormSq (u1 t)) + Real.sqrt (nonzeroL2NormSq (u3 t)) +
        Real.sqrt (japaneseBracket t ^ 3 * nonzeroL2NormSq (u2 t)) +
        Real.sqrt (japaneseBracket t * nonzeroL2NormSq (θ t))
      ≤ 2 * Real.sqrt R := hcs4
    _ ≤ 2 * (Real.sqrt (nonzeroEnhanceConst β) *
          Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          (Real.sqrt (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
            nonzeroSobolevNormSq 3 (u3 0)) + Real.sqrt (nonzeroSobolevNormSq 3 (θ 0)))) := by
        gcongr
    _ = 2 * Real.sqrt (nonzeroEnhanceConst β) *
          Real.exp (-(1 / 24 : ℝ) * enhancedRate β ν κ * t ^ 3) *
          (Real.sqrt (nonzeroSobolevNormSq 3 (u1 0) + nonzeroSobolevNormSq 3 (u2 0) +
            nonzeroSobolevNormSq 3 (u3 0)) + Real.sqrt (nonzeroSobolevNormSq 3 (θ 0))) := by ring

end Papers.arxiv_2309_06426
