module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.CharFunEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Step Gaussian Approximation of Characteristic Functions

This module proves the multi-step vector error bound
$\|\widetilde{S}_t(\vartheta)\|_\infty \le K N |\vartheta|^3$ for all $t \ge 1$ (together with the
explicit boundary bound $\|\widetilde{S}_0(\vartheta)\|_\infty \le C_0 |\vartheta|^3$ at $t = 0$;
`\label{lem:multiple_steps}`) and the characteristic function approximation
$|\widetilde{\gamma}_t(\vartheta)| \le L N |\vartheta|^3$ for all $t \in \mathbb{N}$ from
Bartosz Sobolewski and Lukas Spiegelhofer, *Block occurrences
in the binary expansion* (`arXiv:2309.00142`,
`Block_occurences.tex`, Subsection 3.2).

## Main declarations

* `Papers.arxiv_2309_00142.exists_charVecErr_zero_bound`,
  `Papers.arxiv_2309_00142.not_exists_charVecErr_bound_at_zero`,
  `Papers.arxiv_2309_00142.exists_charVecErr_bound`: boundary bound and counterexample at $t = 0$,
  and Lemma `\ref{lem:multiple_steps}` for all $t \ge 1$.
* `Papers.arxiv_2309_00142.exists_charFunErr_bound`: Proposition `\ref{prop_char_fun_approx}`.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Subsection 3.2 (lines 1129–1173): Lemma `\ref{lem:multiple_steps}` (for $t \ge 1$).
* Subsection 3.2 (lines 1183–1204): Proposition `\ref{prop_char_fun_approx}`.

## Formalization Notes

* Lemma 3.8 (`\label{lem:multiple_steps}`, `Block_occurences.tex` line 1130) states
  $\|\widetilde{S}_t(\vartheta)\|_\infty \le K N |\vartheta|^3$ for all $t \in \mathbb{N}$ with
  $N = |t|_{\mathtt{01}}$, asserting at line 1172 that $\widetilde{S}_0 = 0$. At $t = 0$,
  $N = 0$, while the third entry of $\widetilde{S}_0(\vartheta)$ is
  $\alpha_1(\vartheta) - \alpha_1^*(\vartheta) = \frac{1}{2}(\mathrm{e}(\vartheta) + 1) -
  \exp(i\vartheta/2 - \vartheta^2/8) \ne 0$ for $\vartheta \ne 0$. The bound holds for all
  $t \ge 1$ ($N \ge 1$) using $\|\widetilde{S}_0(\vartheta)\|_\infty \le C_0 |\vartheta|^3$, and
  Proposition 3.9 holds for all $t \in \mathbb{N}$ because
  $\widetilde{\gamma}_0(\vartheta) = 0$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Complex

namespace Papers.arxiv_2309_00142

/-! ### Contraction and power-decay bounds for $D_0(\vartheta)$ and $D_1(\vartheta)$ -/

private lemma norm_half_add_le {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a + b) / 2‖ ≤ B := by
  rw [norm_div, Complex.norm_ofNat]
  linarith [norm_add_le a b]

private lemma norm_half_expI_mul_add_le (x : ℝ) {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(expI x * a + b) / 2‖ ≤ B := by
  refine norm_half_add_le ?_ hb
  rw [norm_mul, norm_expI, one_mul]
  exact ha

private lemma norm_half_add_expI_mul_le (x : ℝ) {a b : ℂ} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(a + expI x * b) / 2‖ ≤ B := by
  refine norm_half_add_le ha ?_
  rw [norm_mul, norm_expI, one_mul]
  exact hb

private lemma norm_half_expI_mul_add_expI_mul_le (x y : ℝ) {a b : ℂ} {B : ℝ}
    (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) :
    ‖(expI x * a + expI y * b) / 2‖ ≤ B := by
  refine norm_half_add_le ?_ ?_
  · rw [norm_mul, norm_expI, one_mul]; exact ha
  · rw [norm_mul, norm_expI, one_mul]; exact hb

private lemma vecSupNorm_matD0_mulVec_le (θ : ℝ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD0 θ) v) ≤ vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  have h0 := norm_apply_le_vecSupNorm v 0
  have h1 := norm_apply_le_vecSupNorm v 1
  have h2 := norm_apply_le_vecSupNorm v 2
  have h3 := norm_apply_le_vecSupNorm v 3
  rw [matD0_mulVec]
  fin_cases i
  · exact norm_half_add_le h0 h1
  · exact norm_half_add_le h0 h1
  · exact norm_half_add_expI_mul_le θ h0 h1
  · exact norm_half_add_expI_mul_le (-θ) h2 h3
  · exact norm_half_add_le h2 h3
  · exact norm_half_expI_mul_add_expI_mul_le θ (-θ) h2 h3

private lemma vecSupNorm_matD1_mulVec_le (θ : ℝ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD1 θ) v) ≤ vecSupNorm v := by
  rw [vecSupNorm_le_iff]
  intro i
  have h2 := norm_apply_le_vecSupNorm v 2
  have h3 := norm_apply_le_vecSupNorm v 3
  have h4 := norm_apply_le_vecSupNorm v 4
  have h5 := norm_apply_le_vecSupNorm v 5
  rw [matD1_mulVec]
  fin_cases i
  · exact norm_half_add_le h2 h3
  · exact norm_half_expI_mul_add_expI_mul_le θ (-θ) h2 h3
  · exact norm_half_expI_mul_add_le θ h2 h3
  · exact norm_half_add_expI_mul_le (-θ) h4 h5
  · exact norm_half_add_le h4 h5
  · exact norm_half_add_le h4 h5

private lemma vecSupNorm_matD0_pow_mulVec_le (θ : ℝ) (m : ℕ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD0 θ ^ m) v) ≤ vecSupNorm v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (vecSupNorm_matD0_mulVec_le θ _).trans ih

private lemma vecSupNorm_matD1_pow_mulVec_le (θ : ℝ) (m : ℕ) (v : Fin 6 → ℂ) :
    vecSupNorm (Matrix.mulVec (matD1 θ ^ m) v) ≤ vecSupNorm v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (vecSupNorm_matD1_mulVec_le θ _).trans ih

private lemma matD0_pow_subspace_decay (θ : ℝ) {w : Fin 6 → ℂ} (hw0 : w 0 = 0) (hw1 : w 1 = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (Matrix.mulVec (matD0 θ ^ m) w) 0 = 0 ∧
      (Matrix.mulVec (matD0 θ ^ m) w) 1 = 0 ∧
      (Matrix.mulVec (matD0 θ ^ m) w) 2 = 0 ∧
      vecSupNorm (Matrix.mulVec (matD0 θ ^ m) w) ≤ (1 / 2 : ℝ) ^ (m - 1) * vecSupNorm w := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
    refine ⟨?_, ?_, ?_, vecSupNorm_matD0_mulVec_le θ w⟩
    · simp [matD0_mulVec, hw0, hw1]
    · simp [matD0_mulVec, hw0, hw1]
    · simp [matD0_mulVec, hw0, hw1]
  | succ k hk ih =>
    obtain ⟨h0, h1, h2, hnorm⟩ := ih
    set u := Matrix.mulVec (matD0 θ ^ k) w
    have hstep : Matrix.mulVec (matD0 θ ^ (k + 1)) w = Matrix.mulVec (matD0 θ) u := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep]
    have hu3 : ‖u 3‖ ≤ (1 / 2 : ℝ) ^ (k - 1) * vecSupNorm w :=
      (norm_apply_le_vecSupNorm u 3).trans hnorm
    have hbw : 0 ≤ vecSupNorm w := vecSupNorm_nonneg w
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matD0_mulVec, h0, h1]
    · simp [matD0_mulVec, h0, h1]
    · simp [matD0_mulVec, h0, h1]
    · rw [vecSupNorm_le_iff]
      intro i
      rw [matD0_mulVec]
      have hpow : (1 / 2 : ℝ) ^ (k + 1 - 1) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k - 1)) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      fin_cases i
      · change ‖(u 0 + u 1) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h0, h1, add_zero, zero_div, norm_zero]; positivity
      · change ‖(u 0 + u 1) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h0, h1, add_zero, zero_div, norm_zero]; positivity
      · change ‖(u 0 + expI θ * u 1) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h0, h1, mul_zero, add_zero, zero_div, norm_zero]; positivity
      · change ‖(u 2 + expI (-θ) * u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h2, zero_add, norm_div, Complex.norm_ofNat, norm_mul, norm_expI, one_mul, hpow]
        linarith
      · change ‖(u 2 + u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h2, zero_add, norm_div, Complex.norm_ofNat, hpow]
        linarith
      · change ‖(expI θ * u 2 + expI (-θ) * u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h2, mul_zero, zero_add, norm_div, Complex.norm_ofNat, norm_mul, norm_expI, one_mul,
          hpow]
        linarith

private lemma matD1_pow_subspace_decay (θ : ℝ) {w : Fin 6 → ℂ} (hw4 : w 4 = 0) (hw5 : w 5 = 0)
    (m : ℕ) (hm : 1 ≤ m) :
    (Matrix.mulVec (matD1 θ ^ m) w) 3 = 0 ∧
      (Matrix.mulVec (matD1 θ ^ m) w) 4 = 0 ∧
      (Matrix.mulVec (matD1 θ ^ m) w) 5 = 0 ∧
      vecSupNorm (Matrix.mulVec (matD1 θ ^ m) w) ≤ (1 / 2 : ℝ) ^ (m - 1) * vecSupNorm w := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
    refine ⟨?_, ?_, ?_, vecSupNorm_matD1_mulVec_le θ w⟩
    · simp [matD1_mulVec, hw4, hw5]
    · simp [matD1_mulVec, hw4, hw5]
    · simp [matD1_mulVec, hw4, hw5]
  | succ k hk ih =>
    obtain ⟨h3, h4, h5, hnorm⟩ := ih
    set u := Matrix.mulVec (matD1 θ ^ k) w
    have hstep : Matrix.mulVec (matD1 θ ^ (k + 1)) w = Matrix.mulVec (matD1 θ) u := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep]
    have hu2 : ‖u 2‖ ≤ (1 / 2 : ℝ) ^ (k - 1) * vecSupNorm w :=
      (norm_apply_le_vecSupNorm u 2).trans hnorm
    have hbw : 0 ≤ vecSupNorm w := vecSupNorm_nonneg w
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [matD1_mulVec, h4, h5]
    · simp [matD1_mulVec, h4, h5]
    · simp [matD1_mulVec, h4, h5]
    · rw [vecSupNorm_le_iff]
      intro i
      rw [matD1_mulVec]
      have hpow : (1 / 2 : ℝ) ^ (k + 1 - 1) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (k - 1)) := by
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
      fin_cases i
      · change ‖(u 2 + u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h3, add_zero, norm_div, Complex.norm_ofNat, hpow]
        linarith
      · change ‖(expI θ * u 2 + expI (-θ) * u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h3, mul_zero, add_zero, norm_div, Complex.norm_ofNat, norm_mul, norm_expI, one_mul,
          hpow]
        linarith
      · change ‖(expI θ * u 2 + u 3) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h3, add_zero, norm_div, Complex.norm_ofNat, norm_mul, norm_expI, one_mul, hpow]
        linarith
      · change ‖(u 4 + expI (-θ) * u 5) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h4, h5, mul_zero, add_zero, zero_div, norm_zero]; positivity
      · change ‖(u 4 + u 5) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h4, h5, add_zero, zero_div, norm_zero]; positivity
      · change ‖(u 4 + u 5) / 2‖ ≤ (1 / 2 : ℝ) ^ (k + 1 - 1) * vecSupNorm w
        rw [h4, h5, add_zero, zero_div, norm_zero]; positivity

/-! ### Telescoping bounds and Lemma `\ref{lem:multiple_steps}` -/

private lemma singleStepDefectEven_two_mul_zero_one (r : ℕ) (θ : ℝ) :
    singleStepDefectEven (2 * r) θ 0 = 0 ∧ singleStepDefectEven (2 * r) θ 1 = 0 := by
  have hm4a : evenMean (4 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * r)).1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
  have hm4b : oddMean (4 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * r)).2.1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
  have hm8a : evenMean (8 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (4 * r)).1; rwa [show 2 * (4 * r) = 8 * r by omega] at h
  have hm8b : oddMean (8 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (4 * r)).2.1; rwa [show 2 * (4 * r) = 8 * r by omega] at h
  have hv4a : evenVar (4 * r) = (evenVar (2 * r) + oddVar (2 * r)) / 2 := evenVar_four_mul_zero r
  have hv4b : oddVar (4 * r) = (evenVar (2 * r) + oddVar (2 * r)) / 2 := oddVar_four_mul_zero r
  have hv8a : evenVar (8 * r) = (evenVar (4 * r) + oddVar (4 * r)) / 2 := by
    simpa [show 4 * (2 * r) = 8 * r by omega, show 2 * (2 * r) = 4 * r by omega] using
      evenVar_four_mul_zero (2 * r)
  have hv8b : oddVar (8 * r) = (evenVar (4 * r) + oddVar (4 * r)) / 2 := by
    simpa [show 4 * (2 * r) = 8 * r by omega, show 2 * (2 * r) = 4 * r by omega] using
      oddVar_four_mul_zero (2 * r)
  have heq_a : evenCharFunApprox (8 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [evenCharFunApprox_def, evenCharFunApprox_def, hm8a, hm4a, hv8a, hv4a, hv4b]; congr 1
    push_cast; ring
  have heq_b : oddCharFunApprox (8 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [oddCharFunApprox_def, evenCharFunApprox_def, hm8b, hm4a, hv8b, hv4a, hv4b]; congr 1
    push_cast; ring
  have heq_ab : oddCharFunApprox (4 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [oddCharFunApprox_def, evenCharFunApprox_def, hm4b, hm4a, hv4b, hv4a]
  constructor
  · rw [singleStepDefectEven_apply, matD0_mulVec, charVecApprox_def, charVecApprox_def]
    simp [show 2 * (2 * r) = 4 * r by omega, show 2 * (4 * r) = 8 * r by omega, heq_a, heq_ab]
  · rw [singleStepDefectEven_apply, matD0_mulVec, charVecApprox_def, charVecApprox_def]
    simp [show 2 * (2 * r) = 4 * r by omega, show 2 * (4 * r) = 8 * r by omega, heq_b, heq_ab]

private lemma singleStepDefectOdd_four_five {s r : ℕ} (hs : s + 1 = 2 * r) (θ : ℝ) :
    singleStepDefectOdd s θ 4 = 0 ∧ singleStepDefectOdd s θ 5 = 0 := by
  have hm4a : evenMean (4 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * r)).1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
  have hm4b : oddMean (4 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (2 * r)).2.1; rwa [show 2 * (2 * r) = 4 * r by omega] at h
  have hm8a : evenMean (8 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (4 * r)).1; rwa [show 2 * (4 * r) = 8 * r by omega] at h
  have hm8b : oddMean (8 * r) = 0 := by
    have h := (evenMean_and_oddMean_eq (4 * r)).2.1; rwa [show 2 * (4 * r) = 8 * r by omega] at h
  have hv4a : evenVar (4 * r) = (evenVar (2 * r) + oddVar (2 * r)) / 2 := evenVar_four_mul_zero r
  have hv4b : oddVar (4 * r) = (evenVar (2 * r) + oddVar (2 * r)) / 2 := oddVar_four_mul_zero r
  have hv8a : evenVar (8 * r) = (evenVar (4 * r) + oddVar (4 * r)) / 2 := by
    simpa [show 4 * (2 * r) = 8 * r by omega, show 2 * (2 * r) = 4 * r by omega] using
      evenVar_four_mul_zero (2 * r)
  have hv8b : oddVar (8 * r) = (evenVar (4 * r) + oddVar (4 * r)) / 2 := by
    simpa [show 4 * (2 * r) = 8 * r by omega, show 2 * (2 * r) = 4 * r by omega] using
      oddVar_four_mul_zero (2 * r)
  have heq_a : evenCharFunApprox (8 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [evenCharFunApprox_def, evenCharFunApprox_def, hm8a, hm4a, hv8a, hv4a, hv4b]; congr 1
    push_cast; ring
  have heq_b : oddCharFunApprox (8 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [oddCharFunApprox_def, evenCharFunApprox_def, hm8b, hm4a, hv8b, hv4a, hv4b]; congr 1
    push_cast; ring
  have heq_ab : oddCharFunApprox (4 * r) θ = evenCharFunApprox (4 * r) θ := by
    rw [oddCharFunApprox_def, evenCharFunApprox_def, hm4b, hm4a, hv4b, hv4a]
  have h2s2 : 2 * s + 2 = 4 * r := by omega
  have h4s4 : 2 * (2 * s + 1) + 2 = 8 * r := by omega
  constructor
  · rw [singleStepDefectOdd_apply, matD1_mulVec, charVecApprox_def, charVecApprox_def]
    simp [h2s2, h4s4, heq_a, heq_ab]
  · rw [singleStepDefectOdd_apply, matD1_mulVec, charVecApprox_def, charVecApprox_def]
    simp [h2s2, h4s4, heq_b, heq_ab]

private lemma charVecErr_two_mul (t : ℕ) (θ : ℝ) :
    charVecErr (2 * t) θ =
      Matrix.mulVec (matD0 θ) (charVecErr t θ) - singleStepDefectEven t θ := by
  ext i
  have herr : charVecErr t θ = charVec t θ - charVecApprox t θ := funext (charVecErr_apply t θ)
  rw [charVecErr_apply, Pi.sub_apply, singleStepDefectEven_apply, herr,
    Matrix.mulVec_sub, Pi.sub_apply, charVec_two_mul]
  ring

private lemma charVecErr_two_mul_add_one (t : ℕ) (θ : ℝ) :
    charVecErr (2 * t + 1) θ =
      Matrix.mulVec (matD1 θ) (charVecErr t θ) - singleStepDefectOdd t θ := by
  ext i
  have herr : charVecErr t θ = charVec t θ - charVecApprox t θ := funext (charVecErr_apply t θ)
  rw [charVecErr_apply, Pi.sub_apply, singleStepDefectOdd_apply, herr,
    Matrix.mulVec_sub, Pi.sub_apply, charVec_two_mul_add_one]
  ring

private lemma geom_half_sum_le (m : ℕ) :
    (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have hsum : (∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ (x + 1)) =
        (1 / 2 : ℝ) * ∑ x ∈ Finset.range m, (1 / 2 : ℝ) ^ x := by
      simp_rw [pow_succ', ← Finset.mul_sum]
    rw [hsum, pow_zero]
    linarith

private lemma vecSupNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℂ) :
    vecSupNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecSupNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, vecSupNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecSupNorm_add_le _ _).trans (add_le_add_right ih _)

private lemma charVecErr_two_pow_mul_eq (m t : ℕ) (θ : ℝ) :
    charVecErr (2 ^ m * t) θ =
      Matrix.mulVec (matD0 θ ^ m) (charVecErr t θ) -
        ∑ j ∈ Finset.range m,
          Matrix.mulVec (matD0 θ ^ (m - 1 - j)) (singleStepDefectEven (2 ^ j * t) θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 2 ^ (m + 1) * t = 2 * (2 ^ m * t) := by rw [pow_succ']; ring
    rw [hpow, charVecErr_two_mul, ih, Matrix.mulVec_sub, Finset.sum_range_succ, pow_succ',
      ← Matrix.mulVec_mulVec]
    have hsum : Matrix.mulVec (matD0 θ)
        (∑ j ∈ Finset.range m,
          Matrix.mulVec (matD0 θ ^ (m - 1 - j)) (singleStepDefectEven (2 ^ j * t) θ)) =
        ∑ j ∈ Finset.range m,
          Matrix.mulVec (matD0 θ ^ (m - j)) (singleStepDefectEven (2 ^ j * t) θ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have hpow_j : matD0 θ * matD0 θ ^ (m - 1 - j) = matD0 θ ^ (m - j) := by
        rw [← pow_succ', show (m - 1 - j) + 1 = m - j by omega]
      have hmv : Matrix.mulVec (matD0 θ)
          (Matrix.mulVec (matD0 θ ^ (m - 1 - j)) (singleStepDefectEven (2 ^ j * t) θ)) i =
          Matrix.mulVec (matD0 θ ^ (m - j)) (singleStepDefectEven (2 ^ j * t) θ) i := by
        rw [Matrix.mulVec_mulVec, hpow_j]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at hmv
      exact hmv
    rw [hsum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel_nf

private lemma charVecErr_two_pow_mul_add_pred_eq (m t : ℕ) (θ : ℝ) :
    charVecErr (2 ^ m * t + 2 ^ m - 1) θ =
      Matrix.mulVec (matD1 θ ^ m) (charVecErr t θ) -
        ∑ j ∈ Finset.range m,
          Matrix.mulVec (matD1 θ ^ (m - 1 - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) * t + 2 ^ (m + 1) - 1 = 2 * (2 ^ m * t + 2 ^ m - 1) + 1 := by
      rw [pow_succ']; ring_nf; omega
    rw [hpow, charVecErr_two_mul_add_one, ih, Matrix.mulVec_sub, Finset.sum_range_succ, pow_succ',
      ← Matrix.mulVec_mulVec]
    have hsum : Matrix.mulVec (matD1 θ)
        (∑ j ∈ Finset.range m,
          Matrix.mulVec (matD1 θ ^ (m - 1 - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ)) =
        ∑ j ∈ Finset.range m,
          Matrix.mulVec (matD1 θ ^ (m - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have hpow_j : matD1 θ * matD1 θ ^ (m - 1 - j) = matD1 θ ^ (m - j) := by
        rw [← pow_succ', show (m - 1 - j) + 1 = m - j by omega]
      have hmv : Matrix.mulVec (matD1 θ)
          (Matrix.mulVec (matD1 θ ^ (m - 1 - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ)) i =
          Matrix.mulVec (matD1 θ ^ (m - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ) i := by
        rw [Matrix.mulVec_mulVec, hpow_j]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum] at hmv
      exact hmv
    rw [hsum, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    abel_nf

private lemma vecSupNorm_charVecErr_two_pow_mul_le {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ s θ, |θ| ≤ Real.pi → vecSupNorm (singleStepDefectEven s θ) ≤ C * |θ| ^ 3)
    (k t : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    vecSupNorm (charVecErr (2 ^ k * t) θ) ≤
      vecSupNorm (charVecErr t θ) + 4 * C * |θ| ^ 3 := by
  have hθ3 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, one_mul]; linarith [mul_nonneg hC hθ3]
  · rw [charVecErr_two_pow_mul_eq]
    refine (vecSupNorm_sub_le _ _).trans (add_le_add (vecSupNorm_matD0_pow_mulVec_le θ k _) ?_)
    refine (vecSupNorm_sum_le _ _).trans ?_
    have hsplit : ∀ m : ℕ, 1 ≤ m →
        (∑ j ∈ Finset.range m,
          vecSupNorm (Matrix.mulVec (matD0 θ ^ (m - 1 - j))
            (singleStepDefectEven (2 ^ j * t) θ))) ≤ 4 * C * |θ| ^ 3 := by
      intro m hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Finset.sum_range_succ']
      have hj0 : vecSupNorm (Matrix.mulVec (matD0 θ ^ (n + 1 - 1 - 0))
          (singleStepDefectEven (2 ^ 0 * t) θ)) ≤ C * |θ| ^ 3 := by
        simpa using (vecSupNorm_matD0_pow_mulVec_le θ n _).trans (hstep t θ hθ)
      have htail : (∑ j ∈ Finset.range n,
          vecSupNorm (Matrix.mulVec (matD0 θ ^ (n + 1 - 1 - (j + 1)))
            (singleStepDefectEven (2 ^ (j + 1) * t) θ))) ≤
          C * |θ| ^ 3 + (∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r) * (C * |θ| ^ 3) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; positivity
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn0)
          rw [Finset.sum_range_succ]
          have hlast : vecSupNorm (Matrix.mulVec (matD0 θ ^ (r + 1 + 1 - 1 - (r + 1)))
              (singleStepDefectEven (2 ^ (r + 1) * t) θ)) ≤ C * |θ| ^ 3 := by
            have hzero : r + 1 + 1 - 1 - (r + 1) = 0 := by omega
            rw [hzero, pow_zero, Matrix.one_mulVec]
            exact hstep _ θ hθ
          have hmid : (∑ j ∈ Finset.range r,
              vecSupNorm (Matrix.mulVec (matD0 θ ^ (r + 1 + 1 - 1 - (j + 1)))
                (singleStepDefectEven (2 ^ (j + 1) * t) θ))) ≤
              (∑ s ∈ Finset.range r, (1 / 2 : ℝ) ^ s) * (C * |θ| ^ 3) := by
            rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun s ↦ (1 / 2 : ℝ) ^ s * (C * |θ| ^ 3))
              r]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjlt : j < r := Finset.mem_range.mp hj
            obtain ⟨q, hq⟩ : ∃ q, 2 ^ (j + 1) * t = 2 * q := ⟨2 ^ j * t, by rw [pow_succ']; ring⟩
            have hz := singleStepDefectEven_two_mul_zero_one q θ
            rw [← hq] at hz
            have hdec := (matD0_pow_subspace_decay θ hz.1 hz.2
              (r + 1 + 1 - 1 - (j + 1)) (by omega)).2.2.2
            have hpow_eq : r + 1 + 1 - 1 - (j + 1) - 1 = r - 1 - j := by omega
            calc vecSupNorm (Matrix.mulVec (matD0 θ ^ (r + 1 + 1 - 1 - (j + 1)))
                  (singleStepDefectEven (2 ^ (j + 1) * t) θ))
                ≤ (1 / 2 : ℝ) ^ (r + 1 + 1 - 1 - (j + 1) - 1) *
                    vecSupNorm (singleStepDefectEven (2 ^ (j + 1) * t) θ) := hdec
              _ ≤ (1 / 2 : ℝ) ^ (r - 1 - j) * (C * |θ| ^ 3) := by
                  rw [hpow_eq]; exact mul_le_mul_of_nonneg_left (hstep _ θ hθ) (by positivity)
          have hgeom := geom_half_sum_le r
          have hnonneg : 0 ≤ C * |θ| ^ 3 := mul_nonneg hC hθ3
          have hsum_le : (∑ s ∈ Finset.range r, (1 / 2 : ℝ) ^ s) ≤
              ∑ s ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ r))
              (fun _ _ _ ↦ by positivity)
          nlinarith
      have hgeom_n := geom_half_sum_le n
      have hnonneg : 0 ≤ C * |θ| ^ 3 := mul_nonneg hC hθ3
      nlinarith
    exact hsplit k (by omega)

private lemma vecSupNorm_charVecErr_two_pow_mul_add_pred_le {C : ℝ} (hC : 0 ≤ C)
    (hstep : ∀ s θ, |θ| ≤ Real.pi → vecSupNorm (singleStepDefectOdd s θ) ≤ C * |θ| ^ 3)
    (k t : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    vecSupNorm (charVecErr (2 ^ k * t + 2 ^ k - 1) θ) ≤
      vecSupNorm (charVecErr t θ) + 4 * C * |θ| ^ 3 := by
  have hθ3 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [pow_zero, one_mul, Nat.add_sub_cancel]; linarith [mul_nonneg hC hθ3]
  · rw [charVecErr_two_pow_mul_add_pred_eq]
    refine (vecSupNorm_sub_le _ _).trans (add_le_add (vecSupNorm_matD1_pow_mulVec_le θ k _) ?_)
    refine (vecSupNorm_sum_le _ _).trans ?_
    have hsplit : ∀ m : ℕ, 1 ≤ m →
        (∑ j ∈ Finset.range m,
          vecSupNorm (Matrix.mulVec (matD1 θ ^ (m - 1 - j))
            (singleStepDefectOdd (2 ^ j * t + 2 ^ j - 1) θ))) ≤ 4 * C * |θ| ^ 3 := by
      intro m hm
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Finset.sum_range_succ']
      have hj0 : vecSupNorm (Matrix.mulVec (matD1 θ ^ (n + 1 - 1 - 0))
          (singleStepDefectOdd (2 ^ 0 * t + 2 ^ 0 - 1) θ)) ≤ C * |θ| ^ 3 := by
        simpa using (vecSupNorm_matD1_pow_mulVec_le θ n _).trans (hstep t θ hθ)
      have htail : (∑ j ∈ Finset.range n,
          vecSupNorm (Matrix.mulVec (matD1 θ ^ (n + 1 - 1 - (j + 1)))
            (singleStepDefectOdd (2 ^ (j + 1) * t + 2 ^ (j + 1) - 1) θ))) ≤
          C * |θ| ^ 3 + (∑ r ∈ Finset.range n, (1 / 2 : ℝ) ^ r) * (C * |θ| ^ 3) := by
        rcases eq_or_ne n 0 with rfl | hn0
        · rw [Finset.range_zero, Finset.sum_empty, Finset.sum_empty]; positivity
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hn0)
          rw [Finset.sum_range_succ]
          have hlast : vecSupNorm (Matrix.mulVec (matD1 θ ^ (r + 1 + 1 - 1 - (r + 1)))
              (singleStepDefectOdd (2 ^ (r + 1) * t + 2 ^ (r + 1) - 1) θ)) ≤ C * |θ| ^ 3 := by
            have hzero : r + 1 + 1 - 1 - (r + 1) = 0 := by omega
            rw [hzero, pow_zero, Matrix.one_mulVec]
            exact hstep _ θ hθ
          have hmid : (∑ j ∈ Finset.range r,
              vecSupNorm (Matrix.mulVec (matD1 θ ^ (r + 1 + 1 - 1 - (j + 1)))
                (singleStepDefectOdd (2 ^ (j + 1) * t + 2 ^ (j + 1) - 1) θ))) ≤
              (∑ s ∈ Finset.range r, (1 / 2 : ℝ) ^ s) * (C * |θ| ^ 3) := by
            rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun s ↦ (1 / 2 : ℝ) ^ s * (C * |θ| ^ 3))
              r]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjlt : j < r := Finset.mem_range.mp hj
            obtain ⟨q, hq⟩ : ∃ q, (2 ^ (j + 1) * t + 2 ^ (j + 1) - 1) + 1 = 2 * q := by
              refine ⟨2 ^ j * (t + 1), ?_⟩
              have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
              rw [pow_succ']
              ring_nf
              omega
            have hz := singleStepDefectOdd_four_five hq θ
            have hdec := (matD1_pow_subspace_decay θ hz.1 hz.2
              (r + 1 + 1 - 1 - (j + 1)) (by omega)).2.2.2
            have hpow_eq : r + 1 + 1 - 1 - (j + 1) - 1 = r - 1 - j := by omega
            calc vecSupNorm (Matrix.mulVec (matD1 θ ^ (r + 1 + 1 - 1 - (j + 1)))
                  (singleStepDefectOdd (2 ^ (j + 1) * t + 2 ^ (j + 1) - 1) θ))
                ≤ (1 / 2 : ℝ) ^ (r + 1 + 1 - 1 - (j + 1) - 1) *
                    vecSupNorm (singleStepDefectOdd (2 ^ (j + 1) * t + 2 ^ (j + 1) - 1) θ) := hdec
              _ ≤ (1 / 2 : ℝ) ^ (r - 1 - j) * (C * |θ| ^ 3) := by
                  rw [hpow_eq]; exact mul_le_mul_of_nonneg_left (hstep _ θ hθ) (by positivity)
          have hgeom := geom_half_sum_le r
          have hnonneg : 0 ≤ C * |θ| ^ 3 := mul_nonneg hC hθ3
          have hsum_le : (∑ s ∈ Finset.range r, (1 / 2 : ℝ) ^ s) ≤
              ∑ s ∈ Finset.range (r + 1), (1 / 2 : ℝ) ^ s :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ r))
              (fun _ _ _ ↦ by positivity)
          nlinarith
      have hgeom_n := geom_half_sum_le n
      have hnonneg : 0 ≤ C * |θ| ^ 3 := mul_nonneg hC hθ3
      nlinarith
    exact hsplit k (by omega)

/-- Boundary cubic bound $\|\widetilde{S}_0(\vartheta)\|_\infty \le C_0 |\vartheta|^3$
at $t = 0$. -/
theorem exists_charVecErr_zero_bound :
    ∃ C₀ > 0, ∀ θ : ℝ, |θ| ≤ Real.pi →
      vecSupNorm (charVecErr 0 θ) ≤ C₀ * |θ| ^ 3 := by
  obtain ⟨C, hC, hstep⟩ := exists_singleStepDefect_bound
  refine ⟨3 * C, by linarith, fun θ hθ ↦ ?_⟩
  have hX0 := (hstep 0 θ hθ).1
  have hX : ∀ i : Fin 6, ‖singleStepDefectEven 0 θ i‖ ≤ C * |θ| ^ 3 := fun i ↦
    (norm_apply_le_vecSupNorm _ i).trans hX0
  have hfix : charVecErr 0 θ =
      Matrix.mulVec (matD0 θ) (charVecErr 0 θ) - singleStepDefectEven 0 θ := by
    simpa using charVecErr_two_mul 0 θ
  have hm00 : evenMean 0 = 0 := (evenMean_and_oddMean_eq 0).1
  have hm01 : oddMean 0 = 0 := (evenMean_and_oddMean_eq 0).2.1
  have hv00 : evenVar 0 = 0 := by
    have h := congr_fun varVec_zero 0
    rw [varVec_zero_apply] at h
    simpa using h
  have hv01 : oddVar 0 = 0 := by
    have h := congr_fun varVec_zero 1
    rw [varVec_one_apply] at h
    simpa using h
  have he0 : charVecErr 0 θ 0 = 0 := by
    have hz0 : evenCharFun 0 θ = 1 := by
      have h := congr_fun (charVec_zero θ) 0
      rw [charVec_zero_apply] at h
      simpa using h
    rw [charVecErr_apply, charVec_zero_apply, charVecApprox_def]
    simp only [Matrix.cons_val_zero, mul_zero]
    rw [evenCharFunApprox_def, hz0, hm00, hv00]
    norm_num
  have he1 : charVecErr 0 θ 1 = 0 := by
    have hz1 : oddCharFun 0 θ = 1 := by
      have h := congr_fun (charVec_zero θ) 1
      rw [charVec_one_apply] at h
      simpa using h
    rw [charVecErr_apply, charVec_one_apply, charVecApprox_def]
    simp only [Matrix.cons_val_one, mul_zero]
    rw [oddCharFunApprox_def, hz1, hm01, hv01]
    norm_num
  have he2_eq : charVecErr 0 θ 2 = -singleStepDefectEven 0 θ 2 := by
    have h2 := congr_fun hfix 2
    simp only [Pi.sub_apply, matD0_mulVec, Fin.isValue, Matrix.cons_val_two,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.vecHead, Matrix.vecTail] at h2
    rw [he0, he1] at h2
    linear_combination h2
  have he2 : ‖charVecErr 0 θ 2‖ ≤ C * |θ| ^ 3 := by
    rw [he2_eq, norm_neg]; exact hX 2
  have he3_rel : ((2 : ℂ) - expI (-θ)) * charVecErr 0 θ 3 =
      charVecErr 0 θ 2 - 2 * singleStepDefectEven 0 θ 3 := by
    have h3 := congr_fun hfix 3
    simp only [Pi.sub_apply, matD0_mulVec] at h3
    change charVecErr 0 θ 3 =
      (charVecErr 0 θ 2 + expI (-θ) * charVecErr 0 θ 3) / 2 - singleStepDefectEven 0 θ 3 at h3
    linear_combination 2 * h3
  have hden : (1 : ℝ) ≤ ‖(2 : ℂ) - expI (-θ)‖ := by
    have htri := norm_sub_norm_le (2 : ℂ) (expI (-θ))
    rw [Complex.norm_ofNat, norm_expI] at htri
    linarith
  have he3 : ‖charVecErr 0 θ 3‖ ≤ 3 * C * |θ| ^ 3 := by
    have hmul : ‖charVecErr 0 θ 3‖ ≤ ‖((2 : ℂ) - expI (-θ)) * charVecErr 0 θ 3‖ := by
      rw [norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hden
    rw [he3_rel] at hmul
    have htri : ‖charVecErr 0 θ 2 - 2 * singleStepDefectEven 0 θ 3‖ ≤
        ‖charVecErr 0 θ 2‖ + 2 * ‖singleStepDefectEven 0 θ 3‖ := by
      calc ‖charVecErr 0 θ 2 - 2 * singleStepDefectEven 0 θ 3‖
          ≤ ‖charVecErr 0 θ 2‖ + ‖(2 : ℂ) * singleStepDefectEven 0 θ 3‖ := norm_sub_le _ _
        _ = ‖charVecErr 0 θ 2‖ + 2 * ‖singleStepDefectEven 0 θ 3‖ := by
            rw [norm_mul, Complex.norm_ofNat]
    have hX3 := hX 3
    linarith
  have he4_eq : charVecErr 0 θ 4 =
      (charVecErr 0 θ 2 + charVecErr 0 θ 3) / 2 - singleStepDefectEven 0 θ 4 := by
    have h4 := congr_fun hfix 4
    simp only [Pi.sub_apply, matD0_mulVec] at h4
    change charVecErr 0 θ 4 =
      (charVecErr 0 θ 2 + charVecErr 0 θ 3) / 2 - singleStepDefectEven 0 θ 4 at h4
    exact h4
  have he4 : ‖charVecErr 0 θ 4‖ ≤ 3 * C * |θ| ^ 3 := by
    rw [he4_eq]
    have h1 := norm_sub_le ((charVecErr 0 θ 2 + charVecErr 0 θ 3) / 2) (singleStepDefectEven 0 θ 4)
    have h2 : ‖(charVecErr 0 θ 2 + charVecErr 0 θ 3) / 2‖ ≤ 2 * C * |θ| ^ 3 := by
      rw [norm_div, Complex.norm_ofNat]
      have := norm_add_le (charVecErr 0 θ 2) (charVecErr 0 θ 3)
      linarith
    have hX4 := hX 4
    linarith
  have he5_eq : charVecErr 0 θ 5 =
      (expI θ * charVecErr 0 θ 2 + expI (-θ) * charVecErr 0 θ 3) / 2 -
        singleStepDefectEven 0 θ 5 := by
    have h5 := congr_fun hfix 5
    simp only [Pi.sub_apply, matD0_mulVec] at h5
    change charVecErr 0 θ 5 =
      (expI θ * charVecErr 0 θ 2 + expI (-θ) * charVecErr 0 θ 3) / 2 -
        singleStepDefectEven 0 θ 5 at h5
    exact h5
  have he5 : ‖charVecErr 0 θ 5‖ ≤ 3 * C * |θ| ^ 3 := by
    rw [he5_eq]
    have h1 := norm_sub_le ((expI θ * charVecErr 0 θ 2 + expI (-θ) * charVecErr 0 θ 3) / 2)
      (singleStepDefectEven 0 θ 5)
    have h2 : ‖(expI θ * charVecErr 0 θ 2 + expI (-θ) * charVecErr 0 θ 3) / 2‖ ≤
        2 * C * |θ| ^ 3 := by
      rw [norm_div, Complex.norm_ofNat]
      have hadd := norm_add_le (expI θ * charVecErr 0 θ 2) (expI (-θ) * charVecErr 0 θ 3)
      rw [norm_mul, norm_expI, one_mul, norm_mul, norm_expI, one_mul] at hadd
      linarith
    have hX5 := hX 5
    linarith
  rw [vecSupNorm_le_iff]
  intro i
  have hθ3 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  fin_cases i
  · change ‖charVecErr 0 θ 0‖ ≤ 3 * C * |θ| ^ 3; rw [he0, norm_zero]; positivity
  · change ‖charVecErr 0 θ 1‖ ≤ 3 * C * |θ| ^ 3; rw [he1, norm_zero]; positivity
  · exact he2.trans (by nlinarith)
  · exact he3
  · exact he4
  · exact he5

/-- Counterexample at $t = 0$ and $\vartheta = \pi$ to an unrestricted multi-step vector error bound
for all $t \in \mathbb{N}$: since $|0|_{\mathtt{01}} = 0$ while
$\alpha_1(\pi) = 0 \ne \alpha_1^*(\pi)$, we have $\|\widetilde{S}_0(\pi)\|_\infty > 0$, so no bound
of the form $K |0|_{\mathtt{01}} |\vartheta|^3$ can hold at $t = 0$. -/
theorem not_exists_charVecErr_bound_at_zero :
    ¬ ∃ K : ℝ, ∀ (t : ℕ) (θ : ℝ), |θ| ≤ Real.pi →
      vecSupNorm (charVecErr t θ) ≤ K * (blockCount01 t : ℝ) * |θ| ^ 3 := by
  rintro ⟨K, hK⟩
  have hbound := hK 0 Real.pi (by simp)
  simp only [blockCount01_zero, Nat.cast_zero, mul_zero, zero_mul] at hbound
  have hcomp2 : ‖charVecErr 0 Real.pi 2‖ ≤ 0 :=
    (norm_apply_le_vecSupNorm (charVecErr 0 Real.pi) 2).trans hbound
  have he2_eq : charVecErr 0 Real.pi 2 =
      evenCharFun 1 Real.pi - evenCharFunApprox 1 Real.pi := by
    rw [charVecErr_apply, charVec_two_apply, charVecApprox_def]
    simp
  have ha1 : evenCharFun 1 Real.pi = 0 := by
    have h2 := congr_fun (charVec_zero Real.pi) 2
    rw [charVec_two_apply] at h2
    have ha1' : evenCharFun 1 Real.pi = (expI Real.pi + 1) / 2 := by
      simpa using h2
    have hexp_pi : expI Real.pi = -1 := by
      rw [expI_def, mul_comm Complex.I, Complex.exp_pi_mul_I]
    rw [ha1', hexp_pi]
    norm_num
  have ha1s_ne : evenCharFunApprox 1 Real.pi ≠ 0 := by
    rw [evenCharFunApprox_def]
    exact Complex.exp_ne_zero _
  rw [he2_eq, ha1, zero_sub, norm_neg] at hcomp2
  exact ha1s_ne (norm_le_zero_iff.mp hcomp2)

/-- Multi-step vector error bound $\|\widetilde{S}_t(\vartheta)\|_\infty \le K N |\vartheta|^3$
for all $t \ge 1$ and $|\vartheta| \le \pi$, where $N = |t|_{\mathtt{01}}$. -/
theorem exists_charVecErr_bound :
    ∃ K > 0, ∀ (t : ℕ) (θ : ℝ), 1 ≤ t → |θ| ≤ Real.pi →
      vecSupNorm (charVecErr t θ) ≤ K * (blockCount01 t : ℝ) * |θ| ^ 3 := by
  obtain ⟨C, hC, hstep⟩ := exists_singleStepDefect_bound
  obtain ⟨C₀, hC₀, hzero⟩ := exists_charVecErr_zero_bound
  refine ⟨12 * C + C₀, by linarith, fun t θ ht hθ ↦ ?_⟩
  have hθ3 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  set K := 12 * C + C₀
  have hK_nn : 0 ≤ K := by positivity
  induction t using Nat.strongRecOn with
  | ind t ih =>
    obtain ⟨a, u, hu0, hu1, htu⟩ := exists_odd_mul_two_pow t (by omega)
    have hcnt_a : blockCount01 t = blockCount01 u := by rw [htu, blockCount01_two_pow_mul]
    have hstep_a : vecSupNorm (charVecErr t θ) ≤
        vecSupNorm (charVecErr u θ) + 4 * C * |θ| ^ 3 := by
      rw [htu]; exact vecSupNorm_charVecErr_two_pow_mul_le (le_of_lt hC)
        (fun s φ hφ ↦ (hstep s φ hφ).1) a u hθ
    rcases exists_block_decomposition u hu0 hu1 with
      ⟨q, hq, hu_eq⟩ | ⟨p, q, r, hp, hq, hr0, hr1, hu_eq⟩
    · have hu_rep : u = 2 ^ q * 0 + 2 ^ q - 1 := by simp [hu_eq]
      have hcnt_u : (blockCount01 u : ℝ) = 1 := by
        have h1 : blockCount01 (2 ^ q * 0 + 2 ^ q - 1) = 1 := by
          rw [blockCount01_two_pow_mul_add_pred hq 0, mul_zero, zero_add, blockCount01_one]
        rw [hu_rep, h1]; norm_num
      have hstep_u : vecSupNorm (charVecErr u θ) ≤
          vecSupNorm (charVecErr 0 θ) + 4 * C * |θ| ^ 3 := by
        rw [hu_rep]; exact vecSupNorm_charVecErr_two_pow_mul_add_pred_le (le_of_lt hC)
          (fun s φ hφ ↦ (hstep s φ hφ).2) q 0 hθ
      have hz0 := hzero θ hθ
      rw [hcnt_a, hcnt_u]
      calc vecSupNorm (charVecErr t θ)
          ≤ vecSupNorm (charVecErr u θ) + 4 * C * |θ| ^ 3 := hstep_a
        _ ≤ (vecSupNorm (charVecErr 0 θ) + 4 * C * |θ| ^ 3) + 4 * C * |θ| ^ 3 := by linarith
        _ ≤ (C₀ * |θ| ^ 3 + 4 * C * |θ| ^ 3) + 4 * C * |θ| ^ 3 := by linarith
        _ ≤ K * 1 * |θ| ^ 3 := by dsimp [K]; nlinarith
    · have hu_rep : u = 2 ^ q * (2 ^ p * r) + 2 ^ q - 1 := by
        have : 2 ^ q * (2 ^ p * r) = 2 ^ (p + q) * r := by rw [pow_add]; ring
        omega
      have hcnt_u : (blockCount01 u : ℝ) = (blockCount01 r : ℝ) + 1 := by
        have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
        have h41 : 2 * (2 ^ p * r) + 1 = 4 * (2 ^ (p - 1) * r) + 1 := by rw [hpow_p]; ring
        rw [hu_rep, blockCount01_two_pow_mul_add_pred hq (2 ^ p * r), h41,
          blockCount01_four_mul_add_one, blockCount01_two_pow_mul]
        push_cast; ring
      have hr_lt : r < t := by
        have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
        have h1q : 1 ≤ 2 ^ q := Nat.one_le_two_pow
        have h2 : 2 ≤ 2 ^ (p + q) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p + q) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3 : 2 * r ≤ 2 ^ (p + q) * r := Nat.mul_le_mul_right r h2
        have h4 : u ≤ 2 ^ a * u := Nat.le_mul_of_pos_left u (by omega)
        omega
      have ihr := ih r hr_lt hr0
      have hstep_u : vecSupNorm (charVecErr u θ) ≤
          vecSupNorm (charVecErr (2 ^ p * r) θ) + 4 * C * |θ| ^ 3 := by
        rw [hu_rep]; exact vecSupNorm_charVecErr_two_pow_mul_add_pred_le (le_of_lt hC)
          (fun s φ hφ ↦ (hstep s φ hφ).2) q (2 ^ p * r) hθ
      have hstep_p : vecSupNorm (charVecErr (2 ^ p * r) θ) ≤
          vecSupNorm (charVecErr r θ) + 4 * C * |θ| ^ 3 :=
        vecSupNorm_charVecErr_two_pow_mul_le (le_of_lt hC)
          (fun s φ hφ ↦ (hstep s φ hφ).1) p r hθ
      rw [hcnt_a, hcnt_u]
      calc vecSupNorm (charVecErr t θ)
          ≤ vecSupNorm (charVecErr u θ) + 4 * C * |θ| ^ 3 := hstep_a
        _ ≤ vecSupNorm (charVecErr (2 ^ p * r) θ) + 8 * C * |θ| ^ 3 := by linarith
        _ ≤ vecSupNorm (charVecErr r θ) + 12 * C * |θ| ^ 3 := by linarith
        _ ≤ K * (blockCount01 r : ℝ) * |θ| ^ 3 + 12 * C * |θ| ^ 3 := by linarith
        _ ≤ K * ((blockCount01 r : ℝ) + 1) * |θ| ^ 3 := by dsimp [K]; nlinarith

/-! ### Proposition `\ref{prop_char_fun_approx}`: Gaussian approximation of $\gamma_t(\vartheta)$ -/

private lemma norm_cexp_sub_quad_le' {z : ℂ} (hz : ‖z‖ ≤ 500) :
    ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ 10 ^ 240 * ‖z‖ ^ 3 := by
  by_cases hsmall : ‖z‖ ≤ 2
  · have hx : ‖z‖ / (3 : ℕ).succ ≤ 1 / 2 := by norm_num; linarith
    have hb := Complex.exp_bound' (x := z) (n := 3) hx
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hb
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
      Nat.factorial_two, Nat.cast_ofNat] at hb
    have hfact : (3 : ℕ).factorial = 6 := by decide
    rw [hfact] at hb
    simp only [Nat.cast_ofNat] at hb
    have hnn : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
    have hb' : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 / 6 * 2 := by
      simpa [add_assoc] using hb
    nlinarith
  · push Not at hsmall
    have hexp : ‖Complex.exp z‖ ≤ Real.exp 500 := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    have h1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤
        Real.exp 500 + 1 + 500 + 500 ^ 2 / 2 := by
      have htri1 : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤
          ‖Complex.exp z‖ + ‖1 + z + z ^ 2 / 2‖ := norm_sub_le _ _
      have htri2 : ‖(1 : ℂ) + z + z ^ 2 / 2‖ ≤ ‖(1 : ℂ) + z‖ + ‖z ^ 2 / 2‖ :=
        norm_add_le _ _
      have htri3 : ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      have hdiv2 : ‖z ^ 2 / 2‖ = ‖z‖ ^ 2 / 2 := by
        simp only [norm_div, Complex.norm_ofNat, norm_pow]
      rw [norm_one] at htri3
      have hsq : ‖z‖ ^ 2 ≤ 500 ^ 2 := by nlinarith [norm_nonneg z]
      linarith
    have hsq2 : 4 ≤ ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hcube : 8 ≤ ‖z‖ ^ 3 := by nlinarith [norm_nonneg z]
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h3pow : (3 : ℝ) ^ 25 ≤ 10 ^ 12 := by norm_num
    have hexp_bound : Real.exp 500 ≤ 10 ^ 240 := by
      calc Real.exp 500 = (Real.exp 1) ^ 500 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ (3 : ℝ) ^ 500 := pow_le_pow_left₀ (Real.exp_nonneg 1) hexp1 500
        _ = ((3 : ℝ) ^ 25) ^ 20 := by rw [← pow_mul]
        _ ≤ ((10 : ℝ) ^ 12) ^ 20 := pow_le_pow_left₀ (by positivity) h3pow 20
        _ = 10 ^ 240 := by norm_num
    nlinarith

private lemma norm_two_exp_sub_exp_sub_exp_le'
    {a0 a1 a2 b0 b1 b2 θ : ℝ}
    (ha0 : |a0| ≤ 2) (ha1 : |a1| ≤ 2) (ha2 : |a2| ≤ 2)
    (hb0 : |b0| ≤ 30) (hb1 : |b1| ≤ 30) (hb2 : |b2| ≤ 30)
    (hlin : 2 * a0 = a1 + a2)
    (hquad : 2 * (a0 ^ 2 + 2 * b0) = (a1 ^ 2 + 2 * b1) + (a2 ^ 2 + 2 * b2))
    (hθ : |θ| ≤ Real.pi) :
    ‖2 * Complex.exp (Complex.I * (a0 : ℂ) * (θ : ℂ) - (b0 : ℂ) * (θ : ℂ) ^ 2) -
      Complex.exp (Complex.I * (a1 : ℂ) * (θ : ℂ) - (b1 : ℂ) * (θ : ℂ) ^ 2) -
      Complex.exp (Complex.I * (a2 : ℂ) * (θ : ℂ) - (b2 : ℂ) * (θ : ℂ) ^ 2)‖ ≤
      10 ^ 250 * |θ| ^ 3 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hθ4 : |θ| ≤ 4 := hθ.trans (le_of_lt hpi)
  have hθ_nn : 0 ≤ |θ| := abs_nonneg θ
  have hθ2_le : θ ^ 2 ≤ 4 * |θ| := by
    calc θ ^ 2 = |θ| * |θ| := by rw [← sq_abs, sq]
      _ ≤ 4 * |θ| := mul_le_mul_of_nonneg_right hθ4 hθ_nn
  have hθ4_le : |θ| ^ 4 ≤ 4 * |θ| ^ 3 := by
    calc |θ| ^ 4 = |θ| * |θ| ^ 3 := by ring
      _ ≤ 4 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hθ4 (pow_nonneg hθ_nn 3)
  let u : ℝ → ℝ → ℂ := fun a b ↦
    Complex.I * (a : ℂ) * (θ : ℂ) - (b : ℂ) * (θ : ℂ) ^ 2
  have hu_norm : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 → ‖u a b‖ ≤ 122 * |θ| := by
    intro a b ha hb
    dsimp only [u]
    calc ‖Complex.I * (a : ℂ) * (θ : ℂ) - (b : ℂ) * (θ : ℂ) ^ 2‖
        ≤ ‖Complex.I * (a : ℂ) * (θ : ℂ)‖ + ‖(b : ℂ) * (θ : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |a| * |θ| + |b| * θ ^ 2 := by simp [Complex.norm_real, sq_abs]
      _ ≤ 2 * |θ| + 30 * (4 * |θ|) := by gcongr
      _ = 122 * |θ| := by ring
  have hu_le500 : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 → ‖u a b‖ ≤ 500 := by
    intro a b ha hb; have h1 := hu_norm a b ha hb; linarith
  have hrem : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 30 →
      ‖Complex.exp (u a b) - (1 + u a b + (u a b) ^ 2 / 2)‖ ≤
        10 ^ 240 * (122 ^ 3) * |θ| ^ 3 := by
    intro a b ha hb
    have h1 := norm_cexp_sub_quad_le' (hu_le500 a b ha hb)
    have h2 := hu_norm a b ha hb
    have h3 : ‖u a b‖ ^ 3 ≤ (122 * |θ|) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) h2 3
    calc ‖Complex.exp (u a b) - (1 + u a b + (u a b) ^ 2 / 2)‖
        ≤ 10 ^ 240 * ‖u a b‖ ^ 3 := h1
      _ ≤ 10 ^ 240 * (122 * |θ|) ^ 3 := by gcongr
      _ = 10 ^ 240 * 122 ^ 3 * |θ| ^ 3 := by ring
  let q : ℝ → ℝ → ℂ := fun a b ↦ 1 + u a b + (u a b) ^ 2 / 2
  have hlinC : (2 : ℂ) * a0 = (a1 : ℂ) + (a2 : ℂ) := by exact_mod_cast hlin
  have hquadC : (2 : ℂ) * ((a0 : ℂ) ^ 2 + 2 * (b0 : ℂ)) =
      ((a1 : ℂ) ^ 2 + 2 * (b1 : ℂ)) + ((a2 : ℂ) ^ 2 + 2 * (b2 : ℂ)) := by exact_mod_cast hquad
  have hq_diff : 2 * q a0 b0 - q a1 b1 - q a2 b2 =
      (Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) + (a2 : ℂ) * (b2 : ℂ))) *
        (θ : ℂ) ^ 3 +
      ((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4 := by
    dsimp only [q, u]
    calc 2 * (1 + (Complex.I * ↑a0 * ↑θ - ↑b0 * ↑θ ^ 2) +
            (Complex.I * ↑a0 * ↑θ - ↑b0 * ↑θ ^ 2) ^ 2 / 2) -
          (1 + (Complex.I * ↑a1 * ↑θ - ↑b1 * ↑θ ^ 2) +
            (Complex.I * ↑a1 * ↑θ - ↑b1 * ↑θ ^ 2) ^ 2 / 2) -
          (1 + (Complex.I * ↑a2 * ↑θ - ↑b2 * ↑θ ^ 2) +
            (Complex.I * ↑a2 * ↑θ - ↑b2 * ↑θ ^ 2) ^ 2 / 2)
        = Complex.I * (2 * ↑a0 - ↑a1 - ↑a2) * ↑θ -
            (2 * (↑a0 ^ 2 + 2 * ↑b0) - (↑a1 ^ 2 + 2 * ↑b1) - (↑a2 ^ 2 + 2 * ↑b2)) *
              (↑θ ^ 2 / 2) +
            (Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
            (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4 := by
          ring_nf; rw [Complex.I_sq]; ring
      _ = (Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
            (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4 := by
          rw [hlinC, hquadC]; ring
  have hq_norm : ‖2 * q a0 b0 - q a1 b1 - q a2 b2‖ ≤ 10000 * |θ| ^ 3 := by
    rw [hq_diff]
    have hcoeff1 : ‖Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
        (a2 : ℂ) * (b2 : ℂ))‖ ≤ 240 := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have ht1 := norm_add_le (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ))
        ((a2 : ℂ) * (b2 : ℂ))
      have ht2 := norm_add_le (-2 * (a0 : ℂ) * (b0 : ℂ)) ((a1 : ℂ) * (b1 : ℂ))
      have hnorm : ‖-2 * (a0 : ℂ) * (b0 : ℂ)‖ + ‖(a1 : ℂ) * (b1 : ℂ)‖ +
          ‖(a2 : ℂ) * (b2 : ℂ)‖ = 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2| := by
        simp [Complex.norm_real]
      have hbd : 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2| ≤ 240 := by
        calc 2 * |a0| * |b0| + |a1| * |b1| + |a2| * |b2|
            ≤ 2 * 2 * 30 + 2 * 30 + 2 * 30 := by gcongr
          _ = 240 := by norm_num
      linarith
    have hcoeff2 : ‖(b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2‖ ≤ 1800 := by
      have ht1 := norm_sub_le ((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2) ((b2 : ℂ) ^ 2 / 2)
      have ht2 := norm_sub_le ((b0 : ℂ) ^ 2) ((b1 : ℂ) ^ 2 / 2)
      have hnorm : ‖(b0 : ℂ) ^ 2‖ + ‖(b1 : ℂ) ^ 2 / 2‖ + ‖(b2 : ℂ) ^ 2 / 2‖ =
          |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2 := by simp [Complex.norm_real]
      have hbd : |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2 ≤ 1800 := by
        calc |b0| ^ 2 + |b1| ^ 2 / 2 + |b2| ^ 2 / 2
            ≤ 30 ^ 2 + 30 ^ 2 / 2 + 30 ^ 2 / 2 := by gcongr
          _ = 1800 := by norm_num
      linarith
    calc ‖(Complex.I * (-2 * ↑a0 * ↑b0 + ↑a1 * ↑b1 + ↑a2 * ↑b2)) * ↑θ ^ 3 +
          (↑b0 ^ 2 - ↑b1 ^ 2 / 2 - ↑b2 ^ 2 / 2) * ↑θ ^ 4‖
        ≤ ‖(Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
            (a2 : ℂ) * (b2 : ℂ))) * (θ : ℂ) ^ 3‖ +
          ‖((b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2) * (θ : ℂ) ^ 4‖ := norm_add_le _ _
      _ = ‖Complex.I * (-2 * (a0 : ℂ) * (b0 : ℂ) + (a1 : ℂ) * (b1 : ℂ) +
            (a2 : ℂ) * (b2 : ℂ))‖ * |θ| ^ 3 +
          ‖(b0 : ℂ) ^ 2 - (b1 : ℂ) ^ 2 / 2 - (b2 : ℂ) ^ 2 / 2‖ * |θ| ^ 4 := by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 240 * |θ| ^ 3 + 1800 * (4 * |θ| ^ 3) := by gcongr
      _ ≤ 10000 * |θ| ^ 3 := by linarith [pow_nonneg hθ_nn 3]
  have hdecomp : 2 * Complex.exp (u a0 b0) - Complex.exp (u a1 b1) - Complex.exp (u a2 b2) =
      2 * (Complex.exp (u a0 b0) - q a0 b0) - (Complex.exp (u a1 b1) - q a1 b1) -
        (Complex.exp (u a2 b2) - q a2 b2) + (2 * q a0 b0 - q a1 b1 - q a2 b2) := by ring
  change ‖2 * Complex.exp (u a0 b0) - Complex.exp (u a1 b1) - Complex.exp (u a2 b2)‖ ≤ _
  rw [hdecomp]
  have hr0 := hrem a0 b0 ha0 hb0
  have hr1 := hrem a1 b1 ha1 hb1
  have hr2 := hrem a2 b2 ha2 hb2
  have ht1 := norm_add_le (2 * (Complex.exp (u a0 b0) - q a0 b0) -
    (Complex.exp (u a1 b1) - q a1 b1) - (Complex.exp (u a2 b2) - q a2 b2))
    (2 * q a0 b0 - q a1 b1 - q a2 b2)
  have ht2 := norm_sub_le (2 * (Complex.exp (u a0 b0) - q a0 b0) -
    (Complex.exp (u a1 b1) - q a1 b1)) (Complex.exp (u a2 b2) - q a2 b2)
  have ht3 := norm_sub_le (2 * (Complex.exp (u a0 b0) - q a0 b0))
    (Complex.exp (u a1 b1) - q a1 b1)
  have h2norm : ‖(2 : ℂ) * (Complex.exp (u a0 b0) - q a0 b0)‖ =
      2 * ‖Complex.exp (u a0 b0) - q a0 b0‖ := by simp
  have hconst : 4 * (10 ^ 240 * (122 ^ 3 : ℝ)) + 10000 ≤ 10 ^ 250 := by norm_num
  calc ‖2 * (Complex.exp (u a0 b0) - q a0 b0) - (Complex.exp (u a1 b1) - q a1 b1) -
          (Complex.exp (u a2 b2) - q a2 b2) + (2 * q a0 b0 - q a1 b1 - q a2 b2)‖
      ≤ 2 * ‖Complex.exp (u a0 b0) - q a0 b0‖ + ‖Complex.exp (u a1 b1) - q a1 b1‖ +
          ‖Complex.exp (u a2 b2) - q a2 b2‖ + ‖2 * q a0 b0 - q a1 b1 - q a2 b2‖ := by
        linarith [ht1, ht2, ht3, h2norm]
    _ ≤ 2 * (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) + (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) +
          (10 ^ 240 * 122 ^ 3 * |θ| ^ 3) + 10000 * |θ| ^ 3 := by gcongr
    _ = (4 * (10 ^ 240 * (122 ^ 3 : ℝ)) + 10000) * |θ| ^ 3 := by ring
    _ ≤ 10 ^ 250 * |θ| ^ 3 := mul_le_mul_of_nonneg_right hconst (pow_nonneg hθ_nn 3)

private lemma recVar_eq_avg_evenVar_oddVar (t : ℕ) :
    recVar t = (evenVar t + oddVar t) / 2 + (if Even t then 0 else 1 / 4) := by
  have hv00 : evenVar 0 = 0 := by
    have h := congr_fun varVec_zero 0
    rw [varVec_zero_apply] at h
    simpa using h
  have hv01 : oddVar 0 = 0 := by
    have h := congr_fun varVec_zero 1
    rw [varVec_one_apply] at h
    simpa using h
  have hv10 : evenVar 1 = 1 / 4 := by
    have h := congr_fun varVec_zero 2
    rw [varVec_two_apply] at h
    simpa using h
  have hv11 : oddVar 1 = 9 / 4 := by
    have h := congr_fun varVec_zero 3
    rw [varVec_three_apply] at h
    simp at h
    linarith
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [recVar_zero, hv00, hv01]
    rcases eq_or_ne t 1 with rfl | ht1
    · have hodd : ¬ Even (1 : ℕ) := by decide
      simp [recVar_one, hv10, hv11, hodd]
      norm_num
    obtain ⟨q, r, hr4, rfl⟩ : ∃ q r, r < 4 ∧ t = 4 * q + r := ⟨t / 4, t % 4, by omega, by omega⟩
    have hmod : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hmod with rfl | rfl | rfl | rfl
    · have h4q0 : 4 * q + 0 = 4 * q := by omega
      have hlt : 2 * q < 4 * q := by omega
      have hev4 : Even (4 * q) := ⟨2 * q, by omega⟩
      have hev2 : Even (2 * q) := ⟨q, by omega⟩
      have hih := ih (2 * q) hlt
      simp only [hev2, ↓reduceIte, add_zero] at hih
      rw [h4q0]
      simp only [hev4, ↓reduceIte, add_zero, recVar_four_mul, evenVar_four_mul_zero,
        oddVar_four_mul_zero]
      linarith
    · have hlt0 : 2 * q < 4 * q + 1 := by omega
      have hlt1 : 2 * q + 1 < 4 * q + 1 := by omega
      have hodd4 : ¬ Even (4 * q + 1) := by rintro ⟨k, hk⟩; omega
      have hev2 : Even (2 * q) := ⟨q, by omega⟩
      have hodd2 : ¬ Even (2 * q + 1) := by rintro ⟨k, hk⟩; omega
      have ih0 := ih (2 * q) hlt0
      have ih1 := ih (2 * q + 1) hlt1
      simp only [hev2, ↓reduceIte, add_zero] at ih0
      simp only [hodd2, ↓reduceIte] at ih1
      have h4q1 : 4 * q + 1 = 2 * (2 * q) + 1 := by omega
      rw [h4q1, recVar_two_mul_add_one, ← h4q1]
      simp only [hodd4, ↓reduceIte, evenVar_four_mul_one, oddVar_four_mul_one]
      linarith
    · have hlt : 2 * q + 1 < 4 * q + 2 := by omega
      have hev4 : Even (4 * q + 2) := ⟨2 * q + 1, by omega⟩
      have hodd2 : ¬ Even (2 * q + 1) := by rintro ⟨k, hk⟩; omega
      have hih := ih (2 * q + 1) hlt
      simp only [hodd2, ↓reduceIte] at hih
      simp only [hev4, ↓reduceIte, add_zero, recVar_four_mul_add_two, evenVar_four_mul_two,
        oddVar_four_mul_two]
      linarith
    · have hlt1 : 2 * q + 1 < 4 * q + 3 := by omega
      have hlt2 : 2 * q + 2 < 4 * q + 3 := by omega
      have hodd4 : ¬ Even (4 * q + 3) := by rintro ⟨k, hk⟩; omega
      have hodd2 : ¬ Even (2 * q + 1) := by rintro ⟨k, hk⟩; omega
      have hev2 : Even (2 * q + 2) := ⟨q + 1, by omega⟩
      have ih1 := ih (2 * q + 1) hlt1
      have ih2 := ih (2 * q + 2) hlt2
      simp only [hodd2, ↓reduceIte] at ih1
      simp only [hev2, ↓reduceIte, add_zero] at ih2
      have h43 : 4 * q + 3 = 2 * (2 * q + 1) + 1 := by omega
      have h22 : (2 * q + 1) + 1 = 2 * q + 2 := by omega
      rw [h43, recVar_two_mul_add_one, h22, ← h43]
      simp only [hodd4, ↓reduceIte, evenVar_four_mul_three, oddVar_four_mul_three]
      linarith

private lemma norm_charFunApprox_avg_sub_le (t : ℕ) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    ‖(evenCharFunApprox t θ + oddCharFunApprox t θ) / 2 - charFunApprox t θ‖ ≤
      10 ^ 250 * |θ| ^ 3 := by
  have hΔ : |oddVar t - evenVar t| ≤ 48 := by
    rw [abs_sub_comm]; exact abs_evenVar_sub_oddVar_le t
  have ha1 := norm_evenCharFunApprox_le_one t θ
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h2s : s + s = 2 * s := by omega
    rw [h2s] at hΔ ha1 ⊢
    obtain ⟨hma, hmb, _, _⟩ := evenMean_and_oddMean_eq s
    have hv : recVar (2 * s) = (evenVar (2 * s) + oddVar (2 * s)) / 2 := by
      have h2 := recVar_eq_avg_evenVar_oddVar (2 * s)
      have hev : Even (2 * s) := ⟨s, by ring⟩
      simp only [hev, ↓reduceIte, add_zero] at h2
      exact h2
    have hid : (evenCharFunApprox (2 * s) θ + oddCharFunApprox (2 * s) θ) / 2 -
        charFunApprox (2 * s) θ =
        -(evenCharFunApprox (2 * s) θ / 2) *
          (2 * Complex.exp (Complex.I * (0 : ℝ) * θ -
              ((oddVar (2 * s) - evenVar (2 * s)) / 4 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ -
              ((oddVar (2 * s) - evenVar (2 * s)) / 2 : ℝ) * θ ^ 2)) := by
      rw [evenCharFunApprox_def, oddCharFunApprox_def, charFunApprox_def]
      rw [hma, hmb, hv]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, zero_sub, Complex.exp_zero]
      have hexp1 : -(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2) +
          -(↑((oddVar (2 * s) - evenVar (2 * s)) / 4) * (θ : ℂ) ^ 2) =
          -(↑((evenVar (2 * s) + oddVar (2 * s)) / 2) / 2) * (θ : ℂ) ^ 2 := by
        push_cast; ring
      have hexp2 : -(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2) +
          -(↑((oddVar (2 * s) - evenVar (2 * s)) / 2) * (θ : ℂ) ^ 2) =
          -(↑(oddVar (2 * s)) / 2 * (θ : ℂ) ^ 2) := by
        push_cast; ring
      calc (Complex.exp (-(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2)) +
              Complex.exp (-(↑(oddVar (2 * s)) / 2 * (θ : ℂ) ^ 2))) / 2 -
            Complex.exp (-(↑((evenVar (2 * s) + oddVar (2 * s)) / 2) / 2) * (θ : ℂ) ^ 2)
          = (Complex.exp (-(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2)) +
              Complex.exp (-(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2) +
                -(↑((oddVar (2 * s) - evenVar (2 * s)) / 2) * (θ : ℂ) ^ 2))) / 2 -
            Complex.exp (-(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2) +
              -(↑((oddVar (2 * s) - evenVar (2 * s)) / 4) * (θ : ℂ) ^ 2)) := by
            rw [hexp1, hexp2]
        _ = -(Complex.exp (-(↑(evenVar (2 * s)) / 2 * (θ : ℂ) ^ 2)) / 2) *
              (2 * Complex.exp (-(↑((oddVar (2 * s) - evenVar (2 * s)) / 4) * (θ : ℂ) ^ 2)) - 1 -
                Complex.exp (-(↑((oddVar (2 * s) - evenVar (2 * s)) / 2) * (θ : ℂ) ^ 2))) := by
            rw [Complex.exp_add, Complex.exp_add]
            ring
    rw [hid, norm_mul, norm_neg, norm_div, Complex.norm_ofNat]
    have hb := norm_two_exp_sub_exp_sub_exp_le'
      (a0 := 0) (a1 := 0) (a2 := 0)
      (b0 := (oddVar (2 * s) - evenVar (2 * s)) / 4)
      (b1 := 0)
      (b2 := (oddVar (2 * s) - evenVar (2 * s)) / 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith [hΔ])
      (by norm_num)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hΔ])
      (by ring) (by ring) hθ
    have hnn : 0 ≤ ‖2 * Complex.exp (Complex.I * ↑(0 : ℝ) * ↑θ -
        ↑((oddVar (2 * s) - evenVar (2 * s)) / 4) * ↑θ ^ 2) -
        Complex.exp (Complex.I * ↑(0 : ℝ) * ↑θ - ↑(0 : ℝ) * ↑θ ^ 2) -
        Complex.exp (Complex.I * ↑(0 : ℝ) * ↑θ -
          ↑((oddVar (2 * s) - evenVar (2 * s)) / 2) * ↑θ ^ 2)‖ := norm_nonneg _
    nlinarith
  · obtain ⟨_, _, hma, hmb⟩ := evenMean_and_oddMean_eq s
    have hv : recVar (2 * s + 1) = (evenVar (2 * s + 1) + oddVar (2 * s + 1)) / 2 + 1 / 4 := by
      have h2 := recVar_eq_avg_evenVar_oddVar (2 * s + 1)
      have hodd : ¬ Even (2 * s + 1) := by rintro ⟨k, hk⟩; omega
      simp only [hodd, ↓reduceIte] at h2
      exact h2
    have hid : (evenCharFunApprox (2 * s + 1) θ + oddCharFunApprox (2 * s + 1) θ) / 2 -
        charFunApprox (2 * s + 1) θ =
        -(evenCharFunApprox (2 * s + 1) θ / 2) *
          (2 * Complex.exp (Complex.I * (-1 / 2 : ℝ) * θ -
              ((2 * (oddVar (2 * s + 1) - evenVar (2 * s + 1)) + 1) / 8 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (0 : ℝ) * θ - (0 : ℝ) * θ ^ 2) -
            Complex.exp (Complex.I * (-1 : ℝ) * θ -
              ((oddVar (2 * s + 1) - evenVar (2 * s + 1)) / 2 : ℝ) * θ ^ 2)) := by
      rw [evenCharFunApprox_def, oddCharFunApprox_def, charFunApprox_def]
      rw [hma, hmb, hv]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, Complex.exp_zero]
      have hmul1 : Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * (θ : ℂ) -
            ((evenVar (2 * s + 1) : ℂ) / 2) * (θ : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((-1 / 2 : ℝ) : ℂ) * (θ : ℂ) -
            (((2 * (oddVar (2 * s + 1) - evenVar (2 * s + 1)) + 1) / 8 : ℝ) : ℂ) *
              (θ : ℂ) ^ 2) =
          Complex.exp (-((((evenVar (2 * s + 1) + oddVar (2 * s + 1)) / 2 + 1 / 4 : ℝ) : ℂ) / 2) *
            (θ : ℂ) ^ 2) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hmul2 : Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ) * (θ : ℂ) -
            ((evenVar (2 * s + 1) : ℂ) / 2) * (θ : ℂ) ^ 2) *
          Complex.exp (Complex.I * ((-1 : ℝ) : ℂ) * (θ : ℂ) -
            ((((oddVar (2 * s + 1) - evenVar (2 * s + 1)) / 2 : ℝ) : ℂ)) * (θ : ℂ) ^ 2) =
          Complex.exp (Complex.I * ((-1 / 2 : ℝ) : ℂ) * (θ : ℂ) -
            ((oddVar (2 * s + 1) : ℂ) / 2) * (θ : ℂ) ^ 2) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← hmul1, ← hmul2]
      ring
    rw [hid, norm_mul, norm_neg, norm_div, Complex.norm_ofNat]
    have hb := norm_two_exp_sub_exp_sub_exp_le'
      (a0 := -1 / 2) (a1 := 0) (a2 := -1)
      (b0 := (2 * (oddVar (2 * s + 1) - evenVar (2 * s + 1)) + 1) / 8)
      (b1 := 0)
      (b2 := (oddVar (2 * s + 1) - evenVar (2 * s + 1)) / 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have := abs_add_le (2 * (oddVar (2 * s + 1) - evenVar (2 * s + 1))) 1
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by norm_num : (0 : ℝ) < 1)] at this
        linarith [hΔ])
      (by norm_num)
      (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hΔ])
      (by ring) (by ring) hθ
    have hnn : 0 ≤ ‖2 * Complex.exp (Complex.I * ↑(-1 / 2 : ℝ) * ↑θ -
        ↑((2 * (oddVar (2 * s + 1) - evenVar (2 * s + 1)) + 1) / 8) * ↑θ ^ 2) -
        Complex.exp (Complex.I * ↑(0 : ℝ) * ↑θ - ↑(0 : ℝ) * ↑θ ^ 2) -
        Complex.exp (Complex.I * ↑(-1 : ℝ) * ↑θ -
          ↑((oddVar (2 * s + 1) - evenVar (2 * s + 1)) / 2) * ↑θ ^ 2)‖ := norm_nonneg _
    nlinarith

/-- Gaussian approximation of $\gamma_t(\vartheta)$: there exists an absolute constant $L > 0$
such that $|\widetilde{\gamma}_t(\vartheta)| \le L N |\vartheta|^3$ for all $t \in \mathbb{N}$
and $|\vartheta| \le \pi$, where $N = |t|_{\mathtt{01}}$. -/
theorem exists_charFunErr_bound :
    ∃ L > 0, ∀ (t : ℕ) (θ : ℝ), |θ| ≤ Real.pi →
      ‖charFunErr t θ‖ ≤ L * (blockCount01 t : ℝ) * |θ| ^ 3 := by
  obtain ⟨K, hK, hvec⟩ := exists_charVecErr_bound
  obtain ⟨C₀, hC₀, hzero⟩ := exists_charVecErr_zero_bound
  set M := max K C₀
  refine ⟨M + 10 ^ 250, by positivity, fun t θ hθ ↦ ?_⟩
  have hθ3 : 0 ≤ |θ| ^ 3 := pow_nonneg (abs_nonneg θ) 3
  rcases eq_or_ne t 0 with rfl | ht0
  · have hγ0 : charFun 0 θ = 1 := by
      have hz := charVec_zero θ
      have ha0 : evenCharFun 0 θ = 1 := by
        have h := congr_fun hz 0
        rw [charVec_zero_apply] at h
        simpa using h
      have hb0 : oddCharFun 0 θ = 1 := by
        have h := congr_fun hz 1
        rw [charVec_one_apply] at h
        simpa using h
      rw [charFun_eq, ha0, hb0]; norm_num
    have hγ0s : charFunApprox 0 θ = 1 := by
      rw [charFunApprox_def, recVar_zero]
      simp
    rw [charFunErr_def, hγ0, hγ0s]
    simp
  · have hcnt_pos : (1 : ℝ) ≤ (blockCount01 t : ℝ) := by
      have h1 : 1 ≤ blockCount01 t := by
        obtain ⟨a, u, hu0, hu1, htu⟩ := exists_odd_mul_two_pow t (by omega)
        rw [htu, blockCount01_two_pow_mul]
        rcases exists_block_decomposition u hu0 hu1 with
          ⟨q, hq, hu_eq⟩ | ⟨p, q, r, hp, hq, _, _, hu_eq⟩
        · have hu_rep : u = 2 ^ q * 0 + 2 ^ q - 1 := by simp [hu_eq]
          rw [hu_rep, blockCount01_two_pow_mul_add_pred hq 0, mul_zero, zero_add,
            blockCount01_one]
        · have hu_rep : u = 2 ^ q * (2 ^ p * r) + 2 ^ q - 1 := by
            have : 2 ^ q * (2 ^ p * r) = 2 ^ (p + q) * r := by rw [pow_add]; ring
            omega
          have hpow_p : 2 ^ p = 2 * 2 ^ (p - 1) := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
          have h41 : 2 * (2 ^ p * r) + 1 = 4 * (2 ^ (p - 1) * r) + 1 := by rw [hpow_p]; ring
          rw [hu_rep, blockCount01_two_pow_mul_add_pred hq (2 ^ p * r), h41,
            blockCount01_four_mul_add_one]
          omega
      exact_mod_cast h1
    have hcomp : ∀ u : ℕ, ∀ i : Fin 6, ∀ s : ℕ,
        vecSupNorm (charVecErr s θ) ≤ M * (blockCount01 u : ℝ) * |θ| ^ 3 →
        ‖charVecErr s θ i‖ ≤ M * (blockCount01 u : ℝ) * |θ| ^ 3 := fun _ i s hs ↦
      (norm_apply_le_vecSupNorm _ i).trans hs
    have hhalf : ‖charFun t θ - (evenCharFunApprox t θ + oddCharFunApprox t θ) / 2‖ ≤
        M * (blockCount01 t : ℝ) * |θ| ^ 3 := by
      have hid : charFun t θ - (evenCharFunApprox t θ + oddCharFunApprox t θ) / 2 =
          (evenCharFunErr t θ + oddCharFunErr t θ) / 2 := by
        rw [charFun_eq, evenCharFunErr_def, oddCharFunErr_def]; ring
      rw [hid, norm_div, Complex.norm_ofNat]
      have hab : ‖evenCharFunErr t θ‖ ≤ M * (blockCount01 t : ℝ) * |θ| ^ 3 ∧
          ‖oddCharFunErr t θ‖ ≤ M * (blockCount01 t : ℝ) * |θ| ^ 3 := by
        rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
        · have h2s : s + s = 2 * s := by omega
          rw [h2s]
          have hs0 : 1 ≤ s := by omega
          have hvs : vecSupNorm (charVecErr s θ) ≤ M * (blockCount01 (2 * s) : ℝ) * |θ| ^ 3 := by
            rw [blockCount01_two_mul]
            exact (hvec s θ hs0 hθ).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left K C₀) (Nat.cast_nonneg _)) hθ3)
          exact ⟨hcomp (2 * s) 0 s hvs, hcomp (2 * s) 1 s hvs⟩
        · rcases eq_or_ne s 0 with rfl | hs0
          · have hvs : vecSupNorm (charVecErr 0 θ) ≤
                M * (blockCount01 (2 * 0 + 1) : ℝ) * |θ| ^ 3 := by
              rw [show 2 * 0 + 1 = 1 by omega, blockCount01_one, Nat.cast_one, mul_one]
              exact (hzero θ hθ).trans (mul_le_mul_of_nonneg_right (le_max_right K C₀) hθ3)
            exact ⟨hcomp (2 * 0 + 1) 2 0 hvs, hcomp (2 * 0 + 1) 3 0 hvs⟩
          · have hcnt_le : (blockCount01 s : ℝ) ≤ (blockCount01 (2 * s + 1) : ℝ) := by
              have h1 : blockCount01 s ≤ blockCount01 (2 * s + 1) := by
                rw [blockCount01_two_mul_add_one]; omega
              exact_mod_cast h1
            have hvs : vecSupNorm (charVecErr s θ) ≤
                M * (blockCount01 (2 * s + 1) : ℝ) * |θ| ^ 3 := by
              calc vecSupNorm (charVecErr s θ)
                  ≤ K * (blockCount01 s : ℝ) * |θ| ^ 3 := hvec s θ (by omega) hθ
                _ ≤ M * (blockCount01 (2 * s + 1) : ℝ) * |θ| ^ 3 := by
                    have hM : 0 ≤ M := le_trans (le_of_lt hK) (le_max_left K C₀)
                    gcongr
                    exact le_max_left K C₀
            exact ⟨hcomp (2 * s + 1) 2 s hvs, hcomp (2 * s + 1) 3 s hvs⟩
      have htri := norm_add_le (evenCharFunErr t θ) (oddCharFunErr t θ)
      linarith
    have havg := norm_charFunApprox_avg_sub_le t hθ
    have htri : ‖charFunErr t θ‖ ≤
        ‖charFun t θ - (evenCharFunApprox t θ + oddCharFunApprox t θ) / 2‖ +
          ‖(evenCharFunApprox t θ + oddCharFunApprox t θ) / 2 - charFunApprox t θ‖ := by
      have : charFunErr t θ =
          (charFun t θ - (evenCharFunApprox t θ + oddCharFunApprox t θ) / 2) +
            ((evenCharFunApprox t θ + oddCharFunApprox t θ) / 2 - charFunApprox t θ) := by
        rw [charFunErr_def]; ring
      rw [this]; exact norm_add_le _ _
    have h10 : (10 : ℝ) ^ 250 * |θ| ^ 3 ≤ 10 ^ 250 * (blockCount01 t : ℝ) * |θ| ^ 3 := by
      have h0 : 0 ≤ (10 : ℝ) ^ 250 * |θ| ^ 3 := by positivity
      calc (10 : ℝ) ^ 250 * |θ| ^ 3 = (10 ^ 250 * |θ| ^ 3) * 1 := by ring
        _ ≤ (10 ^ 250 * |θ| ^ 3) * (blockCount01 t : ℝ) :=
            mul_le_mul_of_nonneg_left hcnt_pos h0
        _ = 10 ^ 250 * (blockCount01 t : ℝ) * |θ| ^ 3 := by ring
    calc ‖charFunErr t θ‖
        ≤ M * (blockCount01 t : ℝ) * |θ| ^ 3 + 10 ^ 250 * |θ| ^ 3 := by linarith
      _ ≤ M * (blockCount01 t : ℝ) * |θ| ^ 3 +
            10 ^ 250 * (blockCount01 t : ℝ) * |θ| ^ 3 := by linarith
      _ = (M + 10 ^ 250) * (blockCount01 t : ℝ) * |θ| ^ 3 := by ring

end Papers.arxiv_2309_00142


