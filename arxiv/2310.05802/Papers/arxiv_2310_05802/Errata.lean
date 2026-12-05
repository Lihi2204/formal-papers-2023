module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Korablev, "Homologically trivial
   part of the Turaev-Viro invariant order 7", arXiv:2310.05802,
   https://arxiv.org/abs/2310.05802v1, DOI: https://doi.org/10.33048/semi.2022.19.058. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.RacahWigner
public import PaperLib.LowDimTopology.QuantumInvariant.TuraevViro.SixJSystem
public import Papers.arxiv_2310_05802.EpsilonInvariant
public import Papers.arxiv_2310_05802.GammaInvariant

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Counterexamples for `arXiv:2310.05802v1`

This module formalizes compiling counterexamples on the genuine mathematical objects of
Philipp G. Korablev, *Homologically trivial part of the Turaev -- Viro invariant order 7*
(`arXiv:2310.05802v1`) for the four compiled-source discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

* **Erratum 1 (`Section 1, line 56`)**: `Papers.arxiv_2310_05802.biedenharnElliottRHSTypo`,
  `Papers.arxiv_2310_05802.erratum1_epsilon_counterexample`,
  `Papers.arxiv_2310_05802.erratum1_gamma_counterexample`.
* **Erratum 2 (`Section 2, lines 111–112`)**: `Papers.arxiv_2310_05802.erroneousDelta`,
  `Papers.arxiv_2310_05802.erratum2_delta_not_symm`,
  `Papers.arxiv_2310_05802.erratum2_delta_ne_racahDelta`.
* **Erratum 3 (`Section 2, lines 124–149`; `Section 4, lines 204, 307, 322, 328, 332, 344`)**:
  `Papers.arxiv_2310_05802.erratum3_tv70TableSixJ_not_biedenharnElliott_three`,
  `Papers.arxiv_2310_05802.erratum3_tv70TableSixJ_not_biedenharnElliott_five`,
  `Papers.arxiv_2310_05802.erratum3_tv70TableSixJ_ne_racahSixJ_three`,
  `Papers.arxiv_2310_05802.erratum3_tv70TableSixJ_ne_racahSixJ_five`,
  `Papers.arxiv_2310_05802.erratum3_sqrt_branch_gammaRoot2`.
* **Erratum 4 (`Section 4, lines 324, 326, 330, 350`)**:
  `Papers.arxiv_2310_05802.erratum4_inv_gamma_ne_inv_sqrt`,
  `Papers.arxiv_2310_05802.erratum4_neg_inv_three_five_ne`.

## Source correspondence

* `Section 1, line 56`: `biedenharnElliottRHSTypo`, `erratum1_epsilon_counterexample`,
  `erratum1_gamma_counterexample`.
* `Section 2, lines 111–112`: `erroneousDelta`, `erratum2_delta_not_symm`,
  `erratum2_delta_ne_racahDelta`.
* `Section 2, lines 124–149` and `Section 4, lines 204, 307, 322, 328, 332, 344`:
  `erratum3_tv70TableSixJ_not_biedenharnElliott_three`,
  `erratum3_tv70TableSixJ_not_biedenharnElliott_five`,
  `erratum3_tv70TableSixJ_ne_racahSixJ_three`, `erratum3_tv70TableSixJ_ne_racahSixJ_five`,
  `erratum3_sqrt_branch_gammaRoot2`.
* `Section 4, lines 324, 326, 330, 350`: `erratum4_inv_gamma_ne_inv_sqrt`,
  `erratum4_neg_inv_three_five_ne`.

## Formalization Notes

This module isolates the counterexamples for the compiled-source discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open scoped BigOperators
open PaperLib.TuraevViro Polynomial TauCeti

namespace Papers.arxiv_2310_05802

/-! ### Erratum 1 (`Section 1, line 56`): repeated index `m'` in Biedenharn--Elliott RHS -/

section Erratum1

/-- Literally printed Biedenharn--Elliott right-hand side from `Section 1, line 56`, where the
second factor writes `T j l n z n' m'` (repeating `m'`) in place of `T j l n z n' l'`. -/
def biedenharnElliottRHSTypo {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) : R :=
  ∑ z : C, w z * T i m n z n' m' * T j l n z n' m' * T k l m z m' l'

/-- Unfolding identity for `biedenharnElliottRHSTypo`. -/
theorem biedenharnElliottRHSTypo_def {C R : Type*} [Fintype C] [CommSemiring R]
    (w : C → R) (T : C → C → C → C → C → C → R) (i j k l m n l' m' n' : C) :
    biedenharnElliottRHSTypo w T i j k l m n l' m' n' =
      ∑ z : C, w z * T i m n z n' m' * T j l n z n' m' * T k l m z m' l' := by rfl

/-- On the order-3 $\varepsilon$-invariant `(epsilonWeight ε, epsilonSixJ ε sε)` over any field
`K`, `(epsilonWeight ε, epsilonSixJ ε sε)` is a genuine `IsTuraevViroSystem`, yet the printed
Biedenharn--Elliott formula `biedenharnElliottRHSTypo` fails at `(0, 0, 1, 1, 1, 1, 0, 1, 1)`
(`LHS = 0`, erroneous `RHS = 1 / ε ^ 2 ≠ 0`). -/
theorem erratum1_epsilon_counterexample {K : Type*} [Field K] {ε sε : K}
    (hε : ε ^ 2 - ε - 1 = 0) (hsε : sε ^ 2 = ε) :
    IsTuraevViroSystem (epsilonWeight ε) (epsilonSixJ ε sε) ∧
      biedenharnElliottLHS (epsilonSixJ ε sε) 0 0 1 1 1 1 0 1 1 ≠
        biedenharnElliottRHSTypo (epsilonWeight ε) (epsilonSixJ ε sε) 0 0 1 1 1 1 0 1 1 := by
  refine ⟨isTuraevViroSystem_epsilonSixJ hε hsε, ?_⟩
  have hε0 : ε ≠ 0 := fun h ↦ by rw [h] at hε; norm_num at hε
  have hL : biedenharnElliottLHS (epsilonSixJ ε sε) 0 0 1 1 1 1 0 1 1 = 0 := by
    rw [biedenharnElliottLHS_def, epsilonSixJ_eq_zero_of_not ε sε (by decide), zero_mul]
  have hz0 : epsilonSixJ ε sε 1 1 1 0 1 0 = 0 :=
    epsilonSixJ_eq_zero_of_not ε sε (by decide)
  have h1 : epsilonSixJ ε sε 0 1 1 1 1 1 = 1 / ε := epsilonSixJ_011_111 ε sε
  have h2 : epsilonSixJ ε sε 1 1 1 1 1 0 = 1 / ε := by
    have hsw := (isTetrahedrallySymmetric_epsilonSixJ ε sε).swap23 1 1 1 1 0 1
    have hfl := (isTetrahedrallySymmetric_epsilonSixJ ε sε).flip12 0 1 1 1 1 1
    rw [hsw, hfl, h1]
  have hR : biedenharnElliottRHSTypo (epsilonWeight ε) (epsilonSixJ ε sε) 0 0 1 1 1 1 0 1 1 =
      1 / ε ^ 2 := by
    rw [biedenharnElliottRHSTypo_def, Fin.sum_univ_two]
    simp only [Fin.isValue, epsilonWeight_zero, epsilonWeight_one, hz0, h1, h2, mul_zero, zero_add]
    field_simp [hε0]
  rw [hL, hR]
  exact (div_ne_zero one_ne_zero (pow_ne_zero 2 hε0)).symm

/-- On the order-4 $\gamma$-invariant `(gammaWeight (gammaRoot1 : ℂ), gammaSixJC gammaRoot1)`,
the printed Biedenharn--Elliott formula `biedenharnElliottRHSTypo` fails at
`(1, 1, 1, 0, 1, 1, 0, 1, 1)` (`LHS = 1 / gammaRoot1 ^ 2 ≠ 0`, erroneous `RHS = 0`). -/
theorem erratum1_gamma_counterexample :
    biedenharnElliottLHS (gammaSixJC gammaRoot1) 1 1 1 0 1 1 0 1 1 ≠
      biedenharnElliottRHSTypo (gammaWeight (gammaRoot1 : ℂ)) (gammaSixJC gammaRoot1)
        1 1 1 0 1 1 0 1 1 := by
  have hb := gammaRoot1_bounds
  have hg0 : (gammaRoot1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h011 : gammaSixJC gammaRoot1 1 1 1 0 1 1 = 1 / (gammaRoot1 : ℂ) := by
    rw [(isTetrahedrallySymmetric_gammaSixJC gammaRoot1).flip13 0 1 1 1 1 1, gammaSixJC_def,
      gammaSixJ_011_111]
  have hL : biedenharnElliottLHS (gammaSixJC gammaRoot1) 1 1 1 0 1 1 0 1 1 =
      1 / (gammaRoot1 : ℂ) ^ 2 := by
    rw [biedenharnElliottLHS_def, h011]; ring
  have hz0 : gammaSixJC gammaRoot1 1 0 1 0 1 1 = 0 := by
    rw [gammaSixJC_def]; exact gammaSixJ_eq_zero_of_not _ _ _ (by decide)
  have hz1 : gammaSixJC gammaRoot1 1 0 1 1 1 0 = 0 := by
    rw [gammaSixJC_def]; exact gammaSixJ_eq_zero_of_not _ _ _ (by decide)
  have hz2 : gammaSixJC gammaRoot1 1 0 1 2 1 0 = 0 := by
    rw [gammaSixJC_def]; exact gammaSixJ_eq_zero_of_not _ _ _ (by decide)
  have hR : biedenharnElliottRHSTypo (gammaWeight (gammaRoot1 : ℂ)) (gammaSixJC gammaRoot1)
      1 1 1 0 1 1 0 1 1 = 0 := by
    rw [biedenharnElliottRHSTypo_def, Fin.sum_univ_three]
    simp only [Fin.isValue, hz0, hz1, hz2, mul_zero, zero_mul, add_zero]
  rw [hL, hR]
  exact div_ne_zero one_ne_zero (pow_ne_zero 2 hg0)

end Erratum1

/-! ### Erratum 2 (`Section 2, lines 111–112`): repeated factor in $\Delta(i,j,k)$ -/

section Erratum2

/-- Literally printed $\Delta(i, j, k)$ formula from `Section 2, line 112`, repeating the second
numerator factor `[\widehat{k}+\widehat{j}-\widehat{i}]_r!` in place of
`[\widehat{k}+\widehat{i}-\widehat{j}]_r!`. -/
noncomputable def erroneousDelta (q : ℂ) (i j k : ℕ) : ℂ :=
  realComplexSqrt
    (((quantumFactorial q ((i + j - k) / 2) * quantumFactorial q ((j + k - i) / 2) *
        quantumFactorial q ((k + j - i) / 2)) /
      quantumFactorial q ((i + j + k) / 2 + 1)).re)

/-- Unfolding identity for `erroneousDelta`. -/
theorem erroneousDelta_def (q : ℂ) (i j k : ℕ) :
    erroneousDelta q i j k = realComplexSqrt
      (((quantumFactorial q ((i + j - k) / 2) * quantumFactorial q ((j + k - i) / 2) *
          quantumFactorial q ((k + j - i) / 2)) /
        quantumFactorial q ((i + j + k) / 2 + 1)).re) := by rfl

private lemma turaevViroRoot_seven_qInt_two_gt_one :
    1 < (quantumInteger (turaevViroRoot 7) 2).re := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
    quantumInteger_turaevViroRoot_natCast (by decide : 2 ≤ 7) 2, Complex.ofReal_re, qInt_two]
  have hpi := Real.pi_pos
  have hcos : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 7) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith)
  rw [Real.cos_pi_div_three] at hcos
  linarith

private lemma turaevViroRoot_seven_qInt_re_pos (k : ℕ) (hk0 : 0 < k) (hk7 : k < 7) :
    0 < (quantumInteger (turaevViroRoot 7) k).re :=
  quantumInteger_turaevViroRoot_re_pos hk0 hk7

private lemma turaevViroRoot_seven_qFac2_3 :
    quantumFactorial (turaevViroRoot 7) 2 = quantumInteger (turaevViroRoot 7) 2 ∧
      quantumFactorial (turaevViroRoot 7) 3 =
        quantumInteger (turaevViroRoot 7) 2 * quantumInteger (turaevViroRoot 7) 3 ∧
      0 < (quantumInteger (turaevViroRoot 7) 2).re ∧
      0 < (quantumInteger (turaevViroRoot 7) 3).re := by
  set q := turaevViroRoot 7
  have hd := sub_inv_ne_zero_turaevViroRoot (by decide : 2 ≤ 7)
  have hf2 : quantumFactorial q 2 = quantumInteger q 2 := by
    rw [quantumFactorial_succ, quantumFactorial_one, quantumInteger_one hd, one_mul]; rfl
  have hf3 : quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 := by
    rw [quantumFactorial_succ, hf2]; rfl
  exact ⟨hf2, hf3, by simpa using turaevViroRoot_seven_qInt_re_pos 2 (by decide) (by decide),
    by simpa using turaevViroRoot_seven_qInt_re_pos 3 (by decide) (by decide)⟩

private lemma erroneousDelta_022_eq :
    erroneousDelta (turaevViroRoot 7) 0 2 2 =
      ((Real.sqrt ((quantumInteger (turaevViroRoot 7) 2).re /
        (quantumInteger (turaevViroRoot 7) 3).re) : ℝ) : ℂ) := by
  let q := turaevViroRoot 7
  obtain ⟨hf2, hf3, p2, p3⟩ := turaevViroRoot_seven_qFac2_3
  have q2r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 2
  have q3r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 3
  rw [erroneousDelta_def]
  simp only [show (0 + 2 - 2) / 2 = 0 by decide, show (2 + 2 - 0) / 2 = 2 by decide,
    show (0 + 2 + 2) / 2 + 1 = 3 by decide, quantumFactorial_zero, one_mul]
  change realComplexSqrt ((quantumFactorial q 2 * quantumFactorial q 2 /
      quantumFactorial q 3).re) = _
  rw [hf2, hf3]
  have hre : ((quantumInteger q 2 * quantumInteger q 2 /
      (quantumInteger q 2 * quantumInteger q 3)).re) =
      (quantumInteger q 2).re / (quantumInteger q 3).re := by
    conv_lhs => rw [← q2r, ← q3r, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re]
    change (quantumInteger q 2).re * (quantumInteger q 2).re /
      ((quantumInteger q 2).re * (quantumInteger q 3).re) = _
    exact mul_div_mul_left _ _ p2.ne'
  rw [hre, realComplexSqrt_of_nonneg (div_nonneg p2.le p3.le)]

private lemma erroneousDelta_202_eq :
    erroneousDelta (turaevViroRoot 7) 2 0 2 =
      ((Real.sqrt (1 / ((quantumInteger (turaevViroRoot 7) 2).re *
        (quantumInteger (turaevViroRoot 7) 3).re)) : ℝ) : ℂ) := by
  let q := turaevViroRoot 7
  obtain ⟨_, hf3, p2, p3⟩ := turaevViroRoot_seven_qFac2_3
  have q2r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 2
  have q3r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 3
  rw [erroneousDelta_def]
  simp only [show (2 + 0 - 2) / 2 = 0 by decide, show (2 + 0 + 2) / 2 + 1 = 3 by decide,
    quantumFactorial_zero, one_mul]
  change realComplexSqrt ((1 / quantumFactorial q 3).re) = _
  rw [hf3]
  have hre : ((1 / (quantumInteger q 2 * quantumInteger q 3)).re) =
      1 / ((quantumInteger q 2).re * (quantumInteger q 3).re) := by
    conv_lhs => rw [← q2r, ← q3r, ← Complex.ofReal_mul, ← Complex.ofReal_one,
      ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre, realComplexSqrt_of_nonneg (div_nonneg zero_le_one (mul_pos p2 p3).le)]

/-- At `q = turaevViroRoot 7`, the printed $\Delta$ formula `erroneousDelta q` fails symmetry in
its first two arguments on `(0, 2, 2)` vs `(2, 0, 2)`. -/
theorem erratum2_delta_not_symm :
    erroneousDelta (turaevViroRoot 7) 0 2 2 ≠
      erroneousDelta (turaevViroRoot 7) 2 0 2 := by
  rw [erroneousDelta_022_eq, erroneousDelta_202_eq]
  have h2 := turaevViroRoot_seven_qInt_two_gt_one
  obtain ⟨_, _, _, p3⟩ := turaevViroRoot_seven_qFac2_3
  have hsq2 : 1 < (quantumInteger (turaevViroRoot 7) 2).re *
      (quantumInteger (turaevViroRoot 7) 2).re := by nlinarith
  have hlt : 1 / ((quantumInteger (turaevViroRoot 7) 2).re *
      (quantumInteger (turaevViroRoot 7) 3).re) <
      (quantumInteger (turaevViroRoot 7) 2).re /
      (quantumInteger (turaevViroRoot 7) 3).re := by
    rw [div_lt_div_iff₀ (mul_pos (by linarith) p3) p3]
    simpa [mul_assoc] using mul_lt_mul_of_pos_right hsq2 p3
  intro heq
  have hre := Complex.ofReal_injective heq
  have hsq := congrArg (· ^ 2) hre
  rw [Real.sq_sqrt (div_nonneg (by linarith) p3.le),
    Real.sq_sqrt (div_nonneg zero_le_one (mul_pos (by linarith) p3).le)] at hsq
  linarith

/-- At `q = turaevViroRoot 7`, the printed $\Delta$ formula `erroneousDelta q 0 2 2` differs from
the genuine triangle coefficient `racahDelta (turaevViroRoot 7) 0 2 2`. -/
theorem erratum2_delta_ne_racahDelta :
    erroneousDelta (turaevViroRoot 7) 0 2 2 ≠ racahDelta (turaevViroRoot 7) 0 2 2 := by
  let q := turaevViroRoot 7
  have h2 := turaevViroRoot_seven_qInt_two_gt_one
  obtain ⟨hf2, hf3, p2, p3⟩ := turaevViroRoot_seven_qFac2_3
  have q2r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 2
  have q3r := ofReal_re_quantumInteger_of_norm_eq_one (norm_turaevViroRoot 7) 3
  have hrac : racahDelta q 0 2 2 = ((Real.sqrt (1 / (quantumInteger q 3).re) : ℝ) : ℂ) := by
    rw [racahDelta_def]
    simp only [show (0 + 2 - 2) / 2 = 0 by decide, show (2 + 2 - 0) / 2 = 2 by decide,
      show (0 + 2 + 2) / 2 + 1 = 3 by decide, quantumFactorial_zero, one_mul, mul_one]
    rw [hf2, hf3]
    have hre : ((quantumInteger q 2 / (quantumInteger q 2 * quantumInteger q 3)).re) =
        1 / (quantumInteger q 3).re := by
      conv_lhs => rw [← q2r, ← q3r, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      change (quantumInteger q 2).re / ((quantumInteger q 2).re * (quantumInteger q 3).re) = _
      rw [div_mul_cancel_left₀ (show (quantumInteger q 2).re ≠ 0 from p2.ne'), one_div]
    rw [hre, realComplexSqrt_of_nonneg (div_nonneg zero_le_one p3.le)]
  rw [erroneousDelta_022_eq, hrac]
  have hlt : 1 / (quantumInteger q 3).re < (quantumInteger q 2).re / (quantumInteger q 3).re :=
    div_lt_div_of_pos_right h2 p3
  intro heq
  have hre := Complex.ofReal_injective heq
  have hsq := congrArg (· ^ 2) hre
  rw [Real.sq_sqrt (div_nonneg (by linarith) p3.le),
    Real.sq_sqrt (div_nonneg zero_le_one p3.le)] at hsq
  linarith

end Erratum2

/-! ### Erratum 3 (`Section 2, L124–149`; `Section 4, L204, 307, 322, 328, 332, 344`) -/

section Erratum3

/-- At the `14`-th root `q = fourteenthRoot 3` (`q ^ 7 = -1`, `[3]_q = gammaRoot3 < 0`), the
literal single-radical `tv70TableSixJ q` violates `IsBiedenharnElliott` at
`(0, 0, 1, 1, 1, 1, 2, 2, 2)`. -/
theorem erratum3_tv70TableSixJ_not_biedenharnElliott_three :
    ¬ IsBiedenharnElliott (evenWeight (tv70Weight (fourteenthRoot 3)))
      (tv70TableSixJ (fourteenthRoot 3)) := by
  let q := fourteenthRoot 3
  have hqPrim : IsPrimitiveRoot (q ^ 2) 7 := isPrimitiveRoot_fourteenthRoot_sq (by decide)
  have hq7 : q ^ 7 = -1 := fourteenthRoot_pow_seven_eq_neg_one (by decide)
  have hq3 : quantumInteger q 3 = (gammaRoot3 : ℂ) :=
    quantumInteger_fourteenthRoot_three_eq_gammaRoot3 (by decide)
  have hq4 : quantumInteger q 4 = (gammaRoot3 : ℂ) := by
    rw [quantumInteger_four_of_pow_seven_eq_neg_one hq7, hq3]
  have hb := gammaRoot3_bounds
  let r5 : ℝ := gammaRoot3 / (gammaRoot3 - 1)
  have hr5_pos : 0 < r5 := div_pos_of_neg_of_neg hb.2 (by linarith)
  have hq5 : quantumInteger q 5 = (r5 : ℂ) := by
    dsimp only [r5]; rw [(quantumInteger_five_eq_div_seven hqPrim hq3).2]; push_cast; rfl
  have hq2 : quantumInteger q 2 = (r5 : ℂ) := by
    rw [← quantumInteger_five_of_pow_seven_eq_neg_one hq7, hq5]
  have hq6 : quantumInteger q 6 = 1 := quantumInteger_six_of_pow_seven_eq_neg_one hqPrim hq7
  intro hBE
  rw [isBiedenharnElliott_def] at hBE
  have h := hBE 0 0 1 1 1 1 2 2 2
  have hLHS : biedenharnElliottLHS (tv70TableSixJ q) 0 0 1 1 1 1 2 2 2 = 0 := by
    rw [biedenharnElliottLHS_def, tv70TableSixJ_eq_zero_of_not q (by decide), zero_mul]
  have ht0 : tv70TableSixJ q 0 1 1 0 2 2 = 0 := tv70TableSixJ_eq_zero_of_not q (by decide)
  have ht1 : tv70TableSixJ q 0 1 1 1 2 2 = -1 / realComplexSqrt (gammaRoot3 * r5) := by
    rw [tv70TableSixJ_011_122, hq3, hq5, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht2 : tv70TableSixJ q 0 1 1 2 2 2 = -1 / realComplexSqrt (gammaRoot3 * r5) := by
    rw [tv70TableSixJ_011_222, hq3, hq5, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht3 : tv70TableSixJ q 1 1 1 1 2 2 =
      -(1 / (gammaRoot3 : ℂ)) * realComplexSqrt (1 / gammaRoot3) := by
    rw [tv70TableSixJ_111_122, hq2, hq3, hq4, hq5, hq6, mul_one]
    have hre : ((r5 : ℂ) / ((gammaRoot3 : ℂ) * (r5 : ℂ))).re = 1 / gammaRoot3 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      field_simp [hr5_pos.ne', hb.2.ne]
    rw [hre]
  have ht4 : tv70TableSixJ q 1 1 1 2 2 2 =
      (gammaRoot3 : ℂ) / ((gammaRoot3 : ℂ) * realComplexSqrt (r5 ^ 2 * gammaRoot3)) := by
    rw [tv70TableSixJ_111_222, hq2, hq3, hq4, hq5, hq6, mul_one]
    have hre : (((r5 : ℂ) * (gammaRoot3 : ℂ) * (r5 : ℂ)).re) = r5 ^ 2 * gammaRoot3 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
  have hsq_g5 : realComplexSqrt (gammaRoot3 * r5) ^ 2 = ((gammaRoot3 * r5 : ℝ) : ℂ) :=
    sq_realComplexSqrt _
  have ht1_sq : (-1 / realComplexSqrt (gammaRoot3 * r5)) *
        (-1 / realComplexSqrt (gammaRoot3 * r5)) =
      1 / ((gammaRoot3 : ℂ) * (r5 : ℂ)) := by
    rw [← sq, div_pow, neg_one_sq, hsq_g5, Complex.ofReal_mul]
  have hterm1 : (evenWeight (n := 3) (tv70Weight q) 1) * tv70TableSixJ q 0 1 1 1 2 2 *
        tv70TableSixJ q 0 1 1 1 2 2 * tv70TableSixJ q 1 1 1 1 2 2 =
      ((-(1 / (r5 * gammaRoot3)) * Real.sqrt (-(1 / gammaRoot3)) : ℝ) : ℂ) * Complex.I := by
    rw [evenWeight_apply (n := 3), tv70Weight_evenFinEmbed]
    norm_num [hq3, ht1, ht3]
    rw [mul_assoc (gammaRoot3 : ℂ), ht1_sq, ← one_div gammaRoot3,
      realComplexSqrt_of_neg (div_neg_of_pos_of_neg one_pos hb.2)]
    have hg_ne : (gammaRoot3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.ne
    have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_pos.ne'
    field_simp [hg_ne, hr5_ne]
  have hterm2 : (evenWeight (n := 3) (tv70Weight q) 2) * tv70TableSixJ q 0 1 1 2 2 2 *
        tv70TableSixJ q 0 1 1 2 2 2 * tv70TableSixJ q 1 1 1 2 2 2 =
      ((-(1 / (gammaRoot3 * Real.sqrt (-(r5 ^ 2 * gammaRoot3)))) : ℝ) : ℂ) * Complex.I := by
    rw [evenWeight_apply (n := 3), tv70Weight_evenFinEmbed]
    norm_num [hq5, ht2, ht4]
    rw [mul_assoc (r5 : ℂ), ht1_sq]
    have hr5g_neg : r5 ^ 2 * gammaRoot3 < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hr5_pos) hb.2
    rw [realComplexSqrt_of_neg hr5g_neg]
    have hg_ne : (gammaRoot3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.ne
    have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_pos.ne'
    have hsq_ne : (Real.sqrt (-(r5 ^ 2 * gammaRoot3)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hg_ne, hr5_ne, hsq_ne]; rw [Complex.I_sq]; norm_num
  rw [hLHS, biedenharnElliottRHS_def, Fin.sum_univ_three] at h
  change 0 = (evenWeight (n := 3) (tv70Weight q) 0) * tv70TableSixJ q 0 1 1 0 2 2 *
      tv70TableSixJ q 0 1 1 0 2 2 * tv70TableSixJ q 1 1 1 0 2 2 +
    (evenWeight (n := 3) (tv70Weight q) 1) * tv70TableSixJ q 0 1 1 1 2 2 *
      tv70TableSixJ q 0 1 1 1 2 2 * tv70TableSixJ q 1 1 1 1 2 2 +
    (evenWeight (n := 3) (tv70Weight q) 2) * tv70TableSixJ q 0 1 1 2 2 2 *
      tv70TableSixJ q 0 1 1 2 2 2 * tv70TableSixJ q 1 1 1 2 2 2 at h
  rw [ht0, mul_zero, zero_mul, zero_add, hterm1, hterm2] at h
  have him := congrArg Complex.im h
  simp only [Complex.zero_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one] at him
  have hp1 : 0 < -(1 / (r5 * gammaRoot3)) * Real.sqrt (-(1 / gammaRoot3)) :=
    mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg one_pos (mul_neg_of_pos_of_neg hr5_pos hb.2)))
      (Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_pos_of_neg one_pos hb.2)))
  have hp2 : 0 < -(1 / (gammaRoot3 * Real.sqrt (-(r5 ^ 2 * gammaRoot3)))) :=
    neg_pos.mpr (div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos hb.2
      (Real.sqrt_pos.mpr (neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hr5_pos) hb.2)))))
  linarith

/-- At the `14`-th root `q = fourteenthRoot 5` (`q ^ 7 = -1`, `[3]_q = gammaRoot2 ∈ (0, 1)`,
`[5]_q < 0`), the literal single-radical `tv70TableSixJ q` violates `IsBiedenharnElliott` at
`(0, 0, 1, 1, 1, 1, 2, 2, 2)`. -/
theorem erratum3_tv70TableSixJ_not_biedenharnElliott_five :
    ¬ IsBiedenharnElliott (evenWeight (tv70Weight (fourteenthRoot 5)))
      (tv70TableSixJ (fourteenthRoot 5)) := by
  let q := fourteenthRoot 5
  have hqPrim : IsPrimitiveRoot (q ^ 2) 7 := isPrimitiveRoot_fourteenthRoot_sq (by decide)
  have hq7 : q ^ 7 = -1 := fourteenthRoot_pow_seven_eq_neg_one (by decide)
  have hq3 : quantumInteger q 3 = (gammaRoot2 : ℂ) :=
    quantumInteger_fourteenthRoot_three_eq_gammaRoot2 (by decide)
  have hq4 : quantumInteger q 4 = (gammaRoot2 : ℂ) := by
    rw [quantumInteger_four_of_pow_seven_eq_neg_one hq7, hq3]
  have hb := gammaRoot2_bounds
  let r5 : ℝ := gammaRoot2 / (gammaRoot2 - 1)
  have hr5_neg : r5 < 0 := div_neg_of_pos_of_neg hb.1 (by linarith)
  have hq5 : quantumInteger q 5 = (r5 : ℂ) := by
    dsimp only [r5]; rw [(quantumInteger_five_eq_div_seven hqPrim hq3).2]; push_cast; rfl
  have hq2 : quantumInteger q 2 = (r5 : ℂ) := by
    rw [← quantumInteger_five_of_pow_seven_eq_neg_one hq7, hq5]
  have hq6 : quantumInteger q 6 = 1 := quantumInteger_six_of_pow_seven_eq_neg_one hqPrim hq7
  intro hBE
  rw [isBiedenharnElliott_def] at hBE
  have h := hBE 0 0 1 1 1 1 2 2 2
  have hLHS : biedenharnElliottLHS (tv70TableSixJ q) 0 0 1 1 1 1 2 2 2 = 0 := by
    rw [biedenharnElliottLHS_def, tv70TableSixJ_eq_zero_of_not q (by decide), zero_mul]
  have ht0 : tv70TableSixJ q 0 1 1 0 2 2 = 0 := tv70TableSixJ_eq_zero_of_not q (by decide)
  have ht1 : tv70TableSixJ q 0 1 1 1 2 2 = -1 / realComplexSqrt (gammaRoot2 * r5) := by
    rw [tv70TableSixJ_011_122, hq3, hq5, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht2 : tv70TableSixJ q 0 1 1 2 2 2 = -1 / realComplexSqrt (gammaRoot2 * r5) := by
    rw [tv70TableSixJ_011_222, hq3, hq5, ← Complex.ofReal_mul, Complex.ofReal_re]
  have ht3 : tv70TableSixJ q 1 1 1 1 2 2 =
      -(1 / (gammaRoot2 : ℂ)) * realComplexSqrt (1 / gammaRoot2) := by
    rw [tv70TableSixJ_111_122, hq2, hq3, hq4, hq5, hq6, mul_one]
    have hre : ((r5 : ℂ) / ((gammaRoot2 : ℂ) * (r5 : ℂ))).re = 1 / gammaRoot2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      field_simp [hr5_neg.ne, hb.1.ne']
    rw [hre]
  have ht4 : tv70TableSixJ q 1 1 1 2 2 2 =
      (gammaRoot2 : ℂ) / ((gammaRoot2 : ℂ) * realComplexSqrt (r5 ^ 2 * gammaRoot2)) := by
    rw [tv70TableSixJ_111_222, hq2, hq3, hq4, hq5, hq6, mul_one]
    have hre : (((r5 : ℂ) * (gammaRoot2 : ℂ) * (r5 : ℂ)).re) = r5 ^ 2 * gammaRoot2 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [hre]
  have hsq_g5 : realComplexSqrt (gammaRoot2 * r5) ^ 2 = ((gammaRoot2 * r5 : ℝ) : ℂ) :=
    sq_realComplexSqrt _
  have ht1_sq : (-1 / realComplexSqrt (gammaRoot2 * r5)) *
        (-1 / realComplexSqrt (gammaRoot2 * r5)) =
      1 / ((gammaRoot2 : ℂ) * (r5 : ℂ)) := by
    rw [← sq, div_pow, neg_one_sq, hsq_g5, Complex.ofReal_mul]
  have hterm1 : (evenWeight (n := 3) (tv70Weight q) 1) * tv70TableSixJ q 0 1 1 1 2 2 *
        tv70TableSixJ q 0 1 1 1 2 2 * tv70TableSixJ q 1 1 1 1 2 2 =
      ((-(1 / (r5 * gammaRoot2)) * Real.sqrt (1 / gammaRoot2) : ℝ) : ℂ) := by
    rw [evenWeight_apply (n := 3), tv70Weight_evenFinEmbed]
    norm_num [hq3, ht1, ht3]
    rw [mul_assoc (gammaRoot2 : ℂ), ht1_sq, ← one_div gammaRoot2,
      realComplexSqrt_of_nonneg (div_nonneg zero_le_one hb.1.le),
      Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hg_ne : (gammaRoot2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
    have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_neg.ne
    push_cast; field_simp [hg_ne, hr5_ne]
  have hterm2 : (evenWeight (n := 3) (tv70Weight q) 2) * tv70TableSixJ q 0 1 1 2 2 2 *
        tv70TableSixJ q 0 1 1 2 2 2 * tv70TableSixJ q 1 1 1 2 2 2 =
      ((1 / (gammaRoot2 * Real.sqrt (r5 ^ 2 * gammaRoot2)) : ℝ) : ℂ) := by
    rw [evenWeight_apply (n := 3), tv70Weight_evenFinEmbed]
    norm_num [hq5, ht2, ht4]
    rw [mul_assoc (r5 : ℂ), ht1_sq]
    have hr5g_pos : 0 < r5 ^ 2 * gammaRoot2 := mul_pos (sq_pos_of_neg hr5_neg) hb.1
    rw [realComplexSqrt_of_nonneg hr5g_pos.le]
    have hg_ne : (gammaRoot2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.1.ne'
    have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_neg.ne
    have hsq_ne : (Real.sqrt (r5 ^ 2 * gammaRoot2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr5g_pos).ne'
    field_simp [hg_ne, hr5_ne, hsq_ne]
  rw [hLHS, biedenharnElliottRHS_def, Fin.sum_univ_three] at h
  change 0 = (evenWeight (n := 3) (tv70Weight q) 0) * tv70TableSixJ q 0 1 1 0 2 2 *
      tv70TableSixJ q 0 1 1 0 2 2 * tv70TableSixJ q 1 1 1 0 2 2 +
    (evenWeight (n := 3) (tv70Weight q) 1) * tv70TableSixJ q 0 1 1 1 2 2 *
      tv70TableSixJ q 0 1 1 1 2 2 * tv70TableSixJ q 1 1 1 1 2 2 +
    (evenWeight (n := 3) (tv70Weight q) 2) * tv70TableSixJ q 0 1 1 2 2 2 *
      tv70TableSixJ q 0 1 1 2 2 2 * tv70TableSixJ q 1 1 1 2 2 2 at h
  rw [ht0, mul_zero, zero_mul, zero_add, hterm1, hterm2] at h
  have hre := congrArg Complex.re h
  simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hre
  have hp1 : 0 < -(1 / (r5 * gammaRoot2)) * Real.sqrt (1 / gammaRoot2) :=
    mul_pos (neg_pos.mpr (div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos hr5_neg hb.1)))
      (Real.sqrt_pos.mpr (div_pos one_pos hb.1))
  have hp2 : 0 < 1 / (gammaRoot2 * Real.sqrt (r5 ^ 2 * gammaRoot2)) :=
    div_pos one_pos (mul_pos hb.1 (Real.sqrt_pos.mpr (mul_pos (sq_pos_of_neg hr5_neg) hb.1)))
  linarith

/-- At `q = fourteenthRoot 3`, `tv70TableSixJ q 0 0 0 1 1 1` disagrees with the single-radical
Racah--Wigner symbol `racahSixJ 7 q 0 0 0 2 2 2` (positive vs negative imaginary part). -/
theorem erratum3_tv70TableSixJ_ne_racahSixJ_three :
    tv70TableSixJ (fourteenthRoot 3) 0 0 0 1 1 1 ≠
      racahSixJ 7 (fourteenthRoot 3) 0 0 0 2 2 2 := by
  let q := fourteenthRoot 3
  have hqPrim : IsPrimitiveRoot (q ^ 2) 7 := isPrimitiveRoot_fourteenthRoot_sq (by decide)
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 2 ≤ 7)
  have hq3 : quantumInteger q 3 = (gammaRoot3 : ℂ) :=
    quantumInteger_fourteenthRoot_three_eq_gammaRoot3 (by decide)
  have hb := gammaRoot3_bounds
  have hf2 : quantumFactorial q 2 = quantumInteger q 2 := by
    rw [quantumFactorial_succ, quantumFactorial_one, quantumInteger_one hd, one_mul]; rfl
  have hf3 : quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 := by
    rw [quantumFactorial_succ, hf2]; rfl
  have hq7 : q ^ 7 = -1 := fourteenthRoot_pow_seven_eq_neg_one (by decide)
  have hq5 : quantumInteger q 5 = ((gammaRoot3 / (gammaRoot3 - 1) : ℝ) : ℂ) := by
    rw [(quantumInteger_five_eq_div_seven hqPrim hq3).2]; push_cast; rfl
  have hq2 : quantumInteger q 2 = ((gammaRoot3 / (gammaRoot3 - 1) : ℝ) : ℂ) := by
    rw [← quantumInteger_five_of_pow_seven_eq_neg_one hq7, hq5]
  have hq2_ne : quantumInteger q 2 ≠ 0 := by
    rw [hq2]; exact Complex.ofReal_ne_zero.mpr (div_pos_of_neg_of_neg hb.2 (by linarith)).ne'
  have h_tab : tv70TableSixJ q 0 0 0 1 1 1 =
      ((1 / Real.sqrt (-gammaRoot3) : ℝ) : ℂ) * Complex.I := by
    rw [tv70TableSixJ_000_111, hq3, Complex.ofReal_re, realComplexSqrt_of_neg hb.2]
    have hs_ne : (Real.sqrt (-gammaRoot3) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    push_cast; field_simp [hs_ne]; rw [Complex.I_sq]
  have hrac : racahSixJ 7 q 0 0 0 2 2 2 =
      ((-(1 / gammaRoot3 * Real.sqrt (-(1 / gammaRoot3))) * gammaRoot3 : ℝ) : ℂ) * Complex.I := by
    rw [racahSixJ_def]
    have hadm : IsAdmissibleTetrahedron 7 0 0 0 2 2 2 := by decide
    simp only [hadm, ↓reduceIte, racahAlpha_def, racahBeta_def,
      show max (max ((0 + 0 + 0) / 2) ((0 + 2 + 2) / 2))
        (max ((0 + 2 + 2) / 2) ((0 + 2 + 2) / 2)) = 2 by decide,
      show min (min ((0 + 0 + 2 + 2) / 2) ((0 + 0 + 2 + 2) / 2))
        ((0 + 0 + 2 + 2) / 2) = 2 by decide,
      Finset.Icc_self, Finset.sum_singleton, racahDelta_def, racahSumTerm_def,
      show (0 + 0 - 0) / 2 = 0 by decide, show (2 + 2 - 0) / 2 = 2 by decide,
      show (0 + 0 + 0) / 2 + 1 = 1 by decide, show (0 + 2 + 2) / 2 + 1 = 3 by decide,
      show 2 - (0 + 0 + 0) / 2 = 2 by decide, show 2 - (0 + 2 + 2) / 2 = 0 by decide,
      quantumFactorial_zero, quantumFactorial_one, quantumInteger_one hd,
      pow_two, mul_one, one_mul, div_one, hf2, hf3, Complex.one_re, realComplexSqrt_one]
    rw [show (0 + 0 + 0 + 2 + 2 + 2 : ℕ) = 6 by decide, hq3, div_mul_cancel_left₀ hq2_ne]
    have hre : ((gammaRoot3 : ℂ)⁻¹.re) = 1 / gammaRoot3 := by
      rw [← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hre, realComplexSqrt_of_neg (div_neg_of_pos_of_neg one_pos hb.2)]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI6 : Complex.I ^ 6 = -1 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hI2]; norm_num
    have hsq : Real.sqrt (-(1 / gammaRoot3)) * Real.sqrt (-(1 / gammaRoot3)) =
        -(1 / gammaRoot3) := Real.mul_self_sqrt (by linarith [div_neg_of_pos_of_neg one_pos hb.2])
    have hsqC : (Real.sqrt (-(1 / gammaRoot3)) : ℂ) ^ 2 = (-(1 / gammaRoot3) : ℝ) := by
      rw [sq, ← Complex.ofReal_mul, hsq]
    have hprod : (-(1 / gammaRoot3)) * gammaRoot3 = -1 := by field_simp [hb.2.ne]
    have hprodC : ((-(1 / gammaRoot3) : ℝ) : ℂ) * (gammaRoot3 : ℂ) = -1 := by
      rw [← Complex.ofReal_mul, hprod, Complex.ofReal_neg, Complex.ofReal_one]
    have hg_ne : (gammaRoot3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.2.ne
    rw [hI6]
    push_cast
    field_simp [hq2_ne, hg_ne]
    rw [show Complex.I ^ 2 = -1 from hI2]
    calc -(-1 * (Real.sqrt (-(1 / gammaRoot3)) : ℂ) ^ 3 * (gammaRoot3 : ℂ))
        = ((Real.sqrt (-(1 / gammaRoot3)) : ℂ) ^ 2 * (gammaRoot3 : ℂ)) *
            (Real.sqrt (-(1 / gammaRoot3)) : ℂ) := by ring
      _ = (-1 : ℂ) * (Real.sqrt (-(1 / gammaRoot3)) : ℂ) := by rw [hsqC, hprodC]
      _ = -(Real.sqrt (-(1 / gammaRoot3)) : ℂ) := by ring
  intro heq
  rw [h_tab, hrac] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one] at him
  have hp1 : 0 < 1 / Real.sqrt (-gammaRoot3) := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hp2 : -(1 / gammaRoot3 * Real.sqrt (-(1 / gammaRoot3))) * gammaRoot3 < 0 := by
    have hs : 0 < Real.sqrt (-(1 / gammaRoot3)) :=
      Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_pos_of_neg one_pos hb.2))
    have hprod : -(1 / gammaRoot3) * gammaRoot3 = -1 := by field_simp [hb.2.ne]
    nlinarith
  linarith

/-- At `q = fourteenthRoot 5`, `tv70TableSixJ q 0 0 0 2 2 2` disagrees with the single-radical
Racah--Wigner symbol `racahSixJ 7 q 0 0 0 4 4 4` (negative vs positive imaginary part). -/
theorem erratum3_tv70TableSixJ_ne_racahSixJ_five :
    tv70TableSixJ (fourteenthRoot 5) 0 0 0 2 2 2 ≠
      racahSixJ 7 (fourteenthRoot 5) 0 0 0 4 4 4 := by
  let q := fourteenthRoot 5
  have hqPrim : IsPrimitiveRoot (q ^ 2) 7 := isPrimitiveRoot_fourteenthRoot_sq (by decide)
  have hd := sub_inv_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 2 ≤ 7)
  have hq3 : quantumInteger q 3 = (gammaRoot2 : ℂ) :=
    quantumInteger_fourteenthRoot_three_eq_gammaRoot2 (by decide)
  have hb := gammaRoot2_bounds
  let r5 : ℝ := gammaRoot2 / (gammaRoot2 - 1)
  have hr5_neg : r5 < 0 := div_neg_of_pos_of_neg hb.1 (by linarith)
  have hq5 : quantumInteger q 5 = (r5 : ℂ) := by
    dsimp only [r5]; rw [(quantumInteger_five_eq_div_seven hqPrim hq3).2]; push_cast; rfl
  have hf2 : quantumFactorial q 2 = quantumInteger q 2 := by
    rw [quantumFactorial_succ, quantumFactorial_one, quantumInteger_one hd, one_mul]; rfl
  have hf3 : quantumFactorial q 3 = quantumInteger q 2 * quantumInteger q 3 := by
    rw [quantumFactorial_succ, hf2]; rfl
  have hf4 : quantumFactorial q 4 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 := by
    rw [quantumFactorial_succ, hf3]; rfl
  have hf5 : quantumFactorial q 5 =
      quantumInteger q 2 * quantumInteger q 3 * quantumInteger q 4 * quantumInteger q 5 := by
    rw [quantumFactorial_succ, hf4]; rfl
  have h2_ne : quantumInteger q 2 ≠ 0 := by
    have hfac := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 2 < 7)
    rwa [hf2] at hfac
  have h3_ne : quantumInteger q 3 ≠ 0 := by
    have hfac := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 3 < 7)
    rw [hf3] at hfac; exact right_ne_zero_of_mul hfac
  have h4_ne : quantumInteger q 4 ≠ 0 := by
    have hfac := quantumFactorial_ne_zero_of_isPrimitiveRoot_sq hqPrim (by decide : 4 < 7)
    rw [hf4] at hfac; exact right_ne_zero_of_mul hfac
  have h_tab : tv70TableSixJ q 0 0 0 2 2 2 =
      ((-(1 / Real.sqrt (-r5)) : ℝ) : ℂ) * Complex.I := by
    rw [tv70TableSixJ_000_222, hq5, Complex.ofReal_re, realComplexSqrt_of_neg hr5_neg]
    have hs_ne : (Real.sqrt (-r5) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    push_cast; field_simp [hs_ne]; rw [Complex.I_sq]; ring
  have hrac : racahSixJ 7 q 0 0 0 4 4 4 =
      ((Real.sqrt (-(1 / r5)) : ℝ) : ℂ) * Complex.I := by
    rw [racahSixJ_def]
    have hadm : IsAdmissibleTetrahedron 7 0 0 0 4 4 4 := by decide
    simp only [hadm, ↓reduceIte, racahAlpha_def, racahBeta_def,
      show max (max ((0 + 0 + 0) / 2) ((0 + 4 + 4) / 2))
        (max ((0 + 4 + 4) / 2) ((0 + 4 + 4) / 2)) = 4 by decide,
      show min (min ((0 + 0 + 4 + 4) / 2) ((0 + 0 + 4 + 4) / 2))
        ((0 + 0 + 4 + 4) / 2) = 4 by decide,
      Finset.Icc_self, Finset.sum_singleton, racahDelta_def, racahSumTerm_def,
      show (0 + 0 - 0) / 2 = 0 by decide, show (4 + 4 - 0) / 2 = 4 by decide,
      show (0 + 0 + 0) / 2 + 1 = 1 by decide, show (0 + 4 + 4) / 2 + 1 = 5 by decide,
      show 4 - (0 + 0 + 0) / 2 = 4 by decide, show 4 - (0 + 4 + 4) / 2 = 0 by decide,
      quantumFactorial_zero, quantumFactorial_one, quantumInteger_one hd,
      mul_one, one_mul, div_one, Complex.one_re, realComplexSqrt_one]
    have hdiv : quantumFactorial q 4 / quantumFactorial q 5 = 1 / quantumInteger q 5 := by
      rw [hf5, hf4]; field_simp [h2_ne, h3_ne, h4_ne]
    have hsum : (-1 : ℂ) ^ 4 * quantumFactorial q 5 / quantumFactorial q 4 =
        quantumInteger q 5 := by
      rw [hf5, hf4]; norm_num; field_simp [h2_ne, h3_ne, h4_ne]
    rw [hdiv, hsum, hq5]
    have hre : ((1 / (r5 : ℂ)).re) = 1 / r5 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre, realComplexSqrt_of_neg (div_neg_of_pos_of_neg one_pos hr5_neg)]
    have hI12 : Complex.I ^ 12 = 1 := by
      rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, Complex.I_sq]; norm_num
    have hsq : Real.sqrt (-(1 / r5)) * Real.sqrt (-(1 / r5)) = -(1 / r5) :=
      Real.mul_self_sqrt (by linarith [div_neg_of_pos_of_neg one_pos hr5_neg])
    rw [show (0 + 0 + 0 + 4 + 4 + 4 : ℕ) = 12 by decide, hI12, one_mul]
    exact calc (Complex.I * ↑(Real.sqrt (-(1 / r5)))) *
          (Complex.I * ↑(Real.sqrt (-(1 / r5)))) *
          (Complex.I * ↑(Real.sqrt (-(1 / r5)))) * ↑r5
        = (Complex.I * Complex.I) * Complex.I *
            (↑(Real.sqrt (-(1 / r5))) * ↑(Real.sqrt (-(1 / r5)))) *
            ↑(Real.sqrt (-(1 / r5))) * ↑r5 := by ring
      _ = (-Complex.I) * ↑(-(1 / r5)) * ↑(Real.sqrt (-(1 / r5))) * ↑r5 := by
            rw [Complex.I_mul_I, ← Complex.ofReal_mul, hsq]; ring
      _ = ↑(Real.sqrt (-(1 / r5))) * Complex.I := by
            have hr5_ne : (r5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr5_neg.ne
            push_cast; field_simp [hr5_ne]
  intro heq
  rw [h_tab, hrac] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, mul_one] at him
  have hn : -(1 / Real.sqrt (-r5)) < 0 :=
    neg_neg_of_pos (div_pos one_pos (Real.sqrt_pos.mpr (by linarith)))
  have hp : 0 < Real.sqrt (-(1 / r5)) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (div_neg_of_pos_of_neg one_pos hr5_neg))
  linarith

/-- In the proof of `Theorem:GammaInvariant` (`Section 4, line 322`), the equality
$1/\sqrt{[5]} = \sqrt{\gamma - 1}/\sqrt{\gamma}$ (`[5] = \gamma / (\gamma - 1)`) fails under
principal-branch complex square roots at the middle root $\gamma_2 \in (0, 1)$. -/
theorem erratum3_sqrt_branch_gammaRoot2 :
    1 / realComplexSqrt (gammaRoot2 / (gammaRoot2 - 1)) ≠
      realComplexSqrt (gammaRoot2 - 1) / realComplexSqrt gammaRoot2 := by
  have hb := gammaRoot2_bounds
  have hneg1 : gammaRoot2 - 1 < 0 := by linarith
  have hneg5 : gammaRoot2 / (gammaRoot2 - 1) < 0 := div_neg_of_pos_of_neg hb.1 hneg1
  have hLHS : (1 / realComplexSqrt (gammaRoot2 / (gammaRoot2 - 1))).im < 0 := by
    rw [realComplexSqrt_of_neg hneg5]
    have hsq : Real.sqrt (-(gammaRoot2 / (gammaRoot2 - 1))) > 0 :=
      Real.sqrt_pos.mpr (neg_pos.mpr hneg5)
    have heq : 1 / (Complex.I * (Real.sqrt (-(gammaRoot2 / (gammaRoot2 - 1))) : ℂ)) =
        ((-(1 / Real.sqrt (-(gammaRoot2 / (gammaRoot2 - 1)))) : ℝ) : ℂ) * Complex.I := by
      have hne : (Real.sqrt (-(gammaRoot2 / (gammaRoot2 - 1))) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsq.ne'
      push_cast; field_simp [hne]; rw [Complex.I_sq]; norm_num
    rw [heq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one]
    exact neg_neg_of_pos (div_pos one_pos hsq)
  have hRHS : 0 < (realComplexSqrt (gammaRoot2 - 1) / realComplexSqrt gammaRoot2).im := by
    rw [realComplexSqrt_of_neg hneg1, realComplexSqrt_of_nonneg hb.1.le]
    have heq : (Complex.I * (Real.sqrt (-(gammaRoot2 - 1)) : ℂ)) / (Real.sqrt gammaRoot2 : ℂ) =
        ((Real.sqrt (-(gammaRoot2 - 1)) / Real.sqrt gammaRoot2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [heq]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, add_zero, mul_one]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hb.1)
  exact ne_of_apply_ne Complex.im (by linarith)

end Erratum3

/-! ### Erratum 4 (`Section 4, lines 324, 326, 330, 350`): proof arithmetic typos -/

section Erratum4

/-- Proof arithmetic slip in `Section 4, lines 324, 326, 330`: for any field `K`, any root
`γ : K` of `korablevPoly`, and any `sγ : K` with `sγ ^ 2 = γ`, `1 / γ ≠ 1 / sγ`. -/
theorem erratum4_inv_gamma_ne_inv_sqrt {K : Type*} [Field K] {γ sγ : K}
    (hγ : aeval γ korablevPoly = 0) (hsγ : sγ ^ 2 = γ) : 1 / γ ≠ 1 / sγ := by
  have h0 := ne_zero_of_aeval_korablevPoly_eq_zero hγ
  have h1 := ne_one_of_aeval_korablevPoly_eq_zero hγ
  have hs0 : sγ ≠ 0 := fun h ↦ h0 (by rw [← hsγ, h]; norm_num)
  intro heq
  have hgs : γ = sγ := by
    have := congrArg (· * (γ * sγ)) heq
    field_simp [h0, hs0] at this
    exact this.symm
  have hsq : γ * (γ - 1) = 0 := by linear_combination hsγ + (γ + sγ) * hgs
  rcases mul_eq_zero.mp hsq with h | h
  · exact h0 h
  · exact h1 (sub_eq_zero.mp h)

/-- Proof arithmetic slip in `Section 4, line 350`: for any field `K` and any root `γ : K` of
`korablevPoly`, `-1 / (γ * (γ / (γ - 1))) ≠ -(γ - 1) / γ`. -/
theorem erratum4_neg_inv_three_five_ne {K : Type*} [Field K] {γ : K}
    (hγ : aeval γ korablevPoly = 0) :
    -1 / (γ * (γ / (γ - 1))) ≠ -(γ - 1) / γ := by
  have h0 := ne_zero_of_aeval_korablevPoly_eq_zero hγ
  have h1 := ne_one_of_aeval_korablevPoly_eq_zero hγ
  have hsub := sub_one_ne_zero_of_aeval_korablevPoly_eq_zero hγ
  intro heq
  field_simp [h0, hsub] at heq
  exact h1 (by linear_combination heq)

end Erratum4

end Papers.arxiv_2310_05802
