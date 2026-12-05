module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhili Xiao, Shantanu Chakrabartty, "A
   Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear
   Decomposition", arXiv:2304.09242 (v1), https://arxiv.org/abs/2304.09242. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09242.Correlators
public import Papers.arxiv_2304_09242.CramerRao
public import Papers.arxiv_2304_09242.ExpectedCorrelators
public import Papers.arxiv_2304_09242.WalshHadamardCLT

/-!
# Counterexamples for Compiled-Source Discrepancies (`arXiv:2304.09242v1`)

This module provides compiling Lean 4 counterexamples on the paper's genuine carriers for each
discrepancy documented in `README.md#formalization-notes` against the compiled LaTeX source
`template.tex` (`arXiv:2304.09242v1`):

1. `Papers.arxiv_2304_09242.erratum_lemma1_prefactor_counterexample`: Eq. `(12)` (`line 276`)
   writes $\frac{1}{2\sqrt{\pi}}$ instead of $\frac{1}{\sqrt{\pi}}$.
2. `Papers.arxiv_2304_09242.erratum_example2_constant_offset_counterexample`: Example 2
   (`line 350`) writes constant offsets $\alpha_l = c/L$ instead of a linearly spaced Riemann
   grid $\alpha_l = c(l+1)/L$.
3. `Papers.arxiv_2304_09242.erratum_mp_offset_counterexample`: Eq. `(25)` (`line 385`) identifies
   the margin-propagation basis $h(x) = z$ solving $(x - z)_+ + (-x - z)_+ = \gamma$ with Eq. `(9)`
   at $\alpha_1 = 0.5\gamma$, omitting the vertical shift $-\gamma$ (`|x| - \gamma/2` vs.
   `\max(|x|, \gamma/2)`).
4. `Papers.arxiv_2304_09242.erratum_huber_onesided_counterexample`: Eq. `(26)` (`line 391`)
   writes the quadratic branch condition as $x < \delta$ rather than $|x| < \delta$.
5. `Papers.arxiv_2304_09242.erratum_wht_identical_sum_counterexample`: Lemma 4, Eq. `(30)`
   (`line 445`) writes $\sum_{n=1}^{N/2} x_n - \sum_{n=1}^{N/2} x_n$ over identical index ranges
   for non-DC rows $n \neq 1$.
6. `Papers.arxiv_2304_09242.erratum_crb_single_sample_fisher_counterexample`: Eq. `(36)`
   (`line 501`) writes $\frac{1}{I(R)} = \frac{(1 - R^2)^2}{N(1 + R^2)}$, omitting the sample
   count $N$ in the intermediate reciprocal $\frac{1}{N I(R)}$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2304_09242

/-- Counterexample showing that the $\frac{1}{2\sqrt{\pi}}$ prefactor formula is false:
for $L = 1, w_1 = 1, \alpha_1 = 0$ ($f(x, y) = |x + y| - |x - y|$) and $R = 1 \in [-1, 1]$, the
$\frac{1}{2\sqrt{\pi}}$ expression evaluates to $\frac{2}{\sqrt{\pi}}$, whereas the true
expectation $\mathbb{E}[f(X, Y)]$ under `bivariateNormalLaw 1` is $\frac{4}{\sqrt{\pi}}$. -/
theorem erratum_lemma1_prefactor_counterexample :
    (1 / (2 * √Real.pi)) * (2 * (√(1 + (1 : ℝ)) - √(1 - (1 : ℝ)))) ≠
      ∫ z : EuclideanSpace ℝ (Fin 2),
        l1Correlator (z 0) (z 1) ∂(bivariateNormalLaw 1) := by
  rw [integral_l1Correlator_eq ⟨by norm_num, by norm_num⟩, l1ExpectedOutput_def]
  norm_num
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  intro h
  have h' : √2 = 2 * √2 := by
    calc √2 = ((√Real.pi)⁻¹ * (1 / 2) * (2 * √2)) * √Real.pi := by field_simp [hpi]
      _ = (2 / √Real.pi * √2) * √Real.pi := by rw [h]
      _ = 2 * √2 := by field_simp [hpi]
  linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Counterexample showing that constant breakpoints $\alpha_l = c/L$ fail to approximate the
scaled quadratic correlator: with weights $w_l = 1/L$ and constant offsets $\alpha_l = c/L$ for
$c = 4$, $L = 8$, and $(x, y) = (1, 1)$ (satisfying $|1| + |1| \le 4$), the PWL correlator equals
$\frac{3}{2}$ rather than `l2Correlator 4 1 1` $= 1$. -/
theorem erratum_example2_constant_offset_counterexample :
    pwlCorrelator 8 (l2GridWeights 8) (fun _ : Fin 8 ↦ (4 : ℝ) / 8) 1 1 ≠
      l2Correlator 4 1 1 := by
  rw [pwlCorrelator_def, pwlBasis_def, pwlBasis_def, l2Correlator_def]
  simp only [l2GridWeights_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

/-- Counterexample showing that the margin-propagation basis $h_{\mathrm{MP}, \gamma}$ differs from
the single-offset symmetric PWL basis at $\alpha_1 = \gamma / 2$: at $\gamma = 2 \ge 0$ and $x = 0$,
`mpBasis 2 0` equals $-1$ (the unique solution to $(0 - z)_+ + (-0 - z)_+ = 2$), whereas the
symmetric PWL basis with $L = 1, w_1 = 1, \alpha_1 = 1$ evaluates to $+1$. -/
theorem erratum_mp_offset_counterexample :
    mpBasis 2 0 ≠
      pwlBasis 1 (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 / 2 : ℝ) * 2) 0 := by
  rw [mpBasis_def, pwlBasis_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  norm_num

/-- Counterexample showing that the one-sided branch condition $x < \delta$ breaks symmetry of the
Huber basis: at threshold $\delta = 1 > 0$ and $x = -2$, $0.5(-2)^2 / 1 = 2$, whereas the
symmetric Huber basis `huberBasis 1 (-2)` evaluates to $|-2| - \frac{1}{2} = \frac{3}{2}$. -/
theorem erratum_huber_onesided_counterexample :
    (if (-2 : ℝ) < 1 then (1 / 2 : ℝ) * (-2 : ℝ) ^ 2 / 1 else |(-2 : ℝ)| - (1 / 2 : ℝ) * 1) ≠
      huberBasis 1 (-2) := by
  rw [huberBasis_def]
  norm_num

/-- Counterexample showing that subtracting two sums over the identical index range $1, \dots, N/2$
does not match non-DC rows of the normalized Walsh–Hadamard transform: for $N = 2^1 = 2$, row
`i = 1`, and $\mathbf{x} = (1, 0)$, the identical-range difference yields $0$, whereas
`(whtMatrix 1).mulVec ![1, 0] 1` equals $1/\sqrt{2} \neq 0$. -/
theorem erratum_wht_identical_sum_counterexample :
    (√((2 ^ 1 : ℕ) : ℝ))⁻¹ * ((1 : ℝ) - 1) ≠
      (whtMatrix 1).mulVec ![1, 0] 1 := by
  simp only [Matrix.mulVec, dotProduct, whtMatrix_apply, Matrix.sylvesterMatrix_one_apply,
    Finset.sum_fin_eq_sum_range, Nat.pow_one]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  exact (Real.sqrt_pos.mpr zero_lt_two).ne

/-- Counterexample showing that the $N$-sample Cramér–Rao bound uses the total Fisher information
$N I(R)$ rather than the single-sample Fisher information $I(R)$: for $N = 2$ i.i.d. sample pairs
at $R = 0 \in (-1, 1)$, `1 / I(0)` equals $1$, whereas `1 / I_2(0)` equals $\frac{1}{2}$. -/
theorem erratum_crb_single_sample_fisher_counterexample :
    1 / (InformationTheory.fisherInfo bivariateNormalLaw 0).toReal ≠
      1 / (InformationTheory.fisherInfo
        (fun r ↦ Measure.pi fun _ : Fin 2 ↦ bivariateNormalLaw r) 0).toReal := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  rw [toReal_fisherInfo_bivariateNormalLaw h0, toReal_fisherInfo_pi_bivariateNormalLaw h0 2]
  norm_num

end Papers.arxiv_2304_09242
