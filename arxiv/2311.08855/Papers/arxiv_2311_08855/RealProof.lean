module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max von Hippel, Panagiotis Manolios,
   Kenneth L. McMillan, Cristina Nita-Rotaru, Lenore Zuck, "A Case Study in Analytic Protocol
   Analysis in ACL2", arXiv:2311.08855, https://arxiv.org/abs/2311.08855, DOI:
   https://doi.org/10.4204/EPTCS.393.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08855.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real-Analytic Logarithmic Proof of $\lim_{n \to \infty} \alpha^n = 0$ (`arXiv:2311.08855`)

Formalization under standard Lean axioms of the real-analytic logarithmic proof that
$\lim_{n \to \infty} \alpha^n = 0$ for all $\alpha \in [0, 1)$, following the introductory manual
proof and the real-analysis proof in *A Case Study in Analytic Protocol Analysis in ACL2*
(`arXiv:2311.08855`).

## Main declarations

* `Papers.arxiv_2311_08855.realDelta`, `Papers.arxiv_2311_08855.realDelta_def`,
  `Papers.arxiv_2311_08855.realDelta_pos`: the logarithmic cutoff
  $d_\alpha(\varepsilon) = \ln(\varepsilon) / \ln(\alpha)$ and its positivity for
  $\alpha, \varepsilon \in (0, 1)$.
* `Papers.arxiv_2311_08855.neg_of_exp_lt_one`,
  `Papers.arxiv_2311_08855.log_neg_of_pos_of_lt_one`,
  `Papers.arxiv_2311_08855.div_log_mul_log`,
  `Papers.arxiv_2311_08855.mul_log_lt_log_of_gt`,
  `Papers.arxiv_2311_08855.exp_mul_log_lt_of_gt`,
  `Papers.arxiv_2311_08855.log_rpow_eq_mul_log`: logarithmic and exponential arithmetic lemmas.
* `Papers.arxiv_2311_08855.exp_mul_log_eq_rpow`,
  `Papers.arxiv_2311_08855.exp_natCast_mul_log_eq_pow`: translational identities equating
  $e^{x \ln(\alpha)}$ and $e^{n \ln(\alpha)}$ with $\alpha^x$ and $\alpha^n$.
* `Papers.arxiv_2311_08855.pow_lt_of_gt_realDelta`: helper inequality $\alpha^n < \varepsilon$
  for $\alpha, \varepsilon \in (0, 1)$ and $n > d_\alpha(\varepsilon)$.
* `Papers.arxiv_2311_08855.pow_seqLimit_zero_real`,
  `Papers.arxiv_2311_08855.pow_tendsto_zero_real`: convergence of $\alpha^n \to 0$ for
  $\alpha \in [0, 1)$ via the $\alpha = 0$ split and the $\varepsilon < 1$ versus
  $1 \le \varepsilon$ (via $\varepsilon' = 1 / 2$) case split.

## Source correspondence

* `sections/intro.tex`: Theorem 1 and its
  introductory logarithmic proof.
* `sections/real.tex`: Section 2, including the
  witness function $d_\alpha(\varepsilon)$, Section 2.1 arithmetic lemmas, Section 2.2 Lemma R1,
  and Section 2.3 Lemma R2 and proof of
  Theorem 1.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2311_08855

/-- Witness cutoff $d_\alpha(\varepsilon) = \ln(\varepsilon) / \ln(\alpha)$ used in the
real-analytic $\varepsilon/\delta$ proof that $\alpha^n \to 0$ as $n \to \infty$. -/
noncomputable def realDelta (α ε : ℝ) : ℝ :=
  Real.log ε / Real.log α

/-- Definitional unfolding lemma for `realDelta`. -/
theorem realDelta_def (α ε : ℝ) :
    realDelta α ε = Real.log ε / Real.log α :=
  rfl

/-- If $e^y < 1$ for a real number $y$, then $y < 0$. -/
theorem neg_of_exp_lt_one {y : ℝ} (hy : Real.exp y < 1) : y < 0 :=
  Real.exp_lt_one_iff.mp hy

/-- If $y \in (0, 1)$, then $\ln(y) < 0$. -/
theorem log_neg_of_pos_of_lt_one {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) : Real.log y < 0 := by
  apply neg_of_exp_lt_one
  rwa [Real.exp_log hy0]

/-- For $\alpha \in (0, 1)$ and $\varepsilon \in (0, 1)$, the witness cutoff
`realDelta α ε` is strictly positive. -/
theorem realDelta_pos {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < realDelta α ε := by
  rw [realDelta_def]
  exact div_pos_of_neg_of_neg (log_neg_of_pos_of_lt_one hε0 hε1)
    (log_neg_of_pos_of_lt_one hα0 hα1)

/-- For $\alpha \in (0, 1)$ and any $\varepsilon \in \mathbb{R}$,
$(\ln(\varepsilon) / \ln(\alpha)) \ln(\alpha) = \ln(\varepsilon)$. -/
theorem div_log_mul_log {α : ℝ} (ε : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    (Real.log ε / Real.log α) * Real.log α = Real.log ε :=
  div_mul_cancel₀ (Real.log ε) (ne_of_lt (log_neg_of_pos_of_lt_one hα0 hα1))

/-- For $\alpha \in (0, 1)$, $\varepsilon \in \mathbb{R}$, and $n : \mathbb{N}$, if
`realDelta α ε < n`, then $n \ln(\alpha) < \ln(\varepsilon)$. -/
theorem mul_log_lt_log_of_gt {α ε : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hn : realDelta α ε < (n : ℝ)) : (n : ℝ) * Real.log α < Real.log ε := by
  have hlogα : Real.log α < 0 := log_neg_of_pos_of_lt_one hα0 hα1
  rw [realDelta_def] at hn
  calc
    (n : ℝ) * Real.log α < (Real.log ε / Real.log α) * Real.log α :=
      mul_lt_mul_of_neg_right hn hlogα
    _ = Real.log ε := div_log_mul_log ε hα0 hα1

/-- For $\alpha \in (0, 1)$, $\varepsilon > 0$, and $n : \mathbb{N}$, if `realDelta α ε < n`,
then $e^{n \ln(\alpha)} < \varepsilon$. -/
theorem exp_mul_log_lt_of_gt {α ε : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hn : realDelta α ε < (n : ℝ)) :
    Real.exp ((n : ℝ) * Real.log α) < ε := by
  calc
    Real.exp ((n : ℝ) * Real.log α) < Real.exp (Real.log ε) :=
      Real.exp_lt_exp.mpr (mul_log_lt_log_of_gt hα0 hα1 hn)
    _ = ε := Real.exp_log hε0

/-- For $\alpha > 0$ and any real exponent $x$, $\ln(\alpha^x) = x \ln(\alpha)$. -/
theorem log_rpow_eq_mul_log {α : ℝ} (x : ℝ) (hα : 0 < α) :
    Real.log (α ^ x) = x * Real.log α :=
  Real.log_rpow hα x

/-- Translational identity: for $\alpha > 0$ and $x \in \mathbb{R}$,
$e^{x \ln(\alpha)} = \alpha^x$. -/
theorem exp_mul_log_eq_rpow {α : ℝ} (x : ℝ) (hα : 0 < α) :
    Real.exp (x * Real.log α) = α ^ x := by
  rw [← log_rpow_eq_mul_log x hα, Real.exp_log (Real.rpow_pos_of_pos hα x)]

/-- Translational identity for natural exponents: for $\alpha > 0$ and $n : \mathbb{N}$,
$e^{n \ln(\alpha)} = \alpha^n$. -/
theorem exp_natCast_mul_log_eq_pow {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log α) = α ^ n := by
  rw [exp_mul_log_eq_rpow (n : ℝ) hα, Real.rpow_natCast]

/-- Helper bound for $\alpha, \varepsilon \in (0, 1)$: if $n : \mathbb{N}$ satisfies
`realDelta α ε < n`, then $\alpha^n < \varepsilon$. -/
theorem pow_lt_of_gt_realDelta {α ε : ℝ} {n : ℕ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hn : realDelta α ε < (n : ℝ)) : α ^ n < ε := by
  have hn_pos : 0 < n :=
    Nat.cast_pos.mp (lt_trans (realDelta_pos hα0 hα1 hε0 hε1) hn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  rw [← exp_natCast_mul_log_eq_pow hα0 (k + 1)]
  exact exp_mul_log_lt_of_gt hα0 hα1 hε0 hn

/-- For any real $\alpha \in [0, 1)$, the sequence $n \mapsto \alpha^n$ converges to $0$ in the
sense of `SeqLimit`, proved via the logarithmic witness `realDelta` and a case split on
$\varepsilon < 1$ versus $1 \le \varepsilon$ using $\varepsilon' = 1 / 2$. -/
theorem pow_seqLimit_zero_real {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    SeqLimit (fun n ↦ α ^ n) 0 := by
  rw [seqLimit_def]
  intro ε hε
  rcases eq_or_lt_of_le hα0 with rfl | hα0'
  · refine ⟨1, by positivity, fun n hn ↦ ?_⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      linarith
    rw [zero_pow hn0, sub_zero, abs_zero]
    exact hε
  · by_cases hε1 : ε < 1
    · refine ⟨realDelta α ε, realDelta_pos hα0' hα1 hε hε1, fun n hn ↦ ?_⟩
      rw [sub_zero, abs_of_pos (pow_pos hα0' n)]
      exact pow_lt_of_gt_realDelta hα0' hα1 hε hε1 hn
    · have hε1' : 1 ≤ ε := le_of_not_gt hε1
      have hhalf0 : (0 : ℝ) < 1 / 2 := by positivity
      have hhalf1 : (1 / 2 : ℝ) < 1 := by linarith
      refine ⟨realDelta α (1 / 2), realDelta_pos hα0' hα1 hhalf0 hhalf1, fun n hn ↦ ?_⟩
      rw [sub_zero, abs_of_pos (pow_pos hα0' n)]
      have hlt : α ^ n < 1 / 2 := pow_lt_of_gt_realDelta hα0' hα1 hhalf0 hhalf1 hn
      linarith

/-- Filter convergence version of `pow_seqLimit_zero_real`: for any real $\alpha \in [0, 1)$,
`fun n ↦ α ^ n` tends to `0` along `Filter.atTop`. -/
theorem pow_tendsto_zero_real {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Filter.Tendsto (fun n ↦ α ^ n) Filter.atTop (nhds 0) :=
  seqLimit_iff_tendsto.mp (pow_seqLimit_zero_real hα0 hα1)

end Papers.arxiv_2311_08855
