module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, Shota Ogawa, "Improvement
   of selection formulas of mesh size and truncation numbers for the DE-Sinc approximation and
   its theoretical error bound", arXiv:2303.08334, https://arxiv.org/abs/2303.08334, DOI:
   https://doi.org/10.1007/s13160-023-00634-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_08334.SelectionFormulas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error Bounds for Improved DE-Sinc Selection Formulas (`arXiv:2303.08334`)

This module proves all discretization, truncation, and overall uniform error bounds from
Sections 2 and 4 of Okayama and Ogawa (`arXiv:2303.08334`,
`improve-h-n-DE.tex`), covering:
* Boundedness of the truncation and overall DE-Sinc approximation errors over $x \in \mathbb{R}$.
* Lemma `\label{lem:new}`: the general $\mathrm{arsinh}$-ceiling truncation error bound and its
  $q(d n / \mu)$ specialization.
* Theorem `\label{thm:exist}`: Okayama's existing error bound for the standard selection formula.
* Theorem `\label{thm:new1}`: the first improved selection formula error bound (`improvedConst1`)
  and its asymptotic equivalence with `\label{thm:exist}` via $\mathrm{arsinh}\,x \sim \log(2x)$.
* Theorem `\label{thm:new3}`: the general $q$-parameterized selection formula error bound for
  nonnegative monotone (and $q' \ge 0$) $q$.
* Theorem `\label{thm:new2}` and the Section 2 remark: the second improved selection formula error
  bound (`improvedConst2`) and asymptotic strict bound $M, N < n$.
* Corollary `\label{cor:new3}` and Section 4 remark: the linear-$q$ specialization $h = 1 / n$ with
  exponential rate $e^{-\pi d n}$, symmetric equality $M = N$ for $\alpha = \beta$,
  $M, N = \Theta(n \log n)$ asymptotic order, and superlinear growth $M, N > n$.

## Main declarations

* `Papers.arxiv_2303_08334.bddAbove_range_norm_deSincInf_sub_deSincTrunc`,
  `Papers.arxiv_2303_08334.bddAbove_range_norm_sub_deSincTrunc`: uniform boundedness over
  $x \in \mathbb{R}$.
* `Papers.arxiv_2303_08334.norm_deSincInf_sub_deSincTrunc_le`,
  `Papers.arxiv_2303_08334.sSup_norm_deSincInf_sub_deSincTrunc_le`,
  `Papers.arxiv_2303_08334.norm_deSincInf_sub_deSincTrunc_arsinhRatio_le`,
  `Papers.arxiv_2303_08334.sSup_norm_deSincInf_sub_deSincTrunc_arsinhRatio_le`,
  `Papers.arxiv_2303_08334.sSup_truncTail_le_arsinhRatio`: truncation error bounds.
* `Papers.arxiv_2303_08334.max_stdTrunc_eq`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_std_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_std_le`: standard DE-Sinc error bound.
* `Papers.arxiv_2303_08334.max_improvedTrunc1_eq`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_improved1_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_improved1_le`,
  `Papers.arxiv_2303_08334.tendsto_div_arsinh_div_log_one`,
  `Papers.arxiv_2303_08334.tendsto_exp_arsinh_div_exp_log`: first improved DE-Sinc error bound
  and asymptotic rate equivalence with the standard formula.
* `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_genMeshSize_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_genMeshSize_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_genMeshSize_le_of_deriv_nonneg`:
  general-$q$ error bounds.
* `Papers.arxiv_2303_08334.improvedMeshSize2_eq_genMeshSize`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_improved2_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_improved2_le`,
  `Papers.arxiv_2303_08334.improvedLeftTrunc2_le_of_sinh_one_lt`,
  `Papers.arxiv_2303_08334.improvedRightTrunc2_le_of_sinh_one_lt`,
  `Papers.arxiv_2303_08334.eventually_improvedTrunc2_lt`: second improved DE-Sinc error bound and
  truncation number comparison.
* `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_cor_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_cor_le`,
  `Papers.arxiv_2303_08334.corLeftTrunc_eq_corRightTrunc_of_eq`,
  `Papers.arxiv_2303_08334.corLeftTrunc_isTheta`,
  `Papers.arxiv_2303_08334.corRightTrunc_isTheta`,
  `Papers.arxiv_2303_08334.corLeftTrunc_isBigO`,
  `Papers.arxiv_2303_08334.corRightTrunc_isBigO`,
  `Papers.arxiv_2303_08334.tendsto_corLeftTrunc_div_atTop`,
  `Papers.arxiv_2303_08334.tendsto_corRightTrunc_div_atTop`,
  `Papers.arxiv_2303_08334.eventually_corTrunc_gt`: linear-$q$ corollary and $O(n \log n)$ /
  faster-than-$n$ truncation growth.

## Source correspondence

`improve-h-n-DE.tex`:
* `\label{lem:new}`: `Papers.arxiv_2303_08334.norm_deSincInf_sub_deSincTrunc_arsinhRatio_le`,
  `Papers.arxiv_2303_08334.sSup_norm_deSincInf_sub_deSincTrunc_arsinhRatio_le`,
  `Papers.arxiv_2303_08334.sSup_truncTail_le_arsinhRatio`.
* `\label{thm:exist}`: `Papers.arxiv_2303_08334.max_stdTrunc_eq`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_std_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_std_le`.
* `\label{thm:new1}` (and post-theorem rate equivalence remark):
  `Papers.arxiv_2303_08334.max_improvedTrunc1_eq`,
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_improved1_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_improved1_le`,
  `Papers.arxiv_2303_08334.tendsto_div_arsinh_div_log_one`,
  `Papers.arxiv_2303_08334.tendsto_exp_arsinh_div_exp_log`.
* `\label{thm:new2}` (and Section 2 remark $M, N < n$):
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_improved2_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_improved2_le`,
  `Papers.arxiv_2303_08334.improvedLeftTrunc2_le_of_sinh_one_lt`,
  `Papers.arxiv_2303_08334.improvedRightTrunc2_le_of_sinh_one_lt`,
  `Papers.arxiv_2303_08334.eventually_improvedTrunc2_lt`.
* `\label{thm:new3}`: `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_genMeshSize_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_genMeshSize_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_genMeshSize_le_of_deriv_nonneg`.
* `\label{cor:new3}` (and Section 4 remark $M, N = \mathrm{O}(n \log n)$):
  `Papers.arxiv_2303_08334.norm_sub_deSincTrunc_cor_le`,
  `Papers.arxiv_2303_08334.sSup_norm_sub_deSincTrunc_cor_le`,
  `Papers.arxiv_2303_08334.corLeftTrunc_eq_corRightTrunc_of_eq`,
  `Papers.arxiv_2303_08334.corLeftTrunc_isTheta`,
  `Papers.arxiv_2303_08334.corRightTrunc_isTheta`,
  `Papers.arxiv_2303_08334.corLeftTrunc_isBigO`,
  `Papers.arxiv_2303_08334.corRightTrunc_isBigO`,
  `Papers.arxiv_2303_08334.tendsto_corLeftTrunc_div_atTop`,
  `Papers.arxiv_2303_08334.tendsto_corRightTrunc_div_atTop`,
  `Papers.arxiv_2303_08334.eventually_corTrunc_gt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_08334

open Filter Set Asymptotics
open scoped Topology

/-! ### 1. Shared Analytic Helpers -/

private lemma cos_pi_div_two_mul_sin_pos_of_Ioo {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2) :
    0 < Real.cos (Real.pi / 2 * Real.sin d) := by
  have hsin_lt : Real.sin d < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hd.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hd
  have hsin_nn : 0 ≤ Real.sin d :=
    Real.sin_nonneg_of_nonneg_of_le_pi hd0.le (by linarith [Real.pi_pos])
  exact Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], mul_lt_of_lt_one_right Real.pi_div_two_pos hsin_lt⟩

private lemma cos_d_pos_of_Ioo {d : ℝ} (hd0 : 0 < d) (hd : d < Real.pi / 2) : 0 < Real.cos d :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩

private lemma one_sub_exp_neg_pos {a : ℝ} (ha : 0 < a) : 0 < 1 - Real.exp (-a) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))

private lemma exp_log_div_le_self {u : ℝ} (hu : Real.exp 1 ≤ u) :
    Real.exp 1 ≤ u / Real.log u := by
  have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hlog_ge : 1 ≤ Real.log u := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
  have hlog_pos : 0 < Real.log u := lt_of_lt_of_le zero_lt_one hlog_ge
  rw [le_div_iff₀ hlog_pos]
  have hlin := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
  rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlin
  have hm := mul_le_mul_of_nonneg_left (by linarith : Real.log u ≤ u / Real.exp 1)
    (Real.exp_pos 1).le
  rwa [mul_comm (Real.exp 1) (u / Real.exp 1), div_mul_cancel₀ _ (Real.exp_pos 1).ne'] at hm

private lemma disc_const_mono {L μ d α β a b : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (ha : 0 < a) (hab : a ≤ b) :
    4 * L / (Real.pi ^ 2 * d * μ * (1 - Real.exp (-b)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) ≤
      (2 / (Real.pi * d)) * ((2 * L) / (Real.pi * μ * (1 - Real.exp (-a)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) := by
  have hca_pos : 0 < 1 - Real.exp (-a) := one_sub_exp_neg_pos ha
  have hcb_ge : 1 - Real.exp (-a) ≤ 1 - Real.exp (-b) := by
    linarith [Real.exp_le_exp.mpr (neg_le_neg hab)]
  have hcd_pos := cos_pi_div_two_mul_sin_pos_of_Ioo hd0 hd
  have hcos_pos := cos_d_pos_of_Ioo hd0 hd
  have hpow_pos : 0 < Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) :=
    Real.rpow_pos_of_pos hcd_pos _
  have hden1_pos : 0 < Real.pi ^ 2 * d * μ * (1 - Real.exp (-a)) *
      Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d := by positivity
  have hden_le : Real.pi ^ 2 * d * μ * (1 - Real.exp (-a)) *
      Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d ≤
      Real.pi ^ 2 * d * μ * (1 - Real.exp (-b)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d := by
    gcongr
  refine (div_le_div_of_nonneg_left (by positivity) hden1_pos hden_le).trans_eq ?_
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi_ne, hd0.ne', hμ.ne', hca_pos.ne', hpow_pos.ne', hcos_pos.ne']
  ring

/-! ### 2. Boundedness and General Truncation Error Bound (`lem:new`) -/

/-- Uniform boundedness over $x \in \mathbb{R}$ of the truncation remainder norm
$\lVert S_h F(x) - S_{h, M, N} F(x) \rVert$. -/
theorem bddAbove_range_norm_deSincInf_sub_deSincTrunc {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hh : 0 < h) (M N : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖Approximation.deSincInf F h x - deSincTrunc F h M N x‖) :=
  ⟨_, Set.forall_mem_range.mpr fun x ↦ norm_deSincInf_sub_deSincTrunc_le_tails hF hR hα hβ hh M N x⟩

/-- Uniform boundedness over $x \in \mathbb{R}$ of the finite DE-Sinc approximation error norm
$\lVert F(x) - S_{h, M, N} F(x) \rVert$. -/
theorem bddAbove_range_norm_sub_deSincTrunc {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (M N : ℕ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖F (x : ℂ) - deSincTrunc F h M N x‖) := by
  let C : ℝ :=
    (4 * L / (Real.pi ^ 2 * d * min α β * (1 - Real.exp (-2 * Real.pi * d / h)) *
        Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
      Real.exp (-Real.pi * d / h) +
      ((∑' j : ℕ, ‖F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
        (∑' j : ℕ, ‖F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖))
  refine ⟨C, Set.forall_mem_range.mpr fun x ↦ ?_⟩
  exact (norm_sub_deSincTrunc_le_add_tails hF hR hα hβ hh M N x).trans
    (add_le_add (Approximation.norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x) le_rfl)

/-- Pointwise truncation error bound for general $\mathrm{arsinh}$-ceiling truncation numbers
`genLeftTrunc α β h Q` and `genRightTrunc α β h Q` with $Q > 0$. -/
theorem norm_deSincInf_sub_deSincTrunc_le {F : ℂ → ℂ} {L R α β d h Q : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (hQ : 0 < Q) (x : ℝ) :
    ‖Approximation.deSincInf F h x -
        deSincTrunc F h (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x‖ ≤
      (2 * R / (Real.pi * min α β * h * Real.sqrt (1 + Q ^ 2))) *
        Real.exp (-Real.pi * min α β * Q) :=
  (norm_deSincInf_sub_deSincTrunc_le_tails hF hR hα hβ hh _ _ x).trans
    (norm_truncTail_le_of_arsinh_ceil hR hα hβ hF hh hQ)

/-- Uniform supremum truncation error bound for `genLeftTrunc α β h Q` and `genRightTrunc α β h Q`
with $Q > 0$. -/
theorem sSup_norm_deSincInf_sub_deSincTrunc_le {F : ℂ → ℂ} {L R α β d h Q : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (hQ : 0 < Q) :
    sSup (Set.range fun x : ℝ ↦
        ‖Approximation.deSincInf F h x -
          deSincTrunc F h (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x‖) ≤
      (2 * R / (Real.pi * min α β * h * Real.sqrt (1 + Q ^ 2))) *
        Real.exp (-Real.pi * min α β * Q) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦ norm_deSincInf_sub_deSincTrunc_le hR hα hβ hF hh hQ x)

/-- Pointwise truncation error bound for
$M = \lceil h^{-1}\mathrm{arsinh}((\mu/\alpha)q(dn/\mu))\rceil$ and
$N = \lceil h^{-1}\mathrm{arsinh}((\mu/\beta)q(dn/\mu))\rceil$. -/
theorem norm_deSincInf_sub_deSincTrunc_arsinhRatio_le {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (n : ℕ) (x : ℝ) :
    ‖Approximation.deSincInf F h x -
        deSincTrunc F h
          (genLeftTrunc α β h (Real.arsinhRatio (d * n / min α β)))
          (genRightTrunc α β h (Real.arsinhRatio (d * n / min α β))) x‖ ≤
      (2 * R /
          (Real.pi * min α β * h * Real.sqrt (1 + (Real.arsinhRatio (d * n / min α β)) ^ 2))) *
        Real.exp (-Real.pi * min α β * Real.arsinhRatio (d * n / min α β)) :=
  norm_deSincInf_sub_deSincTrunc_le hR hα hβ hF hh
    (lt_of_lt_of_le zero_lt_one (Real.one_le_arsinhRatio _)) x

/-- Uniform supremum truncation error bound in `deSincInf - deSincTrunc`
form. -/
theorem sSup_norm_deSincInf_sub_deSincTrunc_arsinhRatio_le {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (n : ℕ) :
    sSup (Set.range fun x : ℝ ↦
        ‖Approximation.deSincInf F h x -
          deSincTrunc F h
            (genLeftTrunc α β h (Real.arsinhRatio (d * n / min α β)))
            (genRightTrunc α β h (Real.arsinhRatio (d * n / min α β))) x‖) ≤
      (2 * R /
          (Real.pi * min α β * h * Real.sqrt (1 + (Real.arsinhRatio (d * n / min α β)) ^ 2))) *
        Real.exp (-Real.pi * min α β * Real.arsinhRatio (d * n / min α β)) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_deSincInf_sub_deSincTrunc_arsinhRatio_le hR hα hβ hF hh n x)

/-- Uniform supremum truncation error bound expressed directly on the left and
right infinite tail series $\sum_{j=0}^{\infty} F(-(M+1+j)h)\mathrm{sinc}(\dots) +
\sum_{j=0}^{\infty} F((N+1+j)h)\mathrm{sinc}(\dots)$. -/
theorem sSup_truncTail_le_arsinhRatio {F : ℂ → ℂ} {L R α β d h : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hh : 0 < h) (n : ℕ) :
    let M := genLeftTrunc α β h (Real.arsinhRatio (d * n / min α β))
    let N := genRightTrunc α β h (Real.arsinhRatio (d * n / min α β))
    sSup (Set.range fun x : ℝ ↦
        ‖(∑' j : ℕ, F (((-((M : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ) *
            (Approximation.normSinc ((x - (-((M : ℤ) + 1 + j) : ℤ) * h) / h) : ℂ)) +
          (∑' j : ℕ, F ((((N : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ) *
            (Approximation.normSinc ((x - ((N : ℤ) + 1 + j : ℤ) * h) / h) : ℂ))‖) ≤
      (2 * R /
          (Real.pi * min α β * h * Real.sqrt (1 + (Real.arsinhRatio (d * n / min α β)) ^ 2))) *
        Real.exp (-Real.pi * min α β * Real.arsinhRatio (d * n / min α β)) := by
  intro M N
  refine csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr fun x ↦ ?_)
  rw [← deSincInf_sub_deSincTrunc_eq hF hR hα hβ hh M N x]
  exact norm_deSincInf_sub_deSincTrunc_arsinhRatio_le hR hα hβ hF hh n x

/-! ### 3. Standard DE-Sinc Error Bound (`thm:exist`) -/

/-- Exact relation $n = \max\{M, N\}$ for the standard DE-Sinc truncation numbers
`stdLeftTrunc` and `stdRightTrunc`. -/
theorem max_stdTrunc_eq (α β d : ℝ) (n : ℕ) :
    max (stdLeftTrunc α β d n) (stdRightTrunc α β d n) = n := by
  rw [stdLeftTrunc_def, stdRightTrunc_def]
  split_ifs
  · exact max_eq_left (Nat.sub_le _ _)
  · exact max_eq_right (Nat.sub_le _ _)

private lemma std_single_tail_le {R ν μ d h γ : ℝ} {K : ℕ}
    (hR : 0 < R) (hγ : 0 < γ) (hγν : γ ≤ ν) (hd : 0 < d) (hh : 0 < h)
    {n : ℕ} (hn_pos : (0 : ℝ) < n)
    (hh_eq : h = Real.log (2 * d * n / μ) / n)
    (hlog_ge : 1 ≤ Real.log (2 * d * n / μ))
    (hKh : Real.log (2 * d * n / γ) ≤ (K : ℝ) * h)
    (hlogγ : 1 ≤ Real.log (2 * d * n / γ)) :
    (R / (h * Real.pi * γ * Real.cosh ((K : ℝ) * h))) *
        Real.exp (-Real.pi * γ * Real.sinh ((K : ℝ) * h)) ≤
      (1 / (Real.pi * d)) * (R * Real.exp (Real.pi * ν / 2)) *
        Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ)) := by
  have hKh_ge_one : 1 ≤ (K : ℝ) * h := hlogγ.trans hKh
  have hKh_nn : 0 ≤ (K : ℝ) * h := by linarith
  have hexp_ge : 2 * d * n / γ ≤ Real.exp ((K : ℝ) * h) := by
    have h1 := Real.exp_le_exp.mpr hKh
    rwa [Real.exp_log (by positivity)] at h1
  have hexp_neg_le : Real.exp (-((K : ℝ) * h)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hKh_nn)
  have hcosh_ge : d * n / γ ≤ Real.cosh ((K : ℝ) * h) := by
    rw [Real.cosh_eq]
    have hexp_neg_pos : 0 < Real.exp (-((K : ℝ) * h)) := Real.exp_pos _
    linarith [show (2 * d * n / γ) / 2 = d * n / γ by ring]
  have hden_ge : Real.pi * d ≤ h * Real.pi * γ * Real.cosh ((K : ℝ) * h) := by
    have hmul := mul_le_mul_of_nonneg_left hcosh_ge (mul_pos (mul_pos hh Real.pi_pos) hγ).le
    have hdn : h * Real.pi * γ * (d * n / γ) = Real.pi * d * Real.log (2 * d * n / μ) := by
      rw [hh_eq]
      field_simp [hγ.ne', hn_pos.ne']
    rw [hdn] at hmul
    exact (le_mul_of_one_le_right (mul_pos Real.pi_pos hd).le hlog_ge).trans hmul
  have hpref_le : R / (h * Real.pi * γ * Real.cosh ((K : ℝ) * h)) ≤ R / (Real.pi * d) :=
    div_le_div_of_nonneg_left hR.le (mul_pos Real.pi_pos hd) hden_ge
  have hsinh_ge : 2 * d * n / γ - 1 ≤ 2 * Real.sinh ((K : ℝ) * h) := by
    rw [Real.sinh_eq]
    linarith
  have harg_ge : Real.pi * d * n - Real.pi * ν / 2 ≤ Real.pi * γ * Real.sinh ((K : ℝ) * h) := by
    have h1 : (Real.pi * γ / 2) * (2 * d * n / γ - 1) ≤
        (Real.pi * γ / 2) * (2 * Real.sinh ((K : ℝ) * h)) :=
      mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
    have h2 : (Real.pi * γ / 2) * (2 * d * n / γ - 1) = Real.pi * d * n - Real.pi * γ / 2 := by
      field_simp [hγ.ne']
    have h3 : (Real.pi * γ / 2) * (2 * Real.sinh ((K : ℝ) * h)) =
        Real.pi * γ * Real.sinh ((K : ℝ) * h) := by ring
    rw [h2, h3] at h1
    nlinarith [Real.pi_pos]
  have hexp_tail_le : Real.exp (-Real.pi * γ * Real.sinh ((K : ℝ) * h)) ≤
      Real.exp (Real.pi * ν / 2) * Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ)) := by
    have h1 : Real.exp (-Real.pi * γ * Real.sinh ((K : ℝ) * h)) ≤
        Real.exp (Real.pi * ν / 2 - Real.pi * d * n) := by
      apply Real.exp_le_exp.mpr
      linarith
    have h2 : Real.pi * d * n / Real.log (2 * d * n / μ) ≤ Real.pi * d * n :=
      div_le_self (by positivity) hlog_ge
    have h3 : Real.exp (Real.pi * ν / 2 - Real.pi * d * n) ≤
        Real.exp (Real.pi * ν / 2) * Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have heq : -Real.pi * d * n / Real.log (2 * d * n / μ) =
          -(Real.pi * d * n / Real.log (2 * d * n / μ)) := by ring
      linarith
    exact h1.trans h3
  have hprod := mul_le_mul hpref_le hexp_tail_le (Real.exp_pos _).le (by positivity)
  refine hprod.trans_eq ?_
  ring

/-- Pointwise standard DE-Sinc error bound. -/
theorem norm_sub_deSincTrunc_std_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hn : max α β * Real.exp 1 / (2 * d) ≤ n) (x : ℝ) :
    ‖F (x : ℂ) -
        deSincTrunc F (stdMeshSize (min α β) d n)
          (stdLeftTrunc α β d n) (stdRightTrunc α β d n) x‖ ≤
      existConst L R α β d * Real.exp (-Real.pi * d * n / Real.log (2 * d * n / min α β)) := by
  set μ : ℝ := min α β
  set ν : ℝ := max α β
  set h : ℝ := stdMeshSize μ d n
  have hμ : 0 < μ := lt_min hα hβ
  have hμν : μ ≤ ν := min_le_max
  have hμn : μ * Real.exp 1 / (2 * d) ≤ n :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hμν (Real.exp_pos 1).le)
      (by positivity)).trans hn
  have hh : 0 < h := stdMeshSize_pos hμ hd0 hμn
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hμn
  have hratio_ge : ∀ γ : ℝ, 0 < γ → γ ≤ ν → Real.exp 1 ≤ 2 * d * n / γ := fun γ hγ hγν ↦ by
    rw [le_div_iff₀ hγ]
    calc Real.exp 1 * γ
        = (γ * Real.exp 1 / (2 * d)) * (2 * d) := by field_simp [hd0.ne']
      _ ≤ (ν * Real.exp 1 / (2 * d)) * (2 * d) := by gcongr
      _ ≤ n * (2 * d) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = 2 * d * n := by ring
  have hlogμ_ge : 1 ≤ Real.log (2 * d * n / μ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hratio_ge μ hμ hμν)
  have hlogα_ge : 1 ≤ Real.log (2 * d * n / α) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hratio_ge α hα (le_max_left _ _))
  have hlogβ_ge : 1 ≤ Real.log (2 * d * n / β) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hratio_ge β hβ (le_max_right _ _))
  have hlog_pos : 0 < Real.log (2 * d * n / μ) := lt_of_lt_of_le zero_lt_one hlogμ_ge
  have hh_eq : h = Real.log (2 * d * n / μ) / n := stdMeshSize_def μ d n
  have hexp_h_eq : -Real.pi * d / h = -Real.pi * d * n / Real.log (2 * d * n / μ) := by
    rw [hh_eq]
    field_simp [hn_pos.ne', hlog_pos.ne']
  have hdisc_arg : Real.pi * μ * Real.exp 1 ≤ 2 * Real.pi * d / h := by
    have hlin := exp_log_div_le_self (hratio_ge μ hμ hμν)
    have hmul := mul_le_mul_of_nonneg_left hlin (mul_pos Real.pi_pos hμ).le
    refine hmul.trans_eq ?_
    rw [hh_eq]
    field_simp [hμ.ne', hn_pos.ne', hlog_pos.ne']
  have hdisc_le :
      ‖F (x : ℂ) - Approximation.deSincInf F h x‖ ≤
        (2 / (Real.pi * d)) * ((2 * L) / (Real.pi * μ * (1 - Real.exp (-Real.pi * μ * Real.exp 1)) *
            Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
          Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ)) := by
    have hbase := Approximation.norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x
    have hcoeff := disc_const_mono hL hμ hd0 hd (α := α) (β := β)
      (mul_pos (mul_pos Real.pi_pos hμ) (Real.exp_pos 1)) hdisc_arg
    rw [show -(Real.pi * μ * Real.exp 1) = -Real.pi * μ * Real.exp 1 by ring,
      show -(2 * Real.pi * d / h) = -2 * Real.pi * d / h by ring] at hcoeff
    rw [hexp_h_eq] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  have hMh_ge : Real.log (2 * d * n / α) ≤ (stdLeftTrunc α β d n : ℝ) * h := by
    rw [← Int.cast_natCast (stdLeftTrunc α β d n), stdLeftTrunc_intCast hα hβ hd0 hn]
    split_ifs with hle
    · rw [Int.cast_natCast]
      have hhα : h = Real.log (2 * d * n / α) / n := by
        simpa [μ, min_eq_left hle] using hh_eq
      have hnh : (n : ℝ) * h = Real.log (2 * d * n / α) := by
        rw [hhα, mul_div_cancel₀ _ hn_pos.ne']
      exact hnh.ge
    · have hfloor := Int.floor_le ((1 / h) * Real.log (α / β))
      have hsub : (n : ℝ) - (1 / h) * Real.log (α / β) ≤
          ((n : ℤ) - ⌊(1 / h) * Real.log (α / β)⌋ : ℤ) := by
        push_cast
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsub hh.le
      have hlt : β < α := lt_of_not_ge hle
      have hhβ : h = Real.log (2 * d * n / β) / n := by
        simpa [μ, min_eq_right hlt.le] using hh_eq
      have heq : ((n : ℝ) - (1 / h) * Real.log (α / β)) * h = Real.log (2 * d * n / α) := by
        have hnh : (n : ℝ) * h = Real.log (2 * d * n / β) := by
          rw [hhβ, mul_div_cancel₀ _ hn_pos.ne']
        rw [sub_mul, hnh, show (1 / h) * Real.log (α / β) * h = Real.log (α / β) by
            field_simp [hh.ne'],
          ← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp [hα.ne', hβ.ne']
      exact heq ▸ hmul
  have hNh_ge : Real.log (2 * d * n / β) ≤ (stdRightTrunc α β d n : ℝ) * h := by
    rw [← Int.cast_natCast (stdRightTrunc α β d n), stdRightTrunc_intCast hα hβ hd0 hn]
    split_ifs with hle
    · have hfloor := Int.floor_le ((1 / h) * Real.log (β / α))
      have hsub : (n : ℝ) - (1 / h) * Real.log (β / α) ≤
          ((n : ℤ) - ⌊(1 / h) * Real.log (β / α)⌋ : ℤ) := by
        push_cast
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsub hh.le
      have hhα : h = Real.log (2 * d * n / α) / n := by
        simpa [μ, min_eq_left hle] using hh_eq
      have heq : ((n : ℝ) - (1 / h) * Real.log (β / α)) * h = Real.log (2 * d * n / β) := by
        have hnh : (n : ℝ) * h = Real.log (2 * d * n / α) := by
          rw [hhα, mul_div_cancel₀ _ hn_pos.ne']
        rw [sub_mul, hnh, show (1 / h) * Real.log (β / α) * h = Real.log (β / α) by
            field_simp [hh.ne'],
          ← Real.log_div (by positivity) (by positivity)]
        congr 1
        field_simp [hα.ne', hβ.ne']
      exact heq ▸ hmul
    · have hlt : β < α := lt_of_not_ge hle
      rw [Int.cast_natCast]
      have hhβ : h = Real.log (2 * d * n / β) / n := by
        simpa [μ, min_eq_right hlt.le] using hh_eq
      have hnh : (n : ℝ) * h = Real.log (2 * d * n / β) := by
        rw [hhβ, mul_div_cancel₀ _ hn_pos.ne']
      exact hnh.ge
  have hneg_le := (tsum_norm_negTail_le hF hR hα hβ hh (stdLeftTrunc α β d n)).trans
    (std_single_tail_le hR hα (le_max_left α β) hd0 hh hn_pos hh_eq hlogμ_ge hMh_ge hlogα_ge)
  have hpos_le := (tsum_norm_posTail_le hF hR hα hβ hh (stdRightTrunc α β d n)).trans
    (std_single_tail_le hR hβ (le_max_right α β) hd0 hh hn_pos hh_eq hlogμ_ge hNh_ge hlogβ_ge)
  have hsum_le := (norm_sub_deSincTrunc_le_add_tails hF hR hα hβ hh
    (stdLeftTrunc α β d n) (stdRightTrunc α β d n) x).trans
    (add_le_add hdisc_le (add_le_add hneg_le hpos_le))
  refine hsum_le.trans_eq ?_
  rw [existConst_def]
  change _ = (2 / (Real.pi * d)) *
      ((2 * L) / (Real.pi * μ * (1 - Real.exp (-Real.pi * μ * Real.exp 1)) *
          Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
        R * Real.exp (Real.pi * ν / 2)) *
      Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ))
  ring

/-- Uniform supremum standard DE-Sinc error bound. -/
theorem sSup_norm_sub_deSincTrunc_std_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hn : max α β * Real.exp 1 / (2 * d) ≤ n) :
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) -
          deSincTrunc F (stdMeshSize (min α β) d n)
            (stdLeftTrunc α β d n) (stdRightTrunc α β d n) x‖) ≤
      existConst L R α β d * Real.exp (-Real.pi * d * n / Real.log (2 * d * n / min α β)) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_sub_deSincTrunc_std_le hL hR hα hβ hd0 hd hF hn x)

/-! ### 4. First Improved DE-Sinc Error Bound (`thm:new1`) -/

/-- Exact relation $n = \max\{M, N\}$ for the first improved truncation numbers
`improvedLeftTrunc1` and `improvedRightTrunc1` when $\alpha, \beta, d > 0$ and $n > 0$. -/
theorem max_improvedTrunc1_eq {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : 0 < n) :
    max (improvedLeftTrunc1 α β d n) (improvedRightTrunc1 α β d n) = n := by
  have hμ : 0 < min α β := lt_min hα hβ
  have hh : 0 < improvedMeshSize1 (min α β) d n := improvedMeshSize1_pos hμ hd hn
  have hceil_le : ∀ {μ γ : ℝ}, 0 < μ → 0 < γ → μ ≤ γ → 0 < improvedMeshSize1 μ d n →
      Nat.ceil ((1 / improvedMeshSize1 μ d n) *
        Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ))) ≤ n := by
    intro μ γ hμ_pos hγ hμγ hhμ
    rw [Nat.ceil_le]
    have hdn_nn : 0 ≤ d * n / μ := div_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _)) hμ_pos.le
    have hratio_le : (μ / γ) * Real.arsinhRatio (d * n / μ) ≤ Real.arsinhRatio (d * n / μ) :=
      mul_le_of_le_one_left (Real.arsinhRatio_pos_of_nonneg hdn_nn).le ((div_le_one hγ).mpr hμγ)
    have hars_le : Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ)) ≤
        (n : ℝ) * improvedMeshSize1 μ d n := by
      have heq : (n : ℝ) * improvedMeshSize1 μ d n =
          Real.arsinh (Real.arsinhRatio (d * n / μ)) := by
        rw [improvedMeshSize1_def, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
      rw [heq]
      exact Real.arsinh_le_arsinh.mpr hratio_le
    rw [one_div, inv_mul_le_iff₀ hhμ]
    linarith
  rw [improvedLeftTrunc1_def, improvedRightTrunc1_def]
  split_ifs with hle
  · rw [min_eq_left hle] at hh ⊢
    exact max_eq_left (hceil_le hα hβ hle hh)
  · have hlt : β < α := lt_of_not_ge hle
    rw [min_eq_right hlt.le] at hh ⊢
    exact max_eq_right (hceil_le hβ hα hlt.le hh)

/-- Pointwise first improved DE-Sinc error bound. -/
theorem norm_sub_deSincTrunc_improved1_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) (x : ℝ) :
    ‖F (x : ℂ) -
        deSincTrunc F (improvedMeshSize1 (min α β) d n)
          (improvedLeftTrunc1 α β d n) (improvedRightTrunc1 α β d n) x‖ ≤
      improvedConst1 L R α β d * Real.exp (-Real.pi * d * n / Real.arsinh (d * n / min α β)) := by
  set μ : ℝ := min α β
  set h : ℝ := improvedMeshSize1 μ d n
  have hμ : 0 < μ := lt_min hα hβ
  have hh : 0 < h := improvedMeshSize1_pos hμ hd0 hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * n / μ := div_pos (mul_pos hd0 hn_pos) hμ
  have hdμ_pos : 0 < d / μ := div_pos hd0 hμ
  have h1n : d / μ ≤ d * n / μ := by
    rw [div_le_div_iff_of_pos_right hμ]
    exact le_mul_of_one_le_right hd0.le (by exact_mod_cast hn)
  have hp_mono : Real.iterArsinhRatio (d / μ) ≤ Real.iterArsinhRatio (d * n / μ) :=
    Real.monotoneOn_iterArsinhRatio_Ici hdμ_pos.le (hdμ_pos.le.trans h1n) h1n
  have hr_mono : Real.iterArsinhRatioSub (d / μ) ≤ Real.iterArsinhRatioSub (d * n / μ) :=
    Real.monotoneOn_iterArsinhRatioSub_Ici hdμ_pos.le (hdμ_pos.le.trans h1n) h1n
  have hp_pos : 0 < Real.iterArsinhRatio (d / μ) := Real.iterArsinhRatio_pos hdμ_pos
  have hdh_eq : Real.pi * d / h = Real.pi * μ * Real.iterArsinhRatio (d * n / μ) := by
    rw [show h = Real.arsinh (Real.arsinhRatio (d * n / μ)) / n from improvedMeshSize1_def μ d n,
      Real.iterArsinhRatio_of_ne_zero hdn_pos.ne']
    have hars_ne : Real.arsinh (Real.arsinhRatio (d * n / μ)) ≠ 0 :=
      (Real.arsinh_pos_iff.mpr (Real.arsinhRatio_pos_of_nonneg hdn_pos.le)).ne'
    field_simp [hμ.ne', hn_pos.ne', hars_ne]
  have hq_exp_eq : -Real.pi * μ * Real.arsinhRatio (d * n / μ) =
      -Real.pi * d * n / Real.arsinh (d * n / μ) := by
    rw [Real.arsinhRatio_of_ne_zero hdn_pos.ne']
    have hars_ne : Real.arsinh (d * n / μ) ≠ 0 := (Real.arsinh_pos_iff.mpr hdn_pos).ne'
    field_simp [hμ.ne', hars_ne]
  have hdisc_le :
      ‖F (x : ℂ) - Approximation.deSincInf F h x‖ ≤
        (2 / (Real.pi * d)) *
            ((2 * L * Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d / μ))) /
              (Real.pi * μ *
                (1 - Real.exp (-2 * Real.pi * μ * Real.iterArsinhRatio (d / μ))) *
                Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
          Real.exp (-Real.pi * d * n / Real.arsinh (d * n / μ)) := by
    have hbase := Approximation.norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x
    have h2p_le : 2 * Real.pi * (μ * Real.iterArsinhRatio (d / μ)) ≤ 2 * Real.pi * d / h := by
      have hm := mul_le_mul_of_nonneg_left hp_mono (mul_pos (mul_pos two_pos Real.pi_pos) hμ).le
      calc 2 * Real.pi * (μ * Real.iterArsinhRatio (d / μ))
          = 2 * Real.pi * μ * Real.iterArsinhRatio (d / μ) := by ring
        _ ≤ 2 * Real.pi * μ * Real.iterArsinhRatio (d * n / μ) := hm
        _ = 2 * (Real.pi * μ * Real.iterArsinhRatio (d * n / μ)) := by ring
        _ = 2 * (Real.pi * d / h) := by rw [← hdh_eq]
        _ = 2 * Real.pi * d / h := by ring
    have hcoeff := disc_const_mono hL hμ hd0 hd (α := α) (β := β)
      (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hμ hp_pos)) h2p_le
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hdh_eq,
      show -(Real.pi * μ * Real.iterArsinhRatio (d * n / μ)) =
        -Real.pi * μ * Real.iterArsinhRatioSub (d * n / μ) +
          -Real.pi * μ * Real.arsinhRatio (d * n / μ) by
        rw [Real.iterArsinhRatioSub_def]; ring,
      Real.exp_add, hq_exp_eq] at hbase
    have hexp_r : Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d * n / μ)) ≤
        Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d / μ)) := by
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hr_mono (mul_pos Real.pi_pos hμ).le
      linarith
    have hterm_le :
        (4 * L / (Real.pi ^ 2 * d * μ * (1 - Real.exp (-2 * Real.pi * d / h)) *
            Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
          Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d * n / μ)) ≤
          (2 / (Real.pi * d)) *
            ((2 * L * Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d / μ))) /
              (Real.pi * μ *
                (1 - Real.exp (-2 * Real.pi * μ * Real.iterArsinhRatio (d / μ))) *
                Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) := by
      rw [show -(2 * Real.pi * (μ * Real.iterArsinhRatio (d / μ))) =
          -2 * Real.pi * μ * Real.iterArsinhRatio (d / μ) by ring,
        show -(2 * Real.pi * d / h) = -2 * Real.pi * d / h by ring] at hcoeff
      have hsub_pos :
          0 < 1 - Real.exp (-2 * Real.pi * μ * Real.iterArsinhRatio (d / μ)) := by
        rw [show -2 * Real.pi * μ * Real.iterArsinhRatio (d / μ) =
          -(2 * Real.pi * μ * Real.iterArsinhRatio (d / μ)) by ring]
        exact one_sub_exp_neg_pos (by positivity)
      have hcd_pos := cos_pi_div_two_mul_sin_pos_of_Ioo hd0 hd
      have hcos_pos := cos_d_pos_of_Ioo hd0 hd
      have hm := mul_le_mul hcoeff hexp_r (Real.exp_pos _).le (by positivity)
      refine hm.trans_eq ?_
      ring
    rw [← mul_assoc] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hterm_le (Real.exp_pos _).le)
  have htail_le :
      (∑' j : ℕ, ‖F (((-((improvedLeftTrunc1 α β d n : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
          (∑' j : ℕ, ‖F ((((improvedRightTrunc1 α β d n : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) ≤
        (2 / (Real.pi * d)) * ((Real.pi / 2) * R) *
          Real.exp (-Real.pi * d * n / Real.arsinh (d * n / μ)) := by
    rw [improvedLeftTrunc1_eq_genLeftTrunc hα hβ hd0 hn,
      improvedRightTrunc1_eq_genRightTrunc hα hβ hd0 hn]
    set Q : ℝ := Real.arsinhRatio (d * n / μ)
    have hQ : 0 < Q := Real.arsinhRatio_pos_of_nonneg hdn_pos.le
    have hbase := norm_truncTail_le_of_arsinh_ceil hR hα hβ hF hh hQ
    have hdiv_le : Real.arsinh (d * n / μ) / Real.arsinh Q ≤ Real.pi / 2 :=
      Real.div_arsinh_arsinhRatio_le_pi_div_two hdn_pos
    have hinv_eq : 1 / (μ * h) = (Q / d) * (Real.arsinh (d * n / μ) / Real.arsinh Q) := by
      rw [show h = Real.arsinh Q / n from improvedMeshSize1_def μ d n,
        show Q = (d * n / μ) / Real.arsinh (d * n / μ) from
          Real.arsinhRatio_of_ne_zero hdn_pos.ne']
      have harsQ_ne : Real.arsinh Q ≠ 0 := (Real.arsinh_pos_iff.mpr hQ).ne'
      have harsy_ne : Real.arsinh (d * n / μ) ≠ 0 := (Real.arsinh_pos_iff.mpr hdn_pos).ne'
      field_simp [hμ.ne', hn_pos.ne', hd0.ne', harsQ_ne, harsy_ne]
    have hsqrt_le : Q / Real.sqrt (1 + Q ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hcoeff_le :
        2 * R / (Real.pi * μ * h * Real.sqrt (1 + Q ^ 2)) ≤
          (2 / (Real.pi * d)) * ((Real.pi / 2) * R) := by
      have heq : 2 * R / (Real.pi * μ * h * Real.sqrt (1 + Q ^ 2)) =
          (2 * R / Real.pi) * (1 / (μ * h)) * (1 / Real.sqrt (1 + Q ^ 2)) := by ring
      rw [heq, hinv_eq,
        show (2 * R / Real.pi) * ((Q / d) * (Real.arsinh (d * n / μ) / Real.arsinh Q)) *
            (1 / Real.sqrt (1 + Q ^ 2)) =
          (2 * R / (Real.pi * d)) * (Real.arsinh (d * n / μ) / Real.arsinh Q) *
            (Q / Real.sqrt (1 + Q ^ 2)) by ring]
      calc (2 * R / (Real.pi * d)) * (Real.arsinh (d * n / μ) / Real.arsinh Q) *
            (Q / Real.sqrt (1 + Q ^ 2))
          ≤ (2 * R / (Real.pi * d)) * (Real.pi / 2) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by positivity)) hsqrt_le (by positivity)
              (by positivity)
        _ = (2 / (Real.pi * d)) * ((Real.pi / 2) * R) := by ring
    rw [hq_exp_eq] at hbase
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le)
  have hsum_le := (norm_sub_deSincTrunc_le_add_tails hF hR hα hβ hh
    (improvedLeftTrunc1 α β d n) (improvedRightTrunc1 α β d n) x).trans
    (add_le_add hdisc_le htail_le)
  refine hsum_le.trans_eq ?_
  rw [improvedConst1_def]
  change _ = (2 / (Real.pi * d)) *
      ((2 * L * Real.exp (-Real.pi * μ * Real.iterArsinhRatioSub (d / μ))) /
          (Real.pi * μ *
            (1 - Real.exp (-2 * Real.pi * μ * Real.iterArsinhRatio (d / μ))) *
            Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
        (Real.pi / 2) * R) *
      Real.exp (-Real.pi * d * n / Real.arsinh (d * n / μ))
  ring

/-- Uniform supremum first improved DE-Sinc error bound. -/
theorem sSup_norm_sub_deSincTrunc_improved1_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) -
          deSincTrunc F (improvedMeshSize1 (min α β) d n)
            (improvedLeftTrunc1 α β d n) (improvedRightTrunc1 α β d n) x‖) ≤
      improvedConst1 L R α β d * Real.exp (-Real.pi * d * n / Real.arsinh (d * n / min α β)) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_sub_deSincTrunc_improved1_le hL hR hα hβ hd0 hd hF hn x)

private lemma exp_sub_rate_id {μ d n : ℝ} (hμ : μ ≠ 0)
    (hars : Real.arsinh (d * n / μ) ≠ 0) (hlog : Real.log (2 * (d * n / μ)) ≠ 0) :
    -Real.pi * d * n / Real.arsinh (d * n / μ) -
        -Real.pi * d * n / Real.log (2 * (d * n / μ)) =
      Real.pi * μ * (d * n / μ) *
        (Real.arsinh (d * n / μ) - Real.log (2 * (d * n / μ))) /
        (Real.arsinh (d * n / μ) * Real.log (2 * (d * n / μ))) := by
  rw [div_sub_div _ _ hars hlog]
  congr 1
  field_simp [hμ]
  ring

/-- Exponent ratio equivalence between the improved convergence rate and the standard rate:
$(\pi d n / \mathrm{arsinh}(d n / \mu)) / (\pi d n / \log(2 d n / \mu)) \to 1$ as $n \to \infty$
(Section 2 remark following `\label{thm:new1}`). -/
theorem tendsto_div_arsinh_div_log_one {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
        (Real.pi * d * n / Real.arsinh (d * n / μ)) /
          (Real.pi * d * n / Real.log (2 * d * n / μ)))
      atTop (𝓝 1) := by
  have hy : Tendsto (fun n : ℕ ↦ d * n / μ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).atTop_div_const hμ
  have hdiv : Tendsto (fun n : ℕ ↦ Real.arsinh (d * n / μ) / Real.log (2 * (d * n / μ)))
      atTop (𝓝 1) := Real.tendsto_arsinh_div_log_two_mul.comp hy
  have hinv : Tendsto (fun n : ℕ ↦ (Real.arsinh (d * n / μ) / Real.log (2 * (d * n / μ)))⁻¹)
      atTop (𝓝 (1 : ℝ)⁻¹) := hdiv.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hy.eventually_gt_atTop 1] with n hn hdn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hars_ne : Real.arsinh (d * n / μ) ≠ 0 := (Real.arsinh_pos_iff.mpr (by positivity)).ne'
  have hlog_ne : Real.log (2 * (d * n / μ)) ≠ 0 :=
    (Real.log_pos (by linarith)).ne'
  have harg : (2 : ℝ) * d * (n : ℝ) / μ = 2 * (d * n / μ) := by ring
  rw [inv_div, harg]
  field_simp [Real.pi_ne_zero, hd.ne', hn_pos.ne', hars_ne, hlog_ne]

/-- Exponential rate asymptotic equivalence between `\label{thm:new1}` and `\label{thm:exist}`:
$\exp(-\pi d n / \mathrm{arsinh}(d n / \mu)) / \exp(-\pi d n / \log(2 d n / \mu)) \to 1$ as
$n \to \infty$. -/
theorem tendsto_exp_arsinh_div_exp_log {μ d : ℝ} (hμ : 0 < μ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦
        Real.exp (-Real.pi * d * n / Real.arsinh (d * n / μ)) /
          Real.exp (-Real.pi * d * n / Real.log (2 * d * n / μ)))
      atTop (𝓝 1) := by
  have hy : Tendsto (fun n : ℕ ↦ d * n / μ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).atTop_div_const hμ
  have hinv : Tendsto (fun n : ℕ ↦ Real.pi * μ / (4 * (d * n / μ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hy.const_mul_atTop (by norm_num))
  have hsub : Tendsto (fun n : ℕ ↦
      -Real.pi * d * n / Real.arsinh (d * n / μ) -
        -Real.pi * d * n / Real.log (2 * d * n / μ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ ↦ 0)
      (h := fun n ↦ Real.pi * μ / (4 * (d * n / μ))) tendsto_const_nhds hinv ?_ ?_
    · filter_upwards [hy.eventually_gt_atTop (Real.exp 1)] with n hn
      have hy_pos : 0 < d * n / μ := lt_trans (Real.exp_pos 1) hn
      have hlog_pos : 0 < Real.log (2 * (d * n / μ)) := by
        rw [Real.log_pos_iff (by positivity)]
        linarith [Real.add_one_lt_exp one_ne_zero]
      have hars_pos : 0 < Real.arsinh (d * n / μ) := Real.arsinh_pos_iff.mpr hy_pos
      have hdiff := Real.arsinh_sub_log_two_mul_nonneg hy_pos
      have harg : (2 : ℝ) * d * (n : ℝ) / μ = 2 * (d * n / μ) := by ring
      rw [harg, exp_sub_rate_id hμ.ne' hars_pos.ne' hlog_pos.ne']
      exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hy_pos.le) hdiff)
        (mul_pos hars_pos hlog_pos).le
    · filter_upwards [hy.eventually_gt_atTop (Real.exp 1)] with n hn
      have hy_pos : 0 < d * n / μ := lt_trans (Real.exp_pos 1) hn
      have hlog_ge : 1 ≤ Real.log (2 * (d * n / μ)) := by
        rw [Real.le_log_iff_exp_le (by positivity)]
        linarith
      have hars_ge : 1 ≤ Real.arsinh (d * n / μ) := by
        linarith [Real.arsinh_sub_log_two_mul_nonneg hy_pos]
      have hlog_pos : 0 < Real.log (2 * (d * n / μ)) := by linarith
      have hars_pos : 0 < Real.arsinh (d * n / μ) := by linarith
      have harg : (2 : ℝ) * d * (n : ℝ) / μ = 2 * (d * n / μ) := by ring
      rw [harg, exp_sub_rate_id hμ.ne' hars_pos.ne' hlog_pos.ne']
      have hprod : 1 ≤ Real.arsinh (d * n / μ) * Real.log (2 * (d * n / μ)) := by nlinarith
      calc Real.pi * μ * (d * n / μ) *
            (Real.arsinh (d * n / μ) - Real.log (2 * (d * n / μ))) /
            (Real.arsinh (d * n / μ) * Real.log (2 * (d * n / μ)))
          ≤ Real.pi * μ * (d * n / μ) * (1 / (4 * (d * n / μ) ^ 2)) / 1 := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Real.arsinh_sub_log_two_mul_le hy_pos) (by positivity))
              zero_lt_one hprod
        _ = Real.pi * μ / (4 * (d * n / μ)) := by field_simp [hy_pos.ne']
  have hexp := (Real.continuous_exp.tendsto 0).comp hsub
  rw [Real.exp_zero] at hexp
  refine hexp.congr (fun n ↦ ?_)
  simp [Real.exp_sub]

/-! ### 5. General-$q$ Error Bound (`thm:new3`), Second Improved Bound (`thm:new2`), and Linear
Corollary (`cor:new3`) -/

/-- Pointwise general-$q$ DE-Sinc error bound for any monotone function $q$
on $[0, \infty)$ with $q(d / \min\{\alpha, \beta\}) > 0$ and $n > 0$. -/
theorem norm_sub_deSincTrunc_genMeshSize_le {F : ℂ → ℂ} {L R α β d : ℝ} {q : ℝ → ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hq_pos : 0 < q (d / min α β)) (hq_mono : MonotoneOn q (Set.Ici 0)) (hn : 0 < n) (x : ℝ) :
    let h := genMeshSize q (min α β) d n
    let Q := q (d * n / min α β)
    ‖F (x : ℂ) - deSincTrunc F h (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x‖ ≤
      improvedConst2 L R α β d (q (d / min α β)) * Real.exp (-Real.pi * min α β * Q) := by
  intro h Q
  set μ : ℝ := min α β
  have hμ : 0 < μ := lt_min hα hβ
  have hdμ_pos : 0 < d / μ := div_pos hd0 hμ
  have h1n : d / μ ≤ d * n / μ := by
    rw [div_le_div_iff_of_pos_right hμ]
    exact le_mul_of_one_le_right hd0.le (by exact_mod_cast hn)
  have hq_le : q (d / μ) ≤ Q := hq_mono hdμ_pos.le (hdμ_pos.le.trans h1n) h1n
  have hQ_pos : 0 < Q := lt_of_lt_of_le hq_pos hq_le
  have hh_eq : h = d / (μ * Q) := genMeshSize_def q μ d n
  have hh : 0 < h := hh_eq ▸ div_pos hd0 (mul_pos hμ hQ_pos)
  have hdh_eq : Real.pi * d / h = Real.pi * μ * Q := by
    rw [hh_eq]
    field_simp [hμ.ne', hd0.ne', hQ_pos.ne']
  have hdisc_le :
      ‖F (x : ℂ) - Approximation.deSincInf F h x‖ ≤
        (2 / (Real.pi * d)) *
            ((2 * L) /
              (Real.pi * μ * (1 - Real.exp (-2 * Real.pi * μ * q (d / μ))) *
                Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d)) *
          Real.exp (-Real.pi * μ * Q) := by
    have hbase := Approximation.norm_sub_deSincInf_le hL hR hα hβ hd0 hd hF hh x
    have h2q_le : 2 * Real.pi * (μ * q (d / μ)) ≤ 2 * Real.pi * d / h := by
      have hm := mul_le_mul_of_nonneg_left hq_le (mul_pos (mul_pos two_pos Real.pi_pos) hμ).le
      calc 2 * Real.pi * (μ * q (d / μ))
          = 2 * Real.pi * μ * q (d / μ) := by ring
        _ ≤ 2 * Real.pi * μ * Q := hm
        _ = 2 * (Real.pi * μ * Q) := by ring
        _ = 2 * (Real.pi * d / h) := by rw [← hdh_eq]
        _ = 2 * Real.pi * d / h := by ring
    have hcoeff := disc_const_mono hL hμ hd0 hd (α := α) (β := β)
      (mul_pos (mul_pos two_pos Real.pi_pos) (mul_pos hμ hq_pos)) h2q_le
    rw [show -Real.pi * d / h = -(Real.pi * d / h) by ring, hdh_eq,
      show -(Real.pi * μ * Q) = -Real.pi * μ * Q by ring] at hbase
    rw [show -(2 * Real.pi * (μ * q (d / μ))) = -2 * Real.pi * μ * q (d / μ) by ring,
      show -(2 * Real.pi * d / h) = -2 * Real.pi * d / h by ring] at hcoeff
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  have htail_le :
      (∑' j : ℕ, ‖F (((-((genLeftTrunc α β h Q : ℤ) + 1 + j) : ℤ) * h : ℝ) : ℂ)‖) +
          (∑' j : ℕ, ‖F ((((genRightTrunc α β h Q : ℤ) + 1 + j : ℤ) * h : ℝ) : ℂ)‖) ≤
        (2 / (Real.pi * d)) * R * Real.exp (-Real.pi * μ * Q) := by
    have hbase := norm_truncTail_le_of_arsinh_ceil hR hα hβ hF hh hQ_pos
    have hinv_eq : 1 / (μ * h) = Q / d := by
      rw [hh_eq]
      field_simp [hμ.ne', hd0.ne', hQ_pos.ne']
    have hsqrt_le : Q / Real.sqrt (1 + Q ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hcoeff_le :
        2 * R / (Real.pi * μ * h * Real.sqrt (1 + Q ^ 2)) ≤ (2 / (Real.pi * d)) * R := by
      have heq : 2 * R / (Real.pi * μ * h * Real.sqrt (1 + Q ^ 2)) =
          (2 * R / Real.pi) * (1 / (μ * h)) * (1 / Real.sqrt (1 + Q ^ 2)) := by ring
      rw [heq, hinv_eq,
        show (2 * R / Real.pi) * (Q / d) * (1 / Real.sqrt (1 + Q ^ 2)) =
          ((2 / (Real.pi * d)) * R) * (Q / Real.sqrt (1 + Q ^ 2)) by ring]
      exact mul_le_of_le_one_right (by positivity) hsqrt_le
    exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_pos _).le)
  have hsum_le := (norm_sub_deSincTrunc_le_add_tails hF hR hα hβ hh
    (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x).trans
    (add_le_add hdisc_le htail_le)
  refine hsum_le.trans_eq ?_
  rw [improvedConst2_def]
  change _ = (2 / (Real.pi * d)) *
      ((2 * L) /
          (Real.pi * μ * (1 - Real.exp (-2 * Real.pi * μ * q (d / μ))) *
            Real.cos (Real.pi / 2 * Real.sin d) ^ (α + β) * Real.cos d) +
        R) *
      Real.exp (-Real.pi * μ * Q)
  ring

/-- Uniform supremum general-$q$ DE-Sinc error bound for monotone $q$ on
$[0, \infty)$. -/
theorem sSup_norm_sub_deSincTrunc_genMeshSize_le {F : ℂ → ℂ} {L R α β d : ℝ} {q : ℝ → ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hq_pos : 0 < q (d / min α β)) (hq_mono : MonotoneOn q (Set.Ici 0)) (hn : 0 < n) :
    let h := genMeshSize q (min α β) d n
    let Q := q (d * n / min α β)
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) - deSincTrunc F h (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x‖) ≤
      improvedConst2 L R α β d (q (d / min α β)) * Real.exp (-Real.pi * min α β * Q) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_sub_deSincTrunc_genMeshSize_le hL hR hα hβ hd0 hd hF hq_pos hq_mono hn x)

/-- Differential form of Theorem `\label{thm:new3}` assuming $q$ is continuous on $[0, \infty)$,
differentiable with $q'(x) \ge 0$ on $(0, \infty)$, and $q(d / \min\{\alpha, \beta\}) > 0$. -/
theorem sSup_norm_sub_deSincTrunc_genMeshSize_le_of_deriv_nonneg
    {F : ℂ → ℂ} {L R α β d : ℝ} {q : ℝ → ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d)
    (hq_pos : 0 < q (d / min α β)) (hq_cont : ContinuousOn q (Set.Ici 0))
    (hq_diff : DifferentiableOn ℝ q (Set.Ioi 0))
    (hq_deriv : ∀ x ∈ Set.Ioi 0, 0 ≤ deriv q x) (hn : 0 < n) :
    let h := genMeshSize q (min α β) d n
    let Q := q (d * n / min α β)
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) - deSincTrunc F h (genLeftTrunc α β h Q) (genRightTrunc α β h Q) x‖) ≤
      improvedConst2 L R α β d (q (d / min α β)) * Real.exp (-Real.pi * min α β * Q) :=
  sSup_norm_sub_deSincTrunc_genMeshSize_le hL hR hα hβ hd0 hd hF hq_pos
    (monotoneOn_of_deriv_nonneg (convex_Ici 0) hq_cont
      (by simpa [interior_Ici] using hq_diff) (by simpa [interior_Ici] using hq_deriv))
    hn

/-- Identification between `improvedMeshSize2` and `genMeshSize Real.arsinhRatio` for
$\mu, d > 0$ and $n > 0$. -/
theorem improvedMeshSize2_eq_genMeshSize {μ d : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hd : 0 < d) (hn : 0 < n) :
    improvedMeshSize2 μ d n = genMeshSize Real.arsinhRatio μ d n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hy_pos : 0 < d * n / μ := div_pos (mul_pos hd hn_pos) hμ
  rw [improvedMeshSize2_def, genMeshSize_def, Real.arsinhRatio_of_ne_zero hy_pos.ne']
  have hars_ne : Real.arsinh (d * n / μ) ≠ 0 := (Real.arsinh_pos_iff.mpr hy_pos).ne'
  field_simp [hμ.ne', hd.ne', hn_pos.ne', hars_ne]

/-- Pointwise second improved DE-Sinc error bound. -/
theorem norm_sub_deSincTrunc_improved2_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) (x : ℝ) :
    ‖F (x : ℂ) -
        deSincTrunc F (improvedMeshSize2 (min α β) d n)
          (improvedLeftTrunc2 α β d n) (improvedRightTrunc2 α β d n) x‖ ≤
      improvedConst2 L R α β d (Real.arsinhRatio (d / min α β)) *
        Real.exp (-Real.pi * d * n / Real.arsinh (d * n / min α β)) := by
  have hμ : 0 < min α β := lt_min hα hβ
  have hdμ_pos : 0 < d / min α β := div_pos hd0 hμ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * n / min α β := div_pos (mul_pos hd0 hn_pos) hμ
  have hbase := norm_sub_deSincTrunc_genMeshSize_le hL hR hα hβ hd0 hd hF
    (Real.arsinhRatio_pos_of_nonneg hdμ_pos.le) Real.monotoneOn_arsinhRatio_Ici hn x
  dsimp only at hbase
  rw [← improvedMeshSize2_eq_genMeshSize hμ hd0 hn, ← improvedLeftTrunc2_def,
    ← improvedRightTrunc2_def] at hbase
  refine hbase.trans_eq ?_
  rw [Real.arsinhRatio_of_ne_zero hdn_pos.ne']
  have hars_ne : Real.arsinh (d * n / min α β) ≠ 0 := (Real.arsinh_pos_iff.mpr hdn_pos).ne'
  congr 1
  congr 1
  field_simp [hμ.ne', hars_ne]

/-- Uniform supremum second improved DE-Sinc error bound. -/
theorem sSup_norm_sub_deSincTrunc_improved2_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) -
          deSincTrunc F (improvedMeshSize2 (min α β) d n)
            (improvedLeftTrunc2 α β d n) (improvedRightTrunc2 α β d n) x‖) ≤
      improvedConst2 L R α β d (Real.arsinhRatio (d / min α β)) *
        Real.exp (-Real.pi * d * n / Real.arsinh (d * n / min α β)) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_sub_deSincTrunc_improved2_le hL hR hα hβ hd0 hd hF hn x)

private lemma trunc2_le_of_sinh_one_lt {μ γ d : ℝ} {n : ℕ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hμγ : μ ≤ γ) (hd : 0 < d) (hn : 0 < n)
    (hsinh : Real.sinh 1 < d * n / μ) :
    Nat.ceil ((1 / improvedMeshSize2 μ d n) *
        Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ))) ≤ n := by
  have hh : 0 < improvedMeshSize2 μ d n := improvedMeshSize2_pos hμ hd hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_pos : 0 < d * n / μ := lt_trans (Real.sinh_pos_iff.mpr zero_lt_one) hsinh
  have hq_lt : Real.arsinhRatio (d * n / μ) < d * n / μ := Real.arsinhRatio_lt_self hsinh
  have hmul_lt : (μ / γ) * Real.arsinhRatio (d * n / μ) < d * n / μ :=
    lt_of_le_of_lt
      (mul_le_of_le_one_left (Real.arsinhRatio_pos_of_nonneg hdn_pos.le).le
        ((div_le_one hγ).mpr hμγ)) hq_lt
  have hars_lt : Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ)) <
      (n : ℝ) * improvedMeshSize2 μ d n := by
    have heq : (n : ℝ) * improvedMeshSize2 μ d n = Real.arsinh (d * n / μ) := by
      rw [improvedMeshSize2_def, mul_div_cancel₀ _ hn_pos.ne']
    rw [heq]
    exact Real.arsinh_lt_arsinh.mpr hmul_lt
  exact Nat.ceil_le.mpr
    (by rw [one_div, inv_mul_le_iff₀ hh, mul_comm (improvedMeshSize2 μ d n) (n : ℝ)]
        exact hars_lt.le)

/-- Non-strict truncation bound `improvedLeftTrunc2 α β d n ≤ n` once $d n / \min\{\alpha,\beta\} >
\sinh 1$. -/
theorem improvedLeftTrunc2_le_of_sinh_one_lt {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : 0 < n)
    (hsinh : Real.sinh 1 < d * n / min α β) :
    improvedLeftTrunc2 α β d n ≤ n := by
  rw [improvedLeftTrunc2_def, genLeftTrunc_def]
  exact trunc2_le_of_sinh_one_lt (lt_min hα hβ) hα (min_le_left α β) hd hn hsinh

/-- Non-strict truncation bound `improvedRightTrunc2 α β d n ≤ n` once
$d n / \min\{\alpha,\beta\} > \sinh 1$. -/
theorem improvedRightTrunc2_le_of_sinh_one_lt {α β d : ℝ} {n : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (hn : 0 < n)
    (hsinh : Real.sinh 1 < d * n / min α β) :
    improvedRightTrunc2 α β d n ≤ n := by
  rw [improvedRightTrunc2_def, genRightTrunc_def]
  exact trunc2_le_of_sinh_one_lt (lt_min hα hβ) hβ (min_le_right α β) hd hn hsinh

private lemma arsinh_arsinhRatio_le_sub_one {y : ℝ} (hy : Real.sinh 4 ≤ y) :
    Real.arsinh (Real.arsinhRatio y) ≤ Real.arsinh y - 1 := by
  set u : ℝ := Real.arsinh y
  have hu4 : 4 ≤ u := by
    simpa [u, Real.arsinh_sinh] using Real.arsinh_le_arsinh.mpr hy
  have hu_pos : 0 < u := by linarith
  rw [show Real.arsinh y - 1 = u - 1 from rfl, ← Real.sinh_le_sinh, Real.sinh_arsinh,
    show y = Real.sinh u from (Real.sinh_arsinh y).symm, Real.arsinhRatio_sinh hu_pos.ne']
  have hexp_u_gt : (16 : ℝ) < Real.exp u := by
    have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h16 : (16 : ℝ) < Real.exp 4 := by
      have hpow : (2 : ℝ) ^ (4 : ℕ) < (Real.exp 1) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h2 zero_le_two (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    exact h16.trans_le (Real.exp_le_exp.mpr hu4)
  have hexp_e : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : Real.exp u / (2 * u) + Real.exp 1 / (2 * Real.exp u) ≤
      Real.exp u / (2 * Real.exp 1) := by
    have hgap : (1 : ℝ) / 24 ≤ 1 / (2 * Real.exp 1) - 1 / (2 * u) := by
      have h1_6 : 1 / (2 * (3 : ℝ)) ≤ 1 / (2 * Real.exp 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h1_8 : 1 / (2 * u) ≤ 1 / (8 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hterm1 : Real.exp 1 / (2 * Real.exp u) < 3 / 32 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hterm2 : (2 : ℝ) / 3 ≤ Real.exp u * (1 / 24) := by linarith
    have hterm3 : Real.exp 1 / (2 * Real.exp u) ≤
        Real.exp u * (1 / (2 * Real.exp 1) - 1 / (2 * u)) := by
      calc Real.exp 1 / (2 * Real.exp u)
          ≤ 3 / 32 := hterm1.le
        _ ≤ 2 / 3 := by norm_num
        _ ≤ Real.exp u * (1 / 24) := hterm2
        _ ≤ Real.exp u * (1 / (2 * Real.exp 1) - 1 / (2 * u)) :=
            mul_le_mul_of_nonneg_left hgap (Real.exp_pos u).le
    linarith [show Real.exp u / (2 * Real.exp 1) - Real.exp u / (2 * u) =
      Real.exp u * (1 / (2 * Real.exp 1) - 1 / (2 * u)) by ring]
  have hsinh_eq :
      Real.sinh (u - 1) = Real.exp u / (2 * Real.exp 1) - Real.exp 1 / (2 * Real.exp u) := by
    rw [Real.sinh_eq, Real.exp_sub, neg_sub, Real.exp_sub]
    field_simp [(Real.exp_pos 1).ne', (Real.exp_pos u).ne']
  have hsinh_u_le : Real.sinh u / u ≤ Real.exp u / (2 * u) := by
    rw [Real.sinh_eq, div_div]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos (-u)).le) (by positivity)
  linarith [hsinh_eq]

/-- Eventually for all large $n$, both `improvedLeftTrunc2 α β d n` and
`improvedRightTrunc2 α β d n` are strictly smaller than $n$ (Section 2 remark $M, N < n$). -/
theorem eventually_improvedTrunc2_lt {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop,
      improvedLeftTrunc2 α β d n < n ∧ improvedRightTrunc2 α β d n < n := by
  set μ : ℝ := min α β
  have hμ : 0 < μ := lt_min hα hβ
  have hN₀ : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ n ∧ Real.sinh 4 ≤ d * n / μ ∧ (d * n / μ ≤ (n : ℝ) ^ 2 / 4) := by
    refine ⟨max 1 (max (Nat.ceil (μ * Real.sinh 4 / d)) (Nat.ceil (4 * d / μ))), fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : Nat.ceil (μ * Real.sinh 4 / d) ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : Nat.ceil (4 * d / μ) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    refine ⟨hn1, ?_, ?_⟩
    · have hle : μ * Real.sinh 4 / d ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hn2)
      rw [div_le_iff₀ hd] at hle
      exact (le_div_iff₀ hμ).mpr (by linarith)
    · have hle : 4 * d / μ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn3)
      have h4d : 4 * d ≤ (n : ℝ) * μ := (div_le_iff₀ hμ).mp hle
      rw [div_le_div_iff₀ hμ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨N₀, hN₀⟩ := hN₀
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨hn1, hsinh4, hsq⟩ := hN₀ n hn
  have hars_le_u : Real.arsinh (d * n / μ) ≤ (n : ℝ) := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    have hexp_ge : 1 + (n : ℝ) + (n : ℝ) ^ 2 / 2 ≤ Real.exp n := by
      have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) n) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using hsum
    have hexp_neg_le : Real.exp (-(n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg n))
    have hsinh_ge : (n : ℝ) ^ 2 / 4 ≤ Real.sinh n := by
      rw [Real.sinh_eq]
      linarith
    exact hsq.trans hsinh_ge
  have hstep : ∀ {γ : ℝ}, 0 < γ → μ ≤ γ →
      Nat.ceil ((1 / improvedMeshSize2 μ d n) *
        Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ))) < n := by
    intro γ hγ hμγ
    have hu_pos : 0 < Real.arsinh (d * n / μ) := Real.arsinh_pos_iff.mpr
      (lt_of_lt_of_le (Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 4)) hsinh4)
    have hq_le : Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ)) ≤
        Real.arsinh (d * n / μ) - 1 := by
      have h1 : (μ / γ) * Real.arsinhRatio (d * n / μ) ≤ Real.arsinhRatio (d * n / μ) :=
        mul_le_of_le_one_left
          (Real.arsinhRatio_pos_of_nonneg (div_nonneg (mul_nonneg hd.le (Nat.cast_nonneg _))
            hμ.le)).le ((div_le_one hγ).mpr hμγ)
      exact (Real.arsinh_le_arsinh.mpr h1).trans (arsinh_arsinhRatio_le_sub_one hsinh4)
    have hmul_le : (1 / improvedMeshSize2 μ d n) *
        Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ)) ≤ (n : ℝ) - 1 := by
      rw [improvedMeshSize2_def, one_div, inv_div]
      have h1 : (n : ℝ) / Real.arsinh (d * n / μ) *
          Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ)) ≤
          (n : ℝ) / Real.arsinh (d * n / μ) * (Real.arsinh (d * n / μ) - 1) :=
        mul_le_mul_of_nonneg_left hq_le (div_nonneg (Nat.cast_nonneg _) hu_pos.le)
      have h2 : (n : ℝ) / Real.arsinh (d * n / μ) * (Real.arsinh (d * n / μ) - 1) =
          (n : ℝ) - (n : ℝ) / Real.arsinh (d * n / μ) := by
        rw [mul_sub_left_distrib, div_mul_cancel₀ _ hu_pos.ne', mul_one]
      have h3 : 1 ≤ (n : ℝ) / Real.arsinh (d * n / μ) := (one_le_div hu_pos).mpr hars_le_u
      linarith
    have hceil_le : Nat.ceil ((1 / improvedMeshSize2 μ d n) *
        Real.arsinh ((μ / γ) * Real.arsinhRatio (d * n / μ))) ≤ n - 1 :=
      Nat.ceil_le.mpr (by rw [Nat.cast_sub hn1, Nat.cast_one]; exact hmul_le)
    omega
  rw [improvedLeftTrunc2_def, genLeftTrunc_def, improvedRightTrunc2_def, genRightTrunc_def]
  exact ⟨hstep hα (min_le_left α β), hstep hβ (min_le_right α β)⟩

/-! ### 6. Linear-$q$ Corollary (`cor:new3`) -/

/-- Pointwise linear-$q$ DE-Sinc error bound with $h = 1 / n$. -/
theorem norm_sub_deSincTrunc_cor_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) (x : ℝ) :
    ‖F (x : ℂ) -
        deSincTrunc F (corMeshSize n) (corLeftTrunc α d n) (corRightTrunc β d n) x‖ ≤
      corConst L R α β d * Real.exp (-Real.pi * d * n) := by
  have hμ : 0 < min α β := lt_min hα hβ
  have hdμ_pos : 0 < d / min α β := div_pos hd0 hμ
  have hbase := norm_sub_deSincTrunc_genMeshSize_le (q := fun x ↦ x)
    hL hR hα hβ hd0 hd hF hdμ_pos (fun _ _ _ _ h ↦ h) hn x
  dsimp only at hbase
  rw [← corMeshSize_eq_genMeshSize hμ hd0 hn, ← corLeftTrunc_eq_genLeftTrunc n hα hβ,
    ← corRightTrunc_eq_genRightTrunc n hα hβ, ← corConst_eq_improvedConst2 L R d hα hβ] at hbase
  refine hbase.trans_eq ?_
  have heq : -Real.pi * min α β * (d * n / min α β) = -Real.pi * d * n := by
    field_simp [hμ.ne']
  rw [heq]

/-- Uniform supremum linear-$q$ DE-Sinc error bound with $h = 1 / n$. -/
theorem sSup_norm_sub_deSincTrunc_cor_le {F : ℂ → ℂ} {L R α β d : ℝ} {n : ℕ}
    (hL : 0 < L) (hR : 0 < R) (hα : 0 < α) (hβ : 0 < β) (hd0 : 0 < d) (hd : d < Real.pi / 2)
    (hF : Approximation.HasDEStripDecay F L R α β d) (hn : 0 < n) :
    sSup (Set.range fun x : ℝ ↦
        ‖F (x : ℂ) -
          deSincTrunc F (corMeshSize n) (corLeftTrunc α d n) (corRightTrunc β d n) x‖) ≤
      corConst L R α β d * Real.exp (-Real.pi * d * n) :=
  csSup_le (Set.range_nonempty _)
    (Set.forall_mem_range.mpr fun x ↦
      norm_sub_deSincTrunc_cor_le hL hR hα hβ hd0 hd hF hn x)

/-- Equality $M = N$ of the linear-$q$ truncation numbers when $\alpha = \beta$
(Section 4 remark following `\label{cor:new3}`). -/
theorem corLeftTrunc_eq_corRightTrunc_of_eq {α β d : ℝ} (n : ℕ) (h : α = β) :
    corLeftTrunc α d n = corRightTrunc β d n := by
  rw [h, corLeftTrunc_def, corRightTrunc_def]

private lemma ceil_mul_arsinh_isTheta {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    (fun n : ℕ ↦ (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdn_atTop : Tendsto (fun n : ℕ ↦ d * n / γ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).atTop_div_const hγ
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (|Real.log (2 * d / γ)| + 3) ?_
    filter_upwards [eventually_ge_atTop 2, hdn_atTop.eventually_ge_atTop 1,
      hlog_atTop.eventually_gt_atTop 1] with n hn2 hdn1 hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hceil_nn : 0 ≤ (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ) :=
      Nat.cast_nonneg _
    have hars_le : Real.arsinh (d * n / γ) ≤ Real.log (2 * d / γ) + Real.log n + 1 := by
      have h1 := Real.arsinh_sub_log_two_mul_le (lt_of_lt_of_le zero_lt_one hdn1)
      have hinv : 1 / (4 * (d * n / γ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      have hlog_eq : Real.log (2 * (d * n / γ)) = Real.log (2 * d / γ) + Real.log n := by
        rw [show 2 * (d * n / γ) = (2 * d / γ) * (n : ℝ) by ring,
          Real.log_mul (by positivity) hn_pos.ne']
      linarith
    have hmul_nn : 0 ≤ (n : ℝ) * Real.arsinh (d * n / γ) :=
      mul_nonneg hn_pos.le (Real.arsinh_nonneg_iff.mpr (by positivity))
    have hceil_lt : (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ) <
        (n : ℝ) * Real.arsinh (d * n / γ) + 1 := Nat.ceil_lt_add_one hmul_nn
    have hnlog_pos : 0 < (n : ℝ) * Real.log n := mul_pos hn_pos (by linarith)
    have hle_abs : Real.log (2 * d / γ) ≤ |Real.log (2 * d / γ)| := le_abs_self _
    have hn1_le : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have h1_le : (1 : ℝ) ≤ (n : ℝ) * Real.log n := by nlinarith
    have hmul_abs : |Real.log (2 * d / γ)| ≤ |Real.log (2 * d / γ)| * Real.log n :=
      le_mul_of_one_le_right (abs_nonneg _) hlogn.le
    have hlog1 : 1 ≤ Real.log n := hlogn.le
    rw [Real.norm_of_nonneg hceil_nn, Real.norm_of_nonneg hnlog_pos.le]
    calc (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ)
        ≤ (n : ℝ) * Real.arsinh (d * n / γ) + 1 := hceil_lt.le
      _ ≤ (n : ℝ) * (|Real.log (2 * d / γ)| + Real.log n + 1) + 1 := by nlinarith
      _ ≤ (n : ℝ) * (|Real.log (2 * d / γ)| * Real.log n + Real.log n + Real.log n) +
            (n : ℝ) * Real.log n := by nlinarith
      _ = (|Real.log (2 * d / γ)| + 3) * ((n : ℝ) * Real.log n) := by ring
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2, hdn_atTop.eventually_ge_atTop 1,
      hlog_atTop.eventually_ge_atTop (2 * |Real.log (2 * d / γ)| + 2)] with n hn2 hdn1 hlogn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlogn_pos : 0 < Real.log n := by linarith [abs_nonneg (Real.log (2 * d / γ))]
    have hdn_pos : 0 < d * n / γ := by positivity
    have hlog_eq : Real.log (2 * (d * n / γ)) = Real.log (2 * d / γ) + Real.log n := by
      rw [show 2 * (d * n / γ) = (2 * d / γ) * (n : ℝ) by ring,
        Real.log_mul (by positivity) hn_pos.ne']
    have hars_ge : (1 / 2 : ℝ) * Real.log n ≤ Real.arsinh (d * n / γ) := by
      have h1 := Real.arsinh_sub_log_two_mul_nonneg hdn_pos
      have hneg : -|Real.log (2 * d / γ)| ≤ Real.log (2 * d / γ) := neg_abs_le _
      linarith
    have hceil_ge : (n : ℝ) * Real.arsinh (d * n / γ) ≤
        (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ) := Nat.le_ceil _
    rw [Real.norm_of_nonneg (mul_nonneg hn_pos.le hlogn_pos.le),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) * Real.log n
        = 2 * ((n : ℝ) * ((1 / 2 : ℝ) * Real.log n)) := by ring
      _ ≤ 2 * ((n : ℝ) * Real.arsinh (d * n / γ)) := by nlinarith
      _ ≤ 2 * (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ) := by linarith

private lemma tendsto_ceil_mul_arsinh_div_atTop {γ d : ℝ} (hγ : 0 < γ) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / γ)) : ℝ) / n)
      atTop atTop := by
  have hdn_atTop : Tendsto (fun n : ℕ ↦ d * n / γ) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).atTop_div_const hγ
  have hars_atTop : Tendsto (fun n : ℕ ↦ Real.arsinh (d * n / γ)) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdn_atTop (Real.sinh b)
    exact ⟨N, fun n hn ↦ by simpa [Real.arsinh_sinh] using Real.arsinh_le_arsinh.mpr (hN n hn)⟩
  refine tendsto_atTop_mono' atTop ?_ hars_atTop
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ hn_pos, mul_comm]
  exact Nat.le_ceil _

/-- Exact asymptotic order `corLeftTrunc α d n = Θ(n log n)` for $\alpha, d > 0$
(Section 4 remark following `\label{cor:new3}`). -/
theorem corLeftTrunc_isTheta {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (fun n : ℕ ↦ (corLeftTrunc α d n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  have heq : (fun n : ℕ ↦ (corLeftTrunc α d n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / α)) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [corLeftTrunc_eq_ceil α d hn]
  have hΘ := ceil_mul_arsinh_isTheta hα hd
  exact ⟨hΘ.1.congr' heq.symm EventuallyEq.rfl, hΘ.2.congr' EventuallyEq.rfl heq.symm⟩

/-- Exact asymptotic order `corRightTrunc β d n = Θ(n log n)` for $\beta, d > 0$
(Section 4 remark following `\label{cor:new3}`). -/
theorem corRightTrunc_isTheta {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    (fun n : ℕ ↦ (corRightTrunc β d n : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n := by
  have heq : (fun n : ℕ ↦ (corRightTrunc β d n : ℝ)) =ᶠ[atTop]
      fun n : ℕ ↦ (Nat.ceil ((n : ℝ) * Real.arsinh (d * n / β)) : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [corRightTrunc_eq_ceil β d hn]
  have hΘ := ceil_mul_arsinh_isTheta hβ hd
  exact ⟨hΘ.1.congr' heq.symm EventuallyEq.rfl, hΘ.2.congr' EventuallyEq.rfl heq.symm⟩

/-- Big-$O$ bound $M = \mathrm{O}(n \log n)$ for `corLeftTrunc α d n`
(Section 4 remark following `\label{cor:new3}`). -/
theorem corLeftTrunc_isBigO {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    (fun n : ℕ ↦ (corLeftTrunc α d n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  (corLeftTrunc_isTheta hα hd).isBigO

/-- Big-$O$ bound $N = \mathrm{O}(n \log n)$ for `corRightTrunc β d n`
(Section 4 remark following `\label{cor:new3}`). -/
theorem corRightTrunc_isBigO {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    (fun n : ℕ ↦ (corRightTrunc β d n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log n :=
  (corRightTrunc_isTheta hβ hd).isBigO

/-- Superlinear ratio growth `(corLeftTrunc α d n : ℝ) / n → ∞` as $n \to \infty$
(Section 4 remark following `\label{cor:new3}`). -/
theorem tendsto_corLeftTrunc_div_atTop {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (corLeftTrunc α d n : ℝ) / n) atTop atTop := by
  refine (tendsto_ceil_mul_arsinh_div_atTop hα hd).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [corLeftTrunc_eq_ceil α d hn]

/-- Superlinear ratio growth `(corRightTrunc β d n : ℝ) / n → ∞` as $n \to \infty$
(Section 4 remark following `\label{cor:new3}`). -/
theorem tendsto_corRightTrunc_div_atTop {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    Tendsto (fun n : ℕ ↦ (corRightTrunc β d n : ℝ) / n) atTop atTop := by
  refine (tendsto_ceil_mul_arsinh_div_atTop hβ hd).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [corRightTrunc_eq_ceil β d hn]

/-- Eventually for all large $n$, both `corLeftTrunc α d n` and `corRightTrunc β d n` grow
strictly larger than $n$ (Section 4 remark following `\label{cor:new3}`). -/
theorem eventually_corTrunc_gt {α β d : ℝ} (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, n < corLeftTrunc α d n ∧ n < corRightTrunc β d n := by
  have h1 := (tendsto_corLeftTrunc_div_atTop hα hd).eventually_gt_atTop 1
  have h2 := (tendsto_corRightTrunc_div_atTop hβ hd).eventually_gt_atTop 1
  filter_upwards [eventually_ge_atTop 1, h1, h2] with n hn hl hr
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [one_lt_div hn_pos] at hl hr
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

end Papers.arxiv_2303_08334

end
