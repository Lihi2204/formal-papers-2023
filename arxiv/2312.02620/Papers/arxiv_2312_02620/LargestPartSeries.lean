module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.PartitionClasses
public import Papers.arxiv_2312_02620.GeneratingFunctions

import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex Logarithmic Derivative and Largest-Part Generating Series

Analytic bounds, uniform-convergence differentiation tools on the open unit disk $\lVert q \rVert
< 1$, complex logarithmic derivative of $z \mapsto 1 / (z w; q)_\infty$, and the Lambert-series
generating function for the sum of largest parts $\sigma L(n)$ supporting Section 4 of
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Analytic bounds and partition-series differentiation helpers:
  `summable_norm_card_finset_partition_mul_pow`,
  `norm_inv_qPochhammerInf_le`, `norm_inv_qPochhammer_le`,
  `norm_mul_le_half_add_one_of_mem_ball`,
  `differentiableOn_and_hasDerivAt_inv_qPochhammerInf_mul`,
  `summable_norm_partition_pow_of_norm_mul_lt_one`,
  `hasDerivAt_and_summable_tsum_partition_pow_one`.
* Complex logarithmic derivative and largest-part Lambert series:
  `hasDerivAt_inv_qPochhammerInf_mul`, `deriv_tsum_pow_div_qPochhammer_one`,
  `tsum_sigmaLargestPart_mul_pow`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 4, logarithmic
  differentiation and largest-part generating series:
  `hasDerivAt_inv_qPochhammerInf_mul`, `deriv_tsum_pow_div_qPochhammer_one`,
  `tsum_sigmaLargestPart_mul_pow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Filter Nat.Partition
open scoped BigOperators Topology

/-! ### Complex Logarithmic Derivative and Largest-Part Generating Function -/

private lemma norm_pow_lt_one_pos {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) : ‖q ^ m‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq hm.ne'

/-- Absolute summability of $\sum_{n = 0}^\infty |s(n)| q^n$ for any family of partition finsets
$s(n) \subseteq \mathcal{P}(n)$ when $\lVert q \rVert < 1$. -/
theorem summable_norm_card_finset_partition_mul_pow {q : ℂ} (hq : ‖q‖ < 1)
    (s : ∀ n : ℕ, Finset n.Partition) :
    Summable fun n : ℕ ↦ ‖((s n).card : ℂ) * q ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_card_partition_mul_pow hq)
  simp only [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ (s n))) (norm_nonneg _)

private lemma one_sub_mem_slitPlane_of_norm_lt_one {u : ℂ} (hu : ‖u‖ < 1) :
    1 - u ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have := (le_abs_self u.re).trans (Complex.abs_re_le_norm u)
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma norm_neg_log_one_sub_le {u : ℂ} {r₀ : ℝ} (hr₀_lt : r₀ < 1) (hu : ‖u‖ ≤ r₀) :
    ‖-Complex.log (1 - u)‖ ≤ (r₀ * (1 - r₀)⁻¹ / 2 + 1) * ‖u‖ := by
  have hu1 : ‖-u‖ < 1 := (norm_neg u).symm ▸ lt_of_le_of_lt hu hr₀_lt
  have hlog := Complex.norm_log_one_add_le hu1
  rw [norm_neg] at hlog
  rw [norm_neg, sub_eq_add_neg]
  have hr₀_pos : 0 < 1 - r₀ := sub_pos.mpr hr₀_lt
  have hu_pos : 0 < 1 - ‖u‖ := sub_pos.mpr (lt_of_le_of_lt hu hr₀_lt)
  have hinv : (1 - ‖u‖)⁻¹ ≤ (1 - r₀)⁻¹ := inv_anti₀ hr₀_pos (by linarith)
  have hsq : ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 ≤ r₀ * (1 - r₀)⁻¹ / 2 * ‖u‖ := by
    calc ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2
        = (‖u‖ * (1 - ‖u‖)⁻¹ / 2) * ‖u‖ := by ring
      _ ≤ (r₀ * (1 - r₀)⁻¹ / 2) * ‖u‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
          exact div_le_div_of_nonneg_right
            (mul_le_mul hu hinv (inv_nonneg.mpr hu_pos.le) (le_trans (norm_nonneg u) hu))
            (by norm_num)
  linarith

private lemma inv_qPochhammerInf_eq_exp_tsum {q u : ℂ} (hq : ‖q‖ < 1) {r₀ : ℝ} (hr₀ : r₀ < 1)
    (hu : ‖u‖ ≤ r₀) :
    1 / TauCeti.qPochhammerInf u q =
      Complex.exp (∑' k : ℕ, -Complex.log (1 - u * q ^ k)) ∧
      Summable (fun k : ℕ ↦ ‖-Complex.log (1 - u * q ^ k)‖) := by
  let C : ℝ := (r₀ * (1 - r₀)⁻¹ / 2 + 1) * r₀
  have hmaj : Summable fun k : ℕ ↦ C * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hterm_le : ∀ k : ℕ, ‖-Complex.log (1 - u * q ^ k)‖ ≤ C * ‖q‖ ^ k := fun k ↦ by
    have huk : ‖u * q ^ k‖ ≤ r₀ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hu
    calc ‖-Complex.log (1 - u * q ^ k)‖
        ≤ (r₀ * (1 - r₀)⁻¹ / 2 + 1) * ‖u * q ^ k‖ := norm_neg_log_one_sub_le hr₀ huk
      _ ≤ (r₀ * (1 - r₀)⁻¹ / 2 + 1) * (r₀ * ‖q‖ ^ k) := by
          rw [norm_mul, norm_pow]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
          have hr₀_nn : 0 ≤ r₀ := (norm_nonneg u).trans hu
          have : 0 ≤ (1 - r₀)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hr₀).le
          positivity
      _ = C * ‖q‖ ^ k := by dsimp only [C]; ring
  have hsum_norm : Summable fun k : ℕ ↦ ‖-Complex.log (1 - u * q ^ k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  have hsum := hsum_norm.of_norm
  have hpoch : ∀ N : ℕ, TauCeti.qPochhammer u q N =
      Complex.exp (-∑ k ∈ Finset.range N, -Complex.log (1 - u * q ^ k)) := fun N ↦ by
    rw [TauCeti.qPochhammer_def, ← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have huk : ‖u * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt
        ((mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hu) hr₀
    rw [neg_neg, Complex.exp_log (sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at huk; linarith)]
  have htend := ((Complex.continuous_exp.tendsto _).comp hsum.hasSum.tendsto_sum_nat.neg).congr
    fun N ↦ by rw [Function.comp_apply, ← hpoch N]
  have heq := tendsto_nhds_unique (TauCeti.tendsto_qPochhammer hq u) htend
  refine ⟨?_, hsum_norm⟩
  rw [heq, Complex.exp_neg, one_div, inv_inv]

/-- Uniform exponential upper bound on $\lVert 1 / (u; q)_\infty \rVert$ for $\lVert u \rVert \le
r_0 < 1$ and $\lVert q \rVert < 1$. -/
theorem norm_inv_qPochhammerInf_le {q : ℂ} (hq : ‖q‖ < 1) {r₀ : ℝ} (hr₀ : r₀ < 1)
    {u : ℂ} (hu : ‖u‖ ≤ r₀) :
    ‖1 / TauCeti.qPochhammerInf u q‖ ≤
      Real.exp (((r₀ * (1 - r₀)⁻¹ / 2 + 1) * r₀) / (1 - ‖q‖)) := by
  obtain ⟨hexp, hsn⟩ := inv_qPochhammerInf_eq_exp_tsum hq hr₀ hu
  rw [hexp, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hsn).trans ?_))
  let C : ℝ := (r₀ * (1 - r₀)⁻¹ / 2 + 1) * r₀
  have hmaj : Summable fun k : ℕ ↦ C * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hle : ∀ k : ℕ, ‖-Complex.log (1 - u * q ^ k)‖ ≤ C * ‖q‖ ^ k := fun k ↦ by
    have huk : ‖u * q ^ k‖ ≤ r₀ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hu
    calc ‖-Complex.log (1 - u * q ^ k)‖
        ≤ (r₀ * (1 - r₀)⁻¹ / 2 + 1) * ‖u * q ^ k‖ := norm_neg_log_one_sub_le hr₀ huk
      _ ≤ C * ‖q‖ ^ k := by
          dsimp only [C]; rw [norm_mul, norm_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (by positivity)) ?_
          have hr₀_nn : 0 ≤ r₀ := (norm_nonneg u).trans hu
          have : 0 ≤ (1 - r₀)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hr₀).le
          positivity
  calc (∑' k : ℕ, ‖-Complex.log (1 - u * q ^ k)‖)
      ≤ ∑' k : ℕ, C * ‖q‖ ^ k := hsn.tsum_le_tsum hle hmaj
    _ = C / (1 - ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]

/-- Uniform exponential upper bound on $\lVert 1 / (q; q)_n \rVert$ for $\lVert q \rVert < 1$ and
$n \in \mathbb{N}$. -/
theorem norm_inv_qPochhammer_le {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    ‖1 / TauCeti.qPochhammer q q n‖ ≤
      Real.exp (((‖q‖ * (1 - ‖q‖)⁻¹ / 2 + 1) * ‖q‖) / (1 - ‖q‖)) := by
  let C : ℝ := (‖q‖ * (1 - ‖q‖)⁻¹ / 2 + 1) * ‖q‖
  have hpoch : 1 / TauCeti.qPochhammer q q n =
      Complex.exp (∑ k ∈ Finset.range n, -Complex.log (1 - q * q ^ k)) := by
    have hp : TauCeti.qPochhammer q q n =
        Complex.exp (∑ k ∈ Finset.range n, Complex.log (1 - q * q ^ k)) := by
      rw [TauCeti.qPochhammer_def, Complex.exp_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hqk : ‖q * q ^ k‖ < 1 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_of_le_one_right (norm_nonneg q)
          (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hq
      exact (Complex.exp_log
        (sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hqk; linarith)).symm
    rw [hp, one_div, ← Complex.exp_neg, ← Finset.sum_neg_distrib]
  rw [hpoch, Complex.norm_exp]
  refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_))
  have hmaj : Summable fun k : ℕ ↦ C * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hle : ∀ k : ℕ, ‖-Complex.log (1 - q * q ^ k)‖ ≤ C * ‖q‖ ^ k := fun k ↦ by
    have hqk : ‖q * q ^ k‖ ≤ ‖q‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
    calc ‖-Complex.log (1 - q * q ^ k)‖
        ≤ (‖q‖ * (1 - ‖q‖)⁻¹ / 2 + 1) * ‖q * q ^ k‖ := norm_neg_log_one_sub_le hq hqk
      _ = C * ‖q‖ ^ k := by dsimp only [C]; rw [norm_mul, norm_pow]; ring
  calc (∑ k ∈ Finset.range n, ‖-Complex.log (1 - q * q ^ k)‖)
      ≤ ∑ k ∈ Finset.range n, C * ‖q‖ ^ k := Finset.sum_le_sum fun k _ ↦ hle k
    _ ≤ ∑' k : ℕ, C * ‖q‖ ^ k :=
        hmaj.sum_le_tsum (Finset.range n) fun k _ ↦ by
          dsimp only [C]
          have : 0 ≤ (1 - ‖q‖)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hq).le
          positivity
    _ = C / (1 - ‖q‖) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq, div_eq_mul_inv]

/-- Norm bound $\lVert z w \rVert \le (1 + \lVert w \rVert) / 2$ for $z \in B(1, (1 - \lVert w
\rVert) / 2)$ and $\lVert w \rVert < 1$. -/
theorem norm_mul_le_half_add_one_of_mem_ball {w z : ℂ} (hw : ‖w‖ < 1)
    (hz : z ∈ Metric.ball (1 : ℂ) ((1 - ‖w‖) / 2)) :
    ‖z * w‖ ≤ (1 + ‖w‖) / 2 := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hzn : ‖z‖ ≤ 1 + (1 - ‖w‖) / 2 := by
    have := norm_sub_norm_le z 1; rw [norm_one] at this; linarith
  rw [norm_mul]
  calc ‖z‖ * ‖w‖ ≤ (1 + (1 - ‖w‖) / 2) * ‖w‖ :=
        mul_le_mul_of_nonneg_right hzn (norm_nonneg w)
    _ = ‖w‖ + ‖w‖ * ((1 - ‖w‖) / 2) := by ring
    _ ≤ ‖w‖ + 1 * ((1 - ‖w‖) / 2) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hw.le (by linarith)) _
    _ = (1 + ‖w‖) / 2 := by ring

/-- Analyticity of $z \mapsto 1 / (z w; q)_\infty$ on $B(1, (1 - \lVert w \rVert) / 2)$ together
with its complex derivative at $z = 1$ for $\lVert q \rVert < 1$ and $\lVert w \rVert < 1$. -/
theorem differentiableOn_and_hasDerivAt_inv_qPochhammerInf_mul {q w : ℂ}
    (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * w) q)
      (Metric.ball (1 : ℂ) ((1 - ‖w‖) / 2)) ∧
    HasDerivAt (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * w) q)
      ((1 / TauCeti.qPochhammerInf w q) * ∑' k : ℕ, (w * q ^ k) / (1 - w * q ^ k)) 1 := by
  let δ : ℝ := (1 - ‖w‖) / 2
  let r₀ : ℝ := (1 + ‖w‖) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hr₀ : r₀ < 1 := by dsimp only [r₀]; linarith
  let U := Metric.ball (1 : ℂ) δ
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self hδ
  let F : ℕ → ℂ → ℂ := fun k z ↦ -Complex.log (1 - z * w * q ^ k)
  let C : ℝ := (r₀ * (1 - r₀)⁻¹ / 2 + 1) * r₀
  have hu_sum : Summable fun k : ℕ ↦ C * ‖q‖ ^ k :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hF_hd : ∀ (k : ℕ), ∀ z ∈ U,
      HasDerivAt (F k) ((w * q ^ k) / (1 - z * w * q ^ k)) z := fun k z hz ↦ by
    have hzw : ‖z * w‖ ≤ r₀ := norm_mul_le_half_add_one_of_mem_ball hw hz
    have hlt1 : ‖z * w * q ^ k‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt
        ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hzw)
        hr₀
    have hin : HasDerivAt (fun z : ℂ ↦ 1 - z * w * q ^ k) (-(w * q ^ k)) z := by
      have h0 := (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).mul_const (w * q ^ k))
      rw [one_mul, zero_sub] at h0
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp [id]; ring)
    have hclog := (hin.clog (one_sub_mem_slitPlane_of_norm_lt_one hlt1)).neg
    rw [neg_div, neg_neg] at hclog
    exact hclog.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp [F])
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) U := fun k z hz ↦
    (hF_hd k z hz).differentiableAt.differentiableWithinAt
  have hF_le : ∀ (k : ℕ) (z : ℂ), z ∈ U → ‖F k z‖ ≤ C * ‖q‖ ^ k := fun k z hz ↦ by
    have hzw : ‖z * w‖ ≤ r₀ := norm_mul_le_half_add_one_of_mem_ball hw hz
    have hzwk : ‖z * w * q ^ k‖ ≤ r₀ := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)).trans hzw
    calc ‖F k z‖ ≤ (r₀ * (1 - r₀)⁻¹ / 2 + 1) * ‖z * w * q ^ k‖ :=
          norm_neg_log_one_sub_le hr₀ hzwk
      _ ≤ C * ‖q‖ ^ k := by
          dsimp only [C]; rw [norm_mul, norm_pow, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzw (by positivity)) ?_
          have hr₀_nn : 0 ≤ r₀ := (norm_nonneg (z * w)).trans hzw
          have : 0 ≤ (1 - r₀)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hr₀).le
          positivity
  have hG_diffOn : DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, F k z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le
  have hdiffOn_inv : DifferentiableOn ℂ (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * w) q) U :=
    (Complex.differentiable_exp.comp_differentiableOn hG_diffOn).congr fun z hz ↦
      (inv_qPochhammerInf_eq_exp_tsum hq hr₀ (norm_mul_le_half_add_one_of_mem_ball hw hz)).1
  have hG_diff : DifferentiableAt ℂ (fun z ↦ ∑' k : ℕ, F k z) 1 :=
    hG_diffOn.differentiableAt (Metric.isOpen_ball.mem_nhds h1U)
  have hG_sum := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le h1U
  have hG_hd : HasDerivAt (fun z ↦ ∑' k : ℕ, F k z)
      (∑' k : ℕ, (w * q ^ k) / (1 - w * q ^ k)) 1 := by
    have heq_d : deriv (fun z ↦ ∑' k : ℕ, F k z) 1 =
        ∑' k : ℕ, (w * q ^ k) / (1 - w * q ^ k) := by
      rw [← hG_sum.tsum_eq]
      exact tsum_congr fun k ↦ by simpa only [one_mul] using (hF_hd k 1 h1U).deriv
    exact heq_d ▸ hG_diff.hasDerivAt
  have hexp_hd := hG_hd.cexp
  have hexp_1 : Complex.exp (∑' k : ℕ, F k 1) = 1 / TauCeti.qPochhammerInf w q := by
    simpa only [F, one_mul] using
      (inv_qPochhammerInf_eq_exp_tsum hq hr₀ (norm_mul_le_half_add_one_of_mem_ball hw h1U)).1.symm
  rw [hexp_1] at hexp_hd
  refine ⟨hdiffOn_inv, hexp_hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds h1U] with z hz
  exact (inv_qPochhammerInf_eq_exp_tsum hq hr₀ (norm_mul_le_half_add_one_of_mem_ball hw hz)).1

/-- Complex logarithmic derivative of $z \mapsto 1 / (z w; q)_\infty$ at $z = 1$ for
$\lVert q \rVert < 1$ and $\lVert w \rVert < 1$. -/
theorem hasDerivAt_inv_qPochhammerInf_mul {q w : ℂ} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * w) q)
      ((1 / TauCeti.qPochhammerInf w q) * ∑' k : ℕ, (w * q ^ k) / (1 - w * q ^ k)) 1 :=
  (differentiableOn_and_hasDerivAt_inv_qPochhammerInf_mul hq hw).2

/-- Absolute summability of $\sum_{n = 0}^\infty \left(\sum_{p \in s(n)} z^{g(p)}\right) q^n$
when $g(p) \le n$, $\lVert q \rVert < 1$, and $\lVert z q \rVert < 1$. -/
theorem summable_norm_partition_pow_of_norm_mul_lt_one {q z : ℂ} (hq : ‖q‖ < 1)
    (hzq : ‖z * q‖ < 1) (s : ∀ n : ℕ, Finset n.Partition)
    (g : ∀ {n : ℕ}, n.Partition → ℕ) (hg : ∀ n (p : n.Partition), p ∈ s n → g p ≤ n) :
    Summable fun n : ℕ ↦ ‖(∑ p ∈ s n, z ^ g p) * q ^ n‖ := by
  let ρ : ℝ := max ‖q‖ ‖z * q‖
  have hρ_nn : 0 ≤ ρ := le_max_of_le_left (norm_nonneg q)
  have hρ_lt : ‖(ρ : ℂ)‖ < 1 := by
    rw [Complex.norm_of_nonneg hρ_nn]; exact max_lt hq hzq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_norm_card_partition_mul_pow hρ_lt)
  rw [Finset.sum_mul]
  calc ‖∑ p ∈ s n, z ^ g p * q ^ n‖
      ≤ ∑ p ∈ s n, ‖z ^ g p * q ^ n‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ s n, ρ ^ n := Finset.sum_le_sum fun p hp ↦ by
        have hgp := hg n p hp
        have hsplit : z ^ g p * q ^ n = (z * q) ^ g p * q ^ (n - g p) := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hgp]
        rw [hsplit, norm_mul, norm_pow, norm_pow]
        calc ‖z * q‖ ^ g p * ‖q‖ ^ (n - g p)
            ≤ ρ ^ g p * ρ ^ (n - g p) := mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _) (by positivity) (by positivity)
          _ = ρ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hgp]
    _ = ((s n).card : ℝ) * ρ ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ‖(Fintype.card n.Partition : ℂ) * (ρ : ℂ) ^ n‖ := by
        rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_of_nonneg hρ_nn]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (by positivity)

/-- Termwise differentiation at $z = 1$ and summability of $\sum_{n = 0}^\infty \left(\sum_{p \in
s(n)} g(p)\right) q^n$ for $\lVert q \rVert < 1$ whenever $g(p) \le n$ on $s(n)$. -/
theorem hasDerivAt_and_summable_tsum_partition_pow_one {q : ℂ} (hq : ‖q‖ < 1)
    (s : ∀ n : ℕ, Finset n.Partition) (g : ∀ {n : ℕ}, n.Partition → ℕ)
    (hg : ∀ n (p : n.Partition), p ∈ s n → g p ≤ n) :
    HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, (∑ p ∈ s n, z ^ g p) * q ^ n)
      (∑' n : ℕ, (∑ p ∈ s n, (g p : ℂ)) * q ^ n) 1 ∧
    Summable (fun n : ℕ ↦ (∑ p ∈ s n, (g p : ℂ)) * q ^ n) := by
  let δ : ℝ := (1 - ‖q‖) / 2
  let r₀ : ℝ := (1 + ‖q‖) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hr₀_nn : 0 ≤ r₀ := by dsimp only [r₀]; positivity
  have hr₀ : ‖(r₀ : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hr₀_nn]; dsimp only [r₀]; linarith
  let U := Metric.ball (1 : ℂ) δ
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self hδ
  let F : ℕ → ℂ → ℂ := fun n z ↦ (∑ p ∈ s n, z ^ g p) * q ^ n
  have hu_sum : Summable fun n : ℕ ↦ ‖(Fintype.card n.Partition : ℂ) * (r₀ : ℂ) ^ n‖ :=
    summable_norm_card_partition_mul_pow hr₀
  have hF_hd : ∀ (n : ℕ) (z : ℂ),
      HasDerivAt (F n) ((∑ p ∈ s n, (g p : ℂ) * z ^ (g p - 1)) * q ^ n) z := fun n z ↦
    ((HasDerivAt.sum fun p _ ↦ hasDerivAt_pow (g p) z).mul_const
      (q ^ n)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [F]; simp only [Finset.sum_apply])
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n z _ ↦
    (hF_hd n z).differentiableAt.differentiableWithinAt
  have hF_le : ∀ (n : ℕ) (z : ℂ), z ∈ U →
      ‖F n z‖ ≤ ‖(Fintype.card n.Partition : ℂ) * (r₀ : ℂ) ^ n‖ := fun n z hz ↦ by
    have hzq : ‖z * q‖ ≤ r₀ := norm_mul_le_half_add_one_of_mem_ball hq hz
    have hqr₀ : ‖q‖ ≤ r₀ := by dsimp only [r₀]; linarith
    dsimp only [F]; rw [Finset.sum_mul]
    calc ‖∑ p ∈ s n, z ^ g p * q ^ n‖
        ≤ ∑ p ∈ s n, ‖z ^ g p * q ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ s n, r₀ ^ n := Finset.sum_le_sum fun p hp ↦ by
          have hgp := hg n p hp
          have hsplit : z ^ g p * q ^ n = (z * q) ^ g p * q ^ (n - g p) := by
            rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hgp]
          rw [hsplit, norm_mul, norm_pow, norm_pow]
          calc ‖z * q‖ ^ g p * ‖q‖ ^ (n - g p)
              ≤ r₀ ^ g p * r₀ ^ (n - g p) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzq _)
                (pow_le_pow_left₀ (norm_nonneg _) hqr₀ _) (by positivity) (by positivity)
            _ = r₀ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hgp]
      _ ≤ ‖(Fintype.card n.Partition : ℂ) * (r₀ : ℂ) ^ n‖ := by
          rw [Finset.sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, norm_pow,
            Complex.norm_of_nonneg hr₀_nn]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _))
            (by positivity)
  have hdiff : DifferentiableAt ℂ (fun z ↦ ∑' n : ℕ, F n z) 1 :=
    (Complex.differentiableOn_tsum_of_summable_norm hu_sum hF_diff Metric.isOpen_ball
      hF_le).differentiableAt (Metric.isOpen_ball.mem_nhds h1U)
  have hd_sum := Complex.hasSum_deriv_of_summable_norm hu_sum hF_diff Metric.isOpen_ball hF_le h1U
  have hd_term : ∀ n : ℕ, deriv (F n) 1 = (∑ p ∈ s n, (g p : ℂ)) * q ^ n := fun n ↦ by
    rw [(hF_hd n 1).deriv]; simp only [one_pow, mul_one]
  have hd_eq : deriv (fun z ↦ ∑' n : ℕ, F n z) 1 =
      ∑' n : ℕ, (∑ p ∈ s n, (g p : ℂ)) * q ^ n := by
    rw [← hd_sum.tsum_eq]; exact tsum_congr hd_term
  exact ⟨hd_eq ▸ hdiff.hasDerivAt, hd_sum.summable.congr hd_term⟩

private lemma card_largestPart_eq_succ (n k : ℕ) :
    (Finset.univ.filter fun p : (n + (k + 1)).Partition ↦ p.largestPart = k + 1).card =
      (Finset.univ.filter fun p : n.Partition ↦ p.largestPart ≤ k + 1).card := by
  let S := Finset.univ.filter fun p : (n + (k + 1)).Partition ↦ p.largestPart = k + 1
  let mkErase : ∀ p ∈ S, n.Partition := fun p hp ↦
    ⟨p.parts.erase (k + 1), fun hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx), by
      have hlp : p.largestPart = k + 1 := (Finset.mem_filter.mp hp).2
      have hmem : k + 1 ∈ p.parts := by
        have h := largestPart_mem_parts (by omega) p; rwa [hlp] at h
      have hs := congrArg Multiset.sum (Multiset.cons_erase hmem)
      rw [Multiset.sum_cons, p.parts_sum] at hs; omega⟩
  refine Finset.card_bij mkErase (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hmem : (mkErase p hp).largestPart ∈ p.parts.erase (k + 1) :=
        largestPart_mem_parts hn (mkErase p hp)
      have hlp : p.largestPart = k + 1 := (Finset.mem_filter.mp hp).2
      rw [← hlp]
      exact le_largestPart_of_mem (Multiset.mem_of_mem_erase hmem)⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Nat.Partition.ext <| by
      have hlp₁ : p₁.largestPart = k + 1 := (Finset.mem_filter.mp hp₁).2
      have hm₁ : k + 1 ∈ p₁.parts := by
        have h := largestPart_mem_parts (by omega) p₁; rwa [hlp₁] at h
      have hlp₂ : p₂.largestPart = k + 1 := (Finset.mem_filter.mp hp₂).2
      have hm₂ : k + 1 ∈ p₂.parts := by
        have h := largestPart_mem_parts (by omega) p₂; rwa [hlp₂] at h
      have hp_eq := congrArg Nat.Partition.parts heq
      dsimp only [mkErase] at hp_eq
      rw [← Multiset.cons_erase hm₁, ← Multiset.cons_erase hm₂, hp_eq])
    (fun q hq ↦ ⟨⟨(k + 1) ::ₘ q.parts,
      fun hx ↦ (Multiset.mem_cons.mp hx).elim (fun h ↦ h ▸ Nat.succ_pos k) q.parts_pos,
      by rw [Multiset.sum_cons, q.parts_sum, add_comm]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (largestPart_eq_iff (Nat.succ_pos k)).mpr ⟨Multiset.mem_cons_self _ _,
          fun a ha ↦ (Multiset.mem_cons.mp ha).elim le_of_eq fun h ↦
            (le_largestPart_of_mem h).trans (Finset.mem_filter.mp hq).2⟩⟩,
      Nat.Partition.ext (Multiset.erase_cons_head (k + 1) q.parts)⟩)

private lemma hasSum_card_largestPart_eq_mul_pow {q : ℂ} (hq : ‖q‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦
      ((Finset.univ.filter fun p : n.Partition ↦ p.largestPart = k).card : ℂ) * q ^ n)
      (q ^ k / TauCeti.qPochhammer q q k) := by
  cases k with
  | zero =>
    rw [pow_zero, TauCeti.qPochhammer_zero, div_one]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [ite_eq_right hn.ne', Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun _ _ hp ↦ hn.ne' (largestPart_eq_zero_iff.mp hp)), Nat.cast_zero, zero_mul]
  | succ k =>
    have hinj : Function.Injective (fun m : ℕ ↦ m + (k + 1)) := add_left_injective (k + 1)
    have hsup : ∀ n ∉ Set.range (fun m : ℕ ↦ m + (k + 1)),
        ((Finset.univ.filter fun p : n.Partition ↦ p.largestPart = k + 1).card : ℂ) * q ^ n = 0 :=
      fun n hn ↦ by
        have hlt : n < k + 1 := by
          by_contra! hge; exact hn ⟨n - (k + 1), Nat.sub_add_cancel hge⟩
        suffices (Finset.univ.filter fun p : n.Partition ↦ p.largestPart = k + 1) = ∅ by
          rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
        refine Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ ?_
        have := largestPart_le p; omega
    rw [← hinj.hasSum_iff hsup, div_eq_mul_one_div]
    refine ((hasSum_card_largestPart_le_mul_pow hq (k + 1)).mul_left (q ^ (k + 1))).congr_fun
      fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [card_largestPart_eq_succ m k, pow_add]; ring

private lemma tsum_sum_largestPart_pow_eq {q z : ℂ} (hq : ‖q‖ < 1) (hzq : ‖z * q‖ < 1) :
    (∑' n : ℕ, (∑ p : n.Partition, z ^ p.largestPart) * q ^ n) =
      ∑' k : ℕ, z ^ k * q ^ k / TauCeti.qPochhammer q q k ∧
    (∑' k : ℕ, z ^ k * q ^ k / TauCeti.qPochhammer q q k) =
      1 / TauCeti.qPochhammerInf (z * q) q := by
  let F : ℕ × ℕ → ℂ := fun nk ↦
    ((Finset.univ.filter fun p : nk.1.Partition ↦ p.largestPart = nk.2).card : ℂ) *
      z ^ nk.2 * q ^ nk.1
  have hvanish : ∀ n k : ℕ, n < k → F (n, k) = 0 := fun n k hnk ↦ by
    dsimp only [F]
    suffices (Finset.univ.filter fun p : n.Partition ↦ p.largestPart = k) = ∅ by
      rw [this, Finset.card_empty, Nat.cast_zero, zero_mul, zero_mul]
    refine Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ ?_
    have := largestPart_le p; omega
  have hrow_eq : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), F (n, k)) =
      (∑ p : n.Partition, z ^ p.largestPart) * q ^ n := fun n ↦ by
    dsimp only [F]; simp_rw [← Finset.sum_mul]; congr 1
    have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition), p.largestPart ∈ Finset.range (n + 1) :=
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (largestPart_le p))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      nsmul_eq_mul]
  have hrow_norm : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ‖F (n, k)‖) =
      (∑ p : n.Partition, ‖z‖ ^ p.largestPart) * ‖q‖ ^ n := fun n ↦ by
    dsimp only [F]; simp_rw [norm_mul, Complex.norm_natCast, norm_pow, ← Finset.sum_mul]; congr 1
    have hmaps : ∀ p ∈ (Finset.univ : Finset n.Partition), p.largestPart ∈ Finset.range (n + 1) :=
      fun p _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (largestPart_le p))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2], Finset.sum_const,
      nsmul_eq_mul]
  have hF_norm : Summable fun nk : ℕ × ℕ ↦ ‖F nk‖ := by
    rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
    have h1 : ∀ n : ℕ, Summable fun k : ℕ ↦ ‖F (n, k)‖ := fun n ↦
      summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk ↦ by
        rw [hvanish n k (by rw [Finset.mem_range] at hk; omega), norm_zero]
    have hmaj := summable_norm_partition_pow_of_norm_mul_lt_one (q := (‖q‖ : ℂ)) (z := (‖z‖ : ℂ))
      (by rwa [Complex.norm_of_nonneg (norm_nonneg q)])
      (by rw [← Complex.ofReal_mul, Complex.norm_of_nonneg (by positivity), ← norm_mul]; exact hzq)
      (fun _ ↦ Finset.univ) (fun p ↦ p.largestPart) (fun _ p _ ↦ largestPart_le p)
    refine ⟨h1, hmaj.congr fun n ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦ by
      rw [hvanish n k (by rw [Finset.mem_range] at hk; omega), norm_zero], hrow_norm n]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    rw [Complex.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity))]
  have hF_sum := hF_norm.of_norm
  have hcol : ∀ k : ℕ, (∑' n : ℕ, F (n, k)) = z ^ k * q ^ k / TauCeti.qPochhammer q q k := by
    intro k
    have heq : (fun n : ℕ ↦ F (n, k)) = fun n : ℕ ↦ z ^ k *
        (((Finset.univ.filter fun p : n.Partition ↦ p.largestPart = k).card : ℂ) * q ^ n) :=
      funext fun n ↦ by dsimp only [F]; ring
    rw [heq, ((hasSum_card_largestPart_eq_mul_pow hq k).mul_left (z ^ k)).tsum_eq,
      mul_div_assoc]
  have hrow : ∀ n : ℕ, (∑' k : ℕ, F (n, k)) = (∑ p : n.Partition, z ^ p.largestPart) * q ^ n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) fun k hk ↦
      hvanish n k (by rw [Finset.mem_range] at hk; omega), hrow_eq n]
  refine ⟨?_, ?_⟩
  · rw [← tsum_congr hrow, ← Summable.tsum_comm' (f := fun n k ↦ F (n, k)) hF_sum
        (fun n ↦ (hF_norm.prod_factor n).of_norm)
        (fun k ↦ (hF_norm.prod_symm.prod_factor k).of_norm),
      tsum_congr hcol]
  · simpa only [mul_pow] using QCalculus.tsum_inv_qPochhammer_mul_pow hq hzq

/-- Derivative at $z = 1$ of $\sum_{k = 0}^\infty z^k q^k / (q; q)_k$ for $\lVert q \rVert < 1$. -/
theorem deriv_tsum_pow_div_qPochhammer_one {q : ℂ} (hq : ‖q‖ < 1) :
    deriv (fun z : ℂ ↦ ∑' k : ℕ, z ^ k * q ^ k / TauCeti.qPochhammer q q k) 1 =
      (1 / TauCeti.qPochhammerInf q q) * ∑' k : ℕ, q ^ (k + 1) / (1 - q ^ (k + 1)) := by
  have hball : Metric.ball (1 : ℂ) ((1 - ‖q‖) / 2) ∈ nhds (1 : ℂ) :=
    Metric.ball_mem_nhds 1 (by linarith)
  have hev : (fun z : ℂ ↦ ∑' k : ℕ, z ^ k * q ^ k / TauCeti.qPochhammer q q k) =ᶠ[nhds 1]
      (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * q) q) := by
    filter_upwards [hball] with z hz
    have hzq : ‖z * q‖ < 1 :=
      lt_of_le_of_lt (norm_mul_le_half_add_one_of_mem_ball hq hz) (by linarith)
    exact (tsum_sum_largestPart_pow_eq hq hzq).2
  rw [hev.deriv_eq, (hasDerivAt_inv_qPochhammerInf_mul hq hq).deriv]
  congr 1; exact tsum_congr fun k ↦ by rw [← pow_succ' q k]

/-- Lambert-series generating function for the sum of largest parts $\sigma L(n)$ on
$\lVert q \rVert < 1$. -/
theorem tsum_sigmaLargestPart_mul_pow {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (sigmaLargestPart n : ℂ) * q ^ n) =
      (1 / TauCeti.qPochhammerInf q q) * ∑' k : ℕ, q ^ (k + 1) / (1 - q ^ (k + 1)) := by
  have hhd := (hasDerivAt_and_summable_tsum_partition_pow_one hq (fun _ ↦ Finset.univ)
    (fun p ↦ p.largestPart) (fun _ p _ ↦ largestPart_le p)).1
  have hball : Metric.ball (1 : ℂ) ((1 - ‖q‖) / 2) ∈ nhds (1 : ℂ) :=
    Metric.ball_mem_nhds 1 (by linarith)
  have hev : (fun z : ℂ ↦ ∑' n : ℕ, (∑ p : n.Partition, z ^ p.largestPart) * q ^ n) =ᶠ[nhds 1]
      (fun z : ℂ ↦ 1 / TauCeti.qPochhammerInf (z * q) q) := by
    filter_upwards [hball] with z hz
    have hzq : ‖z * q‖ < 1 :=
      lt_of_le_of_lt (norm_mul_le_half_add_one_of_mem_ball hq hz) (by linarith)
    obtain ⟨h1, h2⟩ := tsum_sum_largestPart_pow_eq hq hzq; exact h1.trans h2
  have heq := (hhd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_inv_qPochhammerInf_mul hq hq)
  rw [show (∑' n : ℕ, (sigmaLargestPart n : ℂ) * q ^ n) =
      ∑' n : ℕ, (∑ p : n.Partition, (p.largestPart : ℂ)) * q ^ n from
    tsum_congr fun n ↦ by rw [sigmaLargestPart_def, Nat.cast_sum], heq]
  congr 1; exact tsum_congr fun k ↦ by rw [← pow_succ' q k]

end Papers.arxiv_2312_02620
