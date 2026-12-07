module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v2), https://arxiv.org/abs/2304.08035v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08035.Discrepancy

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A Posteriori Error Estimates via Morozov's Discrepancy Principle

Formalization of Theorem 4.7 and Remark 4.8 in Subsection 4.2 of Subhankar Mondal and M. Thamban
Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v2`), together with discrepancy-principle counterexamples and
repaired sharp statements.

## Main declarations

- **A posteriori error estimates and global Morozov operator**: `qrm_err_est_apost_gt_two_sharp`,
  `qrm_err_est_apost_gt_two`, `qrm_err_est_apost_eq_two`, `qrm_err_est_apost`,
  `qrm_err_est_apost_of_piecewise`, `qrm_err_est_apost_of_assumptionMain`, `qrmApostOp`,
  `norm_sub_qrmApostOp_le`, `half_lt_apost_exponent`, `two_thirds_lt_apost_exponent`.
- **Statement-discrepancy counterexamples and domain non-vacuity witness**:
  `not_exists_discrepancyParam_eq_norm`, `exists_unitSquareDomain_apost_eq_norm_counterexample`,
  `exists_unitSquareDomain_apost_gt_one_no_root_counterexample`,
  `exists_unitSquareDomain_apost_gt_one_rate_counterexample`,
  `exists_unitSquareDomain_apost_witness`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v2`),
Subsection 4.2 (lines 649–811):
- Theorem 4.7: `qrm_err_est_apost_gt_two_sharp`,
  `qrm_err_est_apost_gt_two`, `qrm_err_est_apost_eq_two`, `qrm_err_est_apost`,
  `qrm_err_est_apost_of_piecewise`, `qrm_err_est_apost_of_assumptionMain`, `qrmApostOp`,
  `norm_sub_qrmApostOp_le`.
- Remark 4.8: `half_lt_apost_exponent`,
  `two_thirds_lt_apost_exponent`.

## Formalization Notes

- **Theorem 4.7 non-strict upper threshold and missing $\delta \le 1$ condition** (lines 650–662,
  773, 789):
  Theorem 4.7 assumes only $0 < \xi \delta^\sigma \le \|h^\delta\|_{L^2(\Omega)}$ and $\delta > 0$.
  (1) Because $\zeta(\alpha) < \|h^\delta\|_{L^2(\Omega)}$ for every $\alpha \ge 0$ when
  $h^\delta \ne 0$, equality $\xi \delta^\sigma = \|h^\delta\|_{L^2(\Omega)}$ admits no discrepancy
  root $\alpha_\delta > 0$ in (ii), nor in (i) at $\delta = 1$
  (`not_exists_discrepancyParam_eq_norm`,
  `exists_unitSquareDomain_apost_eq_norm_counterexample`).
  (2) Without $\delta \le 1$, $\delta^\sigma < \delta$, so for $\delta > 1$ one can satisfy
  $\xi \delta^\sigma < \|h^\delta\|_{L^2(\Omega)} < \xi \delta$ with no discrepancy root in (i)
  (`exists_unitSquareDomain_apost_gt_one_no_root_counterexample`), and in (ii) the step
  $\delta \le \delta^\sigma$ fails while $\|f - f_{\alpha_\delta}^\delta\|$ grows linearly in
  $\delta$, violating the claimed sublinear rate for every choice of $(C_{\mathrm{apost}}, C_5)$
  (`exists_unitSquareDomain_apost_gt_one_rate_counterexample`).
-/

public section

namespace Papers.arxiv_2304_08035

open DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. A Posteriori Error Estimates (Theorem 4.7) and Remark 4.8 -/

section ApostTheorem

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma psiSupNorm_pos_of_lower_bound {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ C : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (hκ0 : 0 < κ 0) (hC_pos : 0 < C)
    (hC0 : C / (κ 0) ^ 2 ≤ |modalEigenvalue κ ψ τ 0|) :
    0 < psiSupNorm ψ τ := by
  have hle := hC0.trans (abs_modalEigenvalue_le hκ0 hτ.le hψ)
  have hc_le : C ≤ psiSupNorm ψ τ := by
    have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (κ 0))
    rwa [div_mul_cancel₀ _ (sq_pos_of_pos hκ0).ne',
      div_mul_cancel₀ _ (sq_pos_of_pos hκ0).ne'] at hmul
  exact lt_of_lt_of_le hC_pos hc_le

private lemma rpow_inv_le_of_inv_le {α b B : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hinv : α⁻¹ ≤ B) : (α ^ (2 / b))⁻¹ ≤ B ^ (2 / b) := by
  rw [← Real.inv_rpow hα.le]
  exact Real.rpow_le_rpow (inv_pos.mpr hα).le hinv (div_pos two_pos hb).le

/-- Sharp a posteriori error estimate for $b > 2$, $\xi > 1$, and $\xi \delta <
\|h^\delta\|_{L^2(\Omega)}$ (valid for all $\delta > 0$ without requiring $\delta \le 1$):
the unique discrepancy root $\alpha_\delta > 0$ solving $\zeta(\alpha_\delta) = \xi \delta$
satisfies the reconstructed error estimate with explicit positive constants $C_{\mathrm{apost}}$,
$C_3$, $C_4$, and $C_6 = C_{\mathrm{apost}} + C_3$. -/
theorem qrm_err_est_apost_gt_two_sharp [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f)
    (hnoise : ‖h - hNoisy‖ ≤ δ) (hthresh : ξ * δ < ‖hNoisy‖) :
    let hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh; nlinarith [mul_pos (by linarith : 0 < ξ) hδ]
    let α := discrepancyParam basis κ heig.eigval_pos b hNoisy (ξ * δ)
    let hα : 0 < α :=
      discrepancyParam_pos basis heig.eigval_pos b hne (mul_pos (by linarith) hδ) hthresh
    let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
    let C_3 : ℝ := (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    let C_4 : ℝ := (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) / C
    let C_6 : ℝ := C_apost + C_3
    0 < C_apost ∧ 0 < C_3 ∧ 0 < C_4 ∧ 0 < C_6 ∧
      discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ ∧
      if p < b - 2 then
        ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖ ≤
          C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
      else
        ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖ ≤
          C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
            C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b) := by
  have hne : hNoisy ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hthresh; nlinarith [mul_pos (by linarith : 0 < ξ) hδ]
  have hψ_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower_bound hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hb_pos : 0 < b := by linarith
  have hp2_pos : 0 < p + 2 := by linarith
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  let α := discrepancyParam basis κ heig.eigval_pos b hNoisy (ξ * δ)
  have hα : 0 < α :=
    discrepancyParam_pos basis heig.eigval_pos b hne (mul_pos (by linarith) hδ) hthresh
  have hdisc : discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ :=
    discrepancyVal_discrepancyParam basis heig.eigval_pos b hne (mul_pos (by linarith) hδ) hthresh
  let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
  let C_3 : ℝ := (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
  let C_4 : ℝ := (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) / C
  let C_6 : ℝ := C_apost + C_3
  have hκ0 := heig.eigval_zero_pos
  have hCapost_pos : 0 < C_apost := by dsimp only [C_apost]; positivity
  have hC3_pos : 0 < C_3 := by dsimp only [C_3]; positivity
  have hC4_pos : 0 < C_4 := by dsimp only [C_4]; positivity
  refine ⟨hCapost_pos, hC3_pos, hC4_pos, add_pos hCapost_pos hC3_pos, hdisc, ?_⟩
  have hbias := norm_sub_qrmRegularizer_apost_le heig hτ hψ hb.le hα hϱ hp
    (by linarith : 0 < ξ) hδ.le hC_pos hC hf hh hnoise hdisc.le le_rfl
  have hnoise_bd := norm_qrmRegularizer_sub_noisy_le basis heig.eigval_pos hb.le hα hC_pos hC
    hnoise
  have htri := norm_sub_le_norm_sub_add_norm_sub f
    (qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC h)
    (qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy)
  split_ifs with hlt
  · have hinv := inv_discrepancyParam_le_of_lt basis heig.eigval_pos hτ hψ hα hδ hϱ hp hlt hξ
      hf hh hnoise hdisc
    have hrpow := rpow_inv_le_of_inv_le hb_pos hα hinv
    have hsplit : ((psiSupNorm ψ τ / (ξ - 1)) ^ (b / (p + 2)) * (ϱ / δ) ^ (b / (p + 2))) ^
        (2 / b) =
        (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) * (ϱ / δ) ^ (2 / (p + 2)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg (div_nonneg hψ_pos.le hξ1.le) _)
          (Real.rpow_nonneg (div_pos hϱ hδ).le _),
        ← Real.rpow_mul (div_nonneg hψ_pos.le hξ1.le),
        ← Real.rpow_mul (div_pos hϱ hδ).le,
        show b / (p + 2) * (2 / b) = 2 / (p + 2) by field_simp [hb_pos.ne', hp2_pos.ne']]
    have hnoise_term : (1 / C) * (δ / α ^ (2 / b)) ≤
        C_3 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
      have hdiv_rpow : δ * (ϱ / δ) ^ (2 / (p + 2)) = ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
        rw [Real.div_rpow hϱ.le hδ.le,
          show δ * (ϱ ^ (2 / (p + 2)) / δ ^ (2 / (p + 2))) =
            ϱ ^ (2 / (p + 2)) * (δ ^ (1 : ℝ) / δ ^ (2 / (p + 2))) by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hδ, show 1 - 2 / (p + 2) = p / (p + 2) by
            field_simp [hp2_pos.ne']; ring]
      calc (1 / C) * (δ / α ^ (2 / b))
          = (δ / C) * (α ^ (2 / b))⁻¹ := by ring
        _ ≤ (δ / C) * ((psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) *
              (ϱ / δ) ^ (2 / (p + 2))) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq hsplit) (div_nonneg hδ.le hC_pos.le)
        _ = ((psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C) *
              (δ * (ϱ / δ) ^ (2 / (p + 2))) := by ring
        _ = C_3 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
            rw [hdiv_rpow]; dsimp only [C_3]; ring
    calc ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖
        ≤ ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC h‖ +
            ‖qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC h -
              qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖ := htri
      _ ≤ C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
            C_3 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) :=
          add_le_add hbias (hnoise_bd.trans hnoise_term)
      _ = C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by dsimp only [C_6]; ring
  · have hinv := inv_discrepancyParam_le_of_ge basis heig.eigval_pos heig.eigval_mono hτ hψ hα hδ
      hϱ (le_of_not_gt hlt) hξ hf hh hnoise hdisc
    have hrpow := rpow_inv_le_of_inv_le hb_pos hα hinv
    have hsplit : ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) * (ϱ / δ)) ^ (2 / b) =
        (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) * (ϱ / δ) ^ (2 / b) :=
      Real.mul_rpow (by positivity) (div_pos hϱ hδ).le
    have hnoise_term : (1 / C) * (δ / α ^ (2 / b)) ≤
        C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b) := by
      have hdiv_rpow : δ * (ϱ / δ) ^ (2 / b) = ϱ ^ (2 / b) * δ ^ ((b - 2) / b) := by
        rw [Real.div_rpow hϱ.le hδ.le,
          show δ * (ϱ ^ (2 / b) / δ ^ (2 / b)) =
            ϱ ^ (2 / b) * (δ ^ (1 : ℝ) / δ ^ (2 / b)) by rw [Real.rpow_one]; ring,
          ← Real.rpow_sub hδ, show 1 - 2 / b = (b - 2) / b by field_simp [hb_pos.ne']]
      calc (1 / C) * (δ / α ^ (2 / b))
          = (δ / C) * (α ^ (2 / b))⁻¹ := by ring
        _ ≤ (δ / C) * ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) *
              (ϱ / δ) ^ (2 / b)) :=
            mul_le_mul_of_nonneg_left (hrpow.trans_eq hsplit) (div_nonneg hδ.le hC_pos.le)
        _ = C_4 * (δ * (ϱ / δ) ^ (2 / b)) := by dsimp only [C_4]; ring
        _ = C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b) := by rw [hdiv_rpow]; ring
    exact htri.trans (add_le_add hbias (hnoise_bd.trans hnoise_term))

/-- A posteriori error estimate for $b > 2$, $0 < \delta \le 1$, $\sigma < 1$, and
$\xi \delta^\sigma < \|h^\delta\|$: derives $\xi \delta < \|h^\delta\|$ from $\delta \le 1$ and
$\sigma < 1$. -/
theorem qrm_err_est_apost_gt_two [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C σ ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hϱ : 0 < ϱ) (hp : 0 < p)
    (hσ1 : σ < 1) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f)
    (hnoise : ‖h - hNoisy‖ ≤ δ) (hthresh : ξ * δ ^ σ < ‖hNoisy‖) :
    let hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh
      nlinarith [mul_pos (by linarith : 0 < ξ) (Real.rpow_pos_of_pos hδ σ)]
    let hξδ : ξ * δ < ‖hNoisy‖ := by
      have hδ_le := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hσ1.le
      rw [Real.rpow_one] at hδ_le
      exact (mul_le_mul_of_nonneg_left hδ_le (by linarith)).trans_lt hthresh
    let α := discrepancyParam basis κ heig.eigval_pos b hNoisy (ξ * δ)
    let hα : 0 < α :=
      discrepancyParam_pos basis heig.eigval_pos b hne (mul_pos (by linarith) hδ) hξδ
    let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
    let C_3 : ℝ := (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    let C_4 : ℝ := (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) / C
    let C_6 : ℝ := C_apost + C_3
    0 < C_apost ∧ 0 < C_3 ∧ 0 < C_4 ∧ 0 < C_6 ∧
      discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ ∧
      if p < b - 2 then
        ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖ ≤
          C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
      else
        ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb.le hα hC_pos hC hNoisy‖ ≤
          C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
            C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b) := by
  have hξδ : ξ * δ < ‖hNoisy‖ := by
    have hδ_le := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hσ1.le
    rw [Real.rpow_one] at hδ_le
    exact (mul_le_mul_of_nonneg_left hδ_le (by linarith)).trans_lt hthresh
  exact qrm_err_est_apost_gt_two_sharp heig hτ hψ hb hδ hϱ hp hξ hC_pos hC hf hh hnoise hξδ

/-- A posteriori error estimate for $b = 2$, $0 < \delta \le 1$, $\sigma < 1$, and
$\xi \delta^\sigma < \|h^\delta\|$: the unique discrepancy root $\alpha_\delta > 0$ solving
$\zeta(\alpha_\delta) = \xi \delta^\sigma$ satisfies
$\|f - f_{\alpha_\delta}^\delta\| \le C_{\mathrm{apost}} \varrho^{\frac{2}{p+2}}
\delta^{\frac{p\sigma}{p+2}} + C_5 \varrho \delta^{1-\sigma}$. -/
theorem qrm_err_est_apost_eq_two [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ δ ϱ p C σ ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hϱ : 0 < ϱ) (hp : 0 < p)
    (hσ1 : σ < 1) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {f h hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hh : h = forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f)
    (hnoise : ‖h - hNoisy‖ ≤ δ) (hthresh : ξ * δ ^ σ < ‖hNoisy‖) :
    let hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh
      nlinarith [mul_pos (by linarith : 0 < ξ) (Real.rpow_pos_of_pos hδ σ)]
    let α := discrepancyParam basis κ heig.eigval_pos 2 hNoisy (ξ * δ ^ σ)
    let hα : 0 < α := discrepancyParam_pos basis heig.eigval_pos 2 hne
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hδ σ)) hthresh
    let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
    let C_5 : ℝ := psiSupNorm ψ τ / (C * (ξ - 1) * (κ 0) ^ p)
    0 < C_apost ∧ 0 < C_5 ∧
      discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC hNoisy‖ ≤
        C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p * σ / (p + 2)) + C_5 * ϱ * δ ^ (1 - σ) := by
  have hne : hNoisy ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hthresh
    nlinarith [mul_pos (by linarith : 0 < ξ) (Real.rpow_pos_of_pos hδ σ)]
  have hψ_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower_bound hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hκ0 := heig.eigval_zero_pos
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  have hδσ_pos : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
  let α := discrepancyParam basis κ heig.eigval_pos 2 hNoisy (ξ * δ ^ σ)
  have hα : 0 < α :=
    discrepancyParam_pos basis heig.eigval_pos 2 hne (mul_pos (by linarith) hδσ_pos) hthresh
  have hdisc : discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ :=
    discrepancyVal_discrepancyParam basis heig.eigval_pos 2 hne (mul_pos (by linarith) hδσ_pos)
      hthresh
  let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
  let C_5 : ℝ := psiSupNorm ψ τ / (C * (ξ - 1) * (κ 0) ^ p)
  have hCapost_pos : 0 < C_apost := by dsimp only [C_apost]; positivity
  have hC5_pos : 0 < C_5 := by dsimp only [C_5]; positivity
  refine ⟨hCapost_pos, hC5_pos, hdisc, ?_⟩
  have hδ_le_rpow : δ ≤ δ ^ σ := by
    have h1 := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hσ1.le
    simpa only [Real.rpow_one] using h1
  have hbias := norm_sub_qrmRegularizer_apost_le heig hτ hψ le_rfl hα hϱ hp
    (by linarith : 0 < ξ) hδσ_pos.le hC_pos hC hf hh hnoise hdisc.le hδ_le_rpow
  have hpow_σ : (δ ^ σ) ^ (p / (p + 2)) = δ ^ (p * σ / (p + 2)) := by
    rw [← Real.rpow_mul hδ.le, show σ * (p / (p + 2)) = p * σ / (p + 2) by ring]
  rw [hpow_σ] at hbias
  have hinv := inv_discrepancyParam_le_of_eq_two basis heig.eigval_pos heig.eigval_mono hτ hψ hα
    hδ hδ1 hϱ hp hσ1 hξ hf hh hnoise hdisc
  have hnoise_bd := norm_qrmRegularizer_sub_noisy_le basis heig.eigval_pos le_rfl hα hC_pos hC
    hnoise
  have h2_div : (2 : ℝ) / 2 = 1 := by norm_num
  have hδ_sub : δ / δ ^ σ = δ ^ (1 - σ) := by
    calc δ / δ ^ σ = δ ^ (1 : ℝ) / δ ^ σ := by rw [Real.rpow_one]
      _ = δ ^ (1 - σ) := (Real.rpow_sub hδ 1 σ).symm
  have hnoise_term : (1 / C) * (δ / α ^ ((2 : ℝ) / 2)) ≤ C_5 * ϱ * δ ^ (1 - σ) := by
    rw [h2_div, Real.rpow_one]
    calc (1 / C) * (δ / α)
        = (δ / C) * α⁻¹ := by ring
      _ ≤ (δ / C) * ((psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ p)) * (ϱ / δ ^ σ)) :=
          mul_le_mul_of_nonneg_left hinv (div_nonneg hδ.le hC_pos.le)
      _ = C_5 * ϱ * δ ^ (1 - σ) := by
          dsimp only [C_5]; rw [← hδ_sub]
          field_simp [hC_pos.ne', hξ1.ne', (Real.rpow_pos_of_pos hκ0 p).ne', hδσ_pos.ne']
  have htri := norm_sub_le_norm_sub_add_norm_sub f
    (qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC h)
    (qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC hNoisy)
  exact htri.trans (add_le_add hbias (hnoise_bd.trans hnoise_term))

/-- Combined a posteriori QRM convergence estimate for $b \ge 2$ and $\sigma < 1$: existentially
quantifies uniform positive constants $C_{\mathrm{apost}}, C_4, C_5, C_6$ (with
$C_6 = C_{\mathrm{apost}} + C_3$) valid for all admissible $f \in S_{\varrho, p}$, $h^\delta$,
$0 < \delta \le 1$, and $\varrho > 0$ satisfying $\xi \delta^\sigma < \|h^\delta\|$. -/
theorem qrm_err_est_apost [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p C σ ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 ≤ b) (hp : 0 < p) (hσ1 : σ < 1) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) :
    ∃ C_apost C_4 C_5 C_6 : ℝ,
      0 < C_apost ∧ 0 < C_4 ∧ 0 < C_5 ∧ 0 < C_6 ∧
      (b ≠ 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ →
            if p < b - 2 then
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
            else
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
                  C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b)) ∧
      (b = 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ →
            ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC hNoisy‖ ≤
              C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p * σ / (p + 2)) + C_5 * ϱ * δ ^ (1 - σ)) := by
  have hψ_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower_bound hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hκ0 := heig.eigval_zero_pos
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
  let C_3 : ℝ := (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
  let C_4 : ℝ := (psiSupNorm ψ τ / ((ξ - 1) * (κ 0) ^ (p - b + 2))) ^ (2 / b) / C
  let C_5 : ℝ := psiSupNorm ψ τ / (C * (ξ - 1) * (κ 0) ^ p)
  let C_6 : ℝ := C_apost + C_3
  refine ⟨C_apost, C_4, C_5, C_6, by positivity, by positivity, by positivity, by positivity,
    ?_, ?_⟩
  · intro hb_ne δ ϱ hδ hδ1 hϱ f h hNoisy hf hh hnoise hthresh
    have hb_gt : 2 < b := lt_of_le_of_ne hb (Ne.symm hb_ne)
    have hgt := qrm_err_est_apost_gt_two heig hτ hψ hb_gt hδ hδ1 hϱ hp hσ1 hξ hC_pos hC
      hf hh hnoise hthresh
    have hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh
      nlinarith [mul_pos (by linarith : 0 < ξ) (Real.rpow_pos_of_pos hδ σ)]
    have hξδ : ξ * δ < ‖hNoisy‖ := by
      have hδ_le := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hσ1.le
      rw [Real.rpow_one] at hδ_le
      exact (mul_le_mul_of_nonneg_left hδ_le (by linarith)).trans_lt hthresh
    refine ⟨existsUnique_discrepancyParam basis heig.eigval_pos b hne
      (mul_pos (by linarith) hδ) hξδ, fun α hα hdisc ↦ ?_⟩
    have hα_eq : α = discrepancyParam basis κ heig.eigval_pos b hNoisy (ξ * δ) :=
      discrepancyParam_eq_of_eq basis heig.eigval_pos b hne (mul_pos (by linarith) hδ)
        hξδ hα hdisc
    subst hα_eq
    exact hgt.2.2.2.2.2
  · rintro rfl δ ϱ hδ hδ1 hϱ f h hNoisy hf hh hnoise hthresh
    have heq2 := qrm_err_est_apost_eq_two heig hτ hψ hδ hδ1 hϱ hp hσ1 hξ hC_pos hC
      hf hh hnoise hthresh
    have hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh
      nlinarith [mul_pos (by linarith : 0 < ξ) (Real.rpow_pos_of_pos hδ σ)]
    have hδσ_pos : 0 < δ ^ σ := Real.rpow_pos_of_pos hδ σ
    refine ⟨existsUnique_discrepancyParam basis heig.eigval_pos 2 hne
      (mul_pos (by linarith) hδσ_pos) hthresh, fun α hα hdisc ↦ ?_⟩
    have hα_eq : α = discrepancyParam basis κ heig.eigval_pos 2 hNoisy (ξ * δ ^ σ) :=
      discrepancyParam_eq_of_eq basis heig.eigval_pos 2 hne (mul_pos (by linarith) hδσ_pos)
        hthresh hα hdisc
    subst hα_eq
    exact heq2.2.2.2

/-- Combined a posteriori QRM convergence estimate under `PiecewiseAssumptionMain ψ τ`, deriving
the modal eigenvalue lower bound $C > 0$ automatically. -/
theorem qrm_err_est_apost_of_piecewise [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p σ ξ : ℝ} (hpiece : PiecewiseAssumptionMain ψ τ)
    (hb : 2 ≤ b) (hp : 0 < p) (hσ1 : σ < 1) (hξ : 1 < ξ) :
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
      (C_apost C_4 C_5 C_6 : ℝ),
      0 < C_apost ∧ 0 < C_4 ∧ 0 < C_5 ∧ 0 < C_6 ∧
      (b ≠ 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto
              hpiece.pos_tau.le hpiece.continuousOn) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ →
            if p < b - 2 then
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
            else
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
                  C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b)) ∧
      (b = 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto
              hpiece.pos_tau.le hpiece.continuousOn) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ →
            ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC hNoisy‖ ≤
              C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p * σ / (p + 2)) + C_5 * ϱ * δ ^ (1 - σ)) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise hpiece.pos_tau
    hpiece.continuousOn hpiece heig.eigval_zero_pos heig.eigval_mono
  exact ⟨C, hC_pos, hC, qrm_err_est_apost heig hpiece.pos_tau hpiece.continuousOn
    hb hp hσ1 hξ hC_pos hC⟩

/-- Combined a posteriori QRM convergence estimate under `AssumptionMain ψ τ` and continuity on
$[0, \tau]$. -/
theorem qrm_err_est_apost_of_assumptionMain [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b p σ ξ : ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hassump : AssumptionMain ψ τ) (hb : 2 ≤ b) (hp : 0 < p) (hσ1 : σ < 1) (hξ : 1 < ξ) :
    ∃ (C : ℝ) (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
      (C_apost C_4 C_5 C_6 : ℝ),
      0 < C_apost ∧ 0 < C_4 ∧ 0 < C_5 ∧ 0 < C_6 ∧
      (b ≠ 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hassump.pos_tau.le hψ) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg b hNoisy α = ξ * δ →
            if p < b - 2 then
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2))
            else
              ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ b α C hb hα hC_pos hC hNoisy‖ ≤
                C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) +
                  C_4 * ϱ ^ (2 / b) * δ ^ ((b - 2) / b)) ∧
      (b = 2 → ∀ {δ ϱ : ℝ}, 0 < δ → δ ≤ 1 → 0 < ϱ →
        ∀ {f h hNoisy : L2Space Ω}, f ∈ sourceSet basis κ ϱ p →
          h = forwardOp basis κ ψ τ
            (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hassump.pos_tau.le hψ) f →
          ‖h - hNoisy‖ ≤ δ → ξ * δ ^ σ < ‖hNoisy‖ →
          (∃! α : ℝ, 0 < α ∧
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ) ∧
          ∀ (α : ℝ) (hα : 0 < α),
            discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * δ ^ σ →
            ‖f - qrmRegularizer basis κ heig.eigval_pos ψ τ 2 α C le_rfl hα hC_pos hC hNoisy‖ ≤
              C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p * σ / (p + 2)) + C_5 * ϱ * δ ^ (1 - σ)) :=
  qrm_err_est_apost_of_piecewise heig (hassump.toPiecewise hψ) hb hp hσ1 hξ

/-- Global Morozov discrepancy-principle QRM reconstruction operator
$R_{\mathrm{apost}} : L^2(\Omega) \to L^2(\Omega)$: returns `qrmRegularizer ... α_δ hNoisy` when
$\xi \delta < \|h^\delta\|_{L^2(\Omega)}$ and `0` when $\|h^\delta\|_{L^2(\Omega)} \le \xi \delta$.
-/
noncomputable def qrmApostOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ C ξ : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hξ : 0 < ξ)
    (hNoisy : L2Space Ω) : L2Space Ω :=
  let _ := Classical.propDecidable
  if hthresh : ξ * δ < ‖hNoisy‖ then
    have hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh; nlinarith [mul_pos hξ hδ]
    qrmRegularizer basis κ hκ ψ τ b
      (discrepancyParam basis κ hκ b hNoisy (ξ * δ)) C hb
      (discrepancyParam_pos basis hκ b hne (mul_pos hξ hδ) hthresh) hC_pos hC hNoisy
  else 0

/-- Definitional expansion of `qrmApostOp`. -/
theorem qrmApostOp_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ C ξ : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hξ : 0 < ξ)
    (hNoisy : L2Space Ω) :
    qrmApostOp basis κ hκ ψ τ b δ C ξ hb hδ hC_pos hC hξ hNoisy =
      let _ := Classical.propDecidable
      if hthresh : ξ * δ < ‖hNoisy‖ then
        have hne : hNoisy ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hthresh; nlinarith [mul_pos hξ hδ]
        qrmRegularizer basis κ hκ ψ τ b
          (discrepancyParam basis κ hκ b hNoisy (ξ * δ)) C hb
          (discrepancyParam_pos basis hκ b hne (mul_pos hξ hδ) hthresh) hC_pos hC hNoisy
      else 0 := by
  unfold qrmApostOp; rfl

/-- Evaluation of `qrmApostOp` above the noise threshold $\xi \delta < \|h^\delta\|$. -/
theorem qrmApostOp_of_lt
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ C ξ : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hξ : 0 < ξ)
    {hNoisy : L2Space Ω} (hthresh : ξ * δ < ‖hNoisy‖) :
    let hne : hNoisy ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hthresh; nlinarith [mul_pos hξ hδ]
    qrmApostOp basis κ hκ ψ τ b δ C ξ hb hδ hC_pos hC hξ hNoisy =
      qrmRegularizer basis κ hκ ψ τ b
        (discrepancyParam basis κ hκ b hNoisy (ξ * δ)) C hb
        (discrepancyParam_pos basis hκ b hne (mul_pos hξ hδ) hthresh) hC_pos hC hNoisy := by
  classical
  rw [qrmApostOp_def, dite_eq_left hthresh]

/-- Evaluation of `qrmApostOp` at or below the noise threshold $\|h^\delta\| \le \xi \delta$. -/
theorem qrmApostOp_of_le
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (ψ : ℝ → ℝ) (τ b δ C ξ : ℝ) (hb : 2 ≤ b) (hδ : 0 < δ) (hC_pos : 0 < C)
    (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|) (hξ : 0 < ξ)
    {hNoisy : L2Space Ω} (hle : ‖hNoisy‖ ≤ ξ * δ) :
    qrmApostOp basis κ hκ ψ τ b δ C ξ hb hδ hC_pos hC hξ hNoisy = 0 := by
  classical
  rw [qrmApostOp_def, dite_eq_right (not_lt.mpr hle)]

/-- Global error bound for the Morozov operator `qrmApostOp` in the order-optimal range
$b > 2$ and $0 < p < b - 2$: valid for all $\delta > 0$, all $f \in S_{\varrho, p}$, and all
$h^\delta \in L^2(\Omega)$ with $\|\mathbb{T} f - h^\delta\| \le \delta$. -/
theorem norm_sub_qrmApostOp_le [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (heig : IsDirichletLaplacianEigensystem Ω basis κ u)
    {ψ : ℝ → ℝ} {τ b δ ϱ p C ξ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hb : 2 < b) (hδ : 0 < δ) (hϱ : 0 < ϱ) (hp : 0 < p) (hp_lt : p < b - 2) (hξ : 1 < ξ)
    (hC_pos : 0 < C) (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ ψ τ n|)
    {f hNoisy : L2Space Ω} (hf : f ∈ sourceSet basis κ ϱ p)
    (hnoise : ‖forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f - hNoisy‖ ≤ δ) :
    let C_6 : ℝ := ((ξ + 2) / C) ^ (p / (p + 2)) +
      (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
    ‖qrmApostOp basis κ heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC (by linarith) hNoisy - f‖ ≤
      C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
  have hξ_pos : 0 < ξ := by linarith
  have hψ_pos : 0 < psiSupNorm ψ τ :=
    psiSupNorm_pos_of_lower_bound hτ hψ heig.eigval_zero_pos hC_pos (hC 0)
  have hξ1 : 0 < ξ - 1 := sub_pos.mpr hξ
  let C_apost : ℝ := ((ξ + 2) / C) ^ (p / (p + 2))
  let C_3 : ℝ := (psiSupNorm ψ τ / (ξ - 1)) ^ (2 / (p + 2)) / C
  let C_6 : ℝ := C_apost + C_3
  rw [norm_sub_rev]
  by_cases hthresh : ξ * δ < ‖hNoisy‖
  · rw [qrmApostOp_of_lt basis heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC hξ_pos hthresh]
    have hgt := qrm_err_est_apost_gt_two_sharp heig hτ hψ hb hδ hϱ hp hξ hC_pos hC hf rfl
      hnoise hthresh
    simpa only [hp_lt, ↓reduceIte] using hgt.2.2.2.2.2
  · have hle : ‖hNoisy‖ ≤ ξ * δ := le_of_not_gt hthresh
    rw [qrmApostOp_of_le basis heig.eigval_pos ψ τ b δ C ξ hb.le hδ hC_pos hC hξ_pos hle,
      sub_zero]
    let h := forwardOp basis κ ψ τ
      (bddAbove_abs_modalEigenvalue heig.eigval_tendsto hτ.le hψ) f
    have hh_le : ‖h‖ ≤ (ξ + 1) * δ := by
      calc ‖h‖ = ‖(h - hNoisy) + hNoisy‖ := by rw [sub_add_cancel]
        _ ≤ ‖h - hNoisy‖ + ‖hNoisy‖ := norm_add_le _ _
        _ ≤ δ + ξ * δ := add_le_add hnoise hle
        _ = (ξ + 1) * δ := by ring
    have hstab := conditional_stability_estimate heig hτ hψ hϱ hp hf rfl hC_pos hC
    have hrpow : ‖h‖ ^ (p / (p + 2)) ≤ ((ξ + 1) * δ) ^ (p / (p + 2)) :=
      Real.rpow_le_rpow (norm_nonneg _) hh_le (by positivity)
    have hcoeff : ((ξ + 1) / C) ^ (p / (p + 2)) ≤ C_apost :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right (by linarith) hC_pos.le) (by positivity)
    have hdiv : C ^ (-(p / (p + 2))) * ((ξ + 1) * δ) ^ (p / (p + 2)) =
        ((ξ + 1) / C) ^ (p / (p + 2)) * δ ^ (p / (p + 2)) := by
      rw [Real.mul_rpow (by positivity) hδ.le, Real.div_rpow (by positivity) hC_pos.le,
        Real.rpow_neg hC_pos.le, div_eq_mul_inv]
      ring
    have hC3_nn : 0 ≤ C_3 := by dsimp only [C_3]; positivity
    have hC6_ge : C_apost ≤ C_6 := le_add_of_nonneg_right hC3_nn
    calc ‖f‖ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ‖h‖ ^ (p / (p + 2)) := hstab
      _ ≤ C ^ (-(p / (p + 2))) * ϱ ^ (2 / (p + 2)) * ((ξ + 1) * δ) ^ (p / (p + 2)) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = ϱ ^ (2 / (p + 2)) * (C ^ (-(p / (p + 2))) * ((ξ + 1) * δ) ^ (p / (p + 2))) := by ring
      _ = ((ξ + 1) / C) ^ (p / (p + 2)) * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
          rw [hdiv]; ring
      _ ≤ C_apost * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
          gcongr
      _ ≤ C_6 * ϱ ^ (2 / (p + 2)) * δ ^ (p / (p + 2)) := by
          gcongr

/-- When $2 < p < b - 2$ or $p \ge b - 2 > 2$, the dominating a posteriori convergence exponent
strictly exceeds $1/2$. -/
theorem half_lt_apost_exponent {b p : ℝ}
    (h : (2 < p ∧ p < b - 2) ∨ (2 < b - 2 ∧ b - 2 ≤ p)) :
    (1 / 2 : ℝ) < if p < b - 2 then p / (p + 2) else min (p / (p + 2)) ((b - 2) / b) := by
  rcases h with ⟨hp2, hlt⟩ | ⟨hb4, hge⟩
  · simp only [hlt, ↓reduceIte]
    rw [div_lt_div_iff₀ two_pos (by linarith)]
    linarith
  · simp only [not_lt.mpr hge, ↓reduceIte, lt_min_iff]
    constructor
    · rw [div_lt_div_iff₀ two_pos (by linarith)]; linarith
    · rw [div_lt_div_iff₀ two_pos (by linarith)]; linarith

/-- When $4 < p < b - 2$ or $p \ge b - 2 > 4$, the dominating a posteriori convergence exponent
strictly exceeds $2/3$. -/
theorem two_thirds_lt_apost_exponent {b p : ℝ}
    (h : (4 < p ∧ p < b - 2) ∨ (4 < b - 2 ∧ b - 2 ≤ p)) :
    (2 / 3 : ℝ) < if p < b - 2 then p / (p + 2) else min (p / (p + 2)) ((b - 2) / b) := by
  rcases h with ⟨hp4, hlt⟩ | ⟨hb6, hge⟩
  · simp only [hlt, ↓reduceIte]
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · simp only [not_lt.mpr hge, ↓reduceIte, lt_min_iff]
    constructor
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    · rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith

end ApostTheorem

/-! ### 2. Theorem 4.7 Discrepancy Counterexamples and Domain Non-Vacuity Witness -/

section ApostCounterexamplesAndWitnesses

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma exists_signUnit (x : ℝ) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ |s| = 1 ∧ s * x = |x| := by
  refine ⟨if 0 ≤ x then 1 else -1, ?_, ?_, ?_⟩
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring

/-- When $\mathrm{target} = \|h^\delta\|_{L^2(\Omega)}$ and $h^\delta \ne 0$, no $\alpha \ge 0$
satisfies $\zeta(\alpha) = \mathrm{target}$. -/
theorem not_exists_discrepancyParam_eq_norm
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n)
    (b : ℝ) {hNoisy : L2Space Ω} (hne : hNoisy ≠ 0) :
    ¬ ∃ α : ℝ, 0 ≤ α ∧ discrepancyVal basis κ (fun n ↦ (hκ n).le) b hNoisy α = ‖hNoisy‖ := by
  rintro ⟨α, hα, heq⟩
  exact absurd heq (discrepancyVal_lt_norm basis hκ b hne hα).ne

/-- Non-strict upper-threshold counterexample: on `unitSquareDomain` with `smoothSignChangePsi`,
at $\delta = 1$, $p = 1$, $\sigma = 1/2$, choosing $\xi = \|h^\delta\| > 1$ gives
$\xi \delta^\sigma = \|h^\delta\|$ (`0 < ξ * δ^σ ≤ ‖hNoisy‖`), yet no $\alpha > 0$ satisfies
$\zeta(\alpha) = \xi \delta$ (for $b = 4$) or $\zeta(\alpha) = \xi \delta^\sigma$ (for $b = 2$). -/
theorem exists_unitSquareDomain_apost_eq_norm_counterexample :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (f h hNoisy : L2Space unitSquareDomain)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|))
      (ξ : ℝ),
      AssumptionMain smoothSignChangePsi 2 ∧
      f ∈ sourceSet basis κ (κ 0) 1 ∧
      h = forwardOp basis κ smoothSignChangePsi 2 hbdd f ∧
      ‖h - hNoisy‖ ≤ 1 ∧ (1 : ℝ) ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧ 1 < ξ ∧
      ξ * (1 : ℝ) ^ (1 / 2 : ℝ) = ‖hNoisy‖ ∧
      (¬ ∃ α : ℝ, 0 < α ∧
        discrepancyVal basis κ heig.eigval_nonneg 4 hNoisy α = ξ * 1) ∧
      (¬ ∃ α : ℝ, 0 < α ∧
        discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = ξ * (1 : ℝ) ^ (1 / 2 : ℝ)) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  let f : L2Space unitSquareDomain := basis 0
  let h : L2Space unitSquareDomain := forwardOp basis κ smoothSignChangePsi 2 hbdd f
  let μ₀ : ℝ := modalEigenvalue κ smoothSignChangePsi 2 0
  have hμ₀_ne : μ₀ ≠ 0 := modalEigenvalue_ne_zero (by norm_num : (0 : ℝ) < 2) hψ
    assumptionMain_smoothSignChangePsi heig.eigval_zero_pos heig.eigval_mono 0
  obtain ⟨s₀, hs₀_sq, hs₀_abs, hs₀_mul⟩ := exists_signUnit μ₀
  let hNoisy : L2Space unitSquareDomain := h + s₀ • basis 0
  have hh : h = μ₀ • basis 0 := forwardOp_basis basis κ smoothSignChangePsi 2 hbdd 0
  have h_eq : hNoisy = (s₀ * (|μ₀| + 1)) • basis 0 := by
    have hcoeff : μ₀ + s₀ = s₀ * (|μ₀| + 1) := by
      calc μ₀ + s₀ = s₀ ^ 2 * μ₀ + s₀ := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * μ₀ + 1) := by ring
        _ = s₀ * (|μ₀| + 1) := by rw [hs₀_mul]
    calc hNoisy = μ₀ • basis 0 + s₀ • basis 0 := by dsimp only [hNoisy]; rw [hh]
      _ = (μ₀ + s₀) • basis 0 := (add_smul μ₀ s₀ (basis 0)).symm
      _ = (s₀ * (|μ₀| + 1)) • basis 0 := by rw [hcoeff]
  have hnorm_hNoisy : ‖hNoisy‖ = |μ₀| + 1 := by
    rw [h_eq, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul, hs₀_abs,
      one_mul, abs_of_pos (by linarith [abs_nonneg μ₀])]
  have hμ₀_pos : 0 < |μ₀| := abs_pos.mpr hμ₀_ne
  have hnoise_le : ‖h - hNoisy‖ ≤ 1 := by
    have hsub : h - hNoisy = -(s₀ • basis 0) := by dsimp only [hNoisy]; abel
    rw [hsub, norm_neg, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, hs₀_abs]
  have hne : hNoisy ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_hNoisy; linarith
  have hf_mem : f ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  refine ⟨basis, κ, u, heig, f, h, hNoisy, hbdd, |μ₀| + 1, assumptionMain_smoothSignChangePsi,
    hf_mem, rfl, hnoise_le, ?_, by linarith, ?_, ?_, ?_⟩
  · rw [Real.one_rpow, hnorm_hNoisy]; linarith
  · rw [Real.one_rpow, mul_one, hnorm_hNoisy]
  · rintro ⟨α, hα, heq⟩
    rw [mul_one, ← hnorm_hNoisy] at heq
    exact not_exists_discrepancyParam_eq_norm basis heig.eigval_pos 4 hne ⟨α, hα.le, heq⟩
  · rintro ⟨α, hα, heq⟩
    rw [Real.one_rpow, mul_one, ← hnorm_hNoisy] at heq
    exact not_exists_discrepancyParam_eq_norm basis heig.eigval_pos 2 hne ⟨α, hα.le, heq⟩

/-- Counterexample for $\delta > 1$ in the `b > 2` discrepancy root condition: on
`unitSquareDomain` with `smoothSignChangePsi`, taking $\delta = 4$, $\sigma = 1/2$, $\xi = 3/2$,
$b = 4$, one can have $\xi \delta^\sigma < \|h^\delta\|$ strictly while $\|h^\delta\| < \xi \delta$,
so no $\alpha > 0$ satisfies $\zeta(\alpha) = \xi \delta$. -/
theorem exists_unitSquareDomain_apost_gt_one_no_root_counterexample :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (f h hNoisy : L2Space unitSquareDomain)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|)),
      AssumptionMain smoothSignChangePsi 2 ∧
      f ∈ sourceSet basis κ (κ 0) 1 ∧
      h = forwardOp basis κ smoothSignChangePsi 2 hbdd f ∧
      ‖h - hNoisy‖ ≤ 4 ∧ (4 : ℝ) ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧
      (3 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧
      ¬ ∃ α : ℝ, 0 < α ∧
        discrepancyVal basis κ heig.eigval_nonneg 4 hNoisy α = (3 / 2 : ℝ) * 4 := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  let f : L2Space unitSquareDomain := basis 0
  let h : L2Space unitSquareDomain := forwardOp basis κ smoothSignChangePsi 2 hbdd f
  let μ₀ : ℝ := modalEigenvalue κ smoothSignChangePsi 2 0
  have hμ₀_ne : μ₀ ≠ 0 := modalEigenvalue_ne_zero (by norm_num : (0 : ℝ) < 2) hψ
    assumptionMain_smoothSignChangePsi heig.eigval_zero_pos heig.eigval_mono 0
  have hμ₀_le : |μ₀| ≤ 1 / 2 := by
    have hbd := abs_modalEigenvalue_le hκ0_pos (by norm_num : (0 : ℝ) ≤ 2) hψ
    have hκ0_eq : κ 0 = 2 * Real.pi ^ 2 := unitSquareDomain_eigval_zero_eq heig
    have hpsi_bd : psiSupNorm smoothSignChangePsi 2 ≤ 64 := by
      refine psiSupNorm_le (by norm_num) fun t ht ↦ ?_
      rw [smoothSignChangePsi_def]
      have ht0 : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
      have ht2 : t ^ 6 ≤ (2 : ℝ) ^ 6 := pow_le_pow_left₀ ht.1 ht.2 6
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hκ0_sq : (128 : ℝ) ≤ (κ 0) ^ 2 := by rw [hκ0_eq]; nlinarith [hpi_sq]
    have hdiv : psiSupNorm smoothSignChangePsi 2 / (κ 0) ^ 2 ≤ 64 / 128 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hκ0_pos) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨s₀, hs₀_sq, hs₀_abs, hs₀_mul⟩ := exists_signUnit μ₀
  let hNoisy : L2Space unitSquareDomain := h + (s₀ * 4) • basis 0
  have hh_eq : h = μ₀ • basis 0 := forwardOp_basis basis κ smoothSignChangePsi 2 hbdd 0
  have hNoisy_eq : hNoisy = (s₀ * (|μ₀| + 4)) • basis 0 := by
    have hc : μ₀ + s₀ * 4 = s₀ * (|μ₀| + 4) := by
      calc μ₀ + s₀ * 4 = s₀ ^ 2 * μ₀ + s₀ * 4 := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * μ₀ + 4) := by ring
        _ = s₀ * (|μ₀| + 4) := by rw [hs₀_mul]
    calc hNoisy = μ₀ • basis 0 + (s₀ * 4) • basis 0 := by dsimp only [hNoisy]; rw [hh_eq]
      _ = (μ₀ + s₀ * 4) • basis 0 := (add_smul _ _ _).symm
      _ = (s₀ * (|μ₀| + 4)) • basis 0 := by rw [hc]
  have hnorm_hNoisy : ‖hNoisy‖ = |μ₀| + 4 := by
    rw [hNoisy_eq, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul, hs₀_abs,
      one_mul, abs_of_pos (by linarith [abs_nonneg μ₀])]
  have hsqrt4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hμ₀_pos : 0 < |μ₀| := abs_pos.mpr hμ₀_ne
  have hlow : (3 / 2 : ℝ) * (4 : ℝ) ^ (1 / 2 : ℝ) < ‖hNoisy‖ := by
    rw [hsqrt4, hnorm_hNoisy]; linarith
  have hhigh : ‖hNoisy‖ < (3 / 2 : ℝ) * 4 := by rw [hnorm_hNoisy]; linarith
  have hnoise_le : ‖h - hNoisy‖ ≤ 4 := by
    have hsub : h - hNoisy = -((s₀ * 4) • basis 0) := by dsimp only [hNoisy]; abel
    rw [hsub, norm_neg, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul,
      hs₀_abs, one_mul, abs_of_pos (by norm_num)]
  have hne : hNoisy ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_hNoisy; linarith
  have hf_mem : f ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  refine ⟨basis, κ, u, heig, f, h, hNoisy, hbdd, assumptionMain_smoothSignChangePsi, hf_mem, rfl,
    hnoise_le, ?_, hlow, ?_⟩
  · rw [hsqrt4, hnorm_hNoisy]; linarith
  · rintro ⟨α, hα, heq⟩
    have hlt := discrepancyVal_lt_norm basis heig.eigval_pos 4 hne hα.le
    linarith

/-- Counterexample for $\delta > 1$ in the `b = 2` a posteriori rate: on `unitSquareDomain` with
`smoothSignChangePsi` ($b = 2, p = 1, \sigma = 1/2, \xi = 2$), once `(basis, κ, C)` is fixed, for
every pair of constants $C_{\mathrm{apost}}, C_5 \in \mathbb{R}$, there exist $\delta > 1$ and
noisy data $h^\delta$ with $\|h - h^\delta\| \le \delta$ and $\xi \delta^\sigma < \|h^\delta\|$
having a unique discrepancy root $\alpha_\delta > 0$, yet
$C_{\mathrm{apost}} \varrho^{2/3} \delta^{1/6} + C_5 \varrho \delta^{1/2} <
\|f - f_{\alpha_\delta}^\delta\|$. -/
theorem exists_unitSquareDomain_apost_gt_one_rate_counterexample :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ smoothSignChangePsi 2 n|))
      (C : ℝ) (hC_pos : 0 < C)
      (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ smoothSignChangePsi 2 n|),
      AssumptionMain smoothSignChangePsi 2 ∧
      ∀ C_apost C_5 : ℝ,
      ∃ (f h hNoisy : L2Space unitSquareDomain) (δ α : ℝ) (hα : 0 < α),
        1 < δ ∧ f ∈ sourceSet basis κ (κ 0) 1 ∧
        h = forwardOp basis κ smoothSignChangePsi 2 hbdd f ∧
        ‖h - hNoisy‖ ≤ δ ∧ δ ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧
        (2 : ℝ) * δ ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧
        discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = 2 * δ ^ (1 / 2 : ℝ) ∧
        C_apost * (κ 0) ^ (2 / (1 + 2 : ℝ)) * δ ^ (1 * (1 / 2 : ℝ) / (1 + 2 : ℝ)) +
            C_5 * (κ 0) * δ ^ (1 - (1 / 2 : ℝ)) <
          ‖f - qrmRegularizer basis κ heig.eigval_pos smoothSignChangePsi 2 2 α C
            le_rfl hα hC_pos hC hNoisy‖ := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn smoothSignChangePsi (Set.Icc 0 2) :=
    contDiff_smoothSignChangePsi.continuous.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto (by norm_num : (0 : ℝ) ≤ 2) hψ
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound (by norm_num : (0 : ℝ) < 2)
    hψ assumptionMain_smoothSignChangePsi heig.eigval_zero_pos heig.eigval_mono
  refine ⟨basis, κ, u, heig, hbdd, C, hC_pos, hC, assumptionMain_smoothSignChangePsi, ?_⟩
  intro C_apost C_5
  let μ₀ : ℝ := modalEigenvalue κ smoothSignChangePsi 2 0
  have hμ₀_ne : μ₀ ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκ0_pos)) (hC 0))
  have hμ₀_pos : 0 < |μ₀| := abs_pos.mpr hμ₀_ne
  let M : ℝ := max C_apost 0 * (κ 0) ^ (2 / (1 + 2 : ℝ)) + max C_5 0 * κ 0
  let K : ℝ := max 4 (|μ₀| * M + 3)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK_bd : |μ₀| * M + 3 ≤ K := le_max_right _ _
  have hK_pos : 0 < K := by linarith [hK4]
  let δ : ℝ := K ^ 2
  have hδ1 : 1 < δ := by
    have hK_sq : 16 ≤ K ^ 2 := by nlinarith [hK4]
    dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hδσ : δ ^ (1 / 2 : ℝ) = K := by
    dsimp only [δ]
    rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK_pos.le]
    norm_num
  let f : L2Space unitSquareDomain := basis 0
  let h : L2Space unitSquareDomain := forwardOp basis κ smoothSignChangePsi 2 hbdd f
  obtain ⟨s₀, hs₀_sq, hs₀_abs, hs₀_mul⟩ := exists_signUnit μ₀
  let hNoisy : L2Space unitSquareDomain := h + (s₀ * δ) • basis 0
  have hh_eq : h = μ₀ • basis 0 := forwardOp_basis basis κ smoothSignChangePsi 2 hbdd 0
  have hNoisy_eq : hNoisy = (s₀ * (|μ₀| + δ)) • basis 0 := by
    have hc : μ₀ + s₀ * δ = s₀ * (|μ₀| + δ) := by
      calc μ₀ + s₀ * δ = s₀ ^ 2 * μ₀ + s₀ * δ := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * μ₀ + δ) := by ring
        _ = s₀ * (|μ₀| + δ) := by rw [hs₀_mul]
    calc hNoisy = μ₀ • basis 0 + (s₀ * δ) • basis 0 := by dsimp only [hNoisy]; rw [hh_eq]
      _ = (μ₀ + s₀ * δ) • basis 0 := (add_smul _ _ _).symm
      _ = (s₀ * (|μ₀| + δ)) • basis 0 := by rw [hc]
  have hnorm_hNoisy : ‖hNoisy‖ = |μ₀| + δ := by
    rw [hNoisy_eq, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul, hs₀_abs,
      one_mul, abs_of_pos (by linarith)]
  have hthresh : (2 : ℝ) * δ ^ (1 / 2 : ℝ) < ‖hNoisy‖ := by
    have h2K_lt : 2 * K < K ^ 2 := by nlinarith [hK4]
    rw [hδσ, hnorm_hNoisy]; change 2 * K < |μ₀| + K ^ 2; linarith
  have hne : hNoisy ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_hNoisy; linarith
  let α : ℝ := discrepancyParam basis κ heig.eigval_pos 2 hNoisy (2 * δ ^ (1 / 2 : ℝ))
  have hα : 0 < α := discrepancyParam_pos basis heig.eigval_pos 2 hne
    (mul_pos two_pos (Real.rpow_pos_of_pos hδ_pos _)) hthresh
  have hdisc : discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α = 2 * δ ^ (1 / 2 : ℝ) :=
    discrepancyVal_discrepancyParam basis heig.eigval_pos 2 hne
      (mul_pos two_pos (Real.rpow_pos_of_pos hδ_pos _)) hthresh
  have hdisc_single :
      discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α =
        (α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ))) * (|μ₀| + δ) := by
    have hsq : discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α ^ 2 =
        ((α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ))) * (|μ₀| + δ)) ^ 2 := by
      rw [discrepancyVal_sq_of_nonneg basis κ heig.eigval_nonneg 2 hNoisy hα.le]
      rw [tsum_eq_single 0]
      · rw [hNoisy_eq, map_smul, basis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self, mul_one, mul_pow, mul_pow, hs₀_sq, one_mul]
      · intro n hn
        rw [hNoisy_eq, map_smul, basis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply, Pi.single_eq_of_ne hn, mul_zero, zero_pow two_ne_zero, mul_zero]
    have hlhs_nn := discrepancyVal_nonneg basis κ heig.eigval_nonneg 2 hNoisy α
    have hrhs_nn : 0 ≤ (α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ))) * (|μ₀| + δ) :=
      mul_nonneg (div_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hκ0_pos.le 2)) (by positivity))
        (by linarith)
    exact (pow_left_inj₀ hlhs_nn hrhs_nn two_ne_zero).mp hsq
  have hwt_val : (1 + α * (κ 0) ^ (2 : ℝ))⁻¹ = (|μ₀| + δ - 2 * K) / (|μ₀| + δ) := by
    have hden_wt : 1 + α * (κ 0) ^ (2 : ℝ) ≠ 0 := by
      have : 0 ≤ α * (κ 0) ^ (2 : ℝ) := mul_nonneg hα.le (Real.rpow_nonneg hκ0_pos.le 2)
      linarith
    have hsub :
        1 - (1 + α * (κ 0) ^ (2 : ℝ))⁻¹ = α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ)) := by
      field_simp [hden_wt]; ring
    have heq2 : (α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ))) * (|μ₀| + δ) = 2 * K := by
      linarith [hdisc, hdisc_single, hδσ]
    have hμδ : |μ₀| + δ ≠ 0 := by linarith
    have heq3 : α * (κ 0) ^ (2 : ℝ) / (1 + α * (κ 0) ^ (2 : ℝ)) = (2 * K) / (|μ₀| + δ) :=
      (eq_div_iff hμδ).mpr heq2
    linarith [hsub, heq3, show 1 - (2 * K) / (|μ₀| + δ) = (|μ₀| + δ - 2 * K) / (|μ₀| + δ) by
      field_simp [hμδ]]
  have herr_lb : (K ^ 2 - 2 * K) / |μ₀| ≤
      ‖f - qrmRegularizer basis κ heig.eigval_pos smoothSignChangePsi 2 2 α C
        le_rfl hα hC_pos hC hNoisy‖ := by
    let err := f - qrmRegularizer basis κ heig.eigval_pos smoothSignChangePsi 2 2 α C
      le_rfl hα hC_pos hC hNoisy
    have herr_0 : |basis.repr err 0| = (K ^ 2 - 2 * K) / |μ₀| := by
      have hc0 : basis.repr err 0 =
          1 - ((1 + α * (κ 0) ^ (2 : ℝ)) * μ₀)⁻¹ * (s₀ * (|μ₀| + δ)) := by
        dsimp only [err]
        rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_qrmRegularizer, hNoisy_eq]
        simp only [f, map_smul, basis.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self, mul_one]
        rfl
      have hcalc : 1 - ((1 + α * (κ 0) ^ (2 : ℝ)) * μ₀)⁻¹ * (s₀ * (|μ₀| + δ)) =
          -(K ^ 2 - 2 * K) / |μ₀| := by
        rw [mul_inv, mul_comm (1 + α * (κ 0) ^ (2 : ℝ))⁻¹, mul_assoc, hwt_val]
        have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ by rw [h0] at hs₀_sq; norm_num at hs₀_sq
        have hs₀_div : μ₀⁻¹ * s₀ = |μ₀|⁻¹ := by
          rw [← hs₀_mul]
          field_simp [hμ₀_ne, hs₀_ne]
          nlinarith [hs₀_sq]
        have hμδ : |μ₀| + δ ≠ 0 := by linarith
        calc 1 - μ₀⁻¹ * (((|μ₀| + δ - 2 * K) / (|μ₀| + δ)) * (s₀ * (|μ₀| + δ)))
            = 1 - (μ₀⁻¹ * s₀) * (((|μ₀| + δ - 2 * K) / (|μ₀| + δ)) * (|μ₀| + δ)) := by ring
          _ = 1 - |μ₀|⁻¹ * (|μ₀| + δ - 2 * K) := by
              rw [hs₀_div, div_mul_cancel₀ _ hμδ]
          _ = -(K ^ 2 - 2 * K) / |μ₀| := by
              dsimp only [δ]; field_simp [hμ₀_pos.ne']; ring
      have hK_nn : 0 ≤ K ^ 2 - 2 * K := by nlinarith [hK4]
      rw [hc0, hcalc, neg_div, abs_neg, abs_of_nonneg (div_nonneg hK_nn hμ₀_pos.le)]
    have hnorm0 : |basis.repr err 0| ≤ ‖err‖ := by
      rw [basis.repr_apply_apply]
      simpa only [basis.orthonormal.1 0, one_mul] using
        abs_real_inner_le_norm (basis 0) err
    exact herr_0 ▸ hnorm0
  have hrhs_ub : C_apost * (κ 0) ^ (2 / (1 + 2 : ℝ)) * δ ^ (1 * (1 / 2 : ℝ) / (1 + 2 : ℝ)) +
      C_5 * (κ 0) * δ ^ (1 - (1 / 2 : ℝ)) ≤ M * K := by
    have hδ_16 : δ ^ (1 * (1 / 2 : ℝ) / (1 + 2 : ℝ)) ≤ K := by
      rw [← hδσ]
      exact Real.rpow_le_rpow_of_exponent_le hδ1.le (by norm_num)
    have hδ_12 : δ ^ (1 - (1 / 2 : ℝ)) = K := by
      rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num]; exact hδσ
    have h1 : C_apost * (κ 0) ^ (2 / (1 + 2 : ℝ)) * δ ^ (1 * (1 / 2 : ℝ) / (1 + 2 : ℝ)) ≤
        max C_apost 0 * (κ 0) ^ (2 / (1 + 2 : ℝ)) * K := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hκ0_pos.le _)) hδ_16 (Real.rpow_nonneg hδ_pos.le _) ?_
      exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hκ0_pos.le _)
    have h2 : C_5 * (κ 0) * δ ^ (1 - (1 / 2 : ℝ)) ≤ max C_5 0 * (κ 0) * K := by
      rw [hδ_12]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hκ0_pos.le)
        hK_pos.le
    dsimp only [M]
    linarith
  have hstrict : M * K < (K ^ 2 - 2 * K) / |μ₀| := by
    rw [lt_div_iff₀ hμ₀_pos]
    have hstep : |μ₀| * M + 2 < K := by linarith [hK_bd]
    have hmul : (|μ₀| * M + 2) * K < K * K := mul_lt_mul_of_pos_right hstep hK_pos
    have hsq : K ^ 2 = K * K := sq K
    linarith [hmul, hsq, show M * K * |μ₀| = |μ₀| * M * K by ring]
  have hnoise_le : ‖h - hNoisy‖ ≤ δ := by
    have hsub : h - hNoisy = -((s₀ * δ) • basis 0) := by dsimp only [hNoisy]; abel
    rw [hsub, norm_neg, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul,
      hs₀_abs, one_mul, abs_of_pos hδ_pos]
  have hf_mem : f ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  refine ⟨f, h, hNoisy, δ, α, hα, hδ1, hf_mem, rfl, hnoise_le, ?_, hthresh, hdisc,
    hrhs_ub.trans_lt (hstrict.trans_le herr_lb)⟩
  have h_le2 : δ ^ (1 / 2 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) := by
    linarith [Real.rpow_pos_of_pos hδ_pos (1 / 2 : ℝ)]
  exact h_le2.trans_lt hthresh

/-- Concrete joint non-vacuity witness on `unitSquareDomain = (0, 1)²` inhabiting strict
monotonicity of `discrepancyVal` and all a posteriori error estimate regimes ($0 < p < b - 2$ for
$b = 4, p = 1$; $p \ge b - 2$ for $b = 4, p = 4$; and $b = 2, p = 1, \sigma = 1/2$) with nonzero
source $f = \varphi_0$ and nonzero data. -/
theorem exists_unitSquareDomain_apost_witness :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2)
      (heig : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u)
      (f h hNoisy : L2Space unitSquareDomain)
      (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ examplePsi Real.pi n|))
      (C : ℝ) (hC_pos : 0 < C)
      (hC : ∀ n, C / (κ n) ^ 2 ≤ |modalEigenvalue κ examplePsi Real.pi n|)
      (δ ξ α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂),
      f ≠ 0 ∧ hNoisy ≠ 0 ∧ 0 < δ ∧ δ ≤ 1 ∧ 1 < ξ ∧
      h = forwardOp basis κ examplePsi Real.pi hbdd f ∧
      ‖h - hNoisy‖ ≤ δ ∧ ξ * δ ^ (1 / 2 : ℝ) < ‖hNoisy‖ ∧
      f ∈ sourceSet basis κ (κ 0) 1 ∧
      f ∈ sourceSet basis κ ((κ 0) ^ (4 : ℝ)) 4 ∧
      StrictMonoOn (discrepancyVal basis κ heig.eigval_nonneg 4 hNoisy) (Set.Ici 0) ∧
      discrepancyVal basis κ heig.eigval_nonneg 4 hNoisy α₁ = ξ * δ ∧
      discrepancyVal basis κ heig.eigval_nonneg 2 hNoisy α₂ = ξ * δ ^ (1 / 2 : ℝ) ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos examplePsi Real.pi 4 α₁ C
          (by norm_num) hα₁ hC_pos hC hNoisy‖ ≤
        (((ξ + 2) / C) ^ (1 / (1 + 2 : ℝ)) +
          (psiSupNorm examplePsi Real.pi / (ξ - 1)) ^ (2 / (1 + 2 : ℝ)) / C) *
          (κ 0) ^ (2 / (1 + 2 : ℝ)) * δ ^ (1 / (1 + 2 : ℝ)) ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos examplePsi Real.pi 4 α₁ C
          (by norm_num) hα₁ hC_pos hC hNoisy‖ ≤
        ((ξ + 2) / C) ^ (4 / (4 + 2 : ℝ)) * ((κ 0) ^ (4 : ℝ)) ^ (2 / (4 + 2 : ℝ)) *
            δ ^ (4 / (4 + 2 : ℝ)) +
          ((psiSupNorm examplePsi Real.pi / ((ξ - 1) * (κ 0) ^ (4 - 4 + 2 : ℝ))) ^ (2 / 4 : ℝ) /
              C) * ((κ 0) ^ (4 : ℝ)) ^ (2 / 4 : ℝ) * δ ^ ((4 - 2) / 4 : ℝ) ∧
      ‖f - qrmRegularizer basis κ heig.eigval_pos examplePsi Real.pi 2 α₂ C
          le_rfl hα₂ hC_pos hC hNoisy‖ ≤
        ((ξ + 2) / C) ^ (1 / (1 + 2 : ℝ)) * (κ 0) ^ (2 / (1 + 2 : ℝ)) *
            δ ^ (1 * (1 / 2 : ℝ) / (1 + 2 : ℝ)) +
          (psiSupNorm examplePsi Real.pi / (C * (ξ - 1) * (κ 0) ^ (1 : ℝ))) *
            κ 0 * δ ^ (1 - (1 / 2 : ℝ)) := by
  obtain ⟨basis, κ, u, heig, hκ0_pos, -⟩ := exists_unitSquareDomain_eigensystem
  have hψ : ContinuousOn examplePsi (Set.Icc 0 Real.pi) := continuous_examplePsi.continuousOn
  have hbdd := bddAbove_abs_modalEigenvalue heig.eigval_tendsto Real.pi_pos.le hψ
  obtain ⟨C, hC_pos, hC⟩ := exists_modalEigenvalue_lower_bound_of_piecewise Real.pi_pos hψ
    piecewiseAssumptionMain_examplePsi heig.eigval_zero_pos heig.eigval_mono
  let f : L2Space unitSquareDomain := basis 0
  let h : L2Space unitSquareDomain := forwardOp basis κ examplePsi Real.pi hbdd f
  let μ₀ : ℝ := modalEigenvalue κ examplePsi Real.pi 0
  have hμ₀_ne : μ₀ ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le (div_pos hC_pos (sq_pos_of_pos hκ0_pos)) (hC 0))
  have hμ₀_pos : 0 < |μ₀| := abs_pos.mpr hμ₀_ne
  obtain ⟨s₀, hs₀_sq, hs₀_abs, hs₀_mul⟩ := exists_signUnit μ₀
  let δ : ℝ := (1 / 4 : ℝ) * (|μ₀| / (|μ₀| + 1)) ^ 2
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    have hlt1 : |μ₀| / (|μ₀| + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h0 : 0 ≤ |μ₀| / (|μ₀| + 1) := by positivity
    nlinarith
  let hNoisy : L2Space unitSquareDomain := h + (s₀ * δ) • basis 0
  have hh_eq : h = μ₀ • basis 0 := forwardOp_basis basis κ examplePsi Real.pi hbdd 0
  have hNoisy_eq : hNoisy = (s₀ * (|μ₀| + δ)) • basis 0 := by
    have hc : μ₀ + s₀ * δ = s₀ * (|μ₀| + δ) := by
      calc μ₀ + s₀ * δ = s₀ ^ 2 * μ₀ + s₀ * δ := by rw [hs₀_sq, one_mul]
        _ = s₀ * (s₀ * μ₀ + δ) := by ring
        _ = s₀ * (|μ₀| + δ) := by rw [hs₀_mul]
    calc hNoisy = μ₀ • basis 0 + (s₀ * δ) • basis 0 := by dsimp only [hNoisy]; rw [hh_eq]
      _ = (μ₀ + s₀ * δ) • basis 0 := (add_smul _ _ _).symm
      _ = (s₀ * (|μ₀| + δ)) • basis 0 := by rw [hc]
  have hnorm_hNoisy : ‖hNoisy‖ = |μ₀| + δ := by
    rw [hNoisy_eq, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul, hs₀_abs,
      one_mul, abs_of_pos (by linarith)]
  have hδσ : δ ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * (|μ₀| / (|μ₀| + 1)) := by
    dsimp only [δ]
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_two (|μ₀| / (|μ₀| + 1)),
      ← Real.rpow_mul (by positivity), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one]
  let ξ : ℝ := 3 / 2
  have hthresh : ξ * δ ^ (1 / 2 : ℝ) < ‖hNoisy‖ := by
    rw [hδσ, hnorm_hNoisy]
    have hlt1 : |μ₀| / (|μ₀| + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hmul : ξ * ((1 / 2 : ℝ) * (|μ₀| / (|μ₀| + 1))) < |μ₀| := by
      have hdiv : |μ₀| / (|μ₀| + 1) < |μ₀| := div_lt_self hμ₀_pos (by linarith)
      dsimp only [ξ]; nlinarith
    linarith
  have hξδ : ξ * δ < ‖hNoisy‖ := by
    have hδ_le := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [Real.rpow_one] at hδ_le
    exact (mul_le_mul_of_nonneg_left hδ_le (by norm_num : (0 : ℝ) ≤ ξ)).trans_lt hthresh
  have hne_f : f ≠ 0 := basis.orthonormal.ne_zero 0
  have hne_hNoisy : hNoisy ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm_hNoisy; linarith
  have hnoise_le : ‖h - hNoisy‖ ≤ δ := by
    have hsub : h - hNoisy = -((s₀ * δ) • basis 0) := by dsimp only [hNoisy]; abel
    rw [hsub, norm_neg, norm_smul, basis.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_mul,
      hs₀_abs, one_mul, abs_of_pos hδ]
  have hf_mem1 : f ∈ sourceSet basis κ (κ 0) 1 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 1, Real.rpow_one]
    exact ⟨basis.memHilbertScale_basis κ 1 0, le_rfl⟩
  have hf_mem4 : f ∈ sourceSet basis κ ((κ 0) ^ (4 : ℝ)) 4 := by
    rw [mem_sourceSet_iff, basis.hilbertScaleNorm_basis hκ0_pos.le 4]
    exact ⟨basis.memHilbertScale_basis κ 4 0, le_rfl⟩
  have hϱ₄ : 0 < (κ 0) ^ (4 : ℝ) := Real.rpow_pos_of_pos hκ0_pos 4
  let α₁ : ℝ := discrepancyParam basis κ heig.eigval_pos 4 hNoisy (ξ * δ)
  let α₂ : ℝ := discrepancyParam basis κ heig.eigval_pos 2 hNoisy (ξ * δ ^ (1 / 2 : ℝ))
  have hgt1 := qrm_err_est_apost_gt_two heig Real.pi_pos hψ (by norm_num : (2 : ℝ) < 4)
    hδ hδ1 hκ0_pos one_pos (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < ξ)
    hC_pos hC hf_mem1 rfl hnoise_le hthresh
  have hgt4 := qrm_err_est_apost_gt_two heig Real.pi_pos hψ (by norm_num : (2 : ℝ) < 4)
    hδ hδ1 hϱ₄ (by norm_num : (0 : ℝ) < 4) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < ξ) hC_pos hC hf_mem4 rfl hnoise_le hthresh
  have heq2 := qrm_err_est_apost_eq_two heig Real.pi_pos hψ hδ hδ1 hκ0_pos one_pos
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < ξ) hC_pos hC hf_mem1 rfl
    hnoise_le hthresh
  have hα₁ : 0 < α₁ := discrepancyParam_pos basis heig.eigval_pos 4 hne_hNoisy
    (mul_pos (by norm_num : (0 : ℝ) < ξ) hδ) hξδ
  have hα₂ : 0 < α₂ := discrepancyParam_pos basis heig.eigval_pos 2 hne_hNoisy
    (mul_pos (by norm_num : (0 : ℝ) < ξ) (Real.rpow_pos_of_pos hδ _)) hthresh
  refine ⟨basis, κ, u, heig, f, h, hNoisy, hbdd, C, hC_pos, hC, δ, ξ, α₁, α₂, hα₁, hα₂,
    hne_f, hne_hNoisy, hδ, hδ1, by norm_num, rfl, hnoise_le, hthresh, hf_mem1, hf_mem4,
    strictMonoOn_discrepancyVal basis heig.eigval_pos 4 hne_hNoisy,
    hgt1.2.2.2.2.1, heq2.2.2.1, ?_, ?_, ?_⟩
  · simpa only [show (1 : ℝ) < 4 - 2 by norm_num, ↓reduceIte] using hgt1.2.2.2.2.2
  · simpa only [show ¬ (4 : ℝ) < 4 - 2 by norm_num, ↓reduceIte] using hgt4.2.2.2.2.2
  · exact heq2.2.2.2

end ApostCounterexamplesAndWitnesses

end Papers.arxiv_2304_08035
