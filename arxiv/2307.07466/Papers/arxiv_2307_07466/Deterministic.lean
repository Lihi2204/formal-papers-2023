module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masha Naslidnyk, Motonobu Kanagawa, Toni
   Karvonen, Maren Mahsereci, "Comparing Scale Parameter Estimators for Gaussian Process
   Interpolation with the Brownian Motion Prior: Leave-One-Out Cross Validation and Maximum
   Likelihood", arXiv:2307.07466 (v3), https://arxiv.org/abs/2307.07466, DOI:
   https://doi.org/10.1137/23M1586884. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07466.ExplicitPosterior
public import Papers.arxiv_2307_07466.FunctionSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Deterministic Asymptotic Rates in Hölder Spaces

This module formalizes Section 4.1, the deterministic half of
Section 4.3, Section 7.2,
and the deterministic half of Section 7.4 of `arXiv:2307.07466v3`:

1. **Asymptotic rates in $C^{l, \alpha}([0, T])$ under $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$**:
   all bounds in `\label{res:holder-spaces}`, and
   `\label{res:holder-spaces-icv}` hold unconditionally throughout the smooth regime
   $l + \alpha \ge 1 / 2$, including the exact Riemann-integral limit
   $N \hat{\sigma}_{\mathrm{ML}}^2 \to \int_0^T f'(x)^2 \, \mathrm{d}x$ and the tight
   $\Theta(N^{-1})$ ML rate for every non-zero $f \in C^{l, \alpha}([0, T])$ with $l \ge 1$ and
   $f(0) = 0$.
2. **Sharp quasi-uniform repair across all $l \ge 0, 0 < \alpha \le 1$**: under `IsQuasiUniform P`,
   all deterministic Hölder rate bounds hold across the entire parameter range $l \ge 0$ and
   $0 < \alpha \le 1$.
3. **Public counterexamples in the rough sub-regime $l = 0, 0 < \alpha < 1 / 2$**: when
   $2\alpha - 1 < 0$, upper-bounding only $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ permits
   clustered subintervals near $0$ on which $\hat{\sigma}_{\mathrm{ML}}^2$,
   $\hat{\sigma}_{\mathrm{ICV}}^2$, and $\hat{\sigma}_{\mathrm{CV}}^2$ grow at least as fast as
   $c N^2 \neq \mathcal{O}(N^{1 - 2\alpha})$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_07466.cvRateExp`, `Papers.arxiv_2307_07466.icvRateExp`:
  rate exponents in `\label{eq:holder-rates}` and `\label{eq:holder-rates-icv}`.
* `Papers.arxiv_2307_07466.sigmaSqCV_isBigO_of_memHolderSpace`,
  `Papers.arxiv_2307_07466.sigmaSqCV_isBigO_of_memHolderSpace_quasiUniform`,
  `Papers.arxiv_2307_07466.exists_counterexample_sigmaSqCV_holder_lt_half`:
  LOO-CV Hölder rates, quasi-uniform repair, and counterexample.
* `Papers.arxiv_2307_07466.tendsto_mul_sigmaSqML_integral_deriv_sq`,
  `Papers.arxiv_2307_07466.sigmaSqML_isTheta_inv_of_memHolderSpace`,
  `Papers.arxiv_2307_07466.sigmaSqML_isBigO_of_memHolderSpace`,
  `Papers.arxiv_2307_07466.sigmaSqML_isBigO_of_memHolderSpace_quasiUniform`,
  `Papers.arxiv_2307_07466.exists_counterexample_sigmaSqML_holder_lt_half`:
  Riemann-integral limit (`main.tex:640-649`), ML Hölder rates,
  quasi-uniform repair, and counterexample.
* `Papers.arxiv_2307_07466.sigmaSqICV_isBigO_of_memHolderSpace`,
  `Papers.arxiv_2307_07466.sigmaSqICV_isBigO_of_memHolderSpace_quasiUniform`,
  `Papers.arxiv_2307_07466.exists_counterexample_sigmaSqICV_holder_lt_half`:
  ICV Hölder rates, quasi-uniform repair, and counterexample.

## Source correspondence

* `main.tex` (`arXiv:2307.07466v3`):
  * `\label{res:holder-spaces}` (`main.tex:581-594`), `\label{res:holder-spaces-ml}`
    (`main.tex:603-614`), Remark (`main.tex:640-649`), `\label{res:holder-spaces-icv}`
    (`main.tex:797-807`), Section 7.2.1–7.2.4 (`main.tex:1158-1252`), and Section 7.4
    (`main.tex:1439-1456`).

## Formalization Notes

See `README.md#formalization-notes` for the quasi-uniformity repair and public counterexample
theorems in the rough
sub-regime $l = 0, 0 < \alpha < 1 / 2$ of `\label{res:holder-spaces}`, and
`\label{res:holder-spaces-icv}`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Asymptotics BigOperators NNReal Topology

namespace Papers.arxiv_2307_07466

/-! ### 1. Pointwise estimates on boundary, interior, and ML sums -/

section PointwiseBounds

private lemma add_sq_le_two_mul_add_sq (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private lemma sub_sq_le_two_mul_add_sq (a b : ℝ) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b)]

private lemma cvBoundaryLeft_le_holder {T : ℝ} {N : ℕ} (hN : 2 ≤ N) {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) {α L : ℝ≥0} {f : ℝ → ℝ}
    (hL : HolderOnWith L α f (Icc 0 T)) (hf0 : f 0 = 0) :
    0 ≤ cvBoundaryLeft (obsPts P) f ∧
      cvBoundaryLeft (obsPts P) f ≤
        (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
          (stepSize P ⟨1, hN⟩ ^ (2 * (α : ℝ) - 1) +
            stepSize P ⟨0, by omega⟩ ^ (2 * (α : ℝ) - 1)) := by
  let x₁ := P ⟨1, by omega⟩
  let x₂ := P ⟨2, by omega⟩
  have hx₁_pos : 0 < x₁ := obsPts_pos hP ⟨0, by omega⟩
  have hx₂_pos : 0 < x₂ := obsPts_pos hP ⟨1, hN⟩
  have hd₀_eq : stepSize P ⟨0, by omega⟩ = x₁ := by
    simp [stepSize_apply, x₁, Fin.succ, Fin.castSucc, hP.2.1]
  have hd₁_eq : stepSize P ⟨1, hN⟩ = x₂ - x₁ := by
    simp [stepSize_apply, x₁, x₂, Fin.succ, Fin.castSucc]
  have hd₁_pos : 0 < x₂ - x₁ := hd₁_eq ▸ stepSize_pos hP ⟨1, hN⟩
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < (N : ℝ) * (x₁ * x₂ * (x₂ - x₁)) := by positivity
  rw [cvBoundaryLeft_of_ge hN]
  simp only [obsPts_apply, Fin.succ]
  change 0 ≤ ((x₂ * f x₁ - x₁ * f x₂) ^ 2) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) ∧
    ((x₂ * f x₁ - x₁ * f x₂) ^ 2) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) ≤ _
  refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_⟩
  have hid : x₂ * f x₁ - x₁ * f x₂ = x₁ * (f x₁ - f x₂) + (x₂ - x₁) * (f x₁ - f 0) := by
    rw [hf0]; ring
  have hdiff1 : (f x₁ - f x₂) ^ 2 ≤ (L : ℝ) ^ 2 * (x₂ - x₁) ^ (2 * (α : ℝ)) := by
    have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP ⟨1, by omega⟩)
      (mem_Icc_of_isIntervalPartition hP ⟨2, by omega⟩)
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x₁ x₂, abs_of_nonneg hd₁_pos.le] at hd
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((x₂ - x₁) ^ (α : ℝ)),
      ← Real.rpow_mul hd₁_pos.le] at hsq
    simpa [mul_comm (α : ℝ) 2] using hsq
  have hdiff0 : (f x₁ - f 0) ^ 2 ≤ (L : ℝ) ^ 2 * x₁ ^ (2 * (α : ℝ)) := by
    have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP ⟨1, by omega⟩)
      ⟨le_rfl, hx₁_pos.le.trans (mem_Icc_of_isIntervalPartition hP ⟨1, by omega⟩).2⟩
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx₁_pos.le] at hd
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (x₁ ^ (α : ℝ)),
      ← Real.rpow_mul hx₁_pos.le] at hsq
    simpa [mul_comm (α : ℝ) 2] using hsq
  have hnum : (x₂ * f x₁ - x₁ * f x₂) ^ 2 ≤
      2 * (L : ℝ) ^ 2 * (x₁ ^ 2 * (x₂ - x₁) ^ (2 * (α : ℝ)) +
        (x₂ - x₁) ^ 2 * x₁ ^ (2 * (α : ℝ))) := by
    rw [hid]
    calc (x₁ * (f x₁ - f x₂) + (x₂ - x₁) * (f x₁ - f 0)) ^ 2
        ≤ 2 * ((x₁ * (f x₁ - f x₂)) ^ 2 + ((x₂ - x₁) * (f x₁ - f 0)) ^ 2) :=
          add_sq_le_two_mul_add_sq _ _
      _ = 2 * (x₁ ^ 2 * (f x₁ - f x₂) ^ 2 + (x₂ - x₁) ^ 2 * (f x₁ - f 0) ^ 2) := by ring
      _ ≤ 2 * (x₁ ^ 2 * ((L : ℝ) ^ 2 * (x₂ - x₁) ^ (2 * (α : ℝ))) +
            (x₂ - x₁) ^ 2 * ((L : ℝ) ^ 2 * x₁ ^ (2 * (α : ℝ)))) := by gcongr
      _ = 2 * (L : ℝ) ^ 2 * (x₁ ^ 2 * (x₂ - x₁) ^ (2 * (α : ℝ)) +
            (x₂ - x₁) ^ 2 * x₁ ^ (2 * (α : ℝ))) := by ring
  rw [hd₀_eq, hd₁_eq]
  calc ((x₂ * f x₁ - x₁ * f x₂) ^ 2) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁)))
      ≤ (2 * (L : ℝ) ^ 2 * (x₁ ^ 2 * (x₂ - x₁) ^ (2 * (α : ℝ)) +
          (x₂ - x₁) ^ 2 * x₁ ^ (2 * (α : ℝ)))) / ((N : ℝ) * (x₁ * x₂ * (x₂ - x₁))) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
          ((x₁ / x₂) * (x₂ - x₁) ^ (2 * (α : ℝ) - 1) +
            ((x₂ - x₁) / x₂) * x₁ ^ (2 * (α : ℝ) - 1)) := by
        have hr1 : (x₂ - x₁) ^ (2 * (α : ℝ)) = (x₂ - x₁) ^ (2 * (α : ℝ) - 1) * (x₂ - x₁) := by
          rw [← Real.rpow_add_one hd₁_pos.ne', sub_add_cancel]
        have hr2 : x₁ ^ (2 * (α : ℝ)) = x₁ ^ (2 * (α : ℝ) - 1) * x₁ := by
          rw [← Real.rpow_add_one hx₁_pos.ne', sub_add_cancel]
        rw [hr1, hr2]
        field_simp [hNR_pos.ne', hx₁_pos.ne', hx₂_pos.ne', hd₁_pos.ne']
    _ ≤ (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
          (1 * (x₂ - x₁) ^ (2 * (α : ℝ) - 1) + 1 * x₁ ^ (2 * (α : ℝ) - 1)) := by
        have h1 : x₁ / x₂ ≤ 1 := (div_le_one hx₂_pos).mpr (by linarith)
        have h2 : (x₂ - x₁) / x₂ ≤ 1 := (div_le_one hx₂_pos).mpr (by linarith)
        gcongr
    _ = (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
          ((x₂ - x₁) ^ (2 * (α : ℝ) - 1) + x₁ ^ (2 * (α : ℝ) - 1)) := by ring

private lemma cvBoundaryRight_le_holder {T : ℝ} {N : ℕ} (hN : 2 ≤ N) {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) {α L : ℝ≥0} {f : ℝ → ℝ}
    (hL : HolderOnWith L α f (Icc 0 T)) :
    0 ≤ cvBoundaryRight (obsPts P) f ∧
      cvBoundaryRight (obsPts P) f ≤
        ((L : ℝ) ^ 2 / (N : ℝ)) * stepSize P ⟨N - 1, by omega⟩ ^ (2 * (α : ℝ) - 1) := by
  let nLast : Fin N := ⟨N - 1, by omega⟩
  have hstep_eq : stepSize P nLast = obsPts P ⟨N - 1, by omega⟩ - obsPts P ⟨N - 2, by omega⟩ := by
    have hc : nLast.castSucc = (⟨N - 2, by omega⟩ : Fin N).succ := Fin.ext (by dsimp [nLast]; omega)
    rw [stepSize_apply, hc, obsPts_apply, obsPts_apply]
  have hd_pos : 0 < stepSize P nLast := stepSize_pos hP nLast
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [cvBoundaryRight_of_ge hN, ← hstep_eq]
  refine ⟨div_nonneg (sq_nonneg _) (mul_pos hNR_pos hd_pos).le, ?_⟩
  have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP (⟨N - 1, by omega⟩ : Fin N).succ)
    (mem_Icc_of_isIntervalPartition hP (⟨N - 2, by omega⟩ : Fin N).succ)
  rw [Real.dist_eq, Real.dist_eq, ← obsPts_apply P, ← obsPts_apply P, ← hstep_eq,
    abs_of_nonneg hd_pos.le] at hd
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, ← Real.rpow_two (stepSize P nLast ^ (α : ℝ)),
    ← Real.rpow_mul hd_pos.le, mul_comm (α : ℝ) 2] at hsq
  calc (f (obsPts P ⟨N - 1, by omega⟩) - f (obsPts P ⟨N - 2, by omega⟩)) ^ 2 /
          ((N : ℝ) * stepSize P nLast)
      ≤ ((L : ℝ) ^ 2 * stepSize P nLast ^ (2 * (α : ℝ))) / ((N : ℝ) * stepSize P nLast) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsq) (mul_pos hNR_pos hd_pos).le
    _ = ((L : ℝ) ^ 2 / (N : ℝ)) * stepSize P nLast ^ (2 * (α : ℝ) - 1) := by
        have hr : stepSize P nLast ^ (2 * (α : ℝ)) =
            stepSize P nLast ^ (2 * (α : ℝ) - 1) * stepSize P nLast := by
          rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
        rw [hr]
        field_simp [hNR_pos.ne', hd_pos.ne']

private lemma cvInteriorSum_le_holder_zero {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) {α L : ℝ≥0} {f : ℝ → ℝ}
    (hL : HolderOnWith L α f (Icc 0 T)) :
    0 ≤ cvInteriorSum (obsPts P) f ∧
      cvInteriorSum (obsPts P) f ≤
        (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
          ∑ n : Fin N,
            (if hn : 0 < n.1 ∧ n.1 + 1 < N then
              stepSize P ⟨n.1 + 1, hn.2⟩ ^ (2 * (α : ℝ) - 1) +
                stepSize P n ^ (2 * (α : ℝ) - 1)
            else 0) := by
  have hterm (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
      0 ≤ cvInteriorTerm (obsPts P) f n hn0 hn1 ∧
        cvInteriorTerm (obsPts P) f n hn0 hn1 ≤
          2 * (L : ℝ) ^ 2 * (stepSize P ⟨n.1 + 1, hn1⟩ ^ (2 * (α : ℝ) - 1) +
            stepSize P n ^ (2 * (α : ℝ) - 1)) := by
    let nNext : Fin N := ⟨n.1 + 1, hn1⟩
    have hdPrev_eq : obsPts P n - obsPts P ⟨n.1 - 1, by omega⟩ = stepSize P n := by
      have hc : n.castSucc = (⟨n.1 - 1, by omega⟩ : Fin N).succ := Fin.ext (by dsimp; omega)
      rw [stepSize_apply, hc, obsPts_apply, obsPts_apply]
    have hdNext_eq : obsPts P nNext - obsPts P n = stepSize P nNext := by
      have hc : nNext.castSucc = n.succ := Fin.ext rfl
      rw [stepSize_apply, hc, obsPts_apply, obsPts_apply]
    have hd1 : 0 < stepSize P n := stepSize_pos hP n
    have hd2 : 0 < stepSize P nNext := stepSize_pos hP nNext
    have hden_pos : 0 < (stepSize P nNext + stepSize P n) * stepSize P nNext * stepSize P n := by
      positivity
    rw [cvInteriorTerm_def, hdPrev_eq]
    change 0 ≤ ((stepSize P n * (f (obsPts P nNext) - f (obsPts P n)) -
        (obsPts P nNext - obsPts P n) *
          (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩))) ^ 2) /
        (((obsPts P nNext - obsPts P n) + stepSize P n) *
          (obsPts P nNext - obsPts P n) * stepSize P n) ∧ _
    rw [hdNext_eq]
    refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_⟩
    have hf1 : (f (obsPts P nNext) - f (obsPts P n)) ^ 2 ≤
        (L : ℝ) ^ 2 * stepSize P nNext ^ (2 * (α : ℝ)) := by
      have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP nNext.succ)
        (mem_Icc_of_isIntervalPartition hP n.succ)
      rw [Real.dist_eq, Real.dist_eq, ← obsPts_apply P, ← obsPts_apply P, hdNext_eq,
        abs_of_nonneg hd2.le] at hd
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs, mul_pow, ← Real.rpow_two (stepSize P nNext ^ (α : ℝ)),
        ← Real.rpow_mul hd2.le, mul_comm (α : ℝ) 2] at hsq
      exact_mod_cast hsq
    have hf2 : (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩)) ^ 2 ≤
        (L : ℝ) ^ 2 * stepSize P n ^ (2 * (α : ℝ)) := by
      have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP n.succ)
        (mem_Icc_of_isIntervalPartition hP (⟨n.1 - 1, by omega⟩ : Fin N).succ)
      rw [Real.dist_eq, Real.dist_eq, ← obsPts_apply P, ← obsPts_apply P, hdPrev_eq,
        abs_of_nonneg hd1.le] at hd
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs, mul_pow, ← Real.rpow_two (stepSize P n ^ (α : ℝ)),
        ← Real.rpow_mul hd1.le, mul_comm (α : ℝ) 2] at hsq
      exact_mod_cast hsq
    have hnum : (stepSize P n * (f (obsPts P nNext) - f (obsPts P n)) -
        stepSize P nNext * (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩))) ^ 2 ≤
        2 * (L : ℝ) ^ 2 * (stepSize P n ^ 2 * stepSize P nNext ^ (2 * (α : ℝ)) +
          stepSize P nNext ^ 2 * stepSize P n ^ (2 * (α : ℝ))) := by
      calc (stepSize P n * (f (obsPts P nNext) - f (obsPts P n)) -
              stepSize P nNext * (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩))) ^ 2
          ≤ 2 * ((stepSize P n * (f (obsPts P nNext) - f (obsPts P n))) ^ 2 +
              (stepSize P nNext * (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩))) ^ 2) :=
            sub_sq_le_two_mul_add_sq _ _
        _ = 2 * (stepSize P n ^ 2 * (f (obsPts P nNext) - f (obsPts P n)) ^ 2 +
              stepSize P nNext ^ 2 *
                (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩)) ^ 2) := by ring
        _ ≤ 2 * (stepSize P n ^ 2 * ((L : ℝ) ^ 2 * stepSize P nNext ^ (2 * (α : ℝ))) +
              stepSize P nNext ^ 2 * ((L : ℝ) ^ 2 * stepSize P n ^ (2 * (α : ℝ)))) := by gcongr
        _ = 2 * (L : ℝ) ^ 2 * (stepSize P n ^ 2 * stepSize P nNext ^ (2 * (α : ℝ)) +
              stepSize P nNext ^ 2 * stepSize P n ^ (2 * (α : ℝ))) := by ring
    calc ((stepSize P n * (f (obsPts P nNext) - f (obsPts P n)) -
            stepSize P nNext * (f (obsPts P n) - f (obsPts P ⟨n.1 - 1, by omega⟩))) ^ 2) /
          ((stepSize P nNext + stepSize P n) * stepSize P nNext * stepSize P n)
        ≤ (2 * (L : ℝ) ^ 2 * (stepSize P n ^ 2 * stepSize P nNext ^ (2 * (α : ℝ)) +
            stepSize P nNext ^ 2 * stepSize P n ^ (2 * (α : ℝ)))) /
            ((stepSize P nNext + stepSize P n) * stepSize P nNext * stepSize P n) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = 2 * (L : ℝ) ^ 2 *
            ((stepSize P n / (stepSize P nNext + stepSize P n)) *
              stepSize P nNext ^ (2 * (α : ℝ) - 1) +
            (stepSize P nNext / (stepSize P nNext + stepSize P n)) *
              stepSize P n ^ (2 * (α : ℝ) - 1)) := by
          have hr1 : stepSize P nNext ^ (2 * (α : ℝ)) =
              stepSize P nNext ^ (2 * (α : ℝ) - 1) * stepSize P nNext := by
            rw [← Real.rpow_add_one hd2.ne', sub_add_cancel]
          have hr2 : stepSize P n ^ (2 * (α : ℝ)) =
              stepSize P n ^ (2 * (α : ℝ) - 1) * stepSize P n := by
            rw [← Real.rpow_add_one hd1.ne', sub_add_cancel]
          rw [hr1, hr2]
          field_simp [hd1.ne', hd2.ne', (add_pos hd2 hd1).ne']
      _ ≤ 2 * (L : ℝ) ^ 2 *
            (1 * stepSize P nNext ^ (2 * (α : ℝ) - 1) +
              1 * stepSize P n ^ (2 * (α : ℝ) - 1)) := by
          have h1 : stepSize P n / (stepSize P nNext + stepSize P n) ≤ 1 :=
            (div_le_one (add_pos hd2 hd1)).mpr (by linarith)
          have h2 : stepSize P nNext / (stepSize P nNext + stepSize P n) ≤ 1 :=
            (div_le_one (add_pos hd2 hd1)).mpr (by linarith)
          gcongr
      _ = 2 * (L : ℝ) ^ 2 *
            (stepSize P nNext ^ (2 * (α : ℝ) - 1) + stepSize P n ^ (2 * (α : ℝ) - 1)) := by ring
  rw [cvInteriorSum_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ ↦ by
      split_ifs with hn
      · exact (hterm n hn.1 hn.2).1
      · exact le_rfl) (Nat.cast_nonneg N), ?_⟩
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  split_ifs with hn
  · exact (hterm n hn.1 hn.2).2
  · simp

/-- Mean-value helper on `[a, b] ⊆ [0, T]` expressed via `derivWithin f (Icc 0 T)`. -/
private lemma exists_derivWithin_eq_slope {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) :
    ∃ ξ ∈ Ioo a b, f b - f a = derivWithin f (Icc 0 T) ξ * (b - a) := by
  have hu : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hsub : Icc a b ⊆ Icc 0 T := fun z hz ↦ ⟨ha.trans hz.1, hz.2.trans hb⟩
  have hcont : ContinuousOn f (Icc a b) := hf.continuousOn.mono hsub
  have hda (z : ℝ) (hz : z ∈ Ioo a b) : DifferentiableAt ℝ f z :=
    (hf.differentiableOn one_ne_zero z (hsub ⟨hz.1.le, hz.2.le⟩)).differentiableAt
      (Icc_mem_nhds (lt_of_le_of_lt ha hz.1) (lt_of_lt_of_le hz.2 hb))
  obtain ⟨ξ, hξ, hslope⟩ :=
    exists_deriv_eq_slope f hab hcont fun z hz ↦ (hda z hz).differentiableWithinAt
  have hdw : derivWithin f (Icc 0 T) ξ = deriv f ξ :=
    (hda ξ hξ).hasDerivAt.hasDerivWithinAt.derivWithin (hu ξ (hsub ⟨hξ.1.le, hξ.2.le⟩))
  refine ⟨ξ, hξ, ?_⟩
  rw [hdw, hslope, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']

/-- Mean-value interior estimate for $f \in C^{1, \alpha}([0, T])$:
`cvInteriorSum (obsPts P) f ≤ (L^2 * 2^{2α}) * meshSize P ^ (1 + 2α)` with no lower-step
hypothesis. -/
private lemma cvInteriorSum_le_holder_one {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    {P : Fin (N + 1) → ℝ} (hP : IsIntervalPartition T N P) {α L : ℝ≥0} {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Icc 0 T))
    (hL : HolderOnWith L α (derivWithin f (Icc 0 T)) (Icc 0 T)) :
    0 ≤ cvInteriorSum (obsPts P) f ∧
      cvInteriorSum (obsPts P) f ≤
        ((L : ℝ) ^ 2 * 2 ^ (2 * (α : ℝ))) * meshSize P ^ (1 + 2 * (α : ℝ)) := by
  have hm_pos : 0 < meshSize P := meshSize_pos hN hP
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm (n : Fin N) (hn0 : 0 < n.1) (hn1 : n.1 + 1 < N) :
      0 ≤ cvInteriorTerm (obsPts P) f n hn0 hn1 ∧
        cvInteriorTerm (obsPts P) f n hn0 hn1 ≤
          ((L : ℝ) ^ 2 * 2 ^ (2 * (α : ℝ))) * meshSize P ^ (1 + 2 * (α : ℝ)) := by
    let nPrev : Fin N := ⟨n.1 - 1, by omega⟩
    let nNext : Fin N := ⟨n.1 + 1, hn1⟩
    have hdPrev_eq : obsPts P n - obsPts P nPrev = stepSize P n := by
      have hc : n.castSucc = nPrev.succ := Fin.ext (by dsimp [nPrev]; omega)
      rw [stepSize_apply, hc, obsPts_apply, obsPts_apply]
    have hdNext_eq : obsPts P nNext - obsPts P n = stepSize P nNext := by
      have hc : nNext.castSucc = n.succ := Fin.ext rfl
      rw [stepSize_apply, hc, obsPts_apply, obsPts_apply]
    have hd1 : 0 < stepSize P n := stepSize_pos hP n
    have hd2 : 0 < stepSize P nNext := stepSize_pos hP nNext
    have hden_pos : 0 < (stepSize P nNext + stepSize P n) * stepSize P nNext * stepSize P n := by
      positivity
    obtain ⟨ξ₁, hξ₁, hmv₁⟩ := exists_derivWithin_eq_slope hT hf_c1
      (mem_Icc_of_isIntervalPartition hP nPrev.succ).1
      (strictMono_obsPts hP (Fin.mk_lt_mk.mpr (by omega)))
      (mem_Icc_of_isIntervalPartition hP n.succ).2
    obtain ⟨ξ₂, hξ₂, hmv₂⟩ := exists_derivWithin_eq_slope hT hf_c1
      (mem_Icc_of_isIntervalPartition hP n.succ).1
      (strictMono_obsPts hP (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n.1)))
      (mem_Icc_of_isIntervalPartition hP nNext.succ).2
    change f (obsPts P n) - f (obsPts P nPrev) =
      derivWithin f (Icc 0 T) ξ₁ * (obsPts P n - obsPts P nPrev) at hmv₁
    change f (obsPts P nNext) - f (obsPts P n) =
      derivWithin f (Icc 0 T) ξ₂ * (obsPts P nNext - obsPts P n) at hmv₂
    rw [hdPrev_eq] at hmv₁
    rw [hdNext_eq] at hmv₂
    rw [cvInteriorTerm_def]
    change 0 ≤ (((obsPts P n - obsPts P nPrev) * (f (obsPts P nNext) - f (obsPts P n)) -
        (obsPts P nNext - obsPts P n) * (f (obsPts P n) - f (obsPts P nPrev))) ^ 2) /
        (((obsPts P nNext - obsPts P n) + (obsPts P n - obsPts P nPrev)) *
          (obsPts P nNext - obsPts P n) * (obsPts P n - obsPts P nPrev)) ∧ _
    rw [hdPrev_eq, hdNext_eq]
    refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_⟩
    rw [hmv₁, hmv₂]
    have hξ₁_mem : ξ₁ ∈ Icc 0 T :=
      ⟨(mem_Icc_of_isIntervalPartition hP nPrev.succ).1.trans hξ₁.1.le,
        hξ₁.2.le.trans (mem_Icc_of_isIntervalPartition hP n.succ).2⟩
    have hξ₂_mem : ξ₂ ∈ Icc 0 T :=
      ⟨(mem_Icc_of_isIntervalPartition hP n.succ).1.trans hξ₂.1.le,
        hξ₂.2.le.trans (mem_Icc_of_isIntervalPartition hP nNext.succ).2⟩
    have hξ_lt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
    have hξ_diff : ξ₂ - ξ₁ ≤ 2 * meshSize P := by
      have hξ₁_lo : obsPts P nPrev < ξ₁ := hξ₁.1
      have hξ₂_hi : ξ₂ < obsPts P nNext := hξ₂.2
      have h1 : ξ₂ - ξ₁ ≤ stepSize P nNext + stepSize P n := by
        linarith [hξ₁_lo, hξ₂_hi, hdPrev_eq, hdNext_eq]
      linarith [stepSize_le_meshSize P n, stepSize_le_meshSize P nNext]
    have hdf' : (derivWithin f (Icc 0 T) ξ₂ - derivWithin f (Icc 0 T) ξ₁) ^ 2 ≤
        (L : ℝ) ^ 2 * (2 * meshSize P) ^ (2 * (α : ℝ)) := by
      have hd := hL.dist_le hξ₂_mem hξ₁_mem
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_lt)] at hd
      have hle_m : (ξ₂ - ξ₁) ^ (α : ℝ) ≤ (2 * meshSize P) ^ (α : ℝ) :=
        Real.rpow_le_rpow (sub_pos.mpr hξ_lt).le hξ_diff α.coe_nonneg
      have hd' : |derivWithin f (Icc 0 T) ξ₂ - derivWithin f (Icc 0 T) ξ₁| ≤
          (L : ℝ) * (2 * meshSize P) ^ (α : ℝ) :=
        hd.trans (mul_le_mul_of_nonneg_left hle_m L.coe_nonneg)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hd' 2
      rw [sq_abs, mul_pow, ← Real.rpow_two ((2 * meshSize P) ^ (α : ℝ)),
        ← Real.rpow_mul (by positivity), mul_comm (α : ℝ) 2] at hsq
      exact hsq
    have hsimp : ((stepSize P n * (derivWithin f (Icc 0 T) ξ₂ * stepSize P nNext) -
          stepSize P nNext * (derivWithin f (Icc 0 T) ξ₁ * stepSize P n)) ^ 2) /
        ((stepSize P nNext + stepSize P n) * stepSize P nNext * stepSize P n) =
        (stepSize P nNext / (stepSize P nNext + stepSize P n)) * stepSize P n *
          (derivWithin f (Icc 0 T) ξ₂ - derivWithin f (Icc 0 T) ξ₁) ^ 2 := by
      field_simp [hd1.ne', hd2.ne', (add_pos hd2 hd1).ne']
    rw [hsimp]
    have hfrac : stepSize P nNext / (stepSize P nNext + stepSize P n) ≤ 1 :=
      (div_le_one (add_pos hd2 hd1)).mpr (by linarith)
    calc (stepSize P nNext / (stepSize P nNext + stepSize P n)) * stepSize P n *
            (derivWithin f (Icc 0 T) ξ₂ - derivWithin f (Icc 0 T) ξ₁) ^ 2
        ≤ 1 * meshSize P * ((L : ℝ) ^ 2 * (2 * meshSize P) ^ (2 * (α : ℝ))) := by
          have h12 : (stepSize P nNext / (stepSize P nNext + stepSize P n)) * stepSize P n ≤
              1 * meshSize P :=
            mul_le_mul hfrac (stepSize_le_meshSize P n) hd1.le zero_le_one
          exact mul_le_mul h12 hdf' (sq_nonneg _) (by positivity)
      _ = ((L : ℝ) ^ 2 * 2 ^ (2 * (α : ℝ))) * meshSize P ^ (1 + 2 * (α : ℝ)) := by
          rw [Real.mul_rpow zero_le_two hm_pos.le, Real.rpow_add hm_pos, Real.rpow_one]
          ring
  rw [cvInteriorSum_def]
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ ↦ by
      split_ifs with hn
      · exact (hterm n hn.1 hn.2).1
      · exact le_rfl) hNR_pos.le, ?_⟩
  set B : ℝ := ((L : ℝ) ^ 2 * 2 ^ (2 * (α : ℝ))) * meshSize P ^ (1 + 2 * (α : ℝ))
  have hB_nn : 0 ≤ B := by positivity
  rw [div_le_iff₀ hNR_pos]
  calc (∑ n : Fin N, if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm (obsPts P) f n hn.1 hn.2 else 0)
      ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun n _ ↦ by
        split_ifs with hn
        · exact (hterm n hn.1 hn.2).2
        · exact hB_nn
    _ = B * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma sigmaSqML_le_holder_zero {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) {β L : ℝ≥0} {f : ℝ → ℝ}
    (hL : HolderOnWith L β f (Icc 0 T)) (hf0 : f 0 = 0) :
    0 ≤ sigmaSqML (obsPts P) f ∧
      sigmaSqML (obsPts P) f ≤
        ((L : ℝ) ^ 2 / (N : ℝ)) * ∑ n : Fin N, stepSize P n ^ (2 * (β : ℝ) - 1) := by
  rw [sigmaSqML_eq_explicit (obsPts_pos hP) (strictMono_obsPts hP) hf0]
  simp only [extPt_obsPts hP.2.1, extStep_obsPts hP.2.1]
  refine ⟨div_nonneg (Finset.sum_nonneg fun n _ ↦
      div_nonneg (sq_nonneg _) (stepSize_pos hP n).le) (Nat.cast_nonneg N), ?_⟩
  rw [div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hd_pos : 0 < stepSize P n := stepSize_pos hP n
  have hd := hL.dist_le (mem_Icc_of_isIntervalPartition hP n.succ)
    (mem_Icc_of_isIntervalPartition hP n.castSucc)
  rw [Real.dist_eq, Real.dist_eq, ← stepSize_apply P n, abs_of_nonneg hd_pos.le] at hd
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, ← Real.rpow_two (stepSize P n ^ (β : ℝ)),
    ← Real.rpow_mul hd_pos.le, mul_comm (β : ℝ) 2] at hsq
  calc (f (P n.succ) - f (P n.castSucc)) ^ 2 / stepSize P n
      ≤ ((L : ℝ) ^ 2 * stepSize P n ^ (2 * (β : ℝ))) / stepSize P n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hsq) hd_pos.le
    _ = (L : ℝ) ^ 2 * stepSize P n ^ (2 * (β : ℝ) - 1) := by
        have hr : stepSize P n ^ (2 * (β : ℝ)) =
            stepSize P n ^ (2 * (β : ℝ) - 1) * stepSize P n := by
          rw [← Real.rpow_add_one hd_pos.ne', sub_add_cancel]
        rw [hr, mul_div_assoc, mul_div_cancel_right₀ _ hd_pos.ne']

end PointwiseBounds

/-! ### 2. Asymptotic rates in Hölder spaces $C^{l, \alpha}([0, T])$ -/

section DeterministicRates

/-- Rate exponent $r_{\mathrm{CV}}(l, \alpha)$ in $\hat{\sigma}_{\mathrm{CV}}^2 =
\mathcal{O}(N^{-r_{\mathrm{CV}}(l, \alpha)})$. -/
def cvRateExp (l : ℕ) (α : ℝ≥0) : ℝ :=
  if l = 0 then 2 * (α : ℝ) - 1
  else if l = 1 then min (1 + 2 * (α : ℝ)) 2
  else 2

@[simp]
lemma cvRateExp_zero (α : ℝ≥0) : cvRateExp 0 α = 2 * (α : ℝ) - 1 := by rfl

@[simp]
lemma cvRateExp_one (α : ℝ≥0) : cvRateExp 1 α = min (1 + 2 * (α : ℝ)) 2 := by rfl

lemma cvRateExp_of_two_le {l : ℕ} (hl : 2 ≤ l) (α : ℝ≥0) : cvRateExp l α = 2 := by
  simp [cvRateExp, show l ≠ 0 by omega, show l ≠ 1 by omega]

/-- Rate exponent $r_{\mathrm{ICV}}(l, \alpha)$ in $\hat{\sigma}_{\mathrm{ICV}}^2 =
\mathcal{O}(N^{-r_{\mathrm{ICV}}(l, \alpha)})$. -/
def icvRateExp (l : ℕ) (α : ℝ≥0) : ℝ :=
  if l = 0 then 2 * (α : ℝ) - 1
  else if l = 1 then 1 + 2 * (α : ℝ)
  else 3

@[simp]
lemma icvRateExp_zero (α : ℝ≥0) : icvRateExp 0 α = 2 * (α : ℝ) - 1 := by rfl

@[simp]
lemma icvRateExp_one (α : ℝ≥0) : icvRateExp 1 α = 1 + 2 * (α : ℝ) := by rfl

lemma icvRateExp_of_two_le {l : ℕ} (hl : 2 ≤ l) (α : ℝ≥0) : icvRateExp l α = 3 := by
  simp [icvRateExp, show l ≠ 0 by omega, show l ≠ 1 by omega]

private lemma inv_nat_rpow_eq {N : ℕ} (p : ℝ) : ((N : ℝ)⁻¹) ^ p = (N : ℝ) ^ (-p) := by
  rw [Real.inv_rpow (Nat.cast_nonneg N), Real.rpow_neg (Nat.cast_nonneg N)]

private lemma stepSize_rpow_le_of_quasiUniformWith {T C_qu : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniformWith C_qu P)
    (p : ℝ) {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    stepSize (P N) n ^ p ≤
      max ((T * C_qu) ^ p) ((T / C_qu) ^ p) * (N : ℝ) ^ (-p) := by
  rcases stepSize_bounds_of_isQuasiUniformWith hP hqu hN n with ⟨hmin, hle1, hle2, hmax⟩
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC_pos : 0 < C_qu := zero_lt_one.trans_le hqu.1
  have hlo : (T / C_qu) * (N : ℝ)⁻¹ ≤ stepSize (P N) n := by
    have hrew : (T / C_qu) * (N : ℝ)⁻¹ = T * (N : ℝ)⁻¹ / C_qu := by ring
    exact (hrew.le.trans hmin).trans hle1
  have hhi : stepSize (P N) n ≤ (T * C_qu) * (N : ℝ)⁻¹ := hle2.trans hmax
  rw [← inv_nat_rpow_eq]
  rcases le_or_gt 0 p with hp | hp
  · calc stepSize (P N) n ^ p ≤ ((T * C_qu) * (N : ℝ)⁻¹) ^ p :=
          Real.rpow_le_rpow (stepSize_pos (hP N hN) n).le hhi hp
      _ = (T * C_qu) ^ p * ((N : ℝ)⁻¹) ^ p :=
          Real.mul_rpow (mul_nonneg hT.le hC_pos.le) (inv_nonneg.mpr hNR_pos.le)
      _ ≤ max ((T * C_qu) ^ p) ((T / C_qu) ^ p) * ((N : ℝ)⁻¹) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hlo_pos : 0 < (T / C_qu) * (N : ℝ)⁻¹ := by positivity
    calc stepSize (P N) n ^ p ≤ ((T / C_qu) * (N : ℝ)⁻¹) ^ p :=
          Real.rpow_le_rpow_of_nonpos hlo_pos hlo hp.le
      _ = (T / C_qu) ^ p * ((N : ℝ)⁻¹) ^ p :=
          Real.mul_rpow (div_nonneg hT.le hC_pos.le) (inv_nonneg.mpr hNR_pos.le)
      _ ≤ max ((T * C_qu) ^ p) ((T / C_qu) ^ p) * ((N : ℝ)⁻¹) ^ p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma sum_integral_partition {T : ℝ} {N : ℕ} {P : Fin (N + 1) → ℝ}
    (hP : IsIntervalPartition T N P) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    ∫ x in (0 : ℝ)..T, g x = ∑ n : Fin N, ∫ x in P n.castSucc..P n.succ, g x := by
  let a (k : ℕ) : ℝ := if hk : k ≤ N then P ⟨k, Nat.lt_succ_of_le hk⟩ else T
  have hint (k : ℕ) (hk : k < N) : IntervalIntegrable g volume (a k) (a (k + 1)) := by
    have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
    simp only [a, hk.le, hk1, ↓reduceDIte]
    have hle : P ⟨k, Nat.lt_succ_of_le hk.le⟩ ≤ P ⟨k + 1, Nat.lt_succ_of_le hk1⟩ :=
      (hP.1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))).le
    exact (hg.mono (Icc_subset_Icc
      (mem_Icc_of_isIntervalPartition hP _).1
      (mem_Icc_of_isIntervalPartition hP _).2)).intervalIntegrable_of_Icc hle
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := a) (n := N) (f := g) hint
  have ha0 : a 0 = 0 := by simp [a, hP.2.1]
  have haN : a N = T := by
    dsimp [a]
    simp only [le_rfl, ↓reduceDIte]
    exact hP.2.2
  rw [ha0, haN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ x in a k..a (k + 1), g x) N]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hk1 : n.1 + 1 ≤ N := Nat.succ_le_of_lt n.2
  simp only [a, n.2.le, hk1, ↓reduceDIte]
  rfl

/-- For $f \in C^1([0, T])$ with $f(0) = 0$ and any sequence of partitions of `[0, T]` whose mesh
sizes converge to $0$, $\lim_{N \to \infty} N \hat{\sigma}_{\mathrm{ML}}^2(\mathcal{P}_N, f) =
\int_0^T f'(x)^2 \, \mathrm{d}x$. -/
theorem tendsto_mul_sigmaSqML_integral_deriv_sq {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : Tendsto (fun N ↦ meshSize (P N)) atTop (𝓝 0))
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf0 : f 0 = 0) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * sigmaSqML (obsPts (P N)) f) atTop
      (𝓝 (∫ x in (0 : ℝ)..T, (derivWithin f (Icc 0 T) x) ^ 2)) := by
  let g : ℝ → ℝ := fun x ↦ (derivWithin f (Icc 0 T) x) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).pow 2
  have hg_uc : UniformContinuousOn g (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hg_uc (ε / (2 * T)) (div_pos hε (by positivity))
  have h_ev : ∀ᶠ N in atTop, meshSize (P N) < δ :=
    hmesh.eventually (gt_mem_nhds hδ_pos)
  rw [Filter.eventually_atTop] at h_ev
  obtain ⟨N₀, hN₀⟩ := h_ev
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  have hPN := hP N hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hm_lt : meshSize (P N) < δ := hN₀ N ((le_max_left N₀ 1).trans hN)
  rw [sigmaSqML_eq_explicit (obsPts_pos hPN) (strictMono_obsPts hPN) hf0]
  simp only [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1]
  rw [mul_div_cancel₀ _ hNR_pos.ne']
  change dist (∑ n : Fin N, (f (P N n.succ) - f (P N n.castSucc)) ^ 2 / stepSize (P N) n)
    (∫ x in (0 : ℝ)..T, g x) < ε
  rw [sum_integral_partition hPN hg_cont, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hterm (n : Fin N) :
      |(f (P N n.succ) - f (P N n.castSucc)) ^ 2 / stepSize (P N) n -
          ∫ x in P N n.castSucc..P N n.succ, g x| ≤
        (ε / (2 * T)) * stepSize (P N) n := by
    have hd_pos : 0 < stepSize (P N) n := stepSize_pos hPN n
    have hlt : P N n.castSucc < P N n.succ := hPN.1 Fin.castSucc_lt_succ
    obtain ⟨ξ, hξ, hmv⟩ := exists_derivWithin_eq_slope hT hf
      (mem_Icc_of_isIntervalPartition hPN n.castSucc).1 hlt
      (mem_Icc_of_isIntervalPartition hPN n.succ).2
    have hsq_eq : (f (P N n.succ) - f (P N n.castSucc)) ^ 2 / stepSize (P N) n =
        ∫ _ in P N n.castSucc..P N n.succ, g ξ := by
      rw [hmv, ← stepSize_apply, mul_pow, mul_div_assoc, sq (stepSize (P N) n),
        mul_div_cancel_right₀ _ hd_pos.ne', intervalIntegral.integral_const,
        smul_eq_mul, stepSize_apply, mul_comm]
    rw [hsq_eq, ← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((hg_cont.mono (Icc_subset_Icc
        (mem_Icc_of_isIntervalPartition hPN _).1
        (mem_Icc_of_isIntervalPartition hPN _).2)).intervalIntegrable_of_Icc hlt.le)]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := P N n.castSucc)
      (b := P N n.succ) (f := fun x ↦ g ξ - g x) (C := ε / (2 * T)) fun x hx ↦ by
        rw [uIoc_of_le hlt.le] at hx
        have hξ_mem : ξ ∈ Icc 0 T :=
          ⟨(mem_Icc_of_isIntervalPartition hPN _).1.trans hξ.1.le,
            hξ.2.le.trans (mem_Icc_of_isIntervalPartition hPN _).2⟩
        have hx_mem : x ∈ Icc 0 T :=
          ⟨(mem_Icc_of_isIntervalPartition hPN _).1.trans hx.1.le,
            hx.2.trans (mem_Icc_of_isIntervalPartition hPN _).2⟩
        have hd_lt : dist ξ x < δ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          have hs := (stepSize_le_meshSize (P N) n).trans_lt hm_lt
          rw [stepSize_apply] at hs
          exact ⟨by linarith [hξ.2, hx.1], by linarith [hx.2, hξ.1]⟩
        rw [Real.norm_eq_abs]
        exact (Real.dist_eq _ _ ▸ hδ ξ hξ_mem x hx_mem hd_lt).le
    rw [Real.norm_eq_abs, ← stepSize_apply, abs_of_nonneg hd_pos.le] at hn
    exact hn
  calc |∑ n : Fin N, ((f (P N n.succ) - f (P N n.castSucc)) ^ 2 / stepSize (P N) n -
          ∫ x in P N n.castSucc..P N n.succ, g x)|
      ≤ ∑ n : Fin N, |(f (P N n.succ) - f (P N n.castSucc)) ^ 2 / stepSize (P N) n -
          ∫ x in P N n.castSucc..P N n.succ, g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n : Fin N, (ε / (2 * T)) * stepSize (P N) n := Finset.sum_le_sum fun n _ ↦ hterm n
    _ = ε / 2 := by
        rw [← Finset.mul_sum, sum_stepSize hPN]
        field_simp [hT.ne']
    _ < ε := half_lt_self hε

private lemma integral_derivWithin_sq_pos {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 T)) (hf0 : f 0 = 0) (hne : ∃ x ∈ Icc 0 T, f x ≠ 0) :
    0 < ∫ x in (0 : ℝ)..T, (derivWithin f (Icc 0 T) x) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦ (derivWithin f (Icc 0 T) x) ^ 2
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl).pow 2
  have hex_pos : ∃ x₀ ∈ Icc 0 T, 0 < g x₀ := by
    obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hne
    have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_mem.1 fun h0 ↦ hx₁_ne (h0 ▸ hf0)
    obtain ⟨ξ, hξ, hmv⟩ := exists_derivWithin_eq_slope hT hf le_rfl hx₁_pos hx₁_mem.2
    have hne' : derivWithin f (Icc 0 T) ξ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, hf0, sub_zero] at hmv
      exact hx₁_ne hmv
    exact ⟨ξ, ⟨hξ.1.le, hξ.2.le.trans hx₁_mem.2⟩, sq_pos_of_ne_zero hne'⟩
  obtain ⟨x₀, hx₀, hgx₀⟩ := hex_pos
  have hcwa := hg_cont x₀ hx₀
  rw [Metric.continuousWithinAt_iff] at hcwa
  obtain ⟨δ, hδ_pos, hδ⟩ := hcwa (g x₀ / 2) (half_pos hgx₀)
  let r : ℝ := min (T / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hT) (half_pos hδ_pos)
  let a : ℝ := if x₀ ≤ T / 2 then x₀ else x₀ - r
  let b : ℝ := if x₀ ≤ T / 2 then x₀ + r else x₀
  have ha0 : 0 ≤ a := by
    dsimp [a]; split_ifs with h
    · exact hx₀.1
    · linarith [min_le_left (T / 2) (δ / 2)]
  have hbT : b ≤ T := by
    dsimp [b]; split_ifs with h
    · linarith [min_le_left (T / 2) (δ / 2)]
    · exact hx₀.2
  have hab : b - a = r := by dsimp [a, b]; split_ifs <;> ring
  have hab_le : a ≤ b := by linarith
  have hlow (x : ℝ) (hx : x ∈ Icc a b) : g x₀ / 2 ≤ g x := by
    have hx_mem : x ∈ Icc 0 T := ⟨ha0.trans hx.1, hx.2.trans hbT⟩
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have hr_lt : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
      dsimp [a, b] at hx
      split_ifs at hx <;> constructor <;> linarith [hx.1, hx.2]
    have hd := hδ hx_mem hdist
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).1]
  have hi1 : IntervalIntegrable g volume 0 a :=
    (hg_cont.mono (Icc_subset_Icc_right (hab_le.trans hbT))).intervalIntegrable_of_Icc ha0
  have hi2 : IntervalIntegrable g volume a b :=
    (hg_cont.mono (Icc_subset_Icc ha0 hbT)).intervalIntegrable_of_Icc hab_le
  have hi3 : IntervalIntegrable g volume b T :=
    (hg_cont.mono (Icc_subset_Icc_left (ha0.trans hab_le))).intervalIntegrable_of_Icc hbT
  have hsplit : ∫ x in (0 : ℝ)..T, g x =
      (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..b, g x) + (∫ x in b..T, g x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, g x :=
    intervalIntegral.integral_nonneg ha0 fun x _ ↦ sq_nonneg _
  have hnn3 : 0 ≤ ∫ x in b..T, g x :=
    intervalIntegral.integral_nonneg hbT fun x _ ↦ sq_nonneg _
  have hpos2 : r * (g x₀ / 2) ≤ ∫ x in a..b, g x := by
    have hc : r * (g x₀ / 2) = ∫ _ in a..b, (g x₀ / 2) := by
      simp [intervalIntegral.integral_const, hab, smul_eq_mul]; ring
    rw [hc]
    exact intervalIntegral.integral_mono_on hab_le (continuous_const.intervalIntegrable _ _)
      hi2 hlow
  have hprod_pos : 0 < r * (g x₀ / 2) := mul_pos hr_pos (half_pos hgx₀)
  linarith

/-- For any $l \ge 1$, $\alpha \in (0, 1]$, non-zero $f \in C^{l, \alpha}([0, T])$ with $f(0) = 0$,
and any partition sequence with $\|\mathcal{P}_N\| \to 0$,
$\hat{\sigma}_{\mathrm{ML}}^2 = \Theta(N^{-1})$. -/
theorem sigmaSqML_isTheta_inv_of_memHolderSpace {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : Tendsto (fun N ↦ meshSize (P N)) atTop (𝓝 0))
    {l : ℕ} (hl : 1 ≤ l) {α : ℝ≥0} {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) (hf0 : f 0 = 0) (hne : ∃ x ∈ Icc 0 T, f x ≠ 0) :
    (fun N ↦ sigmaSqML (obsPts (P N)) f) =Θ[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
  have hf_c1 : ContDiffOn ℝ 1 f (Icc 0 T) := hf.1.of_le (by exact_mod_cast hl)
  let I : ℝ := ∫ x in (0 : ℝ)..T, (derivWithin f (Icc 0 T) x) ^ 2
  have hI_pos : 0 < I := integral_derivWithin_sq_pos hT hf_c1 hf0 hne
  have htend := tendsto_mul_sigmaSqML_integral_deriv_sq hT hP hmesh hf_c1 hf0
  have hev_hi : ∀ᶠ N : ℕ in atTop, (N : ℝ) * sigmaSqML (obsPts (P N)) f < 2 * I :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hev_lo : ∀ᶠ N : ℕ in atTop, I / 2 < (N : ℝ) * sigmaSqML (obsPts (P N)) f :=
    htend.eventually (lt_mem_nhds (half_lt_self hI_pos))
  refine ⟨Asymptotics.IsBigO.of_bound (2 * I) ?_, Asymptotics.IsBigO.of_bound (2 / I) ?_⟩
  · filter_upwards [hev_hi, hev_lo, eventually_ge_atTop 1] with N hhi hlo hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpos : 0 < sigmaSqML (obsPts (P N)) f :=
      pos_of_mul_pos_right ((half_pos hI_pos).trans hlo) hNR_pos.le
    rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)]
    exact (le_mul_inv_iff₀' hNR_pos).mpr hhi.le
  · filter_upwards [hev_lo, eventually_ge_atTop 1] with N hlo hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpos : 0 < sigmaSqML (obsPts (P N)) f :=
      pos_of_mul_pos_right ((half_pos hI_pos).trans hlo) hNR_pos.le
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le), Real.norm_of_nonneg hpos.le,
      div_mul_eq_mul_div, le_div_iff₀ hI_pos]
    have hle : I ≤ 2 * ((N : ℝ) * sigmaSqML (obsPts (P N)) f) := by linarith
    calc (N : ℝ)⁻¹ * I ≤ (N : ℝ)⁻¹ * (2 * ((N : ℝ) * sigmaSqML (obsPts (P N)) f)) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNR_pos.le)
      _ = 2 * sigmaSqML (obsPts (P N)) f := by field_simp [hNR_pos.ne']

/-- For $f \in C^{0, \alpha}([0, T])$ with $\alpha \ge 1 / 2$ and $f(0) = 0$,
$\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ implies
$\hat{\sigma}_{\mathrm{ML}}^2 = \mathcal{O}(N^{1 - 2\alpha})$. -/
theorem sigmaSqML_isBigO_of_memHolderSpace {T : ℝ}
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : (fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹))
    {α : ℝ≥0} (hα_ge : (1 / 2 : ℝ) ≤ (α : ℝ)) {f : ℝ → ℝ}
    (hf : MemHolderSpace 0 α T f) (hf0 : f 0 = 0) :
    (fun N ↦ sigmaSqML (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ))) := by
  have hα_pos : 0 < α := NNReal.coe_pos.mp (by linarith)
  obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
  obtain ⟨C, hC_pos, hC⟩ := hmesh.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  have hp_nn : 0 ≤ 2 * (α : ℝ) - 1 := by linarith
  refine Asymptotics.IsBigO.of_bound ((L : ℝ) ^ 2 * C ^ (2 * (α : ℝ) - 1)) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
  have hPN := hP N hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Real.norm_of_nonneg (meshSize_pos hN hPN).le,
    Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
  rcases sigmaSqML_le_holder_zero hPN hL hf0 with ⟨hnn, hle⟩
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _)]
  calc sigmaSqML (obsPts (P N)) f
      ≤ ((L : ℝ) ^ 2 / (N : ℝ)) * ∑ _ : Fin N, (C * (N : ℝ)⁻¹) ^ (2 * (α : ℝ) - 1) := by
        refine hle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
          (by positivity))
        exact Real.rpow_le_rpow (stepSize_pos hPN n).le
          ((stepSize_le_meshSize (P N) n).trans hCN) hp_nn
    _ = (L : ℝ) ^ 2 * C ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ (1 - 2 * (α : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr hNR_pos.le), inv_nat_rpow_eq, neg_sub]
        field_simp [hNR_pos.ne']

/-- Under `IsQuasiUniform P`, $\hat{\sigma}_{\mathrm{ML}}^2 = \mathcal{O}(N^{1 - 2\alpha})$ for
every $f \in C^{0, \alpha}([0, T])$ with $\alpha > 0$ and $f(0) = 0$. -/
theorem sigmaSqML_isBigO_of_memHolderSpace_quasiUniform {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniform P)
    {α : ℝ≥0} (hα_pos : 0 < α) {f : ℝ → ℝ}
    (hf : MemHolderSpace 0 α T f) (hf0 : f 0 = 0) :
    (fun N ↦ sigmaSqML (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ))) := by
  obtain ⟨C_qu, hC_qu, _⟩ := hqu
  obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
  let p : ℝ := 2 * (α : ℝ) - 1
  let K : ℝ := max ((T * C_qu) ^ p) ((T / C_qu) ^ p)
  refine Asymptotics.IsBigO.of_bound ((L : ℝ) ^ 2 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hPN := hP N hN
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases sigmaSqML_le_holder_zero hPN hL hf0 with ⟨hnn, hle⟩
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _)]
  calc sigmaSqML (obsPts (P N)) f
      ≤ ((L : ℝ) ^ 2 / (N : ℝ)) * ∑ _ : Fin N, (K * (N : ℝ) ^ (-p)) := by
        refine hle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
          (by positivity))
        exact stepSize_rpow_le_of_quasiUniformWith hT hP hC_qu p hN n
    _ = ((L : ℝ) ^ 2 * K) * (N : ℝ) ^ (1 - 2 * (α : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hp_neg : -p = 1 - 2 * (α : ℝ) := by dsimp [p]; ring
        rw [hp_neg]
        field_simp [hNR_pos.ne']

/-- For $f \in C^{l, \alpha}([0, T])$ with $0 < \alpha$ and $l + \alpha \ge 1 / 2$,
$\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ implies
$\hat{\sigma}_{\mathrm{ICV}}^2 = \mathcal{O}(N^{-r_{\mathrm{ICV}}(l, \alpha)})$. -/
theorem sigmaSqICV_isBigO_of_memHolderSpace {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : (fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹))
    {l : ℕ} {α : ℝ≥0} (hα_pos : 0 < α)
    (hsmooth : (1 / 2 : ℝ) ≤ (l : ℝ) + (α : ℝ)) {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) :
    (fun N ↦ sigmaSqICV (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-icvRateExp l α)) := by
  obtain ⟨C, hC_pos, hC⟩ := hmesh.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  by_cases hl0 : l = 0
  · subst hl0
    simp only [Nat.cast_zero, zero_add] at hsmooth
    obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
    have hp_nn : 0 ≤ 2 * (α : ℝ) - 1 := by linarith
    refine Asymptotics.IsBigO.of_bound (4 * (L : ℝ) ^ 2 * C ^ (2 * (α : ℝ) - 1)) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
    have hPN := hP N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.norm_of_nonneg (meshSize_pos hN hPN).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
    rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    rcases cvInteriorSum_le_holder_zero hPN hL with ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _),
      icvRateExp_zero, neg_sub]
    calc cvInteriorSum (obsPts (P N)) f
        ≤ (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
            ∑ _ : Fin N, 2 * (C * (N : ℝ)⁻¹) ^ (2 * (α : ℝ) - 1) := by
          refine hle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
            (by positivity))
          split_ifs with hn
          · have b1 := Real.rpow_le_rpow (stepSize_pos hPN ⟨n.1 + 1, hn.2⟩).le
              ((stepSize_le_meshSize (P N) ⟨n.1 + 1, hn.2⟩).trans hCN) hp_nn
            have b2 := Real.rpow_le_rpow (stepSize_pos hPN n).le
              ((stepSize_le_meshSize (P N) n).trans hCN) hp_nn
            linarith
          · positivity
      _ = 4 * (L : ℝ) ^ 2 * C ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ (1 - 2 * (α : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr hNR_pos.le), inv_nat_rpow_eq, neg_sub]
          field_simp [hNR_pos.ne']
          ring
  · -- Smooth regime `l ≥ 1`: reduce `(l, α)` to `(1, β)` with `β = α` if `l = 1` else `1`!
    let β : ℝ≥0 := if l = 1 then α else 1
    have hrate_eq : icvRateExp l α = 1 + 2 * (β : ℝ) := by
      by_cases hl1 : l = 1
      · subst hl1; simp [β]
      · have hl2 : 2 ≤ l := by omega
        rw [icvRateExp_of_two_le hl2]
        simp [β, hl1]; norm_num
    have hf_1β : MemHolderSpace 1 β T f := by
      by_cases hl1 : l = 1
      · subst hl1; simpa [β] using hf
      · have hgt : 1 < l := by omega
        simpa [β, hl1] using memHolderSpace_mono hT le_rfl (Or.inl hgt) hf
    obtain ⟨hf_c1, L, hL⟩ := hf_1β
    rw [iteratedDerivWithin_one] at hL
    have hp_pos : 0 ≤ 1 + 2 * (β : ℝ) := by positivity
    refine Asymptotics.IsBigO.of_bound
      ((L : ℝ) ^ 2 * 2 ^ (2 * (β : ℝ)) * C ^ (1 + 2 * (β : ℝ))) ?_
    filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN
    have hPN := hP N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.norm_of_nonneg (meshSize_pos hN hPN).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
    rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    rcases cvInteriorSum_le_holder_one hT hN hPN hf_c1 hL with ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _), hrate_eq]
    calc cvInteriorSum (obsPts (P N)) f
        ≤ ((L : ℝ) ^ 2 * 2 ^ (2 * (β : ℝ))) * (C * (N : ℝ)⁻¹) ^ (1 + 2 * (β : ℝ)) :=
          hle.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (meshSize_pos hN hPN).le hCN hp_pos) (by positivity))
      _ = ((L : ℝ) ^ 2 * 2 ^ (2 * (β : ℝ)) * C ^ (1 + 2 * (β : ℝ))) *
            (N : ℝ) ^ (-(1 + 2 * (β : ℝ))) := by
          rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr hNR_pos.le), inv_nat_rpow_eq]
          ring

/-- Under `IsQuasiUniform P`, $\hat{\sigma}_{\mathrm{ICV}}^2 =
\mathcal{O}(N^{-r_{\mathrm{ICV}}(l, \alpha)})$ for all $l \in \mathbb{N}$ and $0 < \alpha$. -/
theorem sigmaSqICV_isBigO_of_memHolderSpace_quasiUniform {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniform P)
    {l : ℕ} {α : ℝ≥0} (hα_pos : 0 < α) {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) :
    (fun N ↦ sigmaSqICV (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-icvRateExp l α)) := by
  obtain ⟨C_qu, hC_qu, _⟩ := hqu
  by_cases hl0 : l = 0
  · subst hl0
    obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
    let p : ℝ := 2 * (α : ℝ) - 1
    let K : ℝ := max ((T * C_qu) ^ p) ((T / C_qu) ^ p)
    have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos
      (mul_pos hT (zero_lt_one.trans_le hC_qu.1)) p) (le_max_left _ _)
    refine Asymptotics.IsBigO.of_bound (4 * (L : ℝ) ^ 2 * K) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hPN := hP N hN
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    rcases cvInteriorSum_le_holder_zero hPN hL with ⟨hnn, hle⟩
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _),
      icvRateExp_zero]
    calc cvInteriorSum (obsPts (P N)) f
        ≤ (2 * (L : ℝ) ^ 2 / (N : ℝ)) * ∑ _ : Fin N, (2 * (K * (N : ℝ) ^ (-p))) := by
          refine hle.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
            (by positivity))
          split_ifs with hn
          · have b1 := stepSize_rpow_le_of_quasiUniformWith hT hP hC_qu p hN ⟨n.1 + 1, hn.2⟩
            have b2 := stepSize_rpow_le_of_quasiUniformWith hT hP hC_qu p hN n
            linarith
          · positivity
      _ = (4 * (L : ℝ) ^ 2 * K) * (N : ℝ) ^ (-(2 * (α : ℝ) - 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p]
          field_simp [hNR_pos.ne']
          ring
  · have hl_ge : (1 / 2 : ℝ) ≤ (l : ℝ) + (α : ℝ) := by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hl0)
      linarith [α.coe_nonneg]
    exact sigmaSqICV_isBigO_of_memHolderSpace hT hP
      (meshSize_isBigO_of_isQuasiUniformWith hP hC_qu) hα_pos hl_ge hf

private lemma cvBoundary_add_isBigO_of_step_bound {T : ℝ}
    {P : (N : ℕ) → Fin (N + 1) → ℝ} (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    {α L : ℝ≥0} {f : ℝ → ℝ} (hL : HolderOnWith L α f (Icc 0 T)) (hf0 : f 0 = 0)
    (M : ℝ) {r : ℝ}
    (hstep : ∀ᶠ N : ℕ in atTop, 1 ≤ N → ∀ n : Fin N,
      stepSize (P N) n ^ (2 * (α : ℝ) - 1) ≤ M * (N : ℝ) ^ (1 - r)) :
    (fun N ↦ cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f)
      =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-r)) := by
  refine Asymptotics.IsBigO.of_bound (5 * (L : ℝ) ^ 2 * M) ?_
  filter_upwards [hstep, eventually_ge_atTop 2] with N hMN hN
  have hN1 : 1 ≤ N := by omega
  have hPN := hP N hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  rcases cvBoundaryLeft_le_holder hN hPN hL hf0 with ⟨hnn1, hle1⟩
  rcases cvBoundaryRight_le_holder hN hPN hL with ⟨hnn2, hle2⟩
  rw [Real.norm_of_nonneg (add_nonneg hnn1 hnn2),
    Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _)]
  have b0 := hMN hN1 ⟨0, hN1⟩
  have b1 := hMN hN1 ⟨1, hN⟩
  have bL := hMN hN1 ⟨N - 1, by omega⟩
  have h1' : cvBoundaryLeft (obsPts (P N)) f ≤
      (4 * (L : ℝ) ^ 2 / (N : ℝ)) * (M * (N : ℝ) ^ (1 - r)) :=
    hle1.trans (by
      have hadd : stepSize (P N) ⟨1, hN⟩ ^ (2 * (α : ℝ) - 1) +
          stepSize (P N) ⟨0, hN1⟩ ^ (2 * (α : ℝ) - 1) ≤
          2 * (M * (N : ℝ) ^ (1 - r)) := by linarith
      calc (2 * (L : ℝ) ^ 2 / (N : ℝ)) *
            (stepSize (P N) ⟨1, hN⟩ ^ (2 * (α : ℝ) - 1) +
              stepSize (P N) ⟨0, hN1⟩ ^ (2 * (α : ℝ) - 1))
          ≤ (2 * (L : ℝ) ^ 2 / (N : ℝ)) * (2 * (M * (N : ℝ) ^ (1 - r))) :=
            mul_le_mul_of_nonneg_left hadd (by positivity)
        _ = (4 * (L : ℝ) ^ 2 / (N : ℝ)) * (M * (N : ℝ) ^ (1 - r)) := by ring)
  have h2' : cvBoundaryRight (obsPts (P N)) f ≤
      ((L : ℝ) ^ 2 / (N : ℝ)) * (M * (N : ℝ) ^ (1 - r)) :=
    hle2.trans (mul_le_mul_of_nonneg_left bL (by positivity))
  have hsum_le : cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f ≤
      (5 * (L : ℝ) ^ 2 * M) * ((N : ℝ) ^ (1 - r) / (N : ℝ)) := by
    calc cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f
        ≤ (4 * (L : ℝ) ^ 2 / (N : ℝ)) * (M * (N : ℝ) ^ (1 - r)) +
            ((L : ℝ) ^ 2 / (N : ℝ)) * (M * (N : ℝ) ^ (1 - r)) := add_le_add h1' h2'
      _ = (5 * (L : ℝ) ^ 2 * M) * ((N : ℝ) ^ (1 - r) / (N : ℝ)) := by ring
  have hdiv_rpow : (N : ℝ) ^ (1 - r) / (N : ℝ) = (N : ℝ) ^ (-r) := by
    rw [div_eq_iff hNR_pos.ne', ← Real.rpow_add_one hNR_pos.ne']
    congr 1; ring
  rwa [hdiv_rpow] at hsum_le

/-- For $f \in C^{l, \alpha}([0, T])$ with $f(0) = 0$, $0 < \alpha$, and
$l + \alpha \ge 1 / 2$, any partition sequence satisfying $\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$
gives $\hat{\sigma}_{\mathrm{CV}}^2 = \mathcal{O}(N^{-r_{\mathrm{CV}}(l, \alpha)})$. -/
theorem sigmaSqCV_isBigO_of_memHolderSpace {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N))
    (hmesh : (fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹))
    {l : ℕ} {α : ℝ≥0} (hα_pos : 0 < α)
    (hsmooth : (1 / 2 : ℝ) ≤ (l : ℝ) + (α : ℝ)) {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) (hf0 : f 0 = 0) :
    (fun N ↦ sigmaSqCV (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp l α)) := by
  obtain ⟨C, hC_pos, hC⟩ := hmesh.exists_pos
  rw [Asymptotics.isBigOWith_iff] at hC
  by_cases hl0 : l = 0
  · subst hl0
    simp only [Nat.cast_zero, zero_add] at hsmooth
    obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
    have hp_nn : 0 ≤ 2 * (α : ℝ) - 1 := by linarith
    have hbnd : (fun N ↦ cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f)
        =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp 0 α)) := by
      refine cvBoundary_add_isBigO_of_step_bound hP hL hf0 (C ^ (2 * (α : ℝ) - 1)) ?_
      filter_upwards [hC] with N hCN hN1 n
      have hPN := hP N hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      rw [Real.norm_of_nonneg (meshSize_pos hN1 hPN).le,
        Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
      calc stepSize (P N) n ^ (2 * (α : ℝ) - 1)
          ≤ (C * (N : ℝ)⁻¹) ^ (2 * (α : ℝ) - 1) :=
            Real.rpow_le_rpow (stepSize_pos hPN n).le
              ((stepSize_le_meshSize (P N) n).trans hCN) hp_nn
        _ = C ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ (-(2 * (α : ℝ) - 1)) := by
            rw [Real.mul_rpow hC_pos.le (inv_nonneg.mpr hNR_pos.le), inv_nat_rpow_eq]
        _ ≤ C ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ (1 - cvRateExp 0 α) := by
            rw [cvRateExp_zero]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) (by positivity)
    have hint := sigmaSqICV_isBigO_of_memHolderSpace hT hP hmesh hα_pos
      (by simpa using hsmooth) hf
    rw [icvRateExp_zero, ← cvRateExp_zero] at hint
    refine (hbnd.add hint).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hPN := hP N (by omega)
    rw [sigmaSqCV_eq_explicit hN (obsPts_pos hPN) (strictMono_obsPts hPN) f,
      sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    ring
  · have hf_01 : MemHolderSpace 0 1 T f :=
      memHolderSpace_mono hT le_rfl (Or.inl (Nat.pos_of_ne_zero hl0)) hf
    obtain ⟨L₁, hL₁⟩ := (memHolderSpace_zero_iff zero_lt_one).mp hf_01
    have h_le2 : cvRateExp l α ≤ 2 := by
      by_cases hl1 : l = 1
      · subst hl1; simp
      · rw [cvRateExp_of_two_le (by omega)]
    have hbnd : (fun N ↦ cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f)
        =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp l α)) := by
      refine cvBoundary_add_isBigO_of_step_bound hP hL₁ hf0 C ?_
      filter_upwards [hC] with N hCN hN1 n
      have hPN := hP N hN1
      have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      rw [Real.norm_of_nonneg (meshSize_pos hN1 hPN).le,
        Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le)] at hCN
      have hexp1 : (2 * ((1 : ℝ≥0) : ℝ) - 1) = 1 := by norm_num
      rw [hexp1, Real.rpow_one]
      calc stepSize (P N) n ≤ C * (N : ℝ)⁻¹ := (stepSize_le_meshSize (P N) n).trans hCN
        _ = C * (N : ℝ) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ ≤ C * (N : ℝ) ^ (1 - cvRateExp l α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)) hC_pos.le
    have hint_icv := sigmaSqICV_isBigO_of_memHolderSpace hT hP hmesh hα_pos hsmooth hf
    have hcv_le_icv : cvRateExp l α ≤ icvRateExp l α := by
      by_cases hl1 : l = 1
      · subst hl1; simp
      · have hl2 : 2 ≤ l := by omega
        rw [cvRateExp_of_two_le hl2, icvRateExp_of_two_le hl2]; norm_num
    have hint : (fun N ↦ sigmaSqICV (obsPts (P N)) f) =O[atTop]
        (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp l α)) := by
      refine hint_icv.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (neg_le_neg hcv_le_icv)
    refine (hbnd.add hint).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hPN := hP N (by omega)
    rw [sigmaSqCV_eq_explicit hN (obsPts_pos hPN) (strictMono_obsPts hPN) f,
      sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    ring

/-- Under `IsQuasiUniform P`, $\hat{\sigma}_{\mathrm{CV}}^2 =
\mathcal{O}(N^{-r_{\mathrm{CV}}(l, \alpha)})$ for all $l \in \mathbb{N}$, $0 < \alpha$, and
$f \in C^{l, \alpha}([0, T])$ with $f(0) = 0$. -/
theorem sigmaSqCV_isBigO_of_memHolderSpace_quasiUniform {T : ℝ} (hT : 0 < T)
    {P : (N : ℕ) → Fin (N + 1) → ℝ}
    (hP : ∀ N ≥ 1, IsIntervalPartition T N (P N)) (hqu : IsQuasiUniform P)
    {l : ℕ} {α : ℝ≥0} (hα_pos : 0 < α) {f : ℝ → ℝ}
    (hf : MemHolderSpace l α T f) (hf0 : f 0 = 0) :
    (fun N ↦ sigmaSqCV (obsPts (P N)) f) =O[atTop]
      (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp l α)) := by
  by_cases hl0 : l = 0
  · subst hl0
    rcases hqu with ⟨C_qu, hC_qu, hqu_eq⟩
    obtain ⟨L, hL⟩ := (memHolderSpace_zero_iff hα_pos).mp hf
    let p : ℝ := 2 * (α : ℝ) - 1
    let K : ℝ := max ((T * C_qu) ^ p) ((T / C_qu) ^ p)
    have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos
      (mul_pos hT (zero_lt_one.trans_le hC_qu.1)) p) (le_max_left _ _)
    have hbnd : (fun N ↦ cvBoundaryLeft (obsPts (P N)) f + cvBoundaryRight (obsPts (P N)) f)
        =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (-cvRateExp 0 α)) := by
      refine cvBoundary_add_isBigO_of_step_bound hP hL hf0 K ?_
      filter_upwards with N hN1 n
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
      rw [cvRateExp_zero]
      exact (stepSize_rpow_le_of_quasiUniformWith hT hP hC_qu p hN1 n).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [p]; linarith)) hK_pos.le)
    have hint := sigmaSqICV_isBigO_of_memHolderSpace_quasiUniform hT hP ⟨C_qu, hC_qu, hqu_eq⟩
      hα_pos hf
    rw [icvRateExp_zero, ← cvRateExp_zero] at hint
    refine (hbnd.add hint).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hPN := hP N (by omega)
    rw [sigmaSqCV_eq_explicit hN (obsPts_pos hPN) (strictMono_obsPts hPN) f,
      sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    ring
  · obtain ⟨C_qu, hC_qu, _⟩ := hqu
    have hl_ge : (1 / 2 : ℝ) ≤ (l : ℝ) + (α : ℝ) := by
      have hl1 : (1 : ℝ) ≤ (l : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hl0)
      linarith [α.coe_nonneg]
    exact sigmaSqCV_isBigO_of_memHolderSpace hT hP
      (meshSize_isBigO_of_isQuasiUniformWith hP hC_qu) hα_pos hl_ge hf hf0

end DeterministicRates

/-! ### 3. Public counterexamples in the rough sub-regime $l = 0, 0 < \alpha < 1 / 2$ -/

section RoughRegimeCounterexamples

private noncomputable def clusteredPts (T : ℝ) (α : ℝ≥0) (N : ℕ) : Fin (N + 1) → ℝ :=
  if 4 ≤ N then
    let q : ℝ := 3 / (1 - 2 * (α : ℝ))
    let δ : ℝ := (T / 8) * ((N : ℝ)⁻¹) ^ q
    fun k ↦
      if k.1 ≤ 3 then (k.1 : ℝ) * δ
      else 3 * δ + ((k.1 - 3 : ℕ) : ℝ) * (T - 3 * δ) / ((N - 3 : ℕ) : ℝ)
  else
    equispacedPts T N

private lemma strictMono_of_stepSize_pos {M : ℕ} {P : Fin (M + 1) → ℝ}
    (h : ∀ n : Fin M, 0 < stepSize P n) : StrictMono P := by
  have hlt : ∀ d a, (ha : a + d + 1 ≤ M) →
      P ⟨a, by omega⟩ < P ⟨a + d + 1, by omega⟩ := by
    intro d
    induction d with
    | zero => intro a ha; exact sub_pos.mp (h ⟨a, ha⟩)
    | succ d ih =>
      intro a ha
      exact (ih a (by omega)).trans (sub_pos.mp (h ⟨a + d + 1, ha⟩))
  intro i j hij
  have hj : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
  have h1 := hlt (j.1 - i.1 - 1) i.1 (by omega)
  convert h1 using 2; exact Fin.ext hj.symm

private lemma clusteredPts_partition_and_mesh {T : ℝ} (hT : 0 < T) {α : ℝ≥0}
    (hα_lt : (α : ℝ) < 1 / 2) :
    let q : ℝ := 3 / (1 - 2 * (α : ℝ))
    (∀ N ≥ 1, IsIntervalPartition T N (clusteredPts T α N)) ∧
      ((fun N ↦ meshSize (clusteredPts T α N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) ∧
      (∀ {N : ℕ} (hN : 4 ≤ N), 0 < (T / 8) * ((N : ℝ)⁻¹) ^ q ∧
        stepSize (clusteredPts T α N) ⟨0, by omega⟩ = (T / 8) * ((N : ℝ)⁻¹) ^ q) := by
  intro q
  have h1_sub_pos : 0 < 1 - 2 * (α : ℝ) := by linarith
  have hq_gt1 : 1 < q := by dsimp [q]; rw [one_lt_div h1_sub_pos]; linarith [α.coe_nonneg]
  have hstep_ge4 {N : ℕ} (hN : 4 ≤ N) (n : Fin N) :
      let δ : ℝ := (T / 8) * ((N : ℝ)⁻¹) ^ q
      stepSize (clusteredPts T α N) n =
        if n.1 < 3 then δ else (T - 3 * δ) / ((N - 3 : ℕ) : ℝ) := by
    intro δ
    rw [stepSize_apply]
    have hpt (k : Fin (N + 1)) : clusteredPts T α N k =
        if k.1 ≤ 3 then (k.1 : ℝ) * δ
        else 3 * δ + ((k.1 - 3 : ℕ) : ℝ) * (T - 3 * δ) / ((N - 3 : ℕ) : ℝ) := by
      simp [clusteredPts, hN, δ, q]
    rw [hpt n.succ, hpt n.castSucc, Fin.val_succ, Fin.val_castSucc]
    by_cases hn3 : n.1 < 3
    · have h1 : n.1 + 1 ≤ 3 := by omega
      have h2 : n.1 ≤ 3 := by omega
      simp only [h1, h2, hn3, ↓reduceIte]
      push_cast; ring
    · have h1 : ¬ (n.1 + 1 ≤ 3) := by omega
      simp only [h1, hn3, ↓reduceIte]
      by_cases hn_eq3 : n.1 = 3
      · rw [hn_eq3]; norm_num
      · have h2 : ¬ (n.1 ≤ 3) := by omega
        have hsub : (n.1 + 1 - 3 : ℕ) = (n.1 - 3) + 1 := by omega
        simp only [h2, ↓reduceIte, hsub, Nat.cast_add, Nat.cast_one]
        have hN3_pos : (0 : ℝ) < ((N - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hN3_pos.ne']; ring
  have hδ_bounds {N : ℕ} (hN : 4 ≤ N) :
      0 < (T / 8) * ((N : ℝ)⁻¹) ^ q ∧
        (T / 8) * ((N : ℝ)⁻¹) ^ q ≤ (T / 8) * (N : ℝ)⁻¹ ∧
        (T / 8) * ((N : ℝ)⁻¹) ^ q ≤ T / 8 := by
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (by omega))
    have hrpow_le_inv : ((N : ℝ)⁻¹) ^ q ≤ (N : ℝ)⁻¹ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hNR_pos) hinv_le1 hq_gt1.le
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hrpow_le_inv (by positivity),
      (mul_le_mul_of_nonneg_left (hrpow_le_inv.trans hinv_le1) (by positivity)).trans_eq
        (mul_one _)⟩
  have hP_part (N : ℕ) (hN1 : 1 ≤ N) : IsIntervalPartition T N (clusteredPts T α N) := by
    by_cases hN4 : 4 ≤ N
    · rcases hδ_bounds hN4 with ⟨hδ_pos, _, hδ_le⟩
      have hstep_pos' (n : Fin N) : 0 < stepSize (clusteredPts T α N) n := by
        rw [hstep_ge4 hN4 n]; split_ifs
        · exact hδ_pos
        · exact div_pos (by linarith) (Nat.cast_pos.mpr (by omega))
      refine ⟨strictMono_of_stepSize_pos hstep_pos', by simp [clusteredPts, hN4], ?_⟩
      dsimp [clusteredPts, Fin.last]
      have hN3_pos : (0 : ℝ) < ((N - 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [hN4, show ¬ (N ≤ 3) by omega, ↓reduceIte]
      field_simp [hN3_pos.ne']; ring
    · dsimp [clusteredPts]; simp only [hN4, ↓reduceIte]
      exact isIntervalPartition_equispacedPts hT hN1
  have hmesh : (fun N ↦ meshSize (clusteredPts T α N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹) := by
    refine Asymptotics.IsBigO.of_bound (4 * T) ?_
    filter_upwards [eventually_ge_atTop 4] with N hN4
    have hN1 : 1 ≤ N := by omega
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [Real.norm_of_nonneg (meshSize_pos hN1 (hP_part N hN1)).le,
      Real.norm_of_nonneg (inv_nonneg.mpr hNR_pos.le), meshSize_le_iff hN1]
    intro n
    rcases hδ_bounds hN4 with ⟨_, hδ_inv, _⟩
    rw [hstep_ge4 hN4 n]; split_ifs
    · linarith
    · have hN3_ge : (N : ℝ) / 4 ≤ ((N - 3 : ℕ) : ℝ) := by
        have hcast : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub (by omega)
        have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN4
        linarith
      calc (T - 3 * ((T / 8) * ((N : ℝ)⁻¹) ^ q)) / ((N - 3 : ℕ) : ℝ)
          ≤ T / ((N : ℝ) / 4) :=
            (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
              (div_le_div_of_nonneg_left hT.le (by positivity) hN3_ge)
        _ = 4 * T * (N : ℝ)⁻¹ := by field_simp [hNR_pos.ne']
  refine ⟨hP_part, hmesh, fun hN ↦ ⟨(hδ_bounds hN).1, ?_⟩⟩
  have hs0 := hstep_ge4 hN ⟨0, by omega⟩
  simpa using hs0

private lemma clustered_construction {T : ℝ} (hT : 0 < T) {α : ℝ≥0}
    (hα_pos : 0 < α) (hα_lt : (α : ℝ) < 1 / 2) :
    let f : ℝ → ℝ := fun x ↦ (max x 0) ^ (α : ℝ)
    let P := clusteredPts T α
    MemHolderSpace 0 α T f ∧ f 0 = 0 ∧ (∃ x ∈ Icc 0 T, f x ≠ 0) ∧
      (∀ N ≥ 1, IsIntervalPartition T N (P N)) ∧
      ((fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) ∧
      ¬ ((fun N ↦ sigmaSqML (obsPts (P N)) f) =O[atTop]
          (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) ∧
      ¬ ((fun N ↦ sigmaSqICV (obsPts (P N)) f) =O[atTop]
          (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) ∧
      ¬ ((fun N ↦ sigmaSqCV (obsPts (P N)) f) =O[atTop]
          (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) := by
  intro f P
  have hα_rpos : 0 < (α : ℝ) := NNReal.coe_pos.mpr hα_pos
  have hα_le1 : (α : ℝ) ≤ 1 := by linarith
  have h1_sub_pos : 0 < 1 - 2 * (α : ℝ) := by linarith
  let q : ℝ := 3 / (1 - 2 * (α : ℝ))
  rcases clusteredPts_partition_and_mesh hT hα_lt with ⟨hP_part, hmesh, hδ0⟩
  have hf_subadd {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      y ^ (α : ℝ) - x ^ (α : ℝ) ≤ (y - x) ^ (α : ℝ) := by
    by_cases hy0 : y = 0
    · simp [le_antisymm (hy0 ▸ hxy) hx, hy0, Real.zero_rpow hα_rpos.ne']
    have hy_pos : 0 < y := lt_of_le_of_ne (hx.trans hxy) (Ne.symm hy0)
    have h1 := Real.self_le_rpow_of_le_one (div_nonneg hx hy_pos.le)
      ((div_le_one hy_pos).mpr hxy) hα_le1
    have h2 := Real.self_le_rpow_of_le_one (div_nonneg (sub_nonneg.mpr hxy) hy_pos.le)
      ((div_le_one hy_pos).mpr (by linarith)) hα_le1
    have hsum : 1 ≤ (x / y) ^ (α : ℝ) + ((y - x) / y) ^ (α : ℝ) := by
      have hadd : x / y + (y - x) / y = 1 := by field_simp [hy_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hy_pos.le (α : ℝ))
    rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hx hy_pos.le) hy_pos.le,
      ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr hxy) hy_pos.le) hy_pos.le,
      div_mul_cancel₀ _ hy_pos.ne', div_mul_cancel₀ _ hy_pos.ne'] at hmul
    linarith
  have hf_hold : HolderOnWith 1 α f (Icc 0 T) := by
    refine holderOnWith_of_dist_le fun x hx y hy ↦ ?_
    simp only [f, max_eq_left hx.1, max_eq_left hy.1, NNReal.coe_one, one_mul, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow hx.1 hxy hα_rpos.le)), neg_sub,
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact hf_subadd hx.1 hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy.1 hyx hα_rpos.le)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact hf_subadd hy.1 hyx
  have hf_mem : MemHolderSpace 0 α T f := (memHolderSpace_zero_iff hα_pos).mpr ⟨1, hf_hold⟩
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow hα_rpos.ne']
  have hf_ne : ∃ x ∈ Icc 0 T, f x ≠ 0 :=
    ⟨T, ⟨hT.le, le_rfl⟩, by simp [f, max_eq_left hT.le, (Real.rpow_pos_of_pos hT _).ne']⟩
  have hc_pos : 0 < ((3 : ℝ) ^ (α : ℝ) - 2 * (2 : ℝ) ^ (α : ℝ) + 1) ^ 2 := by
    apply sq_pos_of_ne_zero
    obtain ⟨ξ₁, hξ₁, hsl₁⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ (α : ℝ)) one_lt_two
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα_rpos.le)
      (fun x hx ↦ (Real.differentiableAt_rpow_const_of_ne (α : ℝ)
        (zero_lt_one.trans hx.1).ne').differentiableWithinAt)
    obtain ⟨ξ₂, hξ₂, hsl₂⟩ := exists_deriv_eq_slope (fun x : ℝ ↦ x ^ (α : ℝ))
      (by norm_num : (2 : ℝ) < 3)
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα_rpos.le)
      (fun x hx ↦ (Real.differentiableAt_rpow_const_of_ne (α : ℝ)
        (zero_lt_two.trans hx.1).ne').differentiableWithinAt)
    have hder₁ : deriv (fun x : ℝ ↦ x ^ (α : ℝ)) ξ₁ = (α : ℝ) * ξ₁ ^ ((α : ℝ) - 1) := by
      simpa using (Real.hasDerivAt_rpow_const (p := (α : ℝ))
        (Or.inl (zero_lt_one.trans hξ₁.1).ne')).deriv
    have hder₂ : deriv (fun x : ℝ ↦ x ^ (α : ℝ)) ξ₂ = (α : ℝ) * ξ₂ ^ ((α : ℝ) - 1) := by
      simpa using (Real.hasDerivAt_rpow_const (p := (α : ℝ))
        (Or.inl (zero_lt_two.trans hξ₂.1).ne')).deriv
    rw [hder₁, Real.one_rpow, show (2 - 1 : ℝ) = 1 by ring, div_one] at hsl₁
    rw [hder₂, show (3 - 2 : ℝ) = 1 by ring, div_one] at hsl₂
    have hpow_lt := Real.rpow_lt_rpow_of_neg (zero_lt_one.trans hξ₁.1) (hξ₁.2.trans hξ₂.1)
      (by linarith : (α : ℝ) - 1 < 0)
    linarith [mul_lt_mul_of_pos_left hpow_lt hα_rpos]
  have hnot_bigO_of_ge_sq {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
      (hge : ∀ (N : ℕ), 4 ≤ N → c * (N : ℝ) ^ 2 ≤ u N) :
      ¬ (u =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) := by
    intro hO
    obtain ⟨B, hB_pos, hB⟩ := hO.exists_pos
    rw [Asymptotics.isBigOWith_iff] at hB
    have h_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ) ≤ (B / c) := by
      filter_upwards [hB, eventually_ge_atTop 4] with N hBN hN4
      have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (by omega)
      have hu_nn : 0 ≤ u N := (by positivity : 0 ≤ c * (N : ℝ) ^ 2).trans (hge N hN4)
      rw [Real.norm_of_nonneg hu_nn,
        Real.norm_of_nonneg (Real.rpow_nonneg hNR_pos.le _)] at hBN
      have hle_N : (N : ℝ) ^ (1 - 2 * (α : ℝ)) ≤ (N : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans_eq (Real.rpow_one _)
      have hchain : c * (N : ℝ) ^ 2 ≤ B * (N : ℝ) :=
        (hge N hN4).trans (hBN.trans (mul_le_mul_of_nonneg_left hle_N hB_pos.le))
      rw [le_div_iff₀ hc]; nlinarith
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h_ev
    obtain ⟨M, hM⟩ := exists_nat_gt (max (B / c) (N₁ : ℝ))
    linarith [hN₁ M (Nat.cast_le.mp ((le_max_right _ _).trans hM.le)),
      (le_max_left (B / c) (N₁ : ℝ)).trans_lt hM]
  have hδ_rpow_eq {N : ℕ} (hN4 : 4 ≤ N) :
      ((T / 8) * ((N : ℝ)⁻¹) ^ q) ^ (2 * (α : ℝ) - 1) =
        (T / 8) ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ 3 := by
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (inv_nonneg.mpr hNR_pos.le)]
    have hmul_exp : q * (2 * (α : ℝ) - 1) = -3 := by
      dsimp [q]; field_simp [h1_sub_pos.ne']; ring
    rw [hmul_exp, inv_nat_rpow_eq, neg_neg]; norm_cast
  have hML_ge : ∀ (N : ℕ), 4 ≤ N →
      (T / 8) ^ (2 * (α : ℝ) - 1) * (N : ℝ) ^ 2 ≤ sigmaSqML (obsPts (P N)) f := by
    intro N hN4
    have hN1 : 1 ≤ N := by omega
    have hPN := hP_part N hN1
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [sigmaSqML_eq_explicit (obsPts_pos hPN) (strictMono_obsPts hPN) hf0]
    simp only [extPt_obsPts hPN.2.1, extStep_obsPts hPN.2.1]
    have hsingle := Finset.single_le_sum
      (fun n _ ↦ div_nonneg (sq_nonneg (f (P N n.succ) - f (P N n.castSucc)))
        (stepSize_pos hPN n).le) (Finset.mem_univ (⟨0, hN1⟩ : Fin N))
    let δ : ℝ := (T / 8) * ((N : ℝ)⁻¹) ^ q
    have hδ_pos : 0 < δ := (hδ0 hN4).1
    have hP1 : P N (⟨0, hN1⟩ : Fin N).succ = δ := by
      dsimp [P, clusteredPts, Fin.succ, δ, q]; simp [hN4]
    rw [show P N (⟨0, hN1⟩ : Fin N).castSucc = 0 from hPN.2.1, hP1, hf0, sub_zero,
      (hδ0 hN4).2] at hsingle
    have hfδ : (f δ) ^ 2 / δ = δ ^ (2 * (α : ℝ) - 1) := by
      dsimp [f]
      rw [max_eq_left hδ_pos.le, ← Real.rpow_two (δ ^ (α : ℝ)),
        ← Real.rpow_mul hδ_pos.le, mul_comm (α : ℝ) 2, ← Real.rpow_sub_one hδ_pos.ne']
    change (f δ) ^ 2 / δ ≤ _ at hsingle
    rw [hfδ, hδ_rpow_eq hN4] at hsingle
    exact (le_of_eq (by field_simp [hNR_pos.ne'])).trans
      (div_le_div_of_nonneg_right hsingle hNR_pos.le)
  let c_icv : ℝ := (((3 : ℝ) ^ (α : ℝ) - 2 * (2 : ℝ) ^ (α : ℝ) + 1) ^ 2 / 2) *
    (T / 8) ^ (2 * (α : ℝ) - 1)
  have hc_icv_pos : 0 < c_icv := mul_pos (div_pos hc_pos zero_lt_two)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hICV_ge : ∀ (N : ℕ), 4 ≤ N → c_icv * (N : ℝ) ^ 2 ≤ sigmaSqICV (obsPts (P N)) f := by
    intro N hN4
    have hN1 : 1 ≤ N := by omega
    have hPN := hP_part N hN1
    have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    rw [sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f, cvInteriorSum_def]
    let n1 : Fin N := ⟨1, by omega⟩
    have hterm_nn (n : Fin N) :
        0 ≤ (if hn : 0 < n.1 ∧ n.1 + 1 < N then
          cvInteriorTerm (obsPts (P N)) f n hn.1 hn.2 else 0) := by
      split_ifs with hn
      · rw [cvInteriorTerm_def]
        have hd1 : 0 < obsPts (P N) n - obsPts (P N) ⟨n.1 - 1, by omega⟩ :=
          sub_pos.mpr (strictMono_obsPts hPN (Fin.mk_lt_mk.mpr (by omega)))
        have hd2 : 0 < obsPts (P N) ⟨n.1 + 1, hn.2⟩ - obsPts (P N) n :=
          sub_pos.mpr (strictMono_obsPts hPN (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n.1)))
        positivity
      · exact le_rfl
    have hsingle := Finset.single_le_sum (fun n _ ↦ hterm_nn n) (Finset.mem_univ n1)
    have hn1_cond : 0 < n1.1 ∧ n1.1 + 1 < N := ⟨zero_lt_one, by dsimp [n1]; omega⟩
    let δ : ℝ := (T / 8) * ((N : ℝ)⁻¹) ^ q
    have hδ_pos : 0 < δ := (hδ0 hN4).1
    have hval : cvInteriorTerm (obsPts (P N)) f n1 zero_lt_one (by dsimp [n1]; omega) =
        (((3 : ℝ) ^ (α : ℝ) - 2 * (2 : ℝ) ^ (α : ℝ) + 1) ^ 2 / 2) *
          δ ^ (2 * (α : ℝ) - 1) := by
      rw [cvInteriorTerm_def]; dsimp [n1]
      have hpt0 : obsPts (P N) ⟨0, by omega⟩ = δ := by
        dsimp [obsPts_apply, P, clusteredPts, δ, q]; simp [hN4]
      have hpt1 : obsPts (P N) ⟨1, by omega⟩ = 2 * δ := by
        dsimp [obsPts_apply, P, clusteredPts, δ, q]; simp [hN4]
      have hpt2 : obsPts (P N) ⟨2, by omega⟩ = 3 * δ := by
        dsimp [obsPts_apply, P, clusteredPts, δ, q]; simp [hN4]
      rw [hpt0, hpt1, hpt2]
      have hf1 : f δ = δ ^ (α : ℝ) := by dsimp [f]; rw [max_eq_left hδ_pos.le]
      have hf2 : f (2 * δ) = (2 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) := by
        dsimp [f]; rw [max_eq_left (by positivity : 0 ≤ 2 * δ), Real.mul_rpow zero_le_two hδ_pos.le]
      have hf3 : f (3 * δ) = (3 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) := by
        dsimp [f]; rw [max_eq_left (by positivity), Real.mul_rpow (by positivity) hδ_pos.le]
      rw [hf1, hf2, hf3, show 2 * δ - δ = δ by ring, show 3 * δ - 2 * δ = δ by ring]
      have hpow_eq : (δ * ((3 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) - (2 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ)) -
          δ * ((2 : ℝ) ^ (α : ℝ) * δ ^ (α : ℝ) - δ ^ (α : ℝ))) ^ 2 =
          ((3 : ℝ) ^ (α : ℝ) - 2 * (2 : ℝ) ^ (α : ℝ) + 1) ^ 2 *
            (δ ^ 2 * (δ ^ (α : ℝ)) ^ 2) := by ring
      rw [hpow_eq, ← Real.rpow_two (δ ^ (α : ℝ)), ← Real.rpow_mul hδ_pos.le,
        mul_comm (α : ℝ) 2,
        show δ ^ (2 * (α : ℝ)) = δ ^ (2 * (α : ℝ) - 1) * δ by
          rw [← Real.rpow_add_one hδ_pos.ne', sub_add_cancel]]
      field_simp [hδ_pos.ne']; ring
    rw [dite_eq_left hn1_cond, hval, hδ_rpow_eq hN4] at hsingle
    exact (le_of_eq (by dsimp [c_icv]; field_simp [hNR_pos.ne'])).trans
      (div_le_div_of_nonneg_right hsingle hNR_pos.le)
  have hCV_ge : ∀ (N : ℕ), 4 ≤ N → c_icv * (N : ℝ) ^ 2 ≤ sigmaSqCV (obsPts (P N)) f := by
    intro N hN4
    have hN2 : 2 ≤ N := by omega
    have hPN := hP_part N (by omega)
    rw [sigmaSqCV_eq_explicit hN2 (obsPts_pos hPN) (strictMono_obsPts hPN) f,
      ← sigmaSqICV_eq_cvInteriorSum (obsPts_pos hPN) (strictMono_obsPts hPN) f]
    linarith [(cvBoundaryLeft_le_holder hN2 hPN hf_hold hf0).1,
      (cvBoundaryRight_le_holder hN2 hPN hf_hold).1, hICV_ge N hN4]
  exact ⟨hf_mem, hf0, hf_ne, hP_part, hmesh,
    hnot_bigO_of_ge_sq (Real.rpow_pos_of_pos (by positivity) _) hML_ge,
    hnot_bigO_of_ge_sq hc_icv_pos hICV_ge,
    hnot_bigO_of_ge_sq hc_icv_pos hCV_ge⟩

/-- For every $T > 0$ and $0 < \alpha < 1 / 2$, there exist $f \in C^{0, \alpha}([0, T])$ with
$f(0) = 0$ and a partition sequence $(\mathcal{P}_N)$ satisfying
$\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ for which
$\hat{\sigma}_{\mathrm{ML}}^2 \neq \mathcal{O}(N^{1 - 2\alpha})$. -/
theorem exists_counterexample_sigmaSqML_holder_lt_half {T : ℝ} (hT : 0 < T)
    {α : ℝ≥0} (hα_pos : 0 < α) (hα_lt : (α : ℝ) < 1 / 2) :
    ∃ (f : ℝ → ℝ) (P : (N : ℕ) → Fin (N + 1) → ℝ),
      MemHolderSpace 0 α T f ∧ f 0 = 0 ∧
        (∀ N ≥ 1, IsIntervalPartition T N (P N)) ∧
        ((fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) ∧
        ¬ ((fun N ↦ sigmaSqML (obsPts (P N)) f) =O[atTop]
            (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) := by
  rcases clustered_construction hT hα_pos hα_lt with
    ⟨hf, hf0, _, hP, hmesh, hnotML, _, _⟩
  exact ⟨_, _, hf, hf0, hP, hmesh, hnotML⟩

/-- For every $T > 0$ and $0 < \alpha < 1 / 2$, there exist $f \in C^{0, \alpha}([0, T])$ with
$f(0) = 0$ and a partition sequence $(\mathcal{P}_N)$ satisfying
$\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ for which
$\hat{\sigma}_{\mathrm{ICV}}^2 \neq \mathcal{O}(N^{1 - 2\alpha})$. -/
theorem exists_counterexample_sigmaSqICV_holder_lt_half {T : ℝ} (hT : 0 < T)
    {α : ℝ≥0} (hα_pos : 0 < α) (hα_lt : (α : ℝ) < 1 / 2) :
    ∃ (f : ℝ → ℝ) (P : (N : ℕ) → Fin (N + 1) → ℝ),
      MemHolderSpace 0 α T f ∧ f 0 = 0 ∧
        (∀ N ≥ 1, IsIntervalPartition T N (P N)) ∧
        ((fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) ∧
        ¬ ((fun N ↦ sigmaSqICV (obsPts (P N)) f) =O[atTop]
            (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) := by
  rcases clustered_construction hT hα_pos hα_lt with
    ⟨hf, hf0, _, hP, hmesh, _, hnotICV, _⟩
  exact ⟨_, _, hf, hf0, hP, hmesh, hnotICV⟩

/-- For every $T > 0$ and $0 < \alpha < 1 / 2$, there exist $f \in C^{0, \alpha}([0, T])$ with
$f(0) = 0$ and a partition sequence $(\mathcal{P}_N)$ satisfying
$\|\mathcal{P}_N\| = \mathcal{O}(N^{-1})$ for which
$\hat{\sigma}_{\mathrm{CV}}^2 \neq \mathcal{O}(N^{1 - 2\alpha})$. -/
theorem exists_counterexample_sigmaSqCV_holder_lt_half {T : ℝ} (hT : 0 < T)
    {α : ℝ≥0} (hα_pos : 0 < α) (hα_lt : (α : ℝ) < 1 / 2) :
    ∃ (f : ℝ → ℝ) (P : (N : ℕ) → Fin (N + 1) → ℝ),
      MemHolderSpace 0 α T f ∧ f 0 = 0 ∧
        (∀ N ≥ 1, IsIntervalPartition T N (P N)) ∧
        ((fun N ↦ meshSize (P N)) =O[atTop] (fun N : ℕ ↦ (N : ℝ)⁻¹)) ∧
        ¬ ((fun N ↦ sigmaSqCV (obsPts (P N)) f) =O[atTop]
            (fun N : ℕ ↦ (N : ℝ) ^ (1 - 2 * (α : ℝ)))) := by
  rcases clustered_construction hT hα_pos hα_lt with
    ⟨hf, hf0, _, hP, hmesh, _, _, hnotCV⟩
  exact ⟨_, _, hf, hf0, hP, hmesh, hnotCV⟩

end RoughRegimeCounterexamples

end Papers.arxiv_2307_07466
