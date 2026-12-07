module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Brugnano, Gianmarco Gurioli, Felice
   Iavernaro, "A shooting-Newton procedure for solving fractional terminal value problems",
   arXiv:2312.08516v5, https://arxiv.org/abs/2312.08516, DOI:
   https://doi.org/10.1016/j.amc.2024.129164. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08516.DiscretizationDefs
public import Papers.arxiv_2312_08516.LinearVolterraFlow

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Scalar and Matrix Mittag-Leffler Theory and Semilinear Propagators

Develops the scalar and matrix Mittag-Leffler fractional calculus identities, strict positivity of
the one-parameter Mittag-Leffler function $E_\alpha(x)$ across all $x \in \mathbb{R}$ for
$0 < \alpha < 1$, quantitative truncation error bounds, and matrix/vector Mittag-Leffler
variational and state propagators for the simplified semilinear shooting-Newton method in
`arXiv:2312.08516v5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2312.08516».riemannLiouvilleIntegral_mittagLefflerOne`,
  `Papers.«arxiv-2312.08516».caputoDeriv_mittagLefflerOne`,
  `Papers.«arxiv-2312.08516».mittagLefflerOne_pos_of_lt_one`: scalar Volterra and Caputo
  eigenfunction identities and global strict positivity of $E_\alpha$ on $\mathbb{R}$ for
  $0 < \alpha < 1$.
- `Papers.«arxiv-2312.08516».summable_norm_matrixMittagLeffler_term`,
  `Papers.«arxiv-2312.08516».tendsto_matrixMittagLefflerPartial`,
  `Papers.«arxiv-2312.08516».hasSum_matrixMittagLefflerOne_apply`,
  `Papers.«arxiv-2312.08516».matrixMittagLefflerOne_smul_one`,
  `Papers.«arxiv-2312.08516».norm_matrixMittagLefflerOne_sub_partial_le`,
  `Papers.«arxiv-2312.08516».norm_matrixMittagLefflerOne_sub_partial_le_of_pow_bound`:
  Banach-algebra convergence, entrywise series expansion, scalar-identity reduction, and
  quantitative truncation error bounds.
- `Papers.«arxiv-2312.08516».matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».continuous_matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».isLinearVolterraVariationalSolution_matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».eqOn_matrixMittagLefflerPropagator_linearVariationalMatrix`,
  `Papers.«arxiv-2312.08516».linearVariationalMatrix_const_terminal`,
  `Papers.«arxiv-2312.08516».isLinearCaputoVariationalSolution_matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».differentiableOn_matrixMittagLefflerPropagator_vec`,
  `Papers.«arxiv-2312.08516».integrableOn_deriv_matrixMittagLefflerPropagator_vec`,
  `Papers.«arxiv-2312.08516».isVolterraIVPSolution_matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».isCaputoIVPSolution_matrixMittagLefflerPropagator`,
  `Papers.«arxiv-2312.08516».isCaputoTVPSolution_matrixMittagLefflerPropagator`: fundamental matrix
  and vector propagators $t \mapsto E_\alpha(\max(0, t)^\alpha L)$ for linear variational, initial
  value, and terminal value problems.

## Source correspondence

- `ShootingNewton5.tex` (`arXiv:2312.08516v5`):
  - `\label{semilin}`, `\label{semi}`, `\label{hPhi}` (Section 3.3, lines 662–677):
    `summable_norm_matrixMittagLeffler_term`, `tendsto_matrixMittagLefflerPartial`,
    `hasSum_matrixMittagLefflerOne_apply`, `matrixMittagLefflerOne_smul_one`,
    `norm_matrixMittagLefflerOne_sub_partial_le`,
    `norm_matrixMittagLefflerOne_sub_partial_le_of_pow_bound`,
    `matrixMittagLefflerPropagator`, `continuous_matrixMittagLefflerPropagator`,
    `isLinearVolterraVariationalSolution_matrixMittagLefflerPropagator`,
    `eqOn_matrixMittagLefflerPropagator_linearVariationalMatrix`,
    `linearVariationalMatrix_const_terminal`,
    `isLinearCaputoVariationalSolution_matrixMittagLefflerPropagator`,
    `differentiableOn_matrixMittagLefflerPropagator_vec`,
    `integrableOn_deriv_matrixMittagLefflerPropagator_vec`,
    `isVolterraIVPSolution_matrixMittagLefflerPropagator`,
    `isCaputoIVPSolution_matrixMittagLefflerPropagator`,
    `isCaputoTVPSolution_matrixMittagLefflerPropagator`.
-/

public section

namespace Papers.arxiv_2312_08516

open Filter Finset MeasureTheory Set
open scoped ENNReal Interval Topology

/-! ### Scalar Mittag-Leffler Fractional Calculus and Global Strict Positivity -/

private lemma nat_mul_pow_pred_le (B : ℝ) (hB : 0 ≤ B) (j : ℕ) :
    (j : ℝ) * B ^ (j - 1) ≤ (2 * B + 2) ^ j := by
  cases j with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hk2 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      induction k with
      | zero => norm_num
      | succ n ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        push_cast at ih ⊢
        linarith [show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by ring]
    have hBk : B ^ k ≤ (B + 1) ^ (k + 1) :=
      (pow_le_pow_left₀ hB (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    calc ((k + 1 : ℕ) : ℝ) * B ^ k
        ≤ (2 : ℝ) ^ (k + 1) * (B + 1) ^ (k + 1) :=
          mul_le_mul hk2 hBk (pow_nonneg hB k) (by positivity)
      _ = (2 * B + 2) ^ (k + 1) := by rw [← mul_pow]; ring

private lemma summable_coeff_div_gamma {α C R : ℝ} (hα : 0 < α)
    {a : ℕ → ℝ} (ha : ∀ j : ℕ, |a j| ≤ C * R ^ j) (u : ℝ) :
    Summable fun j : ℕ ↦ |a j| / Real.Gamma (α * (j : ℝ) + 1) * |u| ^ j := by
  refine Summable.of_nonneg_of_le (fun j ↦ by
      have hG := Real.Gamma_pos_of_pos (by positivity : 0 < α * (j : ℝ) + 1)
      positivity)
    (fun j ↦ ?_) ((Real.hasSum_mittagLeffler hα 1 (R * |u|)).summable.mul_left C)
  have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  calc |a j| / Real.Gamma (α * (j : ℝ) + 1) * |u| ^ j
      ≤ (C * R ^ j) / Real.Gamma (α * (j : ℝ) + 1) * |u| ^ j := by gcongr; exact ha j
    _ = C * ((R * |u|) ^ j / Real.Gamma (α * (j : ℝ) + 1)) := by rw [mul_pow]; ring

private lemma hasDerivAt_series_div_gamma {α C R : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    {a : ℕ → ℝ} (ha : ∀ j : ℕ, |a j| ≤ C * R ^ j) (u₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * u ^ j)
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * a (j + 1) /
        Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) * u₀ ^ j) u₀ := by
  let B : ℝ := |u₀| + 1
  have hB : 0 ≤ B := by positivity
  let c : ℕ → ℝ := fun j ↦ a j / Real.Gamma (α * (j : ℝ) + 1)
  let g : ℕ → ℝ → ℝ := fun j u ↦ c j * u ^ j
  let g' : ℕ → ℝ → ℝ := fun j u ↦ if j = 0 then 0 else c j * ((j : ℝ) * u ^ (j - 1))
  let M : ℕ → ℝ := fun j ↦ C * ((R * (2 * B + 2)) ^ j / Real.Gamma (α * (j : ℝ) + 1))
  have hM : Summable M :=
    (Real.hasSum_mittagLeffler hα 1 (R * (2 * B + 2))).summable.mul_left C
  have hg_deriv : ∀ j y, y ∈ Ioo (u₀ - 1) (u₀ + 1) → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    cases j with
    | zero => simpa [g, g'] using hasDerivAt_const y (c 0)
    | succ k =>
      simpa [g, g', Nat.succ_ne_zero] using (hasDerivAt_pow (k + 1) y).const_mul (c (k + 1))
  have hg_bound : ∀ j y, y ∈ Ioo (u₀ - 1) (u₀ + 1) → ‖g' j y‖ ≤ M j := by
    intro j y hy
    have hyB : |y| ≤ B := by
      dsimp only [B]; rw [abs_le]
      exact ⟨by linarith [hy.1, neg_abs_le u₀], by linarith [hy.2, le_abs_self u₀]⟩
    have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    by_cases hj : j = 0
    · subst hj; simp [g', M, hC]
    · simp only [g', hj, ↓reduceIte, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_pow, c,
        abs_div, abs_of_pos hG]
      have hCR : 0 ≤ C * R ^ j := (abs_nonneg _).trans (ha j)
      calc |a j| / Real.Gamma (α * (j : ℝ) + 1) * ((j : ℝ) * |y| ^ (j - 1))
          ≤ (C * R ^ j) / Real.Gamma (α * (j : ℝ) + 1) *
              ((j : ℝ) * B ^ (j - 1)) := by gcongr; exact ha j
        _ ≤ (C * R ^ j) / Real.Gamma (α * (j : ℝ) + 1) * (2 * B + 2) ^ j := by
            gcongr; exact nat_mul_pow_pred_le B hB j
        _ = M j := by dsimp only [M]; rw [mul_pow]; ring
  have hg0 : Summable fun j ↦ g j u₀ := by
    refine Summable.of_norm ((summable_coeff_div_gamma hα ha u₀).congr fun j ↦ ?_)
    have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    simp [g, c, abs_of_pos hG]
  have hd := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hg_deriv
    hg_bound (show u₀ ∈ Ioo (u₀ - 1) (u₀ + 1) by constructor <;> linarith) hg0
    (show u₀ ∈ Ioo (u₀ - 1) (u₀ + 1) by constructor <;> linarith)
  have hsum_g' : Summable fun j ↦ g' j u₀ :=
    Summable.of_norm_bounded hM fun j ↦ hg_bound j u₀ (by constructor <;> linarith)
  refine hd.congr_deriv ?_
  rw [hsum_g'.tsum_eq_zero_add]
  simp only [g', ↓reduceIte, zero_add, Nat.succ_ne_zero, Nat.add_sub_cancel, c]
  congr 1; ext j; ring

private lemma riemannLiouvilleIntegral_series_div_gamma {α C R : ℝ} (hα : 0 < α)
    {a : ℕ → ℝ} (ha : ∀ j : ℕ, |a j| ≤ C * R ^ j) {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0
      (fun x ↦ ∑' j : ℕ, a (j + 1) / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) t =
      (∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j) - a 0 := by
  have hsum_t : Summable fun j : ℕ ↦ a j / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j := by
    refine Summable.of_norm ((summable_coeff_div_gamma hα ha (t ^ α)).congr fun j ↦ ?_)
    have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    simp [abs_of_pos hG]
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [riemannLiouvilleIntegral_same, hsum_t.tsum_eq_zero_add, Real.zero_rpow hα.ne']
    have htail : (∑' j : ℕ, a (j + 1) / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) *
        (0 : ℝ) ^ (j + 1)) = 0 := by simp
    rw [htail]; simp
  · let μ : Measure ℝ := volume.restrict (Ioo 0 t)
    let F : ℕ → ℝ → ℝ := fun j x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) *
      (a (j + 1) / Real.Gamma (α * (j : ℝ) + 1) * (x - 0) ^ (α * (j : ℝ)))
    have hF_int : ∀ j : ℕ, Integrable (F j) μ := by
      intro j
      have hcont : ContinuousOn (fun x : ℝ ↦ (x - 0) ^ (α * (j : ℝ))) (Icc 0 t) := by
        simpa using (Real.continuous_rpow_const (by positivity : 0 ≤ α * (j : ℝ))).continuousOn
      have hrl : IntegrableOn (fun x ↦ ((t - x) ^ (α - 1) / Real.Gamma α) •
          (x - 0) ^ (α * (j : ℝ))) (Ioo 0 t) :=
        riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable hα hcont)
      refine IntegrableOn.congr_fun
        (hrl.const_mul (a (j + 1) / Real.Gamma (α * (j : ℝ) + 1))) (fun x _ ↦ ?_)
        measurableSet_Ioo
      dsimp only [F, smul_eq_mul]; ring
    have hF_eval : ∀ c : ℝ, ∀ j : ℕ,
        (∫ x in Ioo 0 t, ((t - x) ^ (α - 1) / Real.Gamma α) *
          (c / Real.Gamma (α * (j : ℝ) + 1) * (x - 0) ^ (α * (j : ℝ)))) =
        c / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) * (t ^ α) ^ (j + 1) := by
      intro c j
      have hpull : (∫ x in Ioo 0 t, ((t - x) ^ (α - 1) / Real.Gamma α) *
          (c / Real.Gamma (α * (j : ℝ) + 1) * (x - 0) ^ (α * (j : ℝ)))) =
          (c / Real.Gamma (α * (j : ℝ) + 1)) *
            riemannLiouvilleIntegral α 0 (fun x ↦ (x - 0) ^ (α * (j : ℝ))) t := by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        dsimp only [smul_eq_mul]; ring
      have hβ : -1 < α * (j : ℝ) := by
        have : (0 : ℝ) ≤ α * (j : ℝ) := by positivity
        linarith
      rw [hpull, riemannLiouvilleIntegral_sub_rpow hα hβ ht_pos]
      have hGj : Real.Gamma (α * (j : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hexp1 : α + α * (j : ℝ) + 1 = α * ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hexp2 : (t - 0) ^ (α + α * (j : ℝ)) = (t ^ α) ^ (j + 1) := by
        rw [sub_zero, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht_pos.le]
        congr 1; push_cast; ring
      rw [hexp1, hexp2]; field_simp [hGj]
    have hF_norm : ∀ j : ℕ, ∫ x, ‖F j x‖ ∂μ =
        |a (j + 1)| / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) * (t ^ α) ^ (j + 1) := by
      intro j
      rw [← hF_eval |a (j + 1)| j]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have htx : 0 < t - x := sub_pos.mpr hx.2
      have hx0 : 0 < x - 0 := sub_pos.mpr hx.1
      have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
      have hGj : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos htx _), abs_of_pos hGα, abs_of_pos hGj,
        abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    have hF_sum : Summable fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ := by
      rw [funext hF_norm]
      have hs := (summable_coeff_div_gamma hα ha (t ^ α)).comp_injective (add_left_injective 1)
      refine hs.congr fun j ↦ ?_
      simp [abs_of_pos (Real.rpow_pos_of_pos ht_pos α)]
    have hcongr : riemannLiouvilleIntegral α 0
        (fun x ↦ ∑' j : ℕ, a (j + 1) / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) t =
        ∫ x, (∑' j : ℕ, F j x) ∂μ := by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      dsimp only [F, smul_eq_mul]
      rw [max_eq_right hx.1.le, ← tsum_mul_left]
      congr 1; ext j
      rw [sub_zero, ← Real.rpow_natCast (x ^ α), ← Real.rpow_mul hx.1.le]
    rw [hcongr, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : (fun j : ℕ ↦ ∫ x, F j x ∂μ) =
        fun j : ℕ ↦ a (j + 1) / Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) * (t ^ α) ^ (j + 1) :=
      funext fun j ↦ hF_eval (a (j + 1)) j
    rw [hterm, hsum_t.tsum_eq_zero_add]
    simp

private lemma caputoDeriv_series_div_gamma {α C R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hC : 0 ≤ C) {a : ℕ → ℝ} (ha : ∀ j : ℕ, |a j| ≤ C * R ^ j)
    {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv fun x ↦ ∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) t ∧
    caputoDeriv α 0
      (fun x ↦ ∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) t =
      ∑' j : ℕ, a (j + 1) / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j := by
  let f : ℝ → ℝ := fun x ↦ ∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j
  have hderiv_pos : ∀ s > 0, deriv f s =
      ∑' j : ℕ, a (j + 1) / Real.Gamma (α * (j : ℝ) + α) * (s - 0) ^ (α * (j : ℝ) + α - 1) := by
    intro s hs
    have hev : f =ᶠ[𝓝 s]
        fun x ↦ ∑' j : ℕ, a j / Real.Gamma (α * (j : ℝ) + 1) * (x ^ α) ^ j := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      dsimp only [f]; simp [max_eq_right (mem_Ioi.mp hx).le]
    have hd_outer := hasDerivAt_series_div_gamma hα0 hC ha (s ^ α)
    have hd_inner : HasDerivAt (fun x : ℝ ↦ x ^ α) (α * s ^ (α - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hd := ((hd_outer.comp s hd_inner).congr_of_eventuallyEq hev).deriv
    rw [hd, ← tsum_mul_right]
    congr 1; ext j
    have hpos : 0 < α * ((j + 1 : ℕ) : ℝ) := by positivity
    have hG : Real.Gamma (α * ((j + 1 : ℕ) : ℝ) + 1) =
        (α * ((j + 1 : ℕ) : ℝ)) * Real.Gamma (α * ((j + 1 : ℕ) : ℝ)) :=
      Real.Gamma_add_one hpos.ne'
    have hG_ne : Real.Gamma (α * (j : ℝ) + α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hexp : (s ^ α) ^ j * s ^ (α - 1) = (s - 0) ^ (α * (j : ℝ) + α - 1) := by
      rw [sub_zero, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.le, ← Real.rpow_add hs]
      congr 1; ring
    have harg : α * ((j + 1 : ℕ) : ℝ) = α * (j : ℝ) + α := by push_cast; ring
    rw [hG, harg]
    calc ((j + 1 : ℕ) : ℝ) * a (j + 1) / ((α * (j : ℝ) + α) * Real.Gamma (α * (j : ℝ) + α)) *
          (s ^ α) ^ j * (α * s ^ (α - 1))
        = (a (j + 1) * ((α * ((j + 1 : ℕ) : ℝ)) /
            ((α * (j : ℝ) + α) * Real.Gamma (α * (j : ℝ) + α)))) *
            ((s ^ α) ^ j * s ^ (α - 1)) := by ring
      _ = a (j + 1) / Real.Gamma (α * (j : ℝ) + α) * (s - 0) ^ (α * (j : ℝ) + α - 1) := by
          rw [harg, hexp]
          have hpos' : α * (j : ℝ) + α ≠ 0 := by positivity
          field_simp [hpos', hG_ne]
  let μ : Measure ℝ := volume.restrict (Ioo 0 t)
  let F : ℕ → ℝ → ℝ := fun j s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
    (a (j + 1) / Real.Gamma (α * (j : ℝ) + α) * (s - 0) ^ (α * (j : ℝ) + α - 1))
  have hF_int : ∀ j : ℕ, Integrable (F j) μ := by
    intro j
    have h1 : -1 < α * (j : ℝ) + α - 1 := by
      have : (0 : ℝ) ≤ α * (j : ℝ) := by positivity
      linarith
    have h2 : -1 < (1 - α) - 1 := by linarith
    have hint_ivl : IntervalIntegrable
        (fun s : ℝ ↦ |s - 0| ^ (α * (j : ℝ) + α - 1) * |s - t| ^ ((1 - α) - 1)) volume 0 t :=
      TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow h1 h2
    have hbeta : IntegrableOn
        (fun s : ℝ ↦ |s - 0| ^ (α * (j : ℝ) + α - 1) * |s - t| ^ ((1 - α) - 1)) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hint_ivl
    refine IntegrableOn.congr_fun
      (hbeta.const_mul ((a (j + 1) / Real.Gamma (α * (j : ℝ) + α)) / Real.Gamma (1 - α)))
      (fun s hs ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos (sub_pos.mpr hs.1), abs_sub_comm s t, abs_of_pos (sub_pos.mpr hs.2)]
    dsimp only [F]; ring
  have hF_eval : ∀ c : ℝ, ∀ j : ℕ,
      (∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        (c / Real.Gamma (α * (j : ℝ) + α) * (s - 0) ^ (α * (j : ℝ) + α - 1))) =
      c / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j := by
    intro c j
    have hpull : (∫ s in Ioo 0 t, ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
        (c / Real.Gamma (α * (j : ℝ) + α) * (s - 0) ^ (α * (j : ℝ) + α - 1))) =
        (c / Real.Gamma (α * (j : ℝ) + α)) *
          riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ (s - 0) ^ (α * (j : ℝ) + α - 1)) t := by
      rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [smul_eq_mul]; ring
    have hβ : -1 < α * (j : ℝ) + α - 1 := by
      have : (0 : ℝ) ≤ α * (j : ℝ) := by positivity
      linarith
    rw [hpull, riemannLiouvilleIntegral_sub_rpow (by linarith) hβ ht]
    have hGj : Real.Gamma (α * (j : ℝ) + α) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hexp1 : α * (j : ℝ) + α - 1 + 1 = α * (j : ℝ) + α := by ring
    have hexp2 : 1 - α + (α * (j : ℝ) + α - 1) + 1 = α * (j : ℝ) + 1 := by ring
    have hexp3 : (t - 0) ^ (1 - α + (α * (j : ℝ) + α - 1)) = (t ^ α) ^ j := by
      rw [sub_zero, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
      congr 1; ring
    rw [hexp1, hexp2, hexp3]; field_simp [hGj]
  have hF_norm : ∀ j : ℕ, ∫ s, ‖F j s‖ ∂μ =
      |a (j + 1)| / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j := by
    intro j
    rw [← hF_eval |a (j + 1)| j]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s - 0 := sub_pos.mpr hs.1
    have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hGj : 0 < Real.Gamma (α * (j : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hts _), abs_of_pos hG1, abs_of_pos hGj,
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
  have hF_sum : Summable fun j : ℕ ↦ ∫ s, ‖F j s‖ ∂μ := by
    rw [funext hF_norm]
    refine Summable.of_nonneg_of_le (fun j ↦ by
        have hG := Real.Gamma_pos_of_pos (by positivity : 0 < α * (j : ℝ) + 1)
        have htα := Real.rpow_pos_of_pos ht α
        positivity)
      (fun j ↦ ?_)
      ((Real.hasSum_mittagLeffler hα0 1 (|R| * t ^ α)).summable.mul_left (C * |R|))
    have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have htα : 0 ≤ t ^ α := Real.rpow_nonneg ht.le α
    have ha1 : |a (j + 1)| ≤ C * |R| * |R| ^ j := by
      have hRj : R ^ (j + 1) ≤ |R| ^ (j + 1) := by
        calc R ^ (j + 1) ≤ |R ^ (j + 1)| := le_abs_self _
          _ = |R| ^ (j + 1) := abs_pow R (j + 1)
      calc |a (j + 1)| ≤ C * R ^ (j + 1) := ha (j + 1)
        _ ≤ C * |R| ^ (j + 1) := mul_le_mul_of_nonneg_left hRj hC
        _ = C * |R| * |R| ^ j := by rw [pow_succ]; ring
    calc |a (j + 1)| / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j
        ≤ (C * |R| * |R| ^ j) / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j := by gcongr
      _ = C * |R| * ((|R| * t ^ α) ^ j / Real.Gamma (α * (j : ℝ) + 1)) := by rw [mul_pow]; ring
  have hF_pt : ∀ s ∈ Ioo 0 t, Summable fun j : ℕ ↦ F j s := by
    intro s hs
    refine Summable.of_norm ?_
    have hts : 0 ≤ (t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α) :=
      div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)
        (Real.Gamma_pos_of_pos (by linarith)).le
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (((Real.hasSum_mittagLeffler hα0 α (|R| * s ^ α)).summable).mul_left
        (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (C * |R| * s ^ (α - 1))))
    have hGj : 0 < Real.Gamma (α * (j : ℝ) + α) := Real.Gamma_pos_of_pos (by positivity)
    have hs_pos : 0 < s := hs.1
    have ha1 : |a (j + 1)| ≤ C * |R| * |R| ^ j := by
      have hRj : R ^ (j + 1) ≤ |R| ^ (j + 1) :=
        (le_abs_self _).trans (abs_pow R (j + 1)).le
      calc |a (j + 1)| ≤ C * R ^ (j + 1) := ha (j + 1)
        _ ≤ C * |R| ^ (j + 1) := mul_le_mul_of_nonneg_left hRj hC
        _ = C * |R| * |R| ^ j := by rw [pow_succ]; ring
    have hexp : (s - 0) ^ (α * (j : ℝ) + α - 1) = (s ^ α) ^ j * s ^ (α - 1) := by
      rw [sub_zero, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
      congr 1; ring
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hts, abs_mul, abs_div, abs_of_pos hGj,
      abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr hs_pos) _), hexp]
    calc ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
          (|a (j + 1)| / Real.Gamma (α * (j : ℝ) + α) * ((s ^ α) ^ j * s ^ (α - 1)))
        ≤ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) *
          ((C * |R| * |R| ^ j) / Real.Gamma (α * (j : ℝ) + α) *
            ((s ^ α) ^ j * s ^ (α - 1))) := by gcongr
      _ = ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) * (C * |R| * s ^ (α - 1)) *
          ((|R| * s ^ α) ^ j / Real.Gamma (α * (j : ℝ) + α)) := by rw [mul_pow]; ring
  have htsum_int : Integrable (fun s ↦ ∑' j : ℕ, F j s) μ := by
    have hmeas : AEStronglyMeasurable (fun s ↦ ∑' j : ℕ, F j s) μ := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N s ↦ ∑ j ∈ range N, F j s)
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ (hF_int j).1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hF_pt s hs).hasSum.tendsto_sum_nat
    refine ⟨hmeas, ?_⟩
    have hae : (fun s ↦ ‖∑' j : ℕ, F j s‖ₑ) ≤ᵐ[μ] fun s ↦ ∑' j : ℕ, ‖F j s‖ₑ :=
      Filter.Eventually.of_forall fun s ↦ eNorm_tsum_le_tsum_eNorm
    refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
    rw [lintegral_tsum fun j ↦ (hF_int j).1.eNorm]
    have hl (j : ℕ) : ∫⁻ s, ‖F j s‖ₑ ∂μ = ‖∫ s, ‖F j s‖ ∂μ‖ₑ := by
      dsimp only [eNorm]
      rw [lintegral_coe_eq_integral _ (hF_int j).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
        Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [coe_nnNorm]
    simp_rw [hl]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hF_sum.abs)).lt_top
  have heq_on : EqOn (fun s ↦ ((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv f s)
      (fun s ↦ ∑' j : ℕ, F j s) (Ioo 0 t) := by
    intro s hs
    dsimp only [F, smul_eq_mul]
    rw [hderiv_pos s hs.1, ← tsum_mul_left]
  refine ⟨riemannLiouvilleIntegrable_iff.mpr
    (IntegrableOn.congr_fun htsum_int heq_on.symm measurableSet_Ioo), ?_⟩
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo heq_on,
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact congr_arg tsum (funext fun j ↦ hF_eval (a (j + 1)) j)

/-- Volterra integral identity for the one-parameter Mittag-Leffler eigenfunction: for
$\alpha > 0$, $w \in \mathbb{R}$, and $t \ge 0$,
$I_{0^+}^\alpha(x \mapsto w E_\alpha(w \max(0, x)^\alpha))(t) = E_\alpha(w t^\alpha) - 1$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne {α : ℝ} (hα : 0 < α) (w : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    riemannLiouvilleIntegral α 0
      (fun x ↦ w * Real.mittagLefflerOne α (w * max 0 x ^ α)) t =
      Real.mittagLefflerOne α (w * t ^ α) - 1 := by
  have h := riemannLiouvilleIntegral_series_div_gamma (C := 1) (R := |w|) hα
    (a := fun j ↦ w ^ j) (fun j ↦ by simp [abs_pow]) ht
  have hlhs : (fun x : ℝ ↦ ∑' j : ℕ, w ^ (j + 1) / Real.Gamma (α * (j : ℝ) + 1) *
      (max 0 x ^ α) ^ j) =
      fun x : ℝ ↦ w * Real.mittagLefflerOne α (w * max 0 x ^ α) := by
    ext x
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 (w * max 0 x ^ α)).tsum_eq,
      ← tsum_mul_left]
    congr 1; ext j; rw [pow_succ', mul_pow]; ring
  have hrhs : (∑' j : ℕ, w ^ j / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j) =
      Real.mittagLefflerOne α (w * t ^ α) := by
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα 1 (w * t ^ α)).tsum_eq]
    congr 1; ext j; rw [mul_pow]; ring
  simpa [hlhs, hrhs] using h

/-- Riemann–Liouville integrability of the derivative of $x \mapsto E_\alpha(w \max(0, x)^\alpha)$
at order $1 - \alpha$ on $(0, t)$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem riemannLiouvilleIntegrable_deriv_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (w : ℝ) {t : ℝ} (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0
      (deriv fun x ↦ Real.mittagLefflerOne α (w * max 0 x ^ α)) t := by
  have h := (caputoDeriv_series_div_gamma (C := 1) (R := |w|) hα0 hα1 zero_le_one
    (a := fun j ↦ w ^ j) (fun j ↦ by simp [abs_pow]) ht).1
  have hfun : (fun x : ℝ ↦ ∑' j : ℕ, w ^ j / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) =
      fun x : ℝ ↦ Real.mittagLefflerOne α (w * max 0 x ^ α) := by
    ext x
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα0 1 (w * max 0 x ^ α)).tsum_eq]
    congr 1; ext j; rw [mul_pow]; ring
  rwa [hfun] at h

/-- Caputo fractional eigenfunction identity for the one-parameter Mittag-Leffler function: for
$0 < \alpha < 1$, $w \in \mathbb{R}$, and $t > 0$,
$({}^C D_{0^+}^\alpha (x \mapsto E_\alpha(w \max(0, x)^\alpha)))(t) = w E_\alpha(w t^\alpha)$. -/
theorem caputoDeriv_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ)
    {t : ℝ} (ht : 0 < t) :
    caputoDeriv α 0 (fun x ↦ Real.mittagLefflerOne α (w * max 0 x ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
  have h := (caputoDeriv_series_div_gamma (C := 1) (R := |w|) hα0 hα1 zero_le_one
    (a := fun j ↦ w ^ j) (fun j ↦ by simp [abs_pow]) ht).2
  have hfun : (fun x : ℝ ↦ ∑' j : ℕ, w ^ j / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j) =
      fun x : ℝ ↦ Real.mittagLefflerOne α (w * max 0 x ^ α) := by
    ext x
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα0 1 (w * max 0 x ^ α)).tsum_eq]
    congr 1; ext j; rw [mul_pow]; ring
  have hrhs : (∑' j : ℕ, w ^ (j + 1) / Real.Gamma (α * (j : ℝ) + 1) * (t ^ α) ^ j) =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
    rw [Real.mittagLefflerOne_def, ← (Real.hasSum_mittagLeffler hα0 1 (w * t ^ α)).tsum_eq,
      ← tsum_mul_left]
    congr 1; ext j; rw [pow_succ', mul_pow]; ring
  rwa [hfun, hrhs] at h

/-- Strict positivity of the one-parameter Mittag-Leffler function across the entire real line
when $0 < \alpha < 1$: for every $x \in \mathbb{R}$, $0 < E_\alpha(x)$. -/
theorem mittagLefflerOne_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < Real.mittagLefflerOne α x := by
  rcases le_or_gt 0 x with hx | hx
  · exact Real.mittagLefflerOne_pos hα0 hx
  · by_contra! hle
    let y : ℝ → ℝ := fun t ↦ Real.mittagLefflerOne α ((-1 : ℝ) * max 0 t ^ α)
    have hy_cont : Continuous y :=
      (Real.contDiff_mittagLefflerOne hα0).continuous.comp
        (continuous_const.mul ((continuous_const.max continuous_id).rpow_const
          fun _ ↦ Or.inr hα0.le))
    have hy0 : y 0 = 1 := by simp [y, Real.zero_rpow hα0.ne']
    let T : ℝ := (-x) ^ α⁻¹
    have hT_pos : 0 < T := Real.rpow_pos_of_pos (neg_pos.mpr hx) α⁻¹
    have hyT : y T = Real.mittagLefflerOne α x := by
      dsimp only [y, T]
      rw [max_eq_right hT_pos.le, ← Real.rpow_mul (neg_pos.mpr hx).le, inv_mul_cancel₀ hα0.ne',
        Real.rpow_one]
      ring_nf
    let S : Set ℝ := Icc 0 T ∩ {t : ℝ | y t ≤ 0}
    have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hy_cont)
    have hS_ne : S.Nonempty := ⟨T, ⟨hT_pos.le, le_rfl⟩, hyT.le.trans hle⟩
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_comp.sInf_mem hS_ne
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      have : y 0 ≤ 0 := h0 ▸ ht₀_mem.2
      linarith
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 ht₀_ne.symm
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
    have hyt₀ : y t₀ = 0 := by
      refine le_antisymm ht₀_mem.2 ?_
      by_contra! hneg
      have hmem : {t : ℝ | y t < 0} ∈ 𝓝 t₀ := (isOpen_Iio.preimage hy_cont).mem_nhds hneg
      rw [Metric.mem_nhds_iff] at hmem
      obtain ⟨δ, hδ, hball⟩ := hmem
      let s₁ : ℝ := t₀ - min (δ / 2) (t₀ / 2)
      have hs₁_lt : s₁ < t₀ := sub_lt_self t₀ (lt_min (half_pos hδ) (half_pos ht₀_pos))
      have hs₁_S : s₁ ∈ S := by
        refine ⟨⟨by dsimp only [s₁]; linarith [min_le_right (δ / 2) (t₀ / 2)],
          hs₁_lt.le.trans ht₀_mem.1.2⟩, show y s₁ ≤ 0 from le_of_lt (hball ?_)⟩
        rw [Metric.mem_ball, Real.dist_eq, show s₁ - t₀ = -min (δ / 2) (t₀ / 2) by ring, abs_neg,
          abs_of_pos (lt_min (half_pos hδ) (half_pos ht₀_pos))]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      linarith [csInf_le hS_bdd hs₁_S]
    have hy_pos_on : ∀ s ∈ Ioo 0 t₀, 0 < y s := by
      intro s hs
      by_contra! hys
      have hs_S : s ∈ S := ⟨⟨hs.1.le, hs.2.le.trans ht₀_mem.1.2⟩, hys⟩
      linarith [csInf_le hS_bdd hs_S, hs.2]
    have hy_hasDeriv : ∀ s > 0,
        HasDerivAt y ((-1 : ℝ) * s ^ (α - 1) * Real.mittagLeffler α α ((-1 : ℝ) * s ^ α)) s := by
      intro s hs
      have hev : y =ᶠ[𝓝 s] fun t ↦ Real.mittagLefflerOne α ((-1 : ℝ) * t ^ α) := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        dsimp only [y]; rw [max_eq_right (mem_Ioi.mp ht).le]
      exact (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-1) hs).congr_of_eventuallyEq hev
    have hdy_cont : ContinuousOn (deriv y) (Ioi 0) := by
      refine ContinuousOn.congr (f := fun s ↦
          (-1 : ℝ) * s ^ (α - 1) * Real.mittagLeffler α α ((-1 : ℝ) * s ^ α)) ?_
        fun s hs ↦ (hy_hasDeriv s hs).deriv
      refine ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne')).mul ?_)
      exact (Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun s hs ↦ Or.inl (mem_Ioi.mp hs).ne'))
    let ε : ℕ → ℝ := fun n ↦ t₀ / (2 * ((n : ℝ) + 2))
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
    have hε_lt : ∀ n : ℕ, ε n < t₀ / 2 := fun n ↦ by
      dsimp only [ε]
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hε_anti : Antitone ε := fun m n hmn ↦ by
      dsimp only [ε]
      gcongr
    have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 2)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
      simpa [ε, div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hden)
    have hibp : ∀ n : ℕ, ∫ s in ε n..(t₀ - ε n), (t₀ - s) ^ (-α) * deriv y s ≤
        ε n ^ (-α) * y (t₀ - ε n) - (t₀ - ε n) ^ (-α) * y (ε n) := by
      intro n
      have hab : ε n < t₀ - ε n := by linarith [hε_lt n]
      have hu : ∀ s ∈ [[ε n, t₀ - ε n]],
          HasDerivAt (fun s ↦ (t₀ - s) ^ (-α)) (α * (t₀ - s) ^ (-α - 1)) s := by
        intro s hs
        rw [uIcc_of_le hab.le] at hs
        have hts : t₀ - s ≠ 0 := by linarith [hs.2, hε_pos n]
        have hsub_d : HasDerivAt (fun x ↦ t₀ - x) (0 - 1) s :=
          (hasDerivAt_const s t₀).sub (hasDerivAt_id s)
        exact (hsub_d.rpow_const (p := -α) (Or.inl hts)).congr_deriv (by ring)
      have hv : ∀ s ∈ [[ε n, t₀ - ε n]], HasDerivAt y (deriv y s) s := by
        intro s hs
        rw [uIcc_of_le hab.le] at hs
        exact (hy_hasDeriv s (by linarith [hs.1, hε_pos n])).differentiableAt.hasDerivAt
      have hu' : IntervalIntegrable (fun s ↦ α * (t₀ - s) ^ (-α - 1)) volume
          (ε n) (t₀ - ε n) := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab.le]
        exact continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (by linarith [hs.2, hε_pos n]))
      have hv' : IntervalIntegrable (deriv y) volume (ε n) (t₀ - ε n) := by
        refine (hdy_cont.mono ?_).intervalIntegrable
        rw [uIcc_of_le hab.le]
        exact fun s hs ↦ mem_Ioi.mpr (by linarith [hs.1, hε_pos n])
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv',
        show t₀ - (t₀ - ε n) = ε n by ring]
      have hnn : 0 ≤ ∫ s in ε n..(t₀ - ε n), α * (t₀ - s) ^ (-α - 1) * y s := by
        refine intervalIntegral.integral_nonneg hab.le fun s hs ↦ ?_
        have hs_Ioo : s ∈ Ioo 0 t₀ := ⟨by linarith [hs.1, hε_pos n], by linarith [hs.2, hε_pos n]⟩
        exact mul_nonneg (mul_nonneg hα0.le
          (Real.rpow_nonneg (sub_pos.mpr hs_Ioo.2).le _)) (hy_pos_on s hs_Ioo).le
      linarith
    have hint_Ioo : IntegrableOn (fun s ↦ (t₀ - s) ^ (-α) * deriv y s) (Ioo 0 t₀) := by
      have hrl := riemannLiouvilleIntegrable_iff.mp
        (riemannLiouvilleIntegrable_deriv_mittagLefflerOne hα0 hα1 (-1) ht₀_pos)
      refine IntegrableOn.congr_fun (hrl.const_mul (Real.Gamma (1 - α))) (fun s _ ↦ ?_)
        measurableSet_Ioo
      have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      dsimp only [y, smul_eq_mul]
      rw [show (1 - α) - 1 = -α by ring]
      field_simp [hG]
    have hlhs : Tendsto (fun n ↦ ∫ s in ε n..(t₀ - ε n), (t₀ - s) ^ (-α) * deriv y s)
        atTop (𝓝 0) := by
      let A : ℕ → Set ℝ := fun n ↦ Ioc (ε n) (t₀ - ε n)
      have hA_mono : Monotone A := fun m n hmn s hs ↦
        ⟨lt_of_le_of_lt (hε_anti hmn) hs.1, hs.2.trans (by linarith [hε_anti hmn])⟩
      have hA_union : (⋃ n : ℕ, A n) = Ioo 0 t₀ := by
        ext s
        simp only [mem_iUnion, A, Set.mem_Ioc, Set.mem_Ioo]
        refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨lt_trans (hε_pos n) h1, lt_of_le_of_lt h2
          (by linarith [hε_pos n])⟩, fun ⟨hs0, hst⟩ ↦ ?_⟩
        have hmin : 0 < min s (t₀ - s) := lt_min hs0 (sub_pos.mpr hst)
        obtain ⟨n, hn⟩ := (hε_tendsto.eventually (gt_mem_nhds hmin)).exists
        exact ⟨n, lt_of_lt_of_le hn (min_le_left _ _),
          by linarith [lt_of_lt_of_le hn (min_le_right s (t₀ - s))]⟩
      have htend := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ioc) hA_mono
        (hA_union.symm ▸ hint_Ioo)
      have hval : ∫ s in Ioo 0 t₀, (t₀ - s) ^ (-α) * deriv y s = 0 := by
        have hcap := caputoDeriv_mittagLefflerOne hα0 hα1 (-1) ht₀_pos
        change caputoDeriv α 0 y t₀ = (-1 : ℝ) * Real.mittagLefflerOne α ((-1 : ℝ) * t₀ ^ α)
          at hcap
        have hy_t₀' : Real.mittagLefflerOne α ((-1 : ℝ) * t₀ ^ α) = 0 := by
          simpa [y, max_eq_right ht₀_pos.le] using hyt₀
        rw [hy_t₀', mul_zero, caputoDeriv_def, riemannLiouvilleIntegral_def] at hcap
        have hpull : (∫ s in Ioo 0 t₀, (t₀ - s) ^ (-α) * deriv y s) =
            Real.Gamma (1 - α) *
              ∫ s in Ioo 0 t₀, ((t₀ - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv y s := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          have hG : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
          dsimp only [smul_eq_mul]
          rw [show (1 - α) - 1 = -α by ring]; field_simp [hG]
        rw [hpull, hcap, mul_zero]
      rw [hA_union, hval] at htend
      refine htend.congr fun n ↦ ?_
      exact (intervalIntegral.integral_of_le (by linarith [hε_lt n])).symm
    have hrhs1 : Tendsto (fun n ↦ ε n ^ (-α) * y (t₀ - ε n)) atTop (𝓝 0) := by
      have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t₀ + h) - y t₀)) (𝓝[≠] 0)
          (𝓝 (deriv y t₀)) :=
        hasDerivAt_iff_tendsto_slope_zero.mp (hy_hasDeriv t₀ ht₀_pos).differentiableAt.hasDerivAt
      have hneg_nhds : Tendsto (fun n ↦ -ε n) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨by simpa using hε_tendsto.neg,
          Filter.Eventually.of_forall fun n ↦ neg_ne_zero.mpr (hε_pos n).ne'⟩
      have hpow0 : Tendsto (fun n ↦ ε n ^ (1 - α)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow (by linarith : 1 - α ≠ 0)] using
          (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - α)).continuousAt.tendsto.comp
            hε_tendsto
      have hprod := hpow0.mul ((hslope.comp hneg_nhds).neg)
      rw [zero_mul] at hprod
      refine hprod.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, smul_eq_mul]
      have hεn : 0 < ε n := hε_pos n
      rw [hyt₀, sub_zero, show t₀ + -ε n = t₀ - ε n by ring,
        show -((-ε n)⁻¹ * y (t₀ - ε n)) = ε n ^ (-1 : ℝ) * y (t₀ - ε n) by
          rw [Real.rpow_neg_one]; field_simp [hεn.ne'],
        ← mul_assoc, ← Real.rpow_add hεn, show 1 - α + -1 = -α by ring]
    have hrhs2 : Tendsto (fun n ↦ (t₀ - ε n) ^ (-α) * y (ε n)) atTop (𝓝 (t₀ ^ (-α))) := by
      have hsub : Tendsto (fun n ↦ t₀ - ε n) atTop (𝓝 t₀) := by
        simpa using tendsto_const_nhds.sub hε_tendsto
      have hrp : Tendsto (fun n ↦ (t₀ - ε n) ^ (-α)) atTop (𝓝 (t₀ ^ (-α))) :=
        (Real.continuousAt_rpow_const t₀ (-α) (Or.inl ht₀_pos.ne')).tendsto.comp hsub
      simpa [hy0] using hrp.mul (hy_cont.continuousAt.tendsto.comp hε_tendsto)
    have hrhs : Tendsto (fun n ↦ ε n ^ (-α) * y (t₀ - ε n) - (t₀ - ε n) ^ (-α) * y (ε n))
        atTop (𝓝 (-t₀ ^ (-α))) := by
      simpa using hrhs1.sub hrhs2
    have hcontra : 0 ≤ -t₀ ^ (-α) :=
      le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hibp)
    linarith [Real.rpow_pos_of_pos ht₀_pos (-α)]

/-! ### Matrix Mittag-Leffler Theory and Semilinear Variational Propagators -/

private lemma norm_pow_toEuclideanCLM_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (j : ℕ) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M‖ ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

/-- `Matrix.toEuclideanCLM` maps `matrixMittagLefflerPartial` to the corresponding partial sum in
the Banach algebra of continuous linear operators. -/
@[simp, grind =] theorem toEuclideanCLM_matrixMittagLefflerPartial {m : ℕ} (α : ℝ)
    (M : Matrix (Fin m) (Fin m) ℝ) (J : ℕ) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (matrixMittagLefflerPartial α M J) =
      ∑ j ∈ range (J + 1), (Real.Gamma (α * (j : ℝ) + 1))⁻¹ •
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j := by
  rw [matrixMittagLefflerPartial_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_pow]

/-- Absolute norm summability of the operator-valued Mittag-Leffler series for $\alpha > 0$. -/
theorem summable_norm_matrixMittagLeffler_term {m : ℕ} {α : ℝ} (hα : 0 < α)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Summable fun j : ℕ ↦
      ‖(Real.Gamma (α * (j : ℝ) + 1))⁻¹ •
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ j‖ := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    (Real.hasSum_mittagLeffler hα 1 ‖e M‖).summable
  have hG : 0 < Real.Gamma (α * (j : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hG, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_pow_toEuclideanCLM_le M j) hG.le

/-- Partial sums `matrixMittagLefflerPartial α M J` converge to `matrixMittagLefflerOne α M` as
$J \to \infty$ for $\alpha > 0$. -/
theorem tendsto_matrixMittagLefflerPartial {m : ℕ} {α : ℝ} (hα : 0 < α)
    (M : Matrix (Fin m) (Fin m) ℝ) :
    Tendsto (matrixMittagLefflerPartial α M) atTop (𝓝 (matrixMittagLefflerOne α M)) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hsum := (summable_norm_matrixMittagLeffler_term hα M).of_norm.hasSum
  have htend_clm : Tendsto (fun J : ℕ ↦ e (matrixMittagLefflerPartial α M J)) atTop
      (𝓝 (e (matrixMittagLefflerOne α M))) := by
    dsimp only [e]
    simp_rw [toEuclideanCLM_matrixMittagLefflerPartial, toEuclideanCLM_matrixMittagLefflerOne]
    exact hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_symm := Matrix.continuous_toEuclideanCLM_symm.continuousAt.tendsto.comp htend_clm
  have h1 : (e.symm ∘ fun J : ℕ ↦ e (matrixMittagLefflerPartial α M J)) =
      matrixMittagLefflerPartial α M := funext fun J ↦ e.symm_apply_apply _
  have h2 : e.symm (e (matrixMittagLefflerOne α M)) = matrixMittagLefflerOne α M :=
    e.symm_apply_apply _
  exact h1 ▸ h2 ▸ htend_symm

/-- Entrywise power-series expansion of `matrixMittagLefflerOne α M` for $\alpha > 0$. -/
theorem hasSum_matrixMittagLefflerOne_apply {m : ℕ} {α : ℝ} (hα : 0 < α)
    (M : Matrix (Fin m) (Fin m) ℝ) (i k : Fin m) :
    HasSum (fun j : ℕ ↦ (Real.Gamma (α * (j : ℝ) + 1))⁻¹ * (M ^ j) i k)
      (matrixMittagLefflerOne α M i k) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let proj : (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single k 1))
  have hproj : ∀ A : Matrix (Fin m) (Fin m) ℝ, proj (e A) = A i k := by
    intro A
    change (e A (EuclideanSpace.single k 1)).ofLp i = A i k
    rw [Matrix.ofLp_toEuclideanCLM]
    have hsingle : (EuclideanSpace.single k (1 : ℝ)).ofLp = Pi.single k 1 := rfl
    rw [hsingle, Matrix.mulVec_single_one, Matrix.col_apply]
  have hs := (summable_norm_matrixMittagLeffler_term hα M).of_norm.hasSum
  rw [← toEuclideanCLM_matrixMittagLefflerOne] at hs
  have hp := proj.hasSum hs
  rw [hproj (matrixMittagLefflerOne α M)] at hp
  refine hp.congr_fun fun j ↦ ?_
  rw [map_smul, smul_eq_mul, ← map_pow, hproj (M ^ j)]

/-- On scalar multiples of the identity matrix, `matrixMittagLefflerOne` reduces to the scalar
one-parameter Mittag-Leffler function for $\alpha > 0$. -/
theorem matrixMittagLefflerOne_smul_one {m : ℕ} {α : ℝ} (hα : 0 < α) (w : ℝ) :
    matrixMittagLefflerOne α (w • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      Real.mittagLefflerOne α w • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  apply EquivLike.injective e
  dsimp only [e]
  rw [toEuclideanCLM_matrixMittagLefflerOne, map_smul, map_one, map_smul, map_one,
    Real.mittagLefflerOne_def,
    ← ((Real.hasSum_mittagLeffler hα 1 w).smul_const
      (1 : EuclideanSpace ℝ (Fin m) →L[ℝ] _)).tsum_eq]
  congr 1; ext j
  rw [smul_pow, one_pow, smul_smul, div_eq_inv_mul]

private lemma gamma_add_one_mul_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.Gamma (x + 1) * Real.Gamma (y + 1) ≤ Real.Gamma (x + y + 1) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · have heval := riemannLiouvilleIntegral_sub_rpow hy_pos
        (by linarith : -1 < x) (zero_lt_one : (0 : ℝ) < 1)
      simp only [sub_zero, Real.one_rpow, mul_one, show y + x + 1 = x + y + 1 by ring] at heval
      have hconst := riemannLiouvilleIntegral_const hy_pos (zero_le_one : (0 : ℝ) ≤ 1) (1 : ℝ)
      simp only [sub_zero, Real.one_rpow, smul_eq_mul, mul_one] at hconst
      have hmono := riemannLiouvilleIntegral_mono_on hy_pos
        (ContinuousOn.riemannLiouvilleIntegrable hy_pos
          (Real.continuous_rpow_const hx).continuousOn)
        (ContinuousOn.riemannLiouvilleIntegrable hy_pos continuousOn_const)
        fun s hs ↦ Real.rpow_le_one hs.1.le hs.2.le hx
      rw [heval, hconst] at hmono
      have hGy : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by positivity)
      have hGxy : 0 < Real.Gamma (x + y + 1) := Real.Gamma_pos_of_pos (by positivity)
      exact (div_le_div_iff₀ hGxy hGy).mp hmono |>.trans_eq (one_mul _)

/-- Quantitative operator-norm remainder bound for `matrixMittagLefflerPartial α M J` in terms of
the two-parameter scalar Mittag-Leffler tail $\|M\|^{J+1} E_{\alpha, \alpha(J+1)+1}(\|M\|)$. -/
theorem norm_matrixMittagLefflerOne_sub_partial_le {m : ℕ} {α : ℝ} (hα : 0 < α)
    (M : Matrix (Fin m) (Fin m) ℝ) (J : ℕ) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerOne α M - matrixMittagLefflerPartial α M J)‖ ≤
      ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M‖ ^ (J + 1) *
        Real.mittagLeffler α (α * ((J : ℝ) + 1) + 1)
          ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M‖ := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hs := (summable_norm_matrixMittagLeffler_term hα M).of_norm.hasSum
  have htail := (hasSum_nat_add_iff' (J + 1)).mpr hs
  rw [map_sub, toEuclideanCLM_matrixMittagLefflerOne, toEuclideanCLM_matrixMittagLefflerPartial,
    ← htail.tsum_eq]
  have htsum_norm : Summable fun k : ℕ ↦
      ‖(Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1))⁻¹ • (e M) ^ (k + (J + 1))‖ :=
    (summable_norm_matrixMittagLeffler_term hα M).comp_injective (add_left_injective (J + 1))
  refine (norm_tsum_le_tsum_norm htsum_norm).trans ?_
  have hml := (Real.hasSum_mittagLeffler hα (α * ((J : ℝ) + 1) + 1) ‖e M‖).mul_left
    (‖e M‖ ^ (J + 1))
  rw [← hml.tsum_eq]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) htsum_norm hml.summable
  have hG : 0 < Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by positivity)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hG, inv_mul_eq_div]
  calc ‖(e M) ^ (k + (J + 1))‖ / Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1)
      ≤ ‖e M‖ ^ (k + (J + 1)) / Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1) :=
        div_le_div_of_nonneg_right (norm_pow_toEuclideanCLM_le M _) hG.le
    _ = ‖e M‖ ^ (J + 1) * (‖e M‖ ^ k / Real.Gamma (α * (k : ℝ) + (α * ((J : ℝ) + 1) + 1))) := by
        rw [pow_add, mul_comm (‖e M‖ ^ k), mul_div_assoc]
        congr 2; push_cast; ring

/-- Quantitative operator-norm truncation error bound under the practical stopping criterion
$\frac{\|M^J\|}{\Gamma(\alpha J + 1)} \le \varepsilon$ for $\alpha > 0$. -/
theorem norm_matrixMittagLefflerOne_sub_partial_le_of_pow_bound {m : ℕ} {α : ℝ} (hα : 0 < α)
    (M : Matrix (Fin m) (Fin m) ℝ) (J : ℕ) {ε : ℝ}
    (hε : ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M) ^ J‖ /
      Real.Gamma (α * (J : ℝ) + 1) ≤ ε) :
    ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerOne α M - matrixMittagLefflerPartial α M J)‖ ≤
      ε * (Real.mittagLefflerOne α ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M‖ - 1) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hs := (summable_norm_matrixMittagLeffler_term hα M).of_norm.hasSum
  have htail := (hasSum_nat_add_iff' (J + 1)).mpr hs
  rw [map_sub, toEuclideanCLM_matrixMittagLefflerOne, toEuclideanCLM_matrixMittagLefflerPartial,
    ← htail.tsum_eq]
  have htsum_norm : Summable fun k : ℕ ↦
      ‖(Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1))⁻¹ • (e M) ^ (k + (J + 1))‖ :=
    (summable_norm_matrixMittagLeffler_term hα M).comp_injective (add_left_injective (J + 1))
  have hml1 : HasSum (fun k : ℕ ↦ ‖e M‖ ^ (k + 1) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1))
      (Real.mittagLefflerOne α ‖e M‖ - 1) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_mittagLeffler hα 1 ‖e M‖)
    simpa [Real.mittagLefflerOne_def] using h0
  have hml_nn : 0 ≤ Real.mittagLefflerOne α ‖e M‖ - 1 :=
    tsum_nonneg (fun k ↦ by
      have hG := Real.Gamma_pos_of_pos (by positivity : 0 < α * ((k + 1 : ℕ) : ℝ) + 1)
      positivity) |>.trans_eq hml1.tsum_eq
  refine (norm_tsum_le_tsum_norm htsum_norm).trans ?_
  refine (Summable.tsum_le_tsum (fun k ↦ ?_) htsum_norm
    (hml1.summable.mul_left (‖(e M) ^ J‖ / Real.Gamma (α * (J : ℝ) + 1)))).trans ?_
  · have hGJ : 0 < Real.Gamma (α * (J : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hGk : 0 < Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hGsum : 0 < Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hG_le : Real.Gamma (α * (J : ℝ) + 1) * Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1) ≤
        Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1) := by
      have h := gamma_add_one_mul_le (x := α * (J : ℝ)) (y := α * ((k + 1 : ℕ) : ℝ))
        (by positivity) (by positivity)
      rwa [show α * (J : ℝ) + α * ((k + 1 : ℕ) : ℝ) + 1 =
        α * ((k + (J + 1) : ℕ) : ℝ) + 1 by push_cast; ring] at h
    have hpow : ‖(e M) ^ (k + (J + 1))‖ ≤ ‖(e M) ^ J‖ * ‖e M‖ ^ (k + 1) := by
      rw [show k + (J + 1) = J + (k + 1) by omega, pow_add]
      exact (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_pow_toEuclideanCLM_le M (k + 1)) (norm_nonneg _))
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hGsum, inv_mul_eq_div]
    calc ‖(e M) ^ (k + (J + 1))‖ / Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1)
        ≤ (‖(e M) ^ J‖ * ‖e M‖ ^ (k + 1)) / Real.Gamma (α * ((k + (J + 1) : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_right hpow hGsum.le
      _ ≤ (‖(e M) ^ J‖ * ‖e M‖ ^ (k + 1)) /
            (Real.Gamma (α * (J : ℝ) + 1) * Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hGJ hGk) hG_le
      _ = (‖(e M) ^ J‖ / Real.Gamma (α * (J : ℝ) + 1)) *
            (‖e M‖ ^ (k + 1) / Real.Gamma (α * ((k + 1 : ℕ) : ℝ) + 1)) :=
          (div_mul_div_comm _ _ _ _).symm
  · rw [tsum_mul_left, hml1.tsum_eq]
    exact mul_le_mul_of_nonneg_right hε hml_nn

private lemma abs_matrix_pow_entry_le {m : ℕ} (L : Matrix (Fin m) (Fin m) ℝ)
    (i k : Fin m) (j : ℕ) :
    |(L ^ j) i k| ≤ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L‖ ^ j := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hentry : (L ^ j) i k = ((e L ^ j) (EuclideanSpace.single k 1)).ofLp i := by
    rw [← map_pow, Matrix.ofLp_toEuclideanCLM]
    have hsingle : (EuclideanSpace.single k (1 : ℝ)).ofLp = Pi.single k 1 := rfl
    rw [hsingle, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hentry, ← Real.norm_eq_abs]
  calc ‖((e L ^ j) (EuclideanSpace.single k 1)).ofLp i‖
      ≤ ‖(e L ^ j) (EuclideanSpace.single k 1)‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖e L ^ j‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖e L ^ j‖ := by simp
    _ ≤ ‖e L‖ ^ j := norm_pow_toEuclideanCLM_le L j

/-- Canonical matrix Mittag-Leffler propagator curve
$t \mapsto E_\alpha(\max(0, t)^\alpha L)$ for an autonomous linear system. -/
noncomputable def matrixMittagLefflerPropagator {m : ℕ} (α : ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  matrixMittagLefflerOne α (max 0 t ^ α • L)

/-- Definitional unfolding of `matrixMittagLefflerPropagator`. -/
lemma matrixMittagLefflerPropagator_def {m : ℕ} (α : ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    matrixMittagLefflerPropagator α L t = matrixMittagLefflerOne α (max 0 t ^ α • L) := by rfl

@[simp, grind =] theorem matrixMittagLefflerPropagator_apply {m : ℕ} (α : ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i k : Fin m) :
    matrixMittagLefflerPropagator α L t i k =
      matrixMittagLefflerOne α (max 0 t ^ α • L) i k := by rfl

@[simp, grind =] theorem matrixMittagLefflerPropagator_zero {m : ℕ} {α : ℝ} (hα : 0 < α)
    (L : Matrix (Fin m) (Fin m) ℝ) :
    matrixMittagLefflerPropagator α L 0 = 1 := by
  rw [matrixMittagLefflerPropagator_def, max_self, Real.zero_rpow hα.ne', zero_smul,
    matrixMittagLefflerOne_zero]

/-- On $[0, \infty)$, `matrixMittagLefflerPropagator α L t` equals
`matrixMittagLefflerOne α (t ^ α • L)`. -/
theorem matrixMittagLefflerPropagator_of_nonneg {m : ℕ} (α : ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    matrixMittagLefflerPropagator α L t = matrixMittagLefflerOne α (t ^ α • L) := by
  rw [matrixMittagLefflerPropagator_def, max_eq_right ht]

private lemma matrixMittagLefflerPropagator_entry_eq_tsum {m : ℕ} {α : ℝ} (hα : 0 < α)
    (L : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i k : Fin m) :
    matrixMittagLefflerPropagator α L t i k =
      ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) * (max 0 t ^ α) ^ j := by
  rw [matrixMittagLefflerPropagator_apply,
    ← (hasSum_matrixMittagLefflerOne_apply hα (max 0 t ^ α • L) i k).tsum_eq]
  congr 1; ext j
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

private lemma mul_matrixMittagLefflerPropagator_entry_eq_tsum {m : ℕ} {α : ℝ} (hα : 0 < α)
    (L : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) (i k : Fin m) :
    (L * matrixMittagLefflerPropagator α L t) i k =
      ∑' j : ℕ, (L ^ (j + 1)) i k / Real.Gamma (α * (j : ℝ) + 1) * (max 0 t ^ α) ^ j := by
  rw [Matrix.mul_apply]
  simp only [matrixMittagLefflerPropagator_apply]
  have hs := hasSum_sum (s := Finset.univ) fun r _ ↦
    (hasSum_matrixMittagLefflerOne_apply hα (max 0 t ^ α • L) r k).mul_left (L i r)
  rw [← hs.tsum_eq]
  congr 1; ext j
  have hterm : (∑ r : Fin m, L i r *
      ((Real.Gamma (α * (j : ℝ) + 1))⁻¹ * ((max 0 t ^ α • L) ^ j) r k)) =
      (Real.Gamma (α * (j : ℝ) + 1))⁻¹ * (max 0 t ^ α) ^ j *
        ∑ r : Fin m, L i r * (L ^ j) r k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hterm, ← Matrix.mul_apply, ← pow_succ', div_eq_mul_inv]; ring

/-- Continuity of the matrix Mittag-Leffler propagator $t \mapsto E_\alpha(\max(0, t)^\alpha L)$
on $\mathbb{R}$ when $\alpha > 0$. -/
theorem continuous_matrixMittagLefflerPropagator {m : ℕ} {α : ℝ} (hα : 0 < α)
    (L : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (matrixMittagLefflerPropagator α L) := by
  refine continuous_matrix fun i k ↦ ?_
  have ha : ∀ j : ℕ, |(L ^ j) i k| ≤
      1 * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L‖ ^ j := fun j ↦ by
    simpa using abs_matrix_pow_entry_le L i k j
  have houter : Continuous fun u : ℝ ↦
      ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) * u ^ j :=
    (show Differentiable ℝ _ from
      fun u₀ ↦ (hasDerivAt_series_div_gamma hα zero_le_one ha u₀).differentiableAt).continuous
  have hinner : Continuous fun t : ℝ ↦ max 0 t ^ α :=
    (continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hα.le
  exact (houter.comp hinner).congr fun t ↦
    (matrixMittagLefflerPropagator_entry_eq_tsum hα L t i k).symm

/-- `matrixMittagLefflerPropagator α L` solves the autonomous linear matrix Volterra variational
equation $\Phi(t) = I + I_{0^+}^\alpha(L \Phi)(t)$ on $[0, T]$ for $\alpha > 0$. -/
theorem isLinearVolterraVariationalSolution_matrixMittagLefflerPropagator {m : ℕ} {α : ℝ}
    (hα : 0 < α) (T : ℝ) (L : Matrix (Fin m) (Fin m) ℝ) :
    IsLinearVolterraVariationalSolution α T (fun _ ↦ L) (matrixMittagLefflerPropagator α L) := by
  rw [isLinearVolterraVariationalSolution_iff]
  refine ⟨(continuous_matrixMittagLefflerPropagator hα L).continuousOn, fun t ht ↦ ?_⟩
  ext i k
  have ha : ∀ j : ℕ, |(L ^ j) i k| ≤
      1 * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L‖ ^ j := fun j ↦ by
    simpa using abs_matrix_pow_entry_le L i k j
  have hrl := riemannLiouvilleIntegral_series_div_gamma hα ha ht.1
  have hlhs : (fun x ↦ (L * matrixMittagLefflerPropagator α L x) i k) =
      fun x ↦ ∑' j : ℕ, (L ^ (j + 1)) i k / Real.Gamma (α * (j : ℝ) + 1) *
        (max 0 x ^ α) ^ j :=
    funext fun x ↦ mul_matrixMittagLefflerPropagator_entry_eq_tsum hα L x i k
  have hrhs := matrixMittagLefflerPropagator_entry_eq_tsum hα L t i k
  rw [max_eq_right ht.1] at hrhs
  rw [Matrix.add_apply, matrixRLIntegral_apply, hlhs, hrl, ← hrhs, pow_zero]; ring

/-- On $[0, T]$, `matrixMittagLefflerPropagator α L` coincides with the canonical Volterra
variational propagator `linearVariationalMatrix α T (fun _ ↦ L)` when $\alpha > 0$ and
$T \ge 0$. -/
theorem eqOn_matrixMittagLefflerPropagator_linearVariationalMatrix {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ) :
    EqOn (matrixMittagLefflerPropagator α L)
      (linearVariationalMatrix α T (fun _ ↦ L)) (Icc 0 T) :=
  (existsUnique_linearVolterraVariationalSolution hα hT continuousOn_const).2
    (matrixMittagLefflerPropagator α L)
    (isLinearVolterraVariationalSolution_matrixMittagLefflerPropagator hα T L)

/-- Terminal value identity $\Phi(T) = E_\alpha(T^\alpha L)$ for the canonical linear Volterra
variational matrix of an autonomous linear system when $\alpha > 0$ and $T \ge 0$. -/
theorem linearVariationalMatrix_const_terminal {m : ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ) :
    linearVariationalMatrix α T (fun _ ↦ L) T = matrixMittagLefflerOne α (T ^ α • L) := by
  rw [← eqOn_matrixMittagLefflerPropagator_linearVariationalMatrix hα hT L ⟨hT, le_rfl⟩,
    matrixMittagLefflerPropagator_of_nonneg α L hT]

/-- `matrixMittagLefflerPropagator α L` solves the autonomous linear matrix Caputo variational
problem $\Phi^{(\alpha)}(t) = L \Phi(t)$ on $(0, T]$ with $\Phi(0) = I$ when $0 < \alpha < 1$. -/
theorem isLinearCaputoVariationalSolution_matrixMittagLefflerPropagator {m : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (T : ℝ) (L : Matrix (Fin m) (Fin m) ℝ) :
    IsLinearCaputoVariationalSolution α T (fun _ ↦ L) (matrixMittagLefflerPropagator α L) := by
  rw [isLinearCaputoVariationalSolution_iff]
  refine ⟨(continuous_matrixMittagLefflerPropagator hα0 L).continuousOn, fun t ht ↦ ?_,
    matrixMittagLefflerPropagator_zero hα0 L⟩
  ext i k
  have ha : ∀ j : ℕ, |(L ^ j) i k| ≤
      1 * ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) L‖ ^ j := fun j ↦ by
    simpa using abs_matrix_pow_entry_le L i k j
  have hcap := (caputoDeriv_series_div_gamma hα0 hα1 zero_le_one ha ht.1).2
  have hlhs : (fun x ↦ matrixMittagLefflerPropagator α L x i k) =
      fun x ↦ ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) * (max 0 x ^ α) ^ j :=
    funext fun x ↦ matrixMittagLefflerPropagator_entry_eq_tsum hα0 L x i k
  have hrhs := mul_matrixMittagLefflerPropagator_entry_eq_tsum hα0 L t i k
  rw [max_eq_right ht.1.le] at hrhs
  rw [matrixCaputoDeriv_apply, hlhs, hcap, hrhs]

private lemma toEuclideanCLM_apply_eq_sum_single {m : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (v : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M v =
      ∑ i : Fin m, ∑ k : Fin m, (M i k * v.ofLp k) • EuclideanSpace.single i (1 : ℝ) := by
  ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma hasDerivAt_matrixMittagLefflerPropagator_vec {m : ℕ} {α : ℝ} (hα : 0 < α)
    (L : Matrix (Fin m) (Fin m) ℝ) (ρ₀ : EuclideanSpace ℝ (Fin m)) {s : ℝ} (hs : 0 < s) :
    HasDerivAt
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀)
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (Matrix.of fun i k ↦ deriv (fun x ↦ matrixMittagLefflerPropagator α L x i k) s) ρ₀)
      s := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  have hentry : ∀ i k : Fin m, HasDerivAt (fun x ↦ matrixMittagLefflerPropagator α L x i k)
      (deriv (fun x ↦ matrixMittagLefflerPropagator α L x i k) s) s := by
    intro i k
    have ha : ∀ j : ℕ, |(L ^ j) i k| ≤ 1 * ‖e L‖ ^ j := fun j ↦ by
      simpa [e] using abs_matrix_pow_entry_le L i k j
    have hev : (fun x ↦ matrixMittagLefflerPropagator α L x i k) =ᶠ[𝓝 s]
        fun x ↦ ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) * (x ^ α) ^ j := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      rw [matrixMittagLefflerPropagator_entry_eq_tsum hα L x i k, max_eq_right (mem_Ioi.mp hx).le]
    exact (((hasDerivAt_series_div_gamma hα zero_le_one ha (s ^ α)).comp s
      (Real.hasDerivAt_rpow_const (Or.inl hs.ne'))).congr_of_eventuallyEq hev)
        |>.differentiableAt.hasDerivAt
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
      ((hentry i k).mul_const (ρ₀.ofLp k)).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    exact toEuclideanCLM_apply_eq_sum_single _ ρ₀)).congr_deriv ?_
  simpa using (toEuclideanCLM_apply_eq_sum_single
    (Matrix.of fun i k ↦ deriv (fun x ↦ matrixMittagLefflerPropagator α L x i k) s) ρ₀).symm

/-- Differentiability on $(0, T)$ of the vector Mittag-Leffler trajectory
$t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$ when $\alpha > 0$. -/
theorem differentiableOn_matrixMittagLefflerPropagator_vec {m : ℕ} {α : ℝ} (hα : 0 < α) (T : ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    DifferentiableOn ℝ
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) (Ioo 0 T) :=
  fun _ hs ↦
    (hasDerivAt_matrixMittagLefflerPropagator_vec hα L ρ₀ hs.1)
      |>.differentiableAt.differentiableWithinAt

/-- Bochner integrability on $(0, T)$ of the first derivative of the vector Mittag-Leffler
trajectory $t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$ when $0 < \alpha < 1$ and
$T \ge 0$. -/
theorem integrableOn_deriv_matrixMittagLefflerPropagator_vec {m : ℕ} {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn
      (deriv fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) (Ioo 0 T) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let Φ := matrixMittagLefflerPropagator α L
  have hentry : ∀ i k : Fin m, IntegrableOn (deriv fun x ↦ Φ x i k) (Ioo 0 T) := by
    intro i k
    have ha : ∀ j : ℕ, |(L ^ j) i k| ≤ 1 * ‖e L‖ ^ j := fun j ↦ by
      simpa [e] using abs_matrix_pow_entry_le L i k j
    have hrl := riemannLiouvilleIntegrable_iff.mp
      ((caputoDeriv_series_div_gamma hα0 hα1 zero_le_one ha (t := T + 1) (by linarith)).1)
    have hfun : (fun x ↦ ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) *
        (max 0 x ^ α) ^ j) = fun x ↦ Φ x i k :=
      funext fun x ↦ (matrixMittagLefflerPropagator_entry_eq_tsum hα0 L x i k).symm
    rw [hfun] at hrl
    have hg := hrl.mono_set (Ioo_subset_Ioo_right (by linarith : T ≤ T + 1))
    have hf_meas : AEStronglyMeasurable (fun s : ℝ ↦ Real.Gamma (1 - α) * (T + 1 - s) ^ α)
        (volume.restrict (Ioo 0 T)) :=
      (((measurable_const.sub measurable_id).pow_const α).const_mul _).aestronglyMeasurable
    have hG1 : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    have hf_bdd : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
        ‖Real.Gamma (1 - α) * (T + 1 - s) ^ α‖ ≤ Real.Gamma (1 - α) * (T + 1) ^ α := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : 0 < T + 1 - s := by linarith [hs.2]
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hG1 (Real.rpow_pos_of_pos hts α))]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hts.le (by linarith [hs.1]) hα0.le)
        hG1.le
    refine IntegrableOn.congr_fun (hg.bdd_mul hf_meas hf_bdd) (fun s hs ↦ ?_) measurableSet_Ioo
    have hts : 0 < T + 1 - s := by linarith [hs.2]
    dsimp only [smul_eq_mul]
    rw [show (1 - α) - 1 = -α by ring,
      show (Real.Gamma (1 - α) * (T + 1 - s) ^ α) *
        ((T + 1 - s) ^ (-α) / Real.Gamma (1 - α) * deriv (fun x ↦ Φ x i k) s) =
        ((T + 1 - s) ^ α * (T + 1 - s) ^ (-α)) *
          (Real.Gamma (1 - α) / Real.Gamma (1 - α)) * deriv (fun x ↦ Φ x i k) s by ring,
      ← Real.rpow_add hts, add_neg_cancel, Real.rpow_zero, div_self hG1.ne', one_mul, one_mul]
  have hsum : IntegrableOn
      (∑ i : Fin m, ∑ k : Fin m, fun s ↦
        (deriv (fun x ↦ Φ x i k) s * ρ₀.ofLp k) • EuclideanSpace.single i (1 : ℝ))
      (Ioo 0 T) volume :=
    Finset.sum_induction _ (fun fn ↦ IntegrableOn fn (Ioo 0 T) volume)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) integrableOn_zero fun i _ ↦
        Finset.sum_induction _ (fun fn ↦ IntegrableOn fn (Ioo 0 T) volume)
          (fun _ _ h₁ h₂ ↦ h₁.add h₂) integrableOn_zero fun k _ ↦
            ((hentry i k).mul_const (ρ₀.ofLp k)).smul_const (EuclideanSpace.single i (1 : ℝ))
  refine IntegrableOn.congr_fun hsum (fun s hs ↦ ?_) measurableSet_Ioo
  simp only [Finset.sum_apply]
  rw [(hasDerivAt_matrixMittagLefflerPropagator_vec hα0 L ρ₀ hs.1).deriv,
    toEuclideanCLM_apply_eq_sum_single]
  rfl

/-- For $\alpha > 0$, $t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$ solves the autonomous
linear Abel–Volterra fractional IVP $y(t) = \rho_0 + I_{0^+}^\alpha(L y)(t)$ on $[0, T]$. -/
theorem isVolterraIVPSolution_matrixMittagLefflerPropagator {m : ℕ} {α : ℝ}
    (hα : 0 < α) (T : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    IsVolterraIVPSolution α T (semilinearField L 0) ρ₀
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let Φ := matrixMittagLefflerPropagator α L
  let ev := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) ρ₀
  have hΦ_cont : Continuous Φ := continuous_matrixMittagLefflerPropagator hα L
  have hΦ_sol :=
    (isLinearVolterraVariationalSolution_iff.mp
      (isLinearVolterraVariationalSolution_matrixMittagLefflerPropagator hα T L)).2
  rw [isVolterraIVPSolution_iff]
  refine ⟨(ev.continuous.comp (Matrix.continuous_toEuclideanCLM.comp hΦ_cont)).continuousOn,
    fun t ht ↦ ?_⟩
  have hG_int : ∀ i k : Fin m,
      RiemannLiouvilleIntegrable α 0 (fun x ↦ (L * Φ x) i k) t := fun i k ↦ by
    have hp : Continuous fun x : ℝ ↦ (L * Φ x) i k :=
      (continuous_apply k).comp ((continuous_apply i).comp (continuous_const.mul hΦ_cont))
    exact ContinuousOn.riemannLiouvilleIntegrable hα hp.continuousOn
  have hpt : ev (e (Φ t)) = ev (e (1 + matrixRLIntegral α 0 (fun x ↦ L * Φ x) t)) :=
    congr_arg (fun M ↦ ev (e M)) (hΦ_sol t ht)
  rw [map_add, map_one, map_add, toEuclideanCLM_matrixRLIntegral hG_int] at hpt
  have hint_clm := riemannLiouvilleIntegrable_iff.mp
    (riemannLiouvilleIntegrable_toEuclideanCLM hG_int)
  change e (Φ t) ρ₀ = ρ₀ + ev (riemannLiouvilleIntegral α 0 (fun x ↦ e (L * Φ x)) t) at hpt
  rw [hpt, riemannLiouvilleIntegral_def, ← ev.integral_comp_comm hint_clm,
    riemannLiouvilleIntegral_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
  change ev (((t - x) ^ (α - 1) / Real.Gamma α) • e (L * Φ x)) = _
  rw [map_smul, semilinearField_apply, Pi.zero_apply, add_zero]
  dsimp only [ev, e]; rw [map_mul]; rfl

/-- For $0 < \alpha < 1$, $t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$ solves the autonomous
linear Caputo fractional IVP $y^{(\alpha)}(t) = L y(t)$ on $(0, T]$ with $y(0) = \rho_0$. -/
theorem isCaputoIVPSolution_matrixMittagLefflerPropagator {m : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (T : ℝ) (L : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    IsCaputoIVPSolution α T (semilinearField L 0) ρ₀
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) := by
  let e := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
  let Φ := matrixMittagLefflerPropagator α L
  let DΦ : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun s ↦ Matrix.of fun i k ↦ deriv (fun x ↦ Φ x i k) s
  let ev := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m)) ρ₀
  have hvolt := isVolterraIVPSolution_iff.mp
    (isVolterraIVPSolution_matrixMittagLefflerPropagator hα0 T L ρ₀)
  have hcap_mat :=
    (isLinearCaputoVariationalSolution_iff.mp
      (isLinearCaputoVariationalSolution_matrixMittagLefflerPropagator hα0 hα1 T L)).2.1
  rw [isCaputoIVPSolution_iff]
  refine ⟨hvolt.1, fun t ht ↦ ?_, by simp [matrixMittagLefflerPropagator_zero hα0]⟩
  have hD_int : ∀ i k : Fin m, RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ DΦ s i k) t := by
    intro i k
    have ha : ∀ j : ℕ, |(L ^ j) i k| ≤ 1 * ‖e L‖ ^ j := fun j ↦ by
      simpa [e] using abs_matrix_pow_entry_le L i k j
    have hrl := (caputoDeriv_series_div_gamma hα0 hα1 zero_le_one ha ht.1).1
    have hfun : (fun x ↦ ∑' j : ℕ, (L ^ j) i k / Real.Gamma (α * (j : ℝ) + 1) *
        (max 0 x ^ α) ^ j) = fun x ↦ Φ x i k :=
      funext fun x ↦ (matrixMittagLefflerPropagator_entry_eq_tsum hα0 L x i k).symm
    rwa [hfun] at hrl
  have hrl_eq : matrixRLIntegral (1 - α) 0 DΦ t = L * Φ t := by
    rw [← hcap_mat t ht]
    ext i k
    simp only [matrixRLIntegral_apply, DΦ, Matrix.of_apply, matrixCaputoDeriv_apply,
      caputoDeriv_def]
    rfl
  have hint_clm := riemannLiouvilleIntegrable_iff.mp
    (riemannLiouvilleIntegrable_toEuclideanCLM hD_int)
  have hcongr : caputoDeriv α 0 (fun x ↦ e (Φ x) ρ₀) t =
      ∫ s in Ioo 0 t, ev (((t - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • e (DΦ s)) := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [(hasDerivAt_matrixMittagLefflerPropagator_vec hα0 L ρ₀ hs.1).deriv, map_smul]
    rfl
  change caputoDeriv α 0 (fun x ↦ e (Φ x) ρ₀) t = _
  rw [hcongr, ev.integral_comp_comm hint_clm, ← riemannLiouvilleIntegral_def,
    ← toEuclideanCLM_matrixRLIntegral hD_int, hrl_eq, semilinearField_apply, Pi.zero_apply,
    add_zero]
  dsimp only [ev, e]; rw [map_mul]; rfl

/-- For $0 < \alpha < 1$ and $T \ge 0$, $t \mapsto E_\alpha(\max(0, t)^\alpha L) \rho_0$ solves
the autonomous linear Caputo fractional TVP $y^{(\alpha)}(t) = L y(t)$ on $(0, T]$ with terminal
value $y(T) = E_\alpha(T^\alpha L) \rho_0$. -/
theorem isCaputoTVPSolution_matrixMittagLefflerPropagator {m : ℕ} {α T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T) (L : Matrix (Fin m) (Fin m) ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin m)) :
    IsCaputoTVPSolution α T (semilinearField L 0)
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (matrixMittagLefflerOne α (T ^ α • L)) ρ₀)
      (fun t ↦ Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
        (matrixMittagLefflerPropagator α L t) ρ₀) := by
  have hivp := isCaputoIVPSolution_iff.mp
    (isCaputoIVPSolution_matrixMittagLefflerPropagator hα0 hα1 T L ρ₀)
  rw [isCaputoTVPSolution_iff]
  exact ⟨hivp.1, hivp.2.1, by rw [matrixMittagLefflerPropagator_of_nonneg α L hT]⟩

end Papers.arxiv_2312_08516
