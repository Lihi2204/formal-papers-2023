module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HeatKernel.Smoothing

import TauCeti.Analysis.PDE.HeatKernel.Smoothing

/-!
# Supercritical Thresholds, Gaussian Heat Weights, and Critical Blow-Up Times

Canonical definitions and evaluation, monotonicity, continuity, limit, and translation lemmas for
the supercritical mass threshold $L(M)$, normalized threshold ratio $a(M)$, Gaussian heat weights
$H_{z, n_0}(s)$, and critical blow-up time functionals $T^*_{c, z}(n_0)$ and $T^*_c(n_0)$ in
Patrick Maheux, *"Upper bounds for the blow-up time of the 2-d parabolic-elliptic
Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksThresholdMass`: $L(M) = 2 M^2 / (3 M - 8 \pi)$ and
  `Papers.arxiv_2306_07076.pksThresholdRatio`: $a(M) = L(M) / M = 2 M / (3 M - 8 \pi)$.
* `Papers.arxiv_2306_07076.pksHeatWeight`:
  $H_{z, n_0}(s) = \int_{\mathbb{R}^2} e^{-\|x-z\|^2/(4s)} n_0(x)\,\mathrm{d}x$, including its
  bridge to `heatKernel s ⋆ n₀`, strict monotonicity, continuity, and limits.
* `Papers.arxiv_2306_07076.pksCriticalTimeAt`: $T^*_{c, z}(n_0) = H_{z, n_0}^{-1}(L(M))$ and
  `Papers.arxiv_2306_07076.pksCriticalTime`: $T^*_c(n_0) = \inf_z T^*_{c, z}(n_0)$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 1 (`lines 172–233`, `326–367`, `\eqref{tcnormal}`):
    `pksThresholdMass`, `pksHeatWeight`, `pksCriticalTimeAt`, `pksCriticalTime`.
  * Section 2 (`\eqref{tdeuxc}`): `pksThresholdRatio`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PaperLib.MeasureTheory
open scoped Convolution ENNReal NNReal

/-! ### 1. Supercritical Mass Thresholds `L(M)` and `a(M)` -/

section Thresholds

/-- The supercritical mass threshold $L(M) := 2 M^2 / (3 M - 8 \pi)$ appearing in Wei's heat
estimate and all upper-bound criteria for $M > 8 \pi$. -/
@[expose]
def pksThresholdMass (M : ℝ) : ℝ :=
  2 * M ^ 2 / (3 * M - 8 * π)

theorem pksThresholdMass_def (M : ℝ) :
    pksThresholdMass M = 2 * M ^ 2 / (3 * M - 8 * π) := rfl

@[simp, grind =]
theorem pksThresholdMass_zero : pksThresholdMass 0 = 0 := by
  simp [pksThresholdMass_def]

/-- The normalized threshold ratio $a(M) := L(M) / M = 2 M / (3 M - 8 \pi) \in (2/3, 1)$ for
$M > 8 \pi$. -/
@[expose]
def pksThresholdRatio (M : ℝ) : ℝ :=
  2 * M / (3 * M - 8 * π)

theorem pksThresholdRatio_def (M : ℝ) :
    pksThresholdRatio M = 2 * M / (3 * M - 8 * π) := rfl

@[simp, grind =]
theorem pksThresholdRatio_zero : pksThresholdRatio 0 = 0 := by
  simp [pksThresholdRatio_def]

theorem pksThresholdMass_pos {M : ℝ} (hM : 8 * π < M) : 0 < pksThresholdMass M := by
  have hden : 0 < 3 * M - 8 * π := by linarith [pi_pos]
  have hnum : 0 < 2 * M ^ 2 := by nlinarith [pi_pos]
  exact div_pos hnum hden

theorem pksThresholdMass_lt_self {M : ℝ} (hM : 8 * π < M) : pksThresholdMass M < M := by
  have hden : 0 < 3 * M - 8 * π := by linarith [pi_pos]
  rw [pksThresholdMass_def, div_lt_iff₀ hden]
  nlinarith [pi_pos]

@[simp, grind =]
theorem pksThresholdMass_eight_pi : pksThresholdMass (8 * π) = 8 * π := by
  have hpi : π ≠ 0 := pi_ne_zero
  rw [pksThresholdMass_def]; field_simp; ring

theorem tendsto_pksThresholdMass_eight_pi :
    Tendsto pksThresholdMass (𝓝[>] (8 * π)) (𝓝 (8 * π)) := by
  have hcont : ContinuousAt pksThresholdMass (8 * π) := by
    have hden : 3 * (8 * π) - 8 * π ≠ 0 := by linarith [pi_pos]
    change ContinuousAt (fun M ↦ 2 * M ^ 2 / (3 * M - 8 * π)) (8 * π)
    fun_prop (disch := exact hden)
  simpa only [pksThresholdMass_eight_pi] using hcont.continuousWithinAt.tendsto

theorem pksThresholdRatio_eq_div {M : ℝ} (hM : M ≠ 0) :
    pksThresholdRatio M = pksThresholdMass M / M := by
  rw [pksThresholdRatio_def, pksThresholdMass_def]; field_simp

theorem pksThresholdRatio_pos {M : ℝ} (hM : 8 * π < M) : 0 < pksThresholdRatio M :=
  div_pos (by linarith [pi_pos]) (by linarith [pi_pos])

theorem two_thirds_lt_pksThresholdRatio {M : ℝ} (hM : 8 * π < M) :
    (2 / 3 : ℝ) < pksThresholdRatio M := by
  rw [pksThresholdRatio_def, div_lt_div_iff₀ (by positivity) (by linarith [pi_pos])]
  linarith [pi_pos]

theorem pksThresholdRatio_lt_one {M : ℝ} (hM : 8 * π < M) : pksThresholdRatio M < 1 := by
  rw [pksThresholdRatio_def, div_lt_one (by linarith [pi_pos])]
  linarith [pi_pos]

theorem inv_pksThresholdRatio {M : ℝ} (hM : 8 * π < M) :
    (pksThresholdRatio M)⁻¹ = 1 + (M - 8 * π) / (2 * M) := by
  have hM0 : M ≠ 0 := by linarith [pi_pos]
  have hden : 3 * M - 8 * π ≠ 0 := by linarith [pi_pos]
  rw [pksThresholdRatio_def, inv_div]; field_simp; ring

theorem one_lt_inv_pksThresholdRatio {M : ℝ} (hM : 8 * π < M) :
    1 < (pksThresholdRatio M)⁻¹ :=
  one_lt_inv₀ (pksThresholdRatio_pos hM) |>.mpr (pksThresholdRatio_lt_one hM)

theorem inv_pksThresholdRatio_lt_three_halves {M : ℝ} (hM : 8 * π < M) :
    (pksThresholdRatio M)⁻¹ < 3 / 2 := by
  rw [inv_pksThresholdRatio hM]
  have hMpos : 0 < M := by linarith [pi_pos]
  have hfrac : (M - 8 * π) / (2 * M) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [pi_pos]
  linarith

theorem log_inv_pksThresholdRatio_pos {M : ℝ} (hM : 8 * π < M) :
    0 < Real.log (1 + (M - 8 * π) / (2 * M)) := by
  rw [← inv_pksThresholdRatio hM]
  exact Real.log_pos (one_lt_inv_pksThresholdRatio hM)

theorem strictAntiOn_pksThresholdRatio : StrictAntiOn pksThresholdRatio (Set.Ioi (8 * π)) := by
  intro M₁ hM₁ M₂ hM₂ hlt
  have h1 : 0 < 3 * M₁ - 8 * π := by linarith [Set.mem_Ioi.mp hM₁, pi_pos]
  have h2 : 0 < 3 * M₂ - 8 * π := by linarith [Set.mem_Ioi.mp hM₂, pi_pos]
  rw [pksThresholdRatio_def, pksThresholdRatio_def, div_lt_div_iff₀ h2 h1]
  nlinarith [Set.mem_Ioi.mp hM₁, Set.mem_Ioi.mp hM₂, pi_pos]

end Thresholds

/-! ### 2. Gaussian Heat Weight `H_{z, n₀}(s)` and Critical Time `T^*_c(n₀)` -/

section HeatWeight

/-- The Gaussian heat weight $H_{z, n_0}(s) := \int_{\mathbb{R}^2} \exp(-\|x - z\|^2 / (4 s))\,
n_0(x)\,\mathrm{d}x$ centered at `z : EuclideanSpace ℝ (Fin 2)` at time scale `s : ℝ`. -/
@[expose]
def pksHeatWeight (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x

theorem pksHeatWeight_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pksHeatWeight n₀ z s =
      ∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x := rfl

@[simp, grind =]
theorem pksHeatWeight_zero_fun (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pksHeatWeight 0 z s = 0 := by
  simp [pksHeatWeight_def]

theorem pksHeatWeight_eq_heatKernel_convolution (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight n₀ z s = 4 * π * s * (heatKernel s ⋆ n₀) z := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h4πs : (4 * π * s) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
      (4 * π * s)⁻¹ := by
    rw [hdim]
    norm_num [rpow_neg_one]
  rw [pksHeatWeight_def, convolution_lsmul_swap, ← integral_const_mul]
  congr 1
  ext x
  simp only [smul_eq_mul, heatKernel_apply, h4πs, norm_sub_rev z x]
  have hpi : π ≠ 0 := pi_ne_zero
  have hsne : s ≠ 0 := hs.ne'
  field_simp

private lemma aestronglyMeasurable_exp_neg_sq_div_mul {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_meas : AEStronglyMeasurable n₀ volume) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) volume :=
  ((by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
    Real.exp (-‖x - z‖ ^ 2 / (4 * s))).aestronglyMeasurable).mul hn₀_meas

private lemma norm_exp_neg_sq_div_mul_le (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x‖ ≤ ‖n₀ x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity)))

theorem integrable_exp_neg_sq_div_mul (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hn₀_int : Integrable n₀) (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) := by
  refine hn₀_int.norm.mono'
    (aestronglyMeasurable_exp_neg_sq_div_mul hn₀_int.aestronglyMeasurable z s) ?_
  filter_upwards with x
  exact norm_exp_neg_sq_div_mul_le n₀ z hs x

theorem pksHeatWeight_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : 0 ≤ᵐ[volume] n₀) (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    0 ≤ pksHeatWeight n₀ z s := by
  rw [pksHeatWeight_def]
  exact integral_nonneg_of_ae (hn₀_nn.mono fun x hx ↦ mul_nonneg (exp_pos _).le hx)

theorem pksHeatWeight_le_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight n₀ z s ≤ ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by
  rw [pksHeatWeight_def]
  refine integral_mono_ae (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs) hn₀_int ?_
  filter_upwards [hn₀_nn] with x hx
  refine mul_le_of_le_one_left hx ?_
  exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

theorem pksHeatWeight_mono {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h₁₂ : s₁ ≤ s₂) :
    pksHeatWeight n₀ z s₁ ≤ pksHeatWeight n₀ z s₂ := by
  have hs₂ : 0 < s₂ := hs₁.trans_le h₁₂
  rw [pksHeatWeight_def, pksHeatWeight_def]
  refine integral_mono_ae (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs₁)
    (integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs₂) ?_
  filter_upwards [hn₀_nn] with x hx
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hx
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

theorem pksHeatWeight_strictMonoOn {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    StrictMonoOn (pksHeatWeight n₀ z) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ h₁₂
  rw [Set.mem_Ioi] at hs₁ hs₂
  rw [pksHeatWeight_def, pksHeatWeight_def]
  have h1_int := integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs₁
  have h2_int := integrable_exp_neg_sq_div_mul n₀ hn₀_int z hs₂
  have hle : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) * n₀ x ≤
        Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) * n₀ x := by
    filter_upwards [hn₀_nn] with x hx
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hx
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  by_contra hnot
  push Not at hnot
  have heq : ∫ x, Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) * n₀ x =
      ∫ x, Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) * n₀ x :=
    le_antisymm (integral_mono_ae h1_int h2_int hle) hnot
  have hae : (fun x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) * n₀ x) =ᵐ[volume]
      (fun x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) * n₀ x) := by
    have hsub := integral_sub h2_int h1_int
    have hzero : ∫ x, (Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) * n₀ x -
        Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) * n₀ x) = 0 := by linarith
    have hnn_sub : 0 ≤ᵐ[volume] fun x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) * n₀ x -
        Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) * n₀ x :=
      hle.mono fun x hx ↦ sub_nonneg.mpr hx
    refine ((integral_eq_zero_iff_of_nonneg_ae hnn_sub (h2_int.sub h1_int)).mp hzero).mono
      fun x hx ↦ ?_
    simp only [Pi.zero_apply] at hx
    linarith
  have h_ae_z : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ z := by
    rw [ae_iff]
    simp [measure_singleton z]
  have hn₀_zero : n₀ =ᵐ[volume] 0 := by
    filter_upwards [hae, h_ae_z] with x hx hxz
    have hnorm : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))
    have hexp_lt : Real.exp (-‖x - z‖ ^ 2 / (4 * s₁)) <
        Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) := by
      refine exp_lt_exp.mpr ?_
      rw [neg_div, neg_div, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hnorm (by positivity) (by linarith)
    by_contra hnx
    have hleft : (Real.exp (-‖x - z‖ ^ 2 / (4 * s₂)) -
        Real.exp (-‖x - z‖ ^ 2 / (4 * s₁))) * n₀ x = 0 := by linarith
    rcases mul_eq_zero.mp hleft with h1 | h2
    · linarith
    · exact hnx h2
  have hM0 : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x = 0 := by
    rw [integral_congr_ae hn₀_zero]
    simp
  linarith

theorem pksHeatWeight_lt_integral {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM₀ : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)
    (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight n₀ z s < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x :=
  (pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM₀ z hs (lt_add_of_lt_of_pos hs zero_lt_one)
    (lt_add_one s)).trans_le (pksHeatWeight_le_integral hn₀_int hn₀_nn z (by linarith))

theorem pksHeatWeight_smul (c : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pksHeatWeight (c • n₀) z s = c * pksHeatWeight n₀ z s := by
  rw [pksHeatWeight_def, pksHeatWeight_def, ← integral_const_mul]
  congr 1; ext x; simp [mul_left_comm]

theorem continuousOn_pksHeatWeight {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (z : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (pksHeatWeight n₀ z) (Set.Ioi 0) := by
  intro s₀ hs₀
  rw [Set.mem_Ioi] at hs₀
  have hne : 4 * s₀ ≠ 0 := mul_ne_zero (by norm_num) hs₀.ne'
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) (𝓝 s₀)
      (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2), Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * n₀ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x)
      (f := fun x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s₀)) * n₀ x)
      (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_
    · filter_upwards [Ioi_mem_nhds hs₀] with s _
      exact aestronglyMeasurable_exp_neg_sq_div_mul hn₀_int.aestronglyMeasurable z s
    · filter_upwards [Ioi_mem_nhds hs₀] with s (hs : 0 < s)
      filter_upwards with x
      exact norm_exp_neg_sq_div_mul_le n₀ z hs x
    · filter_upwards with x
      have hcont_s : ContinuousAt (fun s : ℝ ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) s₀ := by
        fun_prop (disch := exact hne)
      exact hcont_s.tendsto
  have hcont : ContinuousAt (pksHeatWeight n₀ z) s₀ := by
    rw [ContinuousAt, pksHeatWeight_def]
    exact hlim.congr fun _ ↦ rfl
  exact hcont.continuousWithinAt

theorem tendsto_pksHeatWeight_zero_right {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (pksHeatWeight n₀ z) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun s : ℝ ↦ ∫ x : EuclideanSpace ℝ (Fin 2),
      Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x) (𝓝[>] 0)
      (𝓝 (∫ _ : EuclideanSpace ℝ (Fin 2), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x)
      (f := fun _ ↦ (0 : ℝ)) (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact aestronglyMeasurable_exp_neg_sq_div_mul hn₀_int.aestronglyMeasurable z s
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards with x
      exact norm_exp_neg_sq_div_mul_le n₀ z hs x
    · have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))), x ≠ z := by
        rw [ae_iff]
        simp [measure_singleton z]
      filter_upwards [hae] with x hxz
      have hpos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxz))
      have h4s : Tendsto (fun s : ℝ ↦ 4 * s) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : ContinuousAt (fun s : ℝ ↦ 4 * s) 0 := by fun_prop
          simpa using this.continuousWithinAt.tendsto
        · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact mul_pos (by positivity) hs
      have hinv : Tendsto (fun s : ℝ ↦ (4 * s)⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.comp h4s
      have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s))) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ ↦ -(‖x - z‖ ^ 2 * (4 * s)⁻¹)) (𝓝[>] 0) atBot :=
          tendsto_neg_atBot_iff.mpr (Tendsto.const_mul_atTop hpos hinv)
        refine (Real.tendsto_exp_atBot.comp h1).congr fun s ↦ ?_
        simp [div_eq_mul_inv]
      simpa only [zero_mul] using hexp.mul (tendsto_const_nhds (x := n₀ x))
  rw [integral_zero] at hlim
  exact hlim.congr fun _ ↦ rfl

theorem tendsto_pksHeatWeight_atTop {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (z : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (pksHeatWeight n₀ z) atTop (𝓝 (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) := by
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun s x ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ x)
    (f := n₀) (bound := fun x ↦ ‖n₀ x‖) ?_ ?_ hn₀_int.norm ?_).congr fun _ ↦ rfl
  · filter_upwards [Ioi_mem_atTop 0] with s _
    exact aestronglyMeasurable_exp_neg_sq_div_mul hn₀_int.aestronglyMeasurable z s
  · filter_upwards [Ioi_mem_atTop 0] with s (hs : 0 < s)
    filter_upwards with x
    exact norm_exp_neg_sq_div_mul_le n₀ z hs x
  · filter_upwards with x
    have hdiv : Tendsto (fun s : ℝ ↦ -‖x - z‖ ^ 2 / (4 * s)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) tendsto_id)
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-‖x - z‖ ^ 2 / (4 * s))) atTop (𝓝 1) := by
      rw [← Real.exp_zero]
      exact (Real.continuous_exp.tendsto 0).comp hdiv
    simpa only [one_mul] using hexp.mul (tendsto_const_nhds (x := n₀ x))

theorem pksHeatWeight_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pksHeatWeight (fun x ↦ n₀ (x + z₀)) z s = pksHeatWeight n₀ (z + z₀) s := by
  rw [pksHeatWeight_def, pksHeatWeight_def]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖x - z‖ ^ 2 / (4 * s)) * n₀ (x + z₀)) =
      fun x ↦ Real.exp (-‖(x + z₀) - (z + z₀)‖ ^ 2 / (4 * s)) * n₀ (x + z₀) := by
    ext x
    rw [add_sub_add_right_eq_sub]
  rw [heq,
    integral_add_right_eq_self
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x - (z + z₀)‖ ^ 2 / (4 * s)) * n₀ x) z₀]

theorem pksHeatWeight_congr_ae {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : m₀ =ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    pksHeatWeight m₀ z s = pksHeatWeight n₀ z s := by
  rw [pksHeatWeight_def, pksHeatWeight_def]
  exact integral_congr_ae (hm.mono fun x hx ↦ by dsimp only; rw [hx])

theorem pksHeatWeight_le_origin_of_radiallyDecreasing {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_nn : ∀ y, 0 ≤ n₀ y) (hn₀_rd : IsRadiallyDecreasing n₀)
    (z : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight n₀ z s ≤ pksHeatWeight n₀ 0 s := by
  rw [pksHeatWeight_eq_heatKernel_convolution n₀ z hs,
    pksHeatWeight_eq_heatKernel_convolution n₀ 0 hs]
  exact mul_le_mul_of_nonneg_left
    (heatKernel_convolution_le_origin_of_radiallyDecreasing hs hn₀_nn hn₀_rd z)
    (by positivity)

/-- Center-dependent critical time bound $T^*_{c, z}(n_0) := H_{z, n_0}^{-1}(L(M))$ characterized
as the infimum of $\{s > 0 : L(M) \le H_{z, n_0}(s)\}$. -/
@[expose]
def pksCriticalTimeAt (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf {s : ℝ | 0 < s ∧ pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ≤
    pksHeatWeight n₀ z s}

theorem pksCriticalTimeAt_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt n₀ z = sInf {s : ℝ | 0 < s ∧
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ≤ pksHeatWeight n₀ z s} := rfl

@[simp, grind =]
theorem pksCriticalTimeAt_zero_fun (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt 0 z = 0 := by
  rw [pksCriticalTimeAt_def]
  simp only [Pi.zero_apply, integral_zero, pksThresholdMass_zero, pksHeatWeight_zero_fun,
    le_refl, and_true]
  exact csInf_Ioi

private lemma exists_pksHeatWeight_eq_threshold {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ s₀ > 0, pksHeatWeight n₀ z s₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  have hL_lt : L < M := pksThresholdMass_lt_self hM
  obtain ⟨s₁, hs₁_pos, hs₁_lt⟩ : ∃ s₁ > 0, pksHeatWeight n₀ z s₁ < L := by
    have hev := (tendsto_pksHeatWeight_zero_right hn₀_int z).eventually (Iio_mem_nhds hL_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := hev
    refine ⟨r / 2, half_pos hr_pos, hr ?_ (half_pos hr_pos)⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    exact half_lt_self hr_pos
  obtain ⟨s₂, hs₂_gt, hs₂_gtL⟩ : ∃ s₂ > s₁, L < pksHeatWeight n₀ z s₂ := by
    have hev := (tendsto_pksHeatWeight_atTop hn₀_int z).eventually (Ioi_mem_nhds hL_lt)
    rw [eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    refine ⟨max (s₁ + 1) R, by linarith [le_max_left (s₁ + 1) R], hR _ (le_max_right _ _)⟩
  have hcont : ContinuousOn (pksHeatWeight n₀ z) (Set.Icc s₁ s₂) :=
    (continuousOn_pksHeatWeight hn₀_int z).mono fun s hs ↦ Set.mem_Ioi.mpr (hs₁_pos.trans_le hs.1)
  have hmem : L ∈ Set.Icc (pksHeatWeight n₀ z s₁) (pksHeatWeight n₀ z s₂) :=
    ⟨hs₁_lt.le, hs₂_gtL.le⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc hs₂_gt.le hcont hmem
  exact ⟨s₀, hs₁_pos.trans_le hs₀_mem.1, hs₀_eq⟩

private lemma pksCriticalTimeAt_set_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ s₀ > 0, pksHeatWeight n₀ z s₀ =
        pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ∧
      {s : ℝ | 0 < s ∧ pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ≤
        pksHeatWeight n₀ z s} = Set.Ici s₀ := by
  obtain ⟨s₀, hs₀_pos, hs₀_eq⟩ := exists_pksHeatWeight_eq_threshold hn₀_int hM z
  have hM_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by linarith [pi_pos]
  have hmono := pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM_pos z
  refine ⟨s₀, hs₀_pos, hs₀_eq, ?_⟩
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · rintro ⟨hs_pos, hs_le⟩
    by_contra hlt
    push Not at hlt
    have := hmono hs_pos hs₀_pos hlt
    linarith
  · intro hle
    exact ⟨hs₀_pos.trans_le hle, hs₀_eq ▸ hmono.monotoneOn hs₀_pos (hs₀_pos.trans_le hle) hle⟩

theorem pksCriticalTimeAt_pos {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    0 < pksCriticalTimeAt n₀ z := by
  obtain ⟨s₀, hs₀_pos, _, hset⟩ := pksCriticalTimeAt_set_eq hn₀_int hn₀_nn hM z
  rw [pksCriticalTimeAt_def, hset, csInf_Ici]
  exact hs₀_pos

theorem pksHeatWeight_pksCriticalTimeAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksHeatWeight n₀ z (pksCriticalTimeAt n₀ z) =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  obtain ⟨s₀, _, hs₀_eq, hset⟩ := pksCriticalTimeAt_set_eq hn₀_int hn₀_nn hM z
  rw [pksCriticalTimeAt_def, hset, csInf_Ici, hs₀_eq]

theorem pksCriticalTimeAt_eq_of_heatWeight_eq {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hs : 0 < s)
    (heq : pksHeatWeight n₀ z s = pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)) :
    pksCriticalTimeAt n₀ z = s := by
  have hM_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by linarith [pi_pos]
  have hmono := pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM_pos z
  exact hmono.injOn (pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z) hs
    ((pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z).trans heq.symm)

theorem le_pksCriticalTimeAt_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hs : 0 < s) :
    s ≤ pksCriticalTimeAt n₀ z ↔
      pksHeatWeight n₀ z s ≤ pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) := by
  have hM_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by linarith [pi_pos]
  have hmono := pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM_pos z
  have hT_pos := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  rw [← pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z]
  exact (hmono.le_iff_le hs hT_pos).symm

theorem pksCriticalTimeAt_le_iff {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hs : 0 < s) :
    pksCriticalTimeAt n₀ z ≤ s ↔
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ≤ pksHeatWeight n₀ z s := by
  have hM_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := by linarith [pi_pos]
  have hmono := pksHeatWeight_strictMonoOn hn₀_int hn₀_nn hM_pos z
  have hT_pos := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  rw [← pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z]
  exact (hmono.le_iff_le hT_pos hs).symm

theorem pksCriticalTimeAt_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt (fun x ↦ n₀ (x + z₀)) z = pksCriticalTimeAt n₀ (z + z₀) := by
  rw [pksCriticalTimeAt_def, pksCriticalTimeAt_def]
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ (x + z₀) =
      ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := integral_add_right_eq_self n₀ z₀
  simp_rw [hmass, pksHeatWeight_translate]

theorem pksCriticalTimeAt_congr_ae {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : m₀ =ᵐ[volume] n₀)
    (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTimeAt m₀ z = pksCriticalTimeAt n₀ z := by
  rw [pksCriticalTimeAt_def, pksCriticalTimeAt_def]
  have hmass : ∫ x : EuclideanSpace ℝ (Fin 2), m₀ x =
      ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x := integral_congr_ae hm
  simp_rw [hmass, pksHeatWeight_congr_ae hm]

theorem pksCriticalTimeAt_le_of_heatWeight_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ z : EuclideanSpace ℝ (Fin 2)}
    (hle : ∀ s > 0, pksHeatWeight n₀ z s ≤ pksHeatWeight n₀ z₀ s) :
    pksCriticalTimeAt n₀ z₀ ≤ pksCriticalTimeAt n₀ z := by
  have hz_pos := pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z
  rw [pksCriticalTimeAt_le_iff hn₀_int hn₀_nn hM hz_pos,
    ← pksHeatWeight_pksCriticalTimeAt hn₀_int hn₀_nn hM z]
  exact hle _ hz_pos

/-- General critical time upper bound $T^*_c(n_0) := \inf_{z \in \mathbb{R}^2} T^*_{c, z}(n_0)$. -/
@[expose]
def pksCriticalTime (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  sInf (Set.range (pksCriticalTimeAt n₀))

theorem pksCriticalTime_def (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksCriticalTime n₀ = sInf (Set.range (pksCriticalTimeAt n₀)) := rfl

@[simp, grind =]
theorem pksCriticalTime_zero_fun : pksCriticalTime 0 = 0 := by
  rw [pksCriticalTime_def]
  have hrange : Set.range (pksCriticalTimeAt 0) = {(0 : ℝ)} := by
    ext r
    simp [pksCriticalTimeAt_zero_fun, eq_comm]
  rw [hrange, csInf_singleton]

theorem pksCriticalTime_nonneg {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    0 ≤ pksCriticalTime n₀ := by
  rw [pksCriticalTime_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨z, rfl⟩
  exact (pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z).le

theorem bddBelow_range_pksCriticalTimeAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    BddBelow (Set.range (pksCriticalTimeAt n₀)) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact (pksCriticalTimeAt_pos hn₀_int hn₀_nn hM z).le⟩

theorem pksCriticalTime_le_at {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime n₀ ≤ pksCriticalTimeAt n₀ z :=
  csInf_le (bddBelow_range_pksCriticalTimeAt hn₀_int hn₀_nn hM) ⟨z, rfl⟩

theorem le_pksCriticalTime_of_forall {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {r : ℝ}
    (hr : ∀ z : EuclideanSpace ℝ (Fin 2), r ≤ pksCriticalTimeAt n₀ z) :
    r ≤ pksCriticalTime n₀ :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hr z)

theorem pksCriticalTime_translate (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (fun x ↦ n₀ (x + z₀)) = pksCriticalTime n₀ := by
  rw [pksCriticalTime_def, pksCriticalTime_def]
  congr 1
  ext r
  simp only [Set.mem_range, pksCriticalTimeAt_translate]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z + z₀, hz⟩, fun ⟨w, hw⟩ ↦ ⟨w - z₀, by simpa using hw⟩⟩

theorem pksCriticalTime_congr_ae {n₀ m₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hm : m₀ =ᵐ[volume] n₀) :
    pksCriticalTime m₀ = pksCriticalTime n₀ := by
  rw [pksCriticalTime_def, pksCriticalTime_def]
  congr 1
  ext r
  simp only [Set.mem_range, pksCriticalTimeAt_congr_ae hm]

theorem pksCriticalTime_eq_at_of_heatWeight_le {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hle : ∀ z s, 0 < s → pksHeatWeight n₀ z s ≤ pksHeatWeight n₀ z₀ s) :
    pksCriticalTime n₀ = pksCriticalTimeAt n₀ z₀ :=
  le_antisymm (pksCriticalTime_le_at hn₀_int hn₀_nn hM z₀)
    (le_pksCriticalTime_of_forall fun z ↦
      pksCriticalTimeAt_le_of_heatWeight_le hn₀_int hn₀_nn hM (hle z))

end HeatWeight

end Papers.arxiv_2306_07076

end
