module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed S. Alahmed, Lang Tong, "Dynamic Net
   Metering for Energy Communities", arXiv:2306.13677 (v3), https://arxiv.org/abs/2306.13677v3,
   DOI: https://doi.org/10.1109/TEMPR.2024.3354162. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13677.IndividualRationality
public import Papers.arxiv_2306_13677.StorageOptimality

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Piecewise Quadratic Household Utility and Central PV / BTM BESS Generalizations

This module formalizes Section VI (`num_v1.tex` lines 4–9) and Appendix B
(`AppendixGeneralization.tex` lines 1–6) of Ahmed S. Alahmed and Lang Tong, *Dynamic Net Metering
for Energy Communities* (`arXiv:2306.13677v3`), under standard Lean axioms:

1. **Section VI Piecewise Quadratic Household Utility (`num_v1.tex`)**:
   `piecewiseQuadUtility`, `piecewiseQuadMarginal`, global derivative
   `hasDerivAt_piecewiseQuadUtility`, global `ContDiff ℝ 1` smoothness
   `contDiff_piecewiseQuadUtility`, concavity `concaveOn_piecewiseQuadUtility`, monotonicity
   `monotone_piecewiseQuadUtility`, and `isConcaveDeviceUtility_piecewiseQuad` (including past the
   satiation threshold `\alpha / \beta`).
2. **Appendix B Central Solar PV and Distributed BTM BESS Generalizations
   (`AppendixGeneralization.tex` lines 1–6)**: `totalMemberGenerationWithCentralPV`,
   `vnemShareToStdSimplex`, `vnemShareUnivEquivStdSimplex`,
   `sum_totalMemberGenerationWithCentralPV`, `sum_totalMemberGenerationWithCentralPV_stdSimplex`,
   `coalitionNetConsumption_withCentralPV`, `coalitionNetConsumption_withCentralPV_stdSimplex`,
   `isCostCausationConforming_dnem_withCentralPV`, `sum_bessNextSoC_btm`,
   `sum_bessSoCTrajectory_btm`, `bessNextSoC_mul_of_nonneg`, `bessSoCTrajectory_mul_of_nonneg`,
   `bessSoCTrajectory_btm_eq_mul_and_mem_Icc`,
   `isCostCausationConforming_projectedMyopicGenDnem_btm`, and
   `expectedMultiIntervalWelfare_le_btm_genDnem`.

## Main declarations

* `Papers.arxiv_2306_13677.piecewiseQuadUtility`,
  `Papers.arxiv_2306_13677.piecewiseQuadMarginal`,
  `Papers.arxiv_2306_13677.hasDerivAt_piecewiseQuadUtility`,
  `Papers.arxiv_2306_13677.contDiff_piecewiseQuadUtility`,
  `Papers.arxiv_2306_13677.concaveOn_piecewiseQuadUtility`,
  `Papers.arxiv_2306_13677.monotone_piecewiseQuadUtility`,
  `Papers.arxiv_2306_13677.isConcaveDeviceUtility_piecewiseQuad`
* `Papers.arxiv_2306_13677.totalMemberGenerationWithCentralPV`,
  `Papers.arxiv_2306_13677.vnemShareToStdSimplex`,
  `Papers.arxiv_2306_13677.vnemShareUnivEquivStdSimplex`,
  `Papers.arxiv_2306_13677.sum_totalMemberGenerationWithCentralPV`,
  `Papers.arxiv_2306_13677.sum_totalMemberGenerationWithCentralPV_stdSimplex`,
  `Papers.arxiv_2306_13677.coalitionNetConsumption_withCentralPV`,
  `Papers.arxiv_2306_13677.coalitionNetConsumption_withCentralPV_stdSimplex`,
  `Papers.arxiv_2306_13677.isCostCausationConforming_dnem_withCentralPV`
* `Papers.arxiv_2306_13677.sum_bessNextSoC_btm`,
  `Papers.arxiv_2306_13677.sum_bessSoCTrajectory_btm`,
  `Papers.arxiv_2306_13677.bessSoCTrajectory_btm_eq_mul_and_mem_Icc`,
  `Papers.arxiv_2306_13677.isCostCausationConforming_projectedMyopicGenDnem_btm`,
  `Papers.arxiv_2306_13677.expectedMultiIntervalWelfare_le_btm_genDnem`

## Source correspondence

* Section VI (`num_v1.tex` lines 4–9): `piecewiseQuadUtility` through
  `isConcaveDeviceUtility_piecewiseQuad`.
* Appendix B (`AppendixGeneralization.tex` lines 1–6): `totalMemberGenerationWithCentralPV` through
  `expectedMultiIntervalWelfare_le_btm_genDnem`.

## Formalization Notes

* `num_v1.tex` line 6 (`arXiv:2306.13677v3`): inside `\label{eq:UtilityForm}`, the first branch
  writes `\alpha_{ik}/\beta_{ik}` instead of `\alpha_{itk}/\beta_{itk}` (whereas line 7 writes
  `\alpha_{itk}/\beta_{itk}`). `piecewiseQuadUtility` parameterizes each `(i, t, k)` term cleanly
  by `(\alpha, \beta)`.
-/

public section

namespace Papers.arxiv_2306_13677

/-! ### Section VI: Piecewise quadratic household utility -/

section PiecewiseQuadraticUtility

/-- Piecewise quadratic household consumption utility function:
`U(d) = \alpha d - \frac{1}{2} \beta d^2` for `d \le \alpha / \beta`, and `\alpha^2 / (2 \beta)`
for `d > \alpha / \beta`. -/
noncomputable def piecewiseQuadUtility (α β d : ℝ) : ℝ :=
  if d ≤ α / β then α * d - 1 / 2 * β * d ^ 2 else α ^ 2 / (2 * β)

theorem piecewiseQuadUtility_def (α β d : ℝ) :
    piecewiseQuadUtility α β d =
      if d ≤ α / β then α * d - 1 / 2 * β * d ^ 2 else α ^ 2 / (2 * β) := by rfl

/-- Marginal utility `U'(d)` of `piecewiseQuadUtility`: `\alpha - \beta d` for
`d \le \alpha / \beta`, and `0` for `d > \alpha / \beta`. -/
noncomputable def piecewiseQuadMarginal (α β d : ℝ) : ℝ :=
  if d ≤ α / β then α - β * d else 0

theorem piecewiseQuadMarginal_def (α β d : ℝ) :
    piecewiseQuadMarginal α β d = if d ≤ α / β then α - β * d else 0 := by rfl

theorem piecewiseQuadUtility_of_le {α β d : ℝ} (hd : d ≤ α / β) :
    piecewiseQuadUtility α β d = α * d - 1 / 2 * β * d ^ 2 := by
  simp [piecewiseQuadUtility, hd]

theorem piecewiseQuadUtility_of_gt {α β d : ℝ} (hd : α / β < d) :
    piecewiseQuadUtility α β d = α ^ 2 / (2 * β) := by
  simp [piecewiseQuadUtility, not_le.mpr hd]

theorem piecewiseQuadMarginal_of_le {α β d : ℝ} (hd : d ≤ α / β) :
    piecewiseQuadMarginal α β d = α - β * d := by
  simp [piecewiseQuadMarginal, hd]

theorem piecewiseQuadMarginal_of_gt {α β d : ℝ} (hd : α / β < d) :
    piecewiseQuadMarginal α β d = 0 := by
  simp [piecewiseQuadMarginal, not_le.mpr hd]

/-- For `0 < \beta`, `piecewiseQuadMarginal \alpha \beta d` equals `\max(0, \alpha - \beta d)`. -/
theorem piecewiseQuadMarginal_eq_max (α : ℝ) {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    piecewiseQuadMarginal α β d = max 0 (α - β * d) := by
  unfold piecewiseQuadMarginal
  split_ifs with hd
  · exact (max_eq_right (by linarith [(le_div_iff₀ hβ).mp hd])).symm
  · exact (max_eq_left (by linarith [(div_lt_iff₀ hβ).mp (not_le.mp hd)])).symm

theorem piecewiseQuadMarginal_nonneg (α : ℝ) {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    0 ≤ piecewiseQuadMarginal α β d := by
  rw [piecewiseQuadMarginal_eq_max α hβ d]; exact le_max_left 0 _

theorem continuous_piecewiseQuadMarginal (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous (piecewiseQuadMarginal α β) := by
  have hfun : piecewiseQuadMarginal α β = fun d ↦ max 0 (α - β * d) :=
    funext (piecewiseQuadMarginal_eq_max α hβ)
  rw [hfun]
  exact continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))

theorem antitone_piecewiseQuadMarginal (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Antitone (piecewiseQuadMarginal α β) := by
  intro x y hxy
  rw [piecewiseQuadMarginal_eq_max α hβ x, piecewiseQuadMarginal_eq_max α hβ y]
  exact max_le_max_left 0 (by linarith [mul_le_mul_of_nonneg_left hxy hβ.le])

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]; exact ⟨neg_abs_le _, le_abs_self _⟩
  · rw [max_eq_right ha, max_eq_left hb, sub_zero]
    exact ⟨by linarith [abs_nonneg (a - b)], (by linarith : a ≤ a - b).trans (le_abs_self _)⟩
  · rw [max_eq_left ha, max_eq_right hb, zero_sub]
    exact ⟨by linarith [neg_abs_le (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · rw [max_eq_left ha, max_eq_left hb, sub_self]
    exact ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩

private lemma abs_piecewiseQuadMarginal_sub_le (α : ℝ) {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    |piecewiseQuadMarginal α β x - piecewiseQuadMarginal α β y| ≤ β * |x - y| := by
  rw [piecewiseQuadMarginal_eq_max α hβ x, piecewiseQuadMarginal_eq_max α hβ y]
  refine (abs_max_zero_sub_le _ _).trans ?_
  have h : (α - β * x) - (α - β * y) = -β * (x - y) := by ring
  rw [h, abs_mul, abs_neg, abs_of_pos hβ]

/-- First-order concave supergradient inequality for `piecewiseQuadUtility`: for `0 < \beta` and all
`x, y \in \mathbb{R}`, `U(y) - U(x) \le U'(x) (y - x)`. -/
theorem piecewiseQuadUtility_sub_le (α : ℝ) {β : ℝ} (hβ : 0 < β) (x y : ℝ) :
    piecewiseQuadUtility α β y - piecewiseQuadUtility α β x ≤
      piecewiseQuadMarginal α β x * (y - x) := by
  unfold piecewiseQuadUtility piecewiseQuadMarginal
  have hβ_ne : β ≠ 0 := hβ.ne'
  split_ifs with hy hx hx
  · have hsq : 0 ≤ 1 / 2 * β * (y - x) ^ 2 := by positivity
    linarith [show (α * y - 1 / 2 * β * y ^ 2) - (α * x - 1 / 2 * β * x ^ 2) =
        (α - β * x) * (y - x) - 1 / 2 * β * (y - x) ^ 2 by ring]
  · have hdiff :
        (α * y - 1 / 2 * β * y ^ 2) - α ^ 2 / (2 * β) = -((α - β * y) ^ 2 / (2 * β)) := by
      field_simp [hβ_ne]; ring
    have hnonneg : 0 ≤ (α - β * y) ^ 2 / (2 * β) := by positivity
    linarith
  · have hy_gt : α / β < y := not_le.mp hy
    have hL_nonneg : 0 ≤ α - β * x := by linarith [(le_div_iff₀ hβ).mp hx]
    have h1 : α ^ 2 / (2 * β) - (α * x - 1 / 2 * β * x ^ 2) =
        1 / 2 * (α - β * x) * (α / β - x) := by field_simp [hβ_ne]; ring
    have h3 : 0 ≤ (α - β * x) * (α / β - x) := mul_nonneg hL_nonneg (sub_nonneg.mpr hx)
    have h4 : (α - β * x) * (α / β - x) ≤ (α - β * x) * (y - x) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hy_gt.le x) hL_nonneg
    linarith
  · simp

/-- `piecewiseQuadUtility \alpha \beta` has derivative `piecewiseQuadMarginal \alpha \beta d` at
every `d \in \mathbb{R}` when `0 < \beta`. -/
theorem hasDerivAt_piecewiseQuadUtility (α : ℝ) {β : ℝ} (hβ : 0 < β) (d : ℝ) :
    HasDerivAt (piecewiseQuadUtility α β) (piecewiseQuadMarginal α β d) d := by
  rw [hasDerivAt_iff_tendsto]
  refine squeeze_zero (g := fun x ↦ β * |x - d|) (fun x ↦ by positivity) (fun x ↦ ?_) ?_
  · simp only [Real.norm_eq_abs, smul_eq_mul]
    have h_upper : piecewiseQuadUtility α β x - piecewiseQuadUtility α β d -
        (x - d) * piecewiseQuadMarginal α β d ≤ 0 := by
      linarith [piecewiseQuadUtility_sub_le α hβ d x]
    have h_lower : -(β * |x - d| * |x - d|) ≤
        piecewiseQuadUtility α β x - piecewiseQuadUtility α β d -
          (x - d) * piecewiseQuadMarginal α β d := by
      have hswap := piecewiseQuadUtility_sub_le α hβ x d
      have h1 : (piecewiseQuadMarginal α β x - piecewiseQuadMarginal α β d) * (x - d) ≤
          piecewiseQuadUtility α β x - piecewiseQuadUtility α β d -
            (x - d) * piecewiseQuadMarginal α β d := by linarith
      have h2 : -(β * |x - d| * |x - d|) ≤
          (piecewiseQuadMarginal α β x - piecewiseQuadMarginal α β d) * (x - d) := by
        have habs : |(piecewiseQuadMarginal α β x - piecewiseQuadMarginal α β d) * (x - d)| ≤
            β * |x - d| * |x - d| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_piecewiseQuadMarginal_sub_le α hβ x d)
            (abs_nonneg _)
        exact neg_le_of_abs_le habs
      exact h2.trans h1
    have hnorm : |piecewiseQuadUtility α β x - piecewiseQuadUtility α β d -
        (x - d) * piecewiseQuadMarginal α β d| ≤ β * |x - d| * |x - d| := by
      rw [abs_le]
      refine ⟨h_lower, ?_⟩
      have hnonneg : 0 ≤ β * |x - d| * |x - d| := by positivity
      linarith
    by_cases hxd : |x - d| = 0
    · rw [hxd, inv_zero, zero_mul, mul_zero]
    · calc
        |x - d|⁻¹ * |piecewiseQuadUtility α β x - piecewiseQuadUtility α β d -
            (x - d) * piecewiseQuadMarginal α β d|
          ≤ |x - d|⁻¹ * (β * |x - d| * |x - d|) :=
            mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg _))
        _ = β * |x - d| := by field_simp [hxd]
  · have hcont : Continuous (fun x : ℝ ↦ β * |x - d|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa using (hcont.continuousAt (x := d)).tendsto

/-- `piecewiseQuadUtility \alpha \beta` is globally `C^1` (`ContDiff ℝ 1`) when `0 < \beta`. -/
theorem contDiff_piecewiseQuadUtility (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ContDiff ℝ 1 (piecewiseQuadUtility α β) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun d ↦ (hasDerivAt_piecewiseQuadUtility α hβ d).differentiableAt, ?_⟩
  have hderiv : deriv (piecewiseQuadUtility α β) = piecewiseQuadMarginal α β :=
    funext fun d ↦ (hasDerivAt_piecewiseQuadUtility α hβ d).deriv
  rw [hderiv]
  exact continuous_piecewiseQuadMarginal α hβ

/-- `piecewiseQuadUtility \alpha \beta` is globally concave on `\mathbb{R}` when `0 < \beta`. -/
theorem concaveOn_piecewiseQuadUtility (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    ConcaveOn ℝ Set.univ (piecewiseQuadUtility α β) :=
  concaveOn_of_sub_le_mul_sub convex_univ fun x _ y _ ↦ piecewiseQuadUtility_sub_le α hβ x y

/-- `piecewiseQuadUtility \alpha \beta` is monotonically non-decreasing on `\mathbb{R}` when
`0 < \beta`. -/
theorem monotone_piecewiseQuadUtility (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    Monotone (piecewiseQuadUtility α β) := by
  intro x y hxy
  have h1 := piecewiseQuadUtility_sub_le α hβ y x
  have h2 : piecewiseQuadMarginal α β y * (x - y) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (piecewiseQuadMarginal_nonneg α hβ y) (sub_nonpos.mpr hxy)
  linarith

/-- `piecewiseQuadUtility` satisfies `IsConcaveDeviceUtility` on any box `[dMin, dMax]`
(`0 \le dMin \le dMax`, including satiated regimes `dMax > \alpha / \beta`) whenever `0 < \beta`
and `0 \le \piMin`. -/
theorem isConcaveDeviceUtility_piecewiseQuad (πMin πMax dMin dMax α β : ℝ)
    (hβ : 0 < β) (hπ0 : 0 ≤ πMin) (hd0 : 0 ≤ dMin) (hd : dMin ≤ dMax) :
    IsConcaveDeviceUtility πMin πMax dMin dMax
      (piecewiseQuadUtility α β)
      (piecewiseQuadMarginal α β)
      (fun y ↦ (α - y) / β) := by
  refine isConcaveDeviceUtility_of_invOn (D := Set.univ) hd0 hd (Set.subset_univ _)
    ((concaveOn_piecewiseQuadUtility α hβ).subset (Set.subset_univ _) (convex_Icc dMin dMax))
    ((monotone_piecewiseQuadUtility α hβ).monotoneOn _)
    (contDiff_piecewiseQuadUtility α hβ).contDiffOn
    (fun x _ ↦ (hasDerivAt_piecewiseQuadUtility α hβ x).hasDerivWithinAt)
    ((antitone_piecewiseQuadMarginal α hβ).antitoneOn _)
    ((continuousOn_const.sub continuousOn_id).div_const β)
    (fun _ _ _ _ hxy ↦ div_le_div_of_nonneg_right (sub_le_sub_left hxy α) hβ.le)
    fun y hy ↦ ⟨trivial, ?_⟩
  have hy_nonneg : 0 ≤ y := hπ0.trans hy.1
  rw [piecewiseQuadMarginal_eq_max α hβ, mul_div_cancel₀ _ hβ.ne', sub_sub_cancel,
    max_eq_right hy_nonneg]

end PiecewiseQuadraticUtility

/-! ### Appendix B: Central PV and distributed BTM BESS generalizations -/

section FrameworkGeneralization

variable {ι κ : Type*}

/-- Total renewable generation `g_i + \omega_i \tilde{g}` of member `i` owning a VNEM share
`\omega_i` of central community solar PV output `\tilde{g}`. -/
def totalMemberGenerationWithCentralPV (g_i ω_i gCentral : ℝ) : ℝ :=
  g_i + ω_i * gCentral

theorem totalMemberGenerationWithCentralPV_def (g_i ω_i gCentral : ℝ) :
    totalMemberGenerationWithCentralPV g_i ω_i gCentral = g_i + ω_i * gCentral := by rfl

/-- When VNEM shares satisfy `\sum_{i \in S} \omega_i = 1`, the sum of members' total generations
equals BTM coalition generation plus central PV output `\tilde{g}`. -/
theorem sum_totalMemberGenerationWithCentralPV {S : Finset ι} (g : ι → ℝ) {ω : ι → ℝ}
    (hω : ∑ i ∈ S, ω i = 1) (gCentral : ℝ) :
    ∑ i ∈ S, totalMemberGenerationWithCentralPV (g i) (ω i) gCentral =
      coalitionGeneration S g + gCentral := by
  simp only [totalMemberGenerationWithCentralPV, Finset.sum_add_distrib, ← Finset.sum_mul, hω,
    one_mul, coalitionGeneration_def]

/-- Aggregate coalition net consumption with central PV shares `\omega_i`
(`\sum_{i \in S} \omega_i = 1`) equals aggregate consumption minus total BTM and central PV
generation. -/
theorem coalitionNetConsumption_withCentralPV {S : Finset ι} (K : Finset κ) (d : ι → κ → ℝ)
    (g : ι → ℝ) {ω : ι → ℝ} (hω : ∑ i ∈ S, ω i = 1) (gCentral : ℝ) :
    coalitionNetConsumption S K d
      (fun i ↦ totalMemberGenerationWithCentralPV (g i) (ω i) gCentral) =
      coalitionConsumption S K d - (coalitionGeneration S g + gCentral) := by
  rw [coalitionNetConsumption_eq_sub, coalitionGeneration_def,
    sum_totalMemberGenerationWithCentralPV g hω gCentral]

/-- Distributed BTM BESS aggregation: under common efficiencies `\tau, \rho` and synchronous
scheduling `b_{it} = \xi_i b_{\mathcal{N}t}` (`\xi \in \Xi`), the sum of individual BTM states of
charge evolves identically to a single central BESS. -/
theorem sum_bessNextSoC_btm {S : Finset ι} {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    (τ ρ : ℝ) (x_t : ι → ℝ) (b_Nt : ℝ) :
    ∑ i ∈ S, bessNextSoC τ ρ (x_t i) (ξ i * b_Nt) =
      bessNextSoC τ ρ (∑ i ∈ S, x_t i) b_Nt := by
  have h1 : ∑ i ∈ S, bessNextSoC τ ρ (x_t i) (ξ i * b_Nt) =
      ∑ i ∈ S, (x_t i + ξ i * (τ * b_Nt⁺ - b_Nt⁻ / ρ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [bessNextSoC_def, real_posPart_mul_of_nonneg (hξ.nonneg hi),
      real_negPart_mul_of_nonneg (hξ.nonneg hi)]
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hξ.sum_eq_one, one_mul, bessNextSoC_def]
  ring

/-- Multi-step distributed BTM BESS trajectory aggregation. -/
theorem sum_bessSoCTrajectory_btm {S : Finset ι} {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    (τ ρ : ℝ) (x0 : ι → ℝ) (bN : ℕ → ℝ) (T : ℕ) :
    ∑ i ∈ S, bessSoCTrajectory τ ρ (x0 i) (fun t ↦ ξ i * bN t) T =
      bessSoCTrajectory τ ρ (∑ i ∈ S, x0 i) bN T := by
  induction T with
  | zero => simp
  | succ t ih =>
    simp only [bessSoCTrajectory_succ]
    rw [← ih, sum_bessNextSoC_btm hξ]

/-- Canonical injection of VNEM central PV shares `\omega` (`IsStorageShareSimplex S \omega`) into
Mathlib's `Convexity.StdSimplex \mathbb{R} {i : \iota // i \in S}`. -/
noncomputable def vnemShareToStdSimplex {S : Finset ι} {ω : ι → ℝ}
    (hω : IsStorageShareSimplex S ω) : Convexity.StdSimplex ℝ {i : ι // i ∈ S} :=
  toStdSimplexOfIsStorageShareSimplex hω

/-- Canonical equivalence between the full-community VNEM central PV share simplex and
`Convexity.StdSimplex \mathbb{R} \iota`. -/
noncomputable def vnemShareUnivEquivStdSimplex [Fintype ι] :
    {ω : ι → ℝ // IsStorageShareSimplex Finset.univ ω} ≃ Convexity.StdSimplex ℝ ι :=
  storageShareSimplexUnivEquivStdSimplex

/-- With VNEM central PV shares represented directly as `ω : Convexity.StdSimplex \mathbb{R} \iota`,
the sum of members' total generations equals BTM coalition generation plus `\tilde{g}`. -/
theorem sum_totalMemberGenerationWithCentralPV_stdSimplex [Fintype ι] (g : ι → ℝ)
    (ω : Convexity.StdSimplex ℝ ι) (gCentral : ℝ) :
    ∑ i : ι, totalMemberGenerationWithCentralPV (g i) (ω.weights i) gCentral =
      coalitionGeneration Finset.univ g + gCentral :=
  sum_totalMemberGenerationWithCentralPV g (by simp) gCentral

/-- Aggregate coalition net consumption with VNEM shares `ω : Convexity.StdSimplex \mathbb{R} \iota`
equals aggregate consumption minus `(coalitionGeneration + gCentral)`. -/
theorem coalitionNetConsumption_withCentralPV_stdSimplex [Fintype ι] (K : Finset κ)
    (d : ι → κ → ℝ) (g : ι → ℝ) (ω : Convexity.StdSimplex ℝ ι) (gCentral : ℝ) :
    coalitionNetConsumption Finset.univ K d
        (fun i ↦ totalMemberGenerationWithCentralPV (g i) (ω.weights i) gCentral) =
      coalitionConsumption Finset.univ K d - (coalitionGeneration Finset.univ g + gCentral) :=
  coalitionNetConsumption_withCentralPV K d g (by simp) gCentral

/-- With central PV allocated by VNEM shares `\omega` (`\sum_{i \in S} \omega_i = 1`), D-NEM
evaluated at effective BTM+VNEM generation `g^{\mathrm{tot}}_i = g_i + \omega_i \tilde{g}` conforms
with Axioms 1–4 (`IsCostCausationConforming`). -/
theorem isCostCausationConforming_dnem_withCentralPV {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℝ} {dMin dMax : ι → κ → ℝ} {U L f : ι → κ → ℝ → ℝ}
    (hreg : IsConcaveCommunity S K πMinus πPlus dMin dMax U L f)
    (g : ι → ℝ) {ω : ι → ℝ} (hω : ∑ i ∈ S, ω i = 1) (gCentral : ℝ) :
    let gTot := fun i ↦ totalMemberGenerationWithCentralPV (g i) (ω i) gCentral
    let gS := coalitionGeneration S g + gCentral
    IsCostCausationConforming S K dMin dMax U πPlus πMinus
      (fun _ ↦ dnemPayment S K πPlus πMinus dMin dMax f gS)
      (dnemOptimalDemand S K πPlus πMinus dMin dMax f gS) gTot := by
  intro gTot gS
  have hgen : coalitionGeneration S gTot = gS := by
    rw [coalitionGeneration_def]
    exact sum_totalMemberGenerationWithCentralPV g hω gCentral
  rw [← hgen]
  exact isCostCausationConforming_dnemPayment hreg gTot

/-- Positive scaling homogeneity of `bessNextSoC` for non-negative shares `0 \le c`. -/
theorem bessNextSoC_mul_of_nonneg (τ ρ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x b : ℝ) :
    bessNextSoC τ ρ (c * x) (c * b) = c * bessNextSoC τ ρ x b := by
  rw [bessNextSoC_def, bessNextSoC_def,
    real_posPart_mul_of_nonneg hc, real_negPart_mul_of_nonneg hc]
  ring

/-- Positive scaling homogeneity of `bessSoCTrajectory` for non-negative shares `0 \le c`. -/
theorem bessSoCTrajectory_mul_of_nonneg (τ ρ : ℝ) {c : ℝ} (hc : 0 ≤ c) (x0 : ℝ)
    (bN : ℕ → ℝ) (T : ℕ) :
    bessSoCTrajectory τ ρ (c * x0) (fun t ↦ c * bN t) T =
      c * bessSoCTrajectory τ ρ x0 bN T := by
  induction T with
  | zero => simp only [bessSoCTrajectory_zero]
  | succ t ih =>
    rw [bessSoCTrajectory_succ, bessSoCTrajectory_succ, ih,
      bessNextSoC_mul_of_nonneg τ ρ hc]

/-- Appendix B.2 distributed BTM BESS per-member SoC and power-rate feasibility
(`AppendixGeneralization.tex` lines 5–6): when all members' BTM BESS units have identical
efficiencies `(\tau, \rho)`, scaled capacities `\xi_i E`, scaled limits
`[-\xi_i b_{\min}, \xi_i b_{\max}]`, initial SoC `x_{i,0} = \xi_i x_0`, and synchronized schedule
`b_{it} = \xi_i b_{\mathcal{N}t}`, every member `i \in S`'s individual SoC equals
`\xi_i x_t \in [0, \xi_i E]` and every power output lies in `[-\xi_i b_{\min}, \xi_i b_{\max}]`.
-/
theorem bessSoCTrajectory_btm_eq_mul_and_mem_Icc {S : Finset ι} {ξ : ι → ℝ}
    (hξ : IsStorageShareSimplex S ξ) (τ ρ bMin bMax E x0 : ℝ) (bN : ℕ → ℝ)
    (hsoc : ∀ t, bessSoCTrajectory τ ρ x0 bN t ∈ Set.Icc 0 E)
    (hb : ∀ t, bN t ∈ Set.Icc (-bMin) bMax) {i : ι} (hi : i ∈ S) (t : ℕ) :
    bessSoCTrajectory τ ρ (ξ i * x0) (fun s ↦ ξ i * bN s) t =
      ξ i * bessSoCTrajectory τ ρ x0 bN t ∧
    bessSoCTrajectory τ ρ (ξ i * x0) (fun s ↦ ξ i * bN s) t ∈ Set.Icc 0 (ξ i * E) ∧
    ξ i * bN t ∈ Set.Icc (-(ξ i * bMin)) (ξ i * bMax) := by
  have hnn := hξ.nonneg hi
  have heq := bessSoCTrajectory_mul_of_nonneg τ ρ hnn x0 bN t
  have hxt := hsoc t
  have hbt := memberStorageShare_mem_Icc hnn (hb t)
  rw [memberStorageShare_def] at hbt
  refine ⟨heq, ?_, hbt⟩
  rw [heq]
  exact ⟨mul_nonneg hnn hxt.1, mul_le_mul_of_nonneg_left hxt.2 hnn⟩

/-- Appendix B.2 unconditional BTM BESS conformity under common efficiencies `(\tau, \rho)` and
projected myopic scheduling (`AppendixGeneralization.tex` lines 5–6): every member's individual BTM
SoC remains in `[0, \xi_i E]`, every member's individual BTM output remains in
`[-\xi_i b_{\min}, \xi_i b_{\max}]`, aggregate SoC evolves in `[0, E]`, and Generalized D-NEM
satisfies Axioms 1–4 (`IsCostCausationConforming`) at every stage `t < T`. -/
theorem isCostCausationConforming_projectedMyopicGenDnem_btm {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax E x0 : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    {T : ℕ} (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax) (hx0 : x0 ∈ Set.Icc 0 E)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ) (g : ℕ → ι → ℝ) :
    let fS : ℕ → ℝ → ℝ := fun s ↦ coalitionThreshold S K (dMin s) (dMax s) (f s)
    let gS : ℕ → ℝ := fun s ↦ coalitionGeneration S (g s)
    let bProj := projectedMyopicBESSOutput fS γ τ ρ bMin bMax E x0 gS
    let PProj := fun t _ ↦ projectedMyopicDnemPayment S K πPlus πMinus γ τ ρ bMin bMax E x0
      dMin dMax f gS t
    let dProj := projectedMyopicDnemOptimalDemand S K πPlus πMinus γ τ ρ bMin bMax E x0
      dMin dMax f gS
    (∀ i ∈ S, ∀ t,
      bessSoCTrajectory τ ρ (ξ i * x0) (fun s ↦ ξ i * bProj s) t ∈ Set.Icc 0 (ξ i * E)) ∧
    (∀ i ∈ S, ∀ t, ξ i * bProj t ∈ Set.Icc (-(ξ i * bMin)) (ξ i * bMax)) ∧
    (∀ t < T, IsCostCausationConforming S K (dMin t) (dMax t) (U t) (πPlus t) (πMinus t)
      (PProj t) (dProj t) (fun i ↦ effectiveMemberGeneration (g t i) (ξ i) (bProj t))) := by
  intro fS gS bProj PProj dProj
  have hmain := isCostCausationConforming_projectedMyopicGenDnem hreg hτ0 hτ1 hρ0 hρ1 hγ0 hγ
    hbMin hbMax hx0 hξ g
  refine ⟨fun i hi t ↦ ?_, fun i hi t ↦ ?_, hmain.2.2⟩
  · exact (bessSoCTrajectory_btm_eq_mul_and_mem_Icc hξ τ ρ bMin bMax E x0 bProj hmain.1
      hmain.2.1 hi t).2.1
  · exact (bessSoCTrajectory_btm_eq_mul_and_mem_Icc hξ τ ρ bMin bMax E x0 bProj hmain.1
      hmain.2.1 hi t).2.2

/-- Appendix B.2 multi-interval stochastic welfare optimality for distributed BTM BESS under common
efficiencies `(\tau, \rho)` and myopic Generalized D-NEM scheduling whenever the aggregate myopic
SoC trajectory remains within `[0, E]`. -/
theorem expectedMultiIntervalWelfare_le_btm_genDnem {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] (T : ℕ)
    {S : Finset ι} {K : Finset κ}
    {πPlus πMinus : ℕ → ℝ} {γ τ ρ bMin bMax E x0 : ℝ}
    {dMin dMax : ℕ → ι → κ → ℝ} {U L f : ℕ → ι → κ → ℝ → ℝ}
    (hreg : ∀ t < T, IsConcaveCommunity S K (πMinus t) (πPlus t) (dMin t) (dMax t)
      (U t) (L t) (f t))
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hγ0 : 0 ≤ γ)
    (hγ : ∀ t < T, γ ∈ Set.Icc (πMinus t / τ) (ρ * πPlus t))
    (hbMin : 0 ≤ bMin) (hbMax : 0 ≤ bMax)
    {ξ : ι → ℝ} (hξ : IsStorageShareSimplex S ξ)
    {g : Ω → ℕ → ι → ℝ} (hg_int : ∀ t < T, ∀ i ∈ S, MeasureTheory.Integrable (fun ω ↦ g ω t i) μ)
    (hsoc_star : ∀ ω, ∀ t ≤ T,
      bessSoCTrajectory τ ρ x0
        (fun s ↦ myopicBESSOutput (coalitionThreshold S K (dMin s) (dMax s) (f s))
          γ τ ρ bMin bMax (coalitionGeneration S (g ω s))) t ∈ Set.Icc 0 E) :
    let bStar : Ω → ℕ → ℝ := fun ω t ↦
      myopicBESSOutput (coalitionThreshold S K (dMin t) (dMax t) (f t))
        γ τ ρ bMin bMax (coalitionGeneration S (g ω t))
    let PStar : Ω → ℕ → ι → ℝ → ℝ := fun ω t _ ↦
      genDnemPayment S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
        (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t))
    let dStar : Ω → ℕ → ι → κ → ℝ := fun ω t ↦
      genDnemOptimalDemand S K (πPlus t) (πMinus t) γ τ ρ bMin bMax
        (dMin t) (dMax t) (f t) (coalitionGeneration S (g ω t))
    (∀ ω, ∀ i ∈ S, ∀ t ≤ T,
      bessSoCTrajectory τ ρ (ξ i * x0) (fun s ↦ ξ i * bStar ω s) t ∈ Set.Icc 0 (ξ i * E)) ∧
    (∀ ω, ∀ i ∈ S, ∀ t < T, ξ i * bStar ω t ∈ Set.Icc (-(ξ i * bMin)) (ξ i * bMax)) ∧
    (∀ t < T, ∀ i ∈ S, MeasureTheory.Integrable
      (fun ω ↦ memberReward K (U t i) (PStar ω t i) γ τ ρ (dStar ω t i)
        (ξ i * bStar ω t) (g ω t i)) μ) ∧
    ∀ (P : Ω → ℕ → ι → ℝ → ℝ) (d : Ω → ℕ → ι → κ → ℝ) (bN : Ω → ℕ → ℝ),
      (∀ ω, ∀ t ≤ T, bessSoCTrajectory τ ρ x0 (bN ω) t ∈ Set.Icc 0 E) →
      (∀ ω, ∀ t < T, IsFeasibleProfile S K (dMin t) (dMax t) (d ω t)) →
      (∀ ω, ∀ t < T, bN ω t ∈ Set.Icc (-bMin) bMax) →
      (∀ ω, ∀ t < T, IsProfitNeutral S (πPlus t) (πMinus t) (P ω t)
        (fun i ↦ memberNetConsumptionWithBESS K (d ω t i) (ξ i * bN ω t) (g ω t i))) →
      (∀ t < T, ∀ i ∈ S, MeasureTheory.Integrable
        (fun ω ↦ memberReward K (U t i) (P ω t i) γ τ ρ (d ω t i) (ξ i * bN ω t) (g ω t i)) μ) →
      expectedMultiIntervalWelfare μ T S K U P γ τ ρ d (fun ω t i ↦ ξ i * bN ω t) g ≤
        expectedMultiIntervalWelfare μ T S K U PStar γ τ ρ dStar
          (fun ω t i ↦ ξ i * bStar ω t) g := by
  intro bStar PStar dStar
  have hmain := expectedMultiIntervalWelfare_le_constrainedGenDnem_of_soc_mem_Icc μ T hreg
    hτ0 hτ1 hρ0 hρ1 hγ0 hγ hbMin hbMax hξ hg_int hsoc_star
  refine ⟨fun ω i hi t ht ↦ ?_, fun ω i hi t ht ↦ ?_, hmain.2.2.2.1, hmain.2.2.2.2⟩
  · have hnn := hξ.nonneg hi
    rw [bessSoCTrajectory_mul_of_nonneg τ ρ hnn x0 (bStar ω) t]
    exact ⟨mul_nonneg hnn (hmain.1 ω t ht).1,
      mul_le_mul_of_nonneg_left (hmain.1 ω t ht).2 hnn⟩
  · have hmem := memberStorageShare_mem_Icc (hξ.nonneg hi) (hmain.2.1 ω t ht)
    rwa [memberStorageShare_def] at hmem

end FrameworkGeneralization

end Papers.arxiv_2306_13677

end
