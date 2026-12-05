module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03962.HopfLyapunov
public import Papers.arxiv_2312_03962.ImkellerThreshold

import Papers.arxiv_2312_03962.ChemnitzEngelAdjoint

/-!
# Uniform and Pointwise Chemnitz–Engel Limits and Large-`μ` Stability Cones

This module establishes the Chemnitz–Engel intermediate-regime asymptotics and large-`μ` conical
stability/instability criteria for the canonical top Lyapunov exponent
`Papers.«arxiv-2312.03962».hopfLyapunov`
studied by Baxendale (`arXiv:2312.03962`, Sections 2.2, 3.5, and 8):

1. **Uniform Chemnitz–Engel limit**: lifts the second-step Imkeller–Lederer adjoint estimate on
   `Set.Ioi (0 : ℝ) × AddCircle Real.pi` to `Papers.«arxiv-2312.03962».hopfLyapunov` , proving
   uniform convergence
   `hopfLyapunov μ a b σ → 2 μ Ψ(b² σ² / (2 μ² a))` as `σ → 0⁺` whenever `b σ` (or `|b| σ`) lies
   in a compact subset `D ⊆ (0, ∞)`.
2. **Pointwise Chemnitz–Engel limit and threshold consequences**: proves
   `lim_{ε → 0⁺} hopfLyapunov μ a (b / ε) (ε σ) = 2 μ Ψ(b² σ² / (2 μ² a))` for `b > 0` (and more
   generally `b ≠ 0`), deducing supercritical positivity `0 < hopfLyapunov μ a (b / ε) (ε σ)` for
   `b² σ² > 2 c_* μ² a` and subcritical negativity `hopfLyapunov μ a (b / ε) (ε σ) < 0` for
   `0 < b² σ² < 2 c_* μ² a`.
3. **Large-`μ` conical stability and instability**: combines Proposition 3.1 space-time scaling with
   the sign trichotomy of `Papers.«arxiv-2312.03962».imkellerPsi` across `√(2 c_*)` to establish
   uniform large-`μ`
   ray asymptotics, stability `hopfLyapunov μ 1 b 1 < 0` for `c₁ ≤ b / μ ≤ c₂ < √(2 c_*)`, and
   instability `0 < hopfLyapunov μ 1 b 1` for `√(2 c_*) < c₃ ≤ b / μ ≤ c₄`, together with their
   general `(μ, a, b, σ)` dimensionless scaled forms and unconditional sign-change witnesses.

## Main declarations

* `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt`,
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt_of_abs` :
  uniform
  Chemnitz–Engel small-noise convergence for `b * σ ∈ D` and `|b| * σ ∈ D`.
* `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel_of_pos`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero` : pointwise
  Chemnitz–Engel limit as
  `ε → 0⁺` for `0 < b` and for `b ≠ 0`.
* `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_pos_of_gt_crit`,
  `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_pos_of_sq_gt_crit`,
  `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_neg_of_lt_crit` : supercritical positivity and
  subcritical
  negativity of `hopfLyapunov μ a (b / ε) (ε * σ)` for small `ε > 0`.
* `Papers.«arxiv-2312.03962».exists_mu0_abs_hopfLyapunov_div_mu_sub_two_mul_imkellerPsi_lt`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_mem_Icc_scaled`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_mem_Icc_div_mu`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu`,
  `Papers.«arxiv-2312.03962».exists_pos_hopfLyapunov_pos_and_neg` : uniform large-`μ` ray
  asymptotics, conical
  stability/instability criteria in dimensionless and unit parameters, and simultaneous positive
  and negative shear witnesses.

## Source correspondence

* Section 2.2 (Theorem `\ref{thm CE}` and positivity remark) ↔
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel_of_pos`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero`,
  `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_pos_of_gt_crit`,
  `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_pos_of_sq_gt_crit`,
  `Papers.«arxiv-2312.03962».exists_eps_hopfLyapunov_neg_of_lt_crit`,
  `Papers.«arxiv-2312.03962».exists_pos_hopfLyapunov_pos_and_neg`.
* Sections 3.5 and 8 (Theorem `\ref{thm CE unif}`, `\eqref{CE unif}`) ↔
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt`,
  `Papers.«arxiv-2312.03962».exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt_of_abs`.
* Section 3.5 (Corollary `\ref{cor CE unif}` (i) and (ii)) ↔
  `Papers.«arxiv-2312.03962».exists_mu0_abs_hopfLyapunov_div_mu_sub_two_mul_imkellerPsi_lt`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_mem_Icc_div_mu`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_mem_Icc_scaled`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled`.

-/

@[expose] public section

open Filter Topology Set

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Uniform Chemnitz–Engel small-noise limit -/

private lemma hopfLyapunov_abs_b {μ a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    hopfLyapunov μ a |b| σ = hopfLyapunov μ a b σ := by
  rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg hb]
  · rw [abs_of_neg hb, hopfLyapunov_neg_b hσ (Or.inl ha)]

/-- Uniform Chemnitz–Engel limit for `hopfLyapunov`: given `0 < μ`, `0 < a`, and a
compact subset `D ⊆ Set.Ioi (0 : ℝ)`, for every `ε > 0` there exists `σ₀ > 0` such that
`|hopfLyapunov μ a b σ - 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε` whenever
`b * σ ∈ D` and `0 < σ ≤ σ₀`. -/
theorem exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) {D : Set ℝ} (hD_comp : IsCompact D) (hD_pos : D ⊆ Set.Ioi 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₀ > 0, ∀ (b σ : ℝ), b * σ ∈ D → 0 < σ → σ ≤ σ₀ →
      |hopfLyapunov μ a b σ - 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε := by
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ :=
    exists_sigma0_abs_integral_hopfQ_sub_two_mul_imkellerPsi_lt hμ ha hD_comp hD_pos hε
  refine ⟨σ₀, hσ₀_pos, fun b σ hbσ hσ hle ↦ ?_⟩
  rw [hopfLyapunov_def, show 2 * μ ^ 2 * a = 2 * a * μ ^ 2 by ring]
  exact hσ₀ b σ hbσ hσ hle
    (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ (Or.inl ha))
    (map_fst_hopfInvariantMeasure hσ (Or.inl ha))

/-- Reflection-symmetric uniform Chemnitz–Engel limit for `hopfLyapunov`: given `0 < μ`,
`0 < a`, and a compact subset `D ⊆ Set.Ioi (0 : ℝ)`, for every `ε > 0` there exists `σ₀ > 0` such
that `|hopfLyapunov μ a b σ - 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε` whenever
`|b| * σ ∈ D` and `0 < σ ≤ σ₀`. -/
theorem exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt_of_abs {μ a : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) {D : Set ℝ} (hD_comp : IsCompact D) (hD_pos : D ⊆ Set.Ioi 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ₀ > 0, ∀ (b σ : ℝ), |b| * σ ∈ D → 0 < σ → σ ≤ σ₀ →
      |hopfLyapunov μ a b σ - 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε := by
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ :=
    exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt hμ ha hD_comp hD_pos hε
  refine ⟨σ₀, hσ₀_pos, fun b σ hbσ hσ hle ↦ ?_⟩
  have h := hσ₀ |b| σ hbσ hσ hle
  rwa [hopfLyapunov_abs_b ha hσ, sq_abs] at h

/-! ### Part 2: Pointwise Chemnitz–Engel limit and threshold sign consequences -/

/-- Pointwise Chemnitz–Engel limit for positive shear: for `0 < μ`, `0 < a`, `0 < b`, and `0 < σ`,
`hopfLyapunov μ a (b / ε) (ε * σ)` converges to
`2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))` as `ε → 0⁺`. -/
theorem tendsto_hopfLyapunov_chemnitzEngel_of_pos {μ a b σ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : 0 < b) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ hopfLyapunov μ a (b / ε) (ε * σ)) (𝓝[>] 0)
      (𝓝 (2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)))) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ :=
    exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt hμ ha isCompact_singleton
      (Set.singleton_subset_iff.mpr (mul_pos hb hσ)) hδ
  refine ⟨σ₀ / σ, div_pos hσ₀_pos hσ, fun ε (hε : 0 < ε) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hdist
  have hεσ_pos : 0 < ε * σ := mul_pos hε hσ
  have hεσ_le : ε * σ ≤ σ₀ := le_of_lt ((lt_div_iff₀ hσ).mp hdist)
  have hprod : (b / ε) * (ε * σ) = b * σ := by field_simp [hε.ne']
  have hsq : (b / ε) ^ 2 * (ε * σ) ^ 2 = b ^ 2 * σ ^ 2 := by
    calc (b / ε) ^ 2 * (ε * σ) ^ 2 = ((b / ε) * (ε * σ)) ^ 2 := (mul_pow _ _ 2).symm
      _ = (b * σ) ^ 2 := by rw [hprod]
      _ = b ^ 2 * σ ^ 2 := mul_pow b σ 2
  rw [Real.dist_eq, ← hsq]
  exact hσ₀ (b / ε) (ε * σ) (Set.mem_singleton_iff.mpr hprod) hεσ_pos hεσ_le

/-- Pointwise Chemnitz–Engel limit for any nonzero shear `b ≠ 0`: for `0 < μ`, `0 < a`, `b ≠ 0`,
and `0 < σ`, `hopfLyapunov μ a (b / ε) (ε * σ)` converges to
`2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))` as `ε → 0⁺`. -/
theorem tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero {μ a b σ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hb : b ≠ 0) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ hopfLyapunov μ a (b / ε) (ε * σ)) (𝓝[>] 0)
      (𝓝 (2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)))) := by
  have hlim := tendsto_hopfLyapunov_chemnitzEngel_of_pos hμ ha (abs_pos.mpr hb) hσ
  rw [sq_abs] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hdiv : |b| / ε = |b / ε| := by rw [abs_div, abs_of_pos hε]
  rw [hdiv, hopfLyapunov_abs_b ha (mul_pos hε hσ)]

private lemma exists_eps_of_eventually_nhdsGT {P : ℝ → Prop} (hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), P ε) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → P ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hev
  refine ⟨δ / 2, half_pos hδ_pos, fun ε hε hle ↦ hδ ⟨?_, hε⟩⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hε.le]
  linarith

/-- Supercritical Chemnitz–Engel positivity for nonnegative shear: if `0 < μ`, `0 < a`, `0 ≤ b`,
`0 < σ`, and `2 * chemnitzEngelCrit * μ ^ 2 * a < b ^ 2 * σ ^ 2`, then there exists `ε₀ > 0` such
that `0 < hopfLyapunov μ a (b / ε) (ε * σ)` for all `0 < ε ≤ ε₀`. -/
theorem exists_eps_hopfLyapunov_pos_of_gt_crit {μ a b σ : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hb : 0 ≤ b) (hσ : 0 < σ) (hcrit : 2 * chemnitzEngelCrit * μ ^ 2 * a < b ^ 2 * σ ^ 2) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < hopfLyapunov μ a (b / ε) (ε * σ) := by
  have hc_pos : 0 < chemnitzEngelCrit := chemnitzEngelCrit_pos
  have hbs_pos : 0 < b ^ 2 * σ ^ 2 := lt_trans (by positivity) hcrit
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hbs_pos
  have hb_pos : 0 < b := lt_of_le_of_ne hb hb_ne.symm
  have hζ_gt : chemnitzEngelCrit < b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [show chemnitzEngelCrit * (2 * μ ^ 2 * a) =
      2 * chemnitzEngelCrit * μ ^ 2 * a by ring]
  have hlim_pos : 0 < 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)) :=
    mul_pos (mul_pos zero_lt_two hμ) (imkellerPsi_pos_iff.mpr hζ_gt)
  exact exists_eps_of_eventually_nhdsGT
    ((tendsto_hopfLyapunov_chemnitzEngel_of_pos hμ ha hb_pos hσ).eventually
      (Ioi_mem_nhds hlim_pos))

/-- Sign-unrestricted supercritical Chemnitz–Engel positivity: for arbitrary `b : ℝ`, if `0 < μ`,
`0 < a`, `0 < σ`, and `2 * chemnitzEngelCrit * μ ^ 2 * a < b ^ 2 * σ ^ 2`, then there exists
`ε₀ > 0` such that `0 < hopfLyapunov μ a (b / ε) (ε * σ)` for all `0 < ε ≤ ε₀`. -/
theorem exists_eps_hopfLyapunov_pos_of_sq_gt_crit {μ a b σ : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hσ : 0 < σ) (hcrit : 2 * chemnitzEngelCrit * μ ^ 2 * a < b ^ 2 * σ ^ 2) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → 0 < hopfLyapunov μ a (b / ε) (ε * σ) := by
  have hc_pos : 0 < chemnitzEngelCrit := chemnitzEngelCrit_pos
  have hbs_pos : 0 < b ^ 2 * σ ^ 2 := lt_trans (by positivity) hcrit
  have hb_ne : b ≠ 0 := fun hb0 ↦ by simp [hb0] at hbs_pos
  have hζ_gt : chemnitzEngelCrit < b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [show chemnitzEngelCrit * (2 * μ ^ 2 * a) =
      2 * chemnitzEngelCrit * μ ^ 2 * a by ring]
  have hlim_pos : 0 < 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)) :=
    mul_pos (mul_pos zero_lt_two hμ) (imkellerPsi_pos_iff.mpr hζ_gt)
  exact exists_eps_of_eventually_nhdsGT
    ((tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero hμ ha hb_ne hσ).eventually
      (Ioi_mem_nhds hlim_pos))

/-- Subcritical Chemnitz–Engel negativity: if `0 < μ`, `0 < a`, `b ≠ 0`, `0 < σ`, and
`b ^ 2 * σ ^ 2 < 2 * chemnitzEngelCrit * μ ^ 2 * a`, then there exists `ε₀ > 0` such that
`hopfLyapunov μ a (b / ε) (ε * σ) < 0` for all `0 < ε ≤ ε₀`. -/
theorem exists_eps_hopfLyapunov_neg_of_lt_crit {μ a b σ : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (hb : b ≠ 0) (hσ : 0 < σ) (hcrit : b ^ 2 * σ ^ 2 < 2 * chemnitzEngelCrit * μ ^ 2 * a) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → hopfLyapunov μ a (b / ε) (ε * σ) < 0 := by
  have hζ_pos : 0 < b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_pos hσ)) (by positivity)
  have hζ_lt : b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) < chemnitzEngelCrit := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [show chemnitzEngelCrit * (2 * μ ^ 2 * a) =
      2 * chemnitzEngelCrit * μ ^ 2 * a by ring]
  have hlim_neg : 2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos zero_lt_two hμ)
      (imkellerPsi_lt_zero_iff.mpr ⟨hζ_pos, hζ_lt⟩)
  exact exists_eps_of_eventually_nhdsGT
    ((tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero hμ ha hb hσ).eventually
      (Iio_mem_nhds hlim_neg))

/-! ### Part 3: Large-`μ` ray asymptotics and conical stability/instability sectors -/

/-- Dimensionless large-`μ` uniform Chemnitz–Engel ray limit: given a compact subset
`D ⊆ Set.Ioi (0 : ℝ)` and `ε > 0`, there exists `μ₀ > 0` such that for all `μ a b σ : ℝ` with
`0 < a`, `0 < σ`, `μ₀ ≤ μ / (σ * Real.sqrt a)`, and `|b| * σ / (μ * Real.sqrt a) ∈ D`,
`|hopfLyapunov μ a b σ / μ - 2 * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε`. -/
theorem exists_mu0_abs_hopfLyapunov_div_mu_sub_two_mul_imkellerPsi_lt
    {D : Set ℝ} (hD_comp : IsCompact D) (hD_pos : D ⊆ Set.Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₀ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      μ₀ ≤ μ / (σ * Real.sqrt a) →
      |b| * σ / (μ * Real.sqrt a) ∈ D →
      |hopfLyapunov μ a b σ / μ -
        2 * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))| < ε := by
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ :=
    exists_sigma0_abs_hopfLyapunov_sub_two_mul_imkellerPsi_lt zero_lt_one zero_lt_one
      hD_comp hD_pos hε
  refine ⟨1 / σ₀, one_div_pos.mpr hσ₀_pos, fun μ a b σ ha hσ hμ_ge hmem ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hden_pos : 0 < σ * Real.sqrt a := mul_pos hσ hsqrt_pos
  have hμ_div_pos : 0 < μ / (σ * Real.sqrt a) :=
    lt_of_lt_of_le (one_div_pos.mpr hσ₀_pos) hμ_ge
  have hμ_pos : 0 < μ := (div_pos_iff_of_pos_right hden_pos).mp hμ_div_pos
  have hσ'_pos : 0 < σ * Real.sqrt a / μ := div_pos hden_pos hμ_pos
  have hσ'_le : σ * Real.sqrt a / μ ≤ σ₀ := by
    rw [div_le_iff₀ hμ_pos]
    have h1 : (1 / σ₀) * (σ * Real.sqrt a) ≤ μ := (le_div_iff₀ hden_pos).mp hμ_ge
    have h2 := mul_le_mul_of_nonneg_left h1 hσ₀_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hσ₀_pos.ne', one_mul] at h2
  have hbs_eq : (|b| / a) * (σ * Real.sqrt a / μ) = |b| * σ / (μ * Real.sqrt a) := by
    rw [show |b| / a = |b| / Real.sqrt a ^ 2 by rw [Real.sq_sqrt ha.le]]
    field_simp [hμ_pos.ne', hsqrt_pos.ne']
  have hζ_eq : (|b| / a) ^ 2 * (σ * Real.sqrt a / μ) ^ 2 / (2 * 1 ^ 2 * 1) =
      b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
    calc (|b| / a) ^ 2 * (σ * Real.sqrt a / μ) ^ 2 / (2 * 1 ^ 2 * 1)
        = ((|b| / a) * (σ * Real.sqrt a / μ)) ^ 2 / 2 := by rw [← mul_pow]; ring
      _ = (|b| * σ / (μ * Real.sqrt a)) ^ 2 / 2 := by rw [hbs_eq]
      _ = b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
          rw [div_pow, mul_pow, sq_abs, mul_pow, Real.sq_sqrt ha.le]; ring
  have hscale : hopfLyapunov μ a b σ / μ = hopfLyapunov 1 1 (|b| / a) (σ * Real.sqrt a / μ) := by
    rw [← hopfLyapunov_abs_b ha hσ, hopfLyapunov_scale_abs_mu_unit hμ_pos.ne' ha hσ,
      abs_of_pos hμ_pos, div_self hμ_pos.ne', mul_div_cancel_left₀ _ hμ_pos.ne']
  have hest := hσ₀ (|b| / a) (σ * Real.sqrt a / μ) (hbs_eq ▸ hmem) hσ'_pos hσ'_le
  rwa [hscale, ← hζ_eq, show 2 * imkellerPsi _ = 2 * 1 * imkellerPsi _ by ring]

/-- Dimensionless subcritical conical stability: given `0 < c₁`, `c₁ ≤ c₂`, and
`c₂ < Real.sqrt (2 * chemnitzEngelCrit)`, there exists `μ₀ > 0` such that
`hopfLyapunov μ a b σ < 0` for all `μ a b σ : ℝ` satisfying `0 < a`, `0 < σ`,
`μ₀ ≤ μ / (σ * Real.sqrt a)`, and `c₁ ≤ |b| * σ / (μ * Real.sqrt a) ≤ c₂`. -/
theorem exists_mu0_hopfLyapunov_neg_of_mem_Icc_scaled {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂ : c₂ < Real.sqrt (2 * chemnitzEngelCrit)) :
    ∃ μ₀ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      μ₀ ≤ μ / (σ * Real.sqrt a) →
      c₁ ≤ |b| * σ / (μ * Real.sqrt a) →
      |b| * σ / (μ * Real.sqrt a) ≤ c₂ →
      hopfLyapunov μ a b σ < 0 := by
  let g : ℝ → ℝ := fun x ↦ 2 * imkellerPsi (x ^ 2 / 2)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_imkellerPsi.comp ((continuous_pow 2).div_const 2))
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hc₁₂) hg_cont.continuousOn
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le hc₁ hx₀_mem.1
  have hx₀_lt : x₀ < Real.sqrt (2 * chemnitzEngelCrit) := lt_of_le_of_lt hx₀_mem.2 hc₂
  have hζ₀_lt : x₀ ^ 2 / 2 < chemnitzEngelCrit := by
    have hsq := pow_lt_pow_left₀ hx₀_lt hx₀_pos.le two_ne_zero
    rw [Real.sq_sqrt (mul_pos zero_lt_two chemnitzEngelCrit_pos).le] at hsq
    linarith
  have hg₀_neg : g x₀ < 0 :=
    mul_neg_of_pos_of_neg zero_lt_two
      (imkellerPsi_lt_zero_iff.mpr ⟨by positivity, hζ₀_lt⟩)
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ :=
    exists_mu0_abs_hopfLyapunov_div_mu_sub_two_mul_imkellerPsi_lt isCompact_Icc
      (fun x hx ↦ lt_of_lt_of_le hc₁ hx.1) (neg_pos.mpr hg₀_neg)
  refine ⟨μ₀, hμ₀_pos, fun μ a b σ ha hσ hμ_ge hlo hhi ↦ ?_⟩
  have hden_pos : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  have hμ_pos : 0 < μ :=
    (div_pos_iff_of_pos_right hden_pos).mp (lt_of_lt_of_le hμ₀_pos hμ_ge)
  set q : ℝ := |b| * σ / (μ * Real.sqrt a)
  have hq_mem : q ∈ Set.Icc c₁ c₂ := ⟨hlo, hhi⟩
  have hq_sq : q ^ 2 / 2 = b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
    dsimp only [q]
    rw [div_pow, mul_pow, sq_abs, mul_pow, Real.sq_sqrt ha.le]; ring
  have hbd := hμ₀ μ a b σ ha hσ hμ_ge hq_mem
  rw [← hq_sq] at hbd
  have hq_le : 2 * imkellerPsi (q ^ 2 / 2) ≤ g x₀ := hx₀_max hq_mem
  have hdiv_neg : hopfLyapunov μ a b σ / μ < 0 := by linarith [(abs_lt.mp hbd).2]
  exact (div_mul_cancel₀ (hopfLyapunov μ a b σ) hμ_pos.ne') ▸ mul_neg_of_neg_of_pos hdiv_neg hμ_pos

/-- Dimensionless supercritical conical instability: given
`Real.sqrt (2 * chemnitzEngelCrit) < c₃` and `c₃ ≤ c₄`, there exists `μ₀ > 0` such that
`0 < hopfLyapunov μ a b σ` for all `μ a b σ : ℝ` satisfying `0 < a`, `0 < σ`,
`μ₀ ≤ μ / (σ * Real.sqrt a)`, and `c₃ ≤ |b| * σ / (μ * Real.sqrt a) ≤ c₄`. -/
theorem exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled {c₃ c₄ : ℝ}
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) (hc₃₄ : c₃ ≤ c₄) :
    ∃ μ₀ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      μ₀ ≤ μ / (σ * Real.sqrt a) →
      c₃ ≤ |b| * σ / (μ * Real.sqrt a) →
      |b| * σ / (μ * Real.sqrt a) ≤ c₄ →
      0 < hopfLyapunov μ a b σ := by
  have hc₃_pos : 0 < c₃ := lt_of_le_of_lt (Real.sqrt_nonneg _) hc₃
  let g : ℝ → ℝ := fun x ↦ 2 * imkellerPsi (x ^ 2 / 2)
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_imkellerPsi.comp ((continuous_pow 2).div_const 2))
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hc₃₄) hg_cont.continuousOn
  have hx₀_gt : Real.sqrt (2 * chemnitzEngelCrit) < x₀ := lt_of_lt_of_le hc₃ hx₀_mem.1
  have hζ₀_gt : chemnitzEngelCrit < x₀ ^ 2 / 2 := by
    have hsq := pow_lt_pow_left₀ hx₀_gt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (mul_pos zero_lt_two chemnitzEngelCrit_pos).le] at hsq
    linarith
  have hg₀_pos : 0 < g x₀ :=
    mul_pos zero_lt_two (imkellerPsi_pos_iff.mpr hζ₀_gt)
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ :=
    exists_mu0_abs_hopfLyapunov_div_mu_sub_two_mul_imkellerPsi_lt isCompact_Icc
      (fun x hx ↦ lt_of_lt_of_le hc₃_pos hx.1) hg₀_pos
  refine ⟨μ₀, hμ₀_pos, fun μ a b σ ha hσ hμ_ge hlo hhi ↦ ?_⟩
  have hden_pos : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  have hμ_pos : 0 < μ :=
    (div_pos_iff_of_pos_right hden_pos).mp (lt_of_lt_of_le hμ₀_pos hμ_ge)
  set q : ℝ := |b| * σ / (μ * Real.sqrt a)
  have hq_mem : q ∈ Set.Icc c₃ c₄ := ⟨hlo, hhi⟩
  have hq_sq : q ^ 2 / 2 = b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a) := by
    dsimp only [q]
    rw [div_pow, mul_pow, sq_abs, mul_pow, Real.sq_sqrt ha.le]; ring
  have hbd := hμ₀ μ a b σ ha hσ hμ_ge hq_mem
  rw [← hq_sq] at hbd
  have hq_ge : g x₀ ≤ 2 * imkellerPsi (q ^ 2 / 2) := hx₀_min hq_mem
  have hdiv_pos : 0 < hopfLyapunov μ a b σ / μ := by linarith [(abs_lt.mp hbd).1]
  exact (div_mul_cancel₀ (hopfLyapunov μ a b σ) hμ_pos.ne') ▸ mul_pos hdiv_pos hμ_pos

/-- Large-`μ` subcritical conical stability for unit nonlinearity and unit noise: given `0 < c₁`,
`c₁ < c₂`, and `c₂ < Real.sqrt (2 * chemnitzEngelCrit)`, there exists `μ₀ > 0` such that
`hopfLyapunov μ 1 b 1 < 0` whenever `μ₀ ≤ μ` and `c₁ ≤ b / μ ≤ c₂`. -/
theorem exists_mu0_hopfLyapunov_neg_of_mem_Icc_div_mu {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < Real.sqrt (2 * chemnitzEngelCrit)) :
    ∃ μ₀ > 0, ∀ μ b : ℝ, μ₀ ≤ μ → c₁ ≤ b / μ → b / μ ≤ c₂ → hopfLyapunov μ 1 b 1 < 0 := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ :=
    exists_mu0_hopfLyapunov_neg_of_mem_Icc_scaled hc₁ hc₁₂.le hc₂
  refine ⟨μ₀, hμ₀_pos, fun μ b hμ_ge hlo hhi ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ_ge
  have hb_pos : 0 < b := (div_pos_iff_of_pos_right hμ_pos).mp (lt_of_lt_of_le hc₁ hlo)
  have hq_eq : |b| * 1 / (μ * Real.sqrt 1) = b / μ := by
    rw [abs_of_pos hb_pos, Real.sqrt_one, mul_one, mul_one]
  exact hμ₀ μ 1 b 1 zero_lt_one zero_lt_one
    (by rwa [Real.sqrt_one, mul_one, div_one])
    (hq_eq.symm ▸ hlo) (hq_eq.symm ▸ hhi)

/-- Large-`μ` supercritical conical instability for unit nonlinearity and unit noise: given
`Real.sqrt (2 * chemnitzEngelCrit) < c₃` and `c₃ < c₄`, there exists `μ₀ > 0` such that
`0 < hopfLyapunov μ 1 b 1` whenever `μ₀ ≤ μ` and `c₃ ≤ b / μ ≤ c₄`. -/
theorem exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu {c₃ c₄ : ℝ}
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) (hc₃₄ : c₃ < c₄) :
    ∃ μ₀ > 0, ∀ μ b : ℝ, μ₀ ≤ μ → c₃ ≤ b / μ → b / μ ≤ c₄ → 0 < hopfLyapunov μ 1 b 1 := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ :=
    exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled hc₃ hc₃₄.le
  refine ⟨μ₀, hμ₀_pos, fun μ b hμ_ge hlo hhi ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ_ge
  have hc₃_pos : 0 < c₃ := lt_of_le_of_lt (Real.sqrt_nonneg _) hc₃
  have hb_pos : 0 < b := (div_pos_iff_of_pos_right hμ_pos).mp (lt_of_lt_of_le hc₃_pos hlo)
  have hq_eq : |b| * 1 / (μ * Real.sqrt 1) = b / μ := by
    rw [abs_of_pos hb_pos, Real.sqrt_one, mul_one, mul_one]
  exact hμ₀ μ 1 b 1 zero_lt_one zero_lt_one
    (by rwa [Real.sqrt_one, mul_one, div_one])
    (hq_eq.symm ▸ hlo) (hq_eq.symm ▸ hhi)

/-- Unconditional shear-induced sign-change witness: for every `0 < a` and `0 < σ`, there exist
`μ > 0` and positive shear parameters `0 < b₁ < b₂` such that `hopfLyapunov μ a b₁ σ < 0` and
`0 < hopfLyapunov μ a b₂ σ`. -/
theorem exists_pos_hopfLyapunov_pos_and_neg {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ μ > 0, ∃ b₁ > 0, ∃ b₂ > b₁,
      hopfLyapunov μ a b₁ σ < 0 ∧ 0 < hopfLyapunov μ a b₂ σ := by
  set s : ℝ := Real.sqrt (2 * chemnitzEngelCrit)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos zero_lt_two chemnitzEngelCrit_pos)
  obtain ⟨μ₁, hμ₁_pos, hμ₁⟩ :=
    exists_mu0_hopfLyapunov_neg_of_mem_Icc_scaled
      (c₁ := s / 3) (c₂ := 2 * s / 3) (by linarith) (by linarith) (by linarith)
  obtain ⟨μ₂, hμ₂_pos, hμ₂⟩ :=
    exists_mu0_hopfLyapunov_pos_of_mem_Icc_scaled
      (c₃ := 2 * s) (c₄ := 3 * s) (by linarith) (by linarith)
  set M : ℝ := max μ₁ μ₂
  have hM_pos : 0 < M := lt_of_lt_of_le hμ₁_pos (le_max_left _ _)
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  set μ : ℝ := M * σ * Real.sqrt a
  have hμ_pos : 0 < μ := by positivity
  set b₁ : ℝ := (s / 2) * M * a
  set b₂ : ℝ := (5 * s / 2) * M * a
  have hb₁_pos : 0 < b₁ := by positivity
  have hb₂_pos : 0 < b₂ := by positivity
  have hb₁₂ : b₁ < b₂ := by dsimp [b₁, b₂]; nlinarith [mul_pos hM_pos ha]
  have hμ_ratio : μ / (σ * Real.sqrt a) = M := by
    dsimp [μ]; field_simp [hσ.ne', hsqrt_pos.ne']
  have hq₁ : |b₁| * σ / (μ * Real.sqrt a) = s / 2 := by
    rw [abs_of_pos hb₁_pos, show b₁ = (s / 2) * M * Real.sqrt a ^ 2 by
      dsimp [b₁]; rw [Real.sq_sqrt ha.le]]
    dsimp [μ]; field_simp [hM_pos.ne', hσ.ne', hsqrt_pos.ne']
  have hq₂ : |b₂| * σ / (μ * Real.sqrt a) = 5 * s / 2 := by
    rw [abs_of_pos hb₂_pos, show b₂ = (5 * s / 2) * M * Real.sqrt a ^ 2 by
      dsimp [b₂]; rw [Real.sq_sqrt ha.le]]
    dsimp [μ]; field_simp [hM_pos.ne', hσ.ne', hsqrt_pos.ne']
  refine ⟨μ, hμ_pos, b₁, hb₁_pos, b₂, hb₁₂, ?_, ?_⟩
  · exact hμ₁ μ a b₁ σ ha hσ (hμ_ratio ▸ le_max_left _ _)
      (hq₁ ▸ by linarith) (hq₁ ▸ by linarith)
  · exact hμ₂ μ a b₂ σ ha hσ (hμ_ratio ▸ le_max_right _ _)
      (hq₂ ▸ by linarith) (hq₂ ▸ by linarith)

/-- Witness that the repeated-endpoint inequality `c₃ ≤ b / μ ≤ c₃` collapses to a single ray and
excludes interior rays `b = ((c₃ + c₄) / 2) * μ` of `[c₃, c₄]` where `0 < hopfLyapunov μ 1 b 1`
holds for all `μ ≥ μ₀`. -/
theorem chemnitzEngel_cor_typo_omits_sector {c₃ c₄ : ℝ}
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) (hc₃₄ : c₃ < c₄) :
    ∃ μ₀ > 0, ∀ μ : ℝ, μ₀ ≤ μ →
      let b := ((c₃ + c₄) / 2) * μ
      c₃ < b / μ ∧ b / μ < c₄ ∧ 0 < hopfLyapunov μ 1 b 1 ∧ ¬(c₃ ≤ b / μ ∧ b / μ ≤ c₃) := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu hc₃ hc₃₄
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le hμ₀_pos hμ
  dsimp only
  have hdiv : ((c₃ + c₄) / 2) * μ / μ = (c₃ + c₄) / 2 := mul_div_cancel_right₀ _ hμ_pos.ne'
  refine ⟨by rw [hdiv]; linarith, by rw [hdiv]; linarith,
    hμ₀ μ (((c₃ + c₄) / 2) * μ) hμ (by rw [hdiv]; linarith) (by rw [hdiv]; linarith), ?_⟩
  rw [hdiv]; intro ⟨_, hle⟩; linarith

end Papers.arxiv_2312_03962

end
