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

public import Papers.arxiv_2312_03962.ChemnitzEngelLimit
public import Papers.arxiv_2312_03962.LargeShear
public import Papers.arxiv_2312_03962.SmallNoiseTheorem

/-!
# Negativity Corollaries, Stochastic Bifurcation Scenario, and Stability Diagrams

This module synthesizes the small-noise (`SmallNoiseTheorem`), upper-bound (`UpperBoundJ`,
`HopfLyapunov`), large-shear (`LargeShear`), and Chemnitz–Engel (`ChemnitzEngelLimit`) asymptotics
into the global stability and bifurcation results of Baxendale (`arXiv:2312.03962`, Sections 3.3,
3.4, and 3.5, including Figures `\ref{fig stab diag}` and `\ref{fig stab diag2}`):

1. **Negativity corollaries (`\ref{cor sigma0}`, `\ref{cor sigma0 2}`)**: establishes uniform
   small-`σ` (`μ > 0`) and large-`μ` (`σ > 0`) negativity, and proves existence of a universal
   small-twist stability threshold `k₀ > 0` such that `hopfLyapunov μ a b σ < 0` across all
   `(μ, a, b, σ) ∈ ℝ × (0, ∞) × ℝ × (0, ∞)` with `|b| / a ≤ k₀`.
2. **Stochastic bifurcation scenario (Section `\ref{sec stocbif}` (i)–(iii))**: establishes
   universal noise-induced destruction of the Hopf bifurcation for `|b| / a ≤ k₀`, two-sided
   `μ ≤ μ₁` / `μ ≥ μ₂` stability, uniform central instability `|μ| ≤ c √a σ` for `|b| / a ≥ k₁`,
   and the combined `- → + → -` sign-change transition.
3. **Stability diagrams and gapless unstable cone (Section `\ref{sec stab diag}`, Figures
   `\ref{fig stab diag}` and `\ref{fig stab diag2}`)**: establishes the `ℝ × [0, ∞)` sign
   reduction, the quadratic asymptote `hopfJhat (μ / √2) ~ μ²` as `μ → -∞`, the gapless
   supercritical Chemnitz–Engel unstable cone `c₃ ≤ b / μ` (`√(2 c_*) < c₃`) obtained by gluing
   `cor CE unif`(ii) with `cor binf unif`(ii), and the unified Figure `\ref{fig stab diag2}` region
   synthesis.

## Main declarations

* `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel`: full sign-unrestricted
  Chemnitz–Engel limit (`Theorem \ref{thm CE}`, including the zero-shear boundary case `b = 0`).
* `Papers.«arxiv-2312.03962».exists_sigma0_hopfLyapunov_neg_of_pos_mu`,
  `Papers.«arxiv-2312.03962».exists_sigma0_hopfLyapunov_neg_of_pos_mu_abs`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_le`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_abs_le` : Corollary `\ref{cor sigma0}`
  (i)–(ii).
* `Papers.«arxiv-2312.03962».exists_k0_hopfLyapunov_neg_of_abs_div_le`,
  `Papers.«arxiv-2312.03962».exists_k0_hopfLyapunov_neg_of_div_le`: Corollary `\ref{cor sigma0 2}`.
* `Papers.«arxiv-2312.03962».exists_mu1_lt_mu2_hopfLyapunov_neg`,
  `Papers.«arxiv-2312.03962».exists_k1_c_hopfLyapunov_pos_of_abs_mu_le`,
  `Papers.«arxiv-2312.03962».hopf_bifurcation_destruction_and_sign_change` : Section
  `\ref{sec stocbif}` (i)–(iii)
  and `- → + → -` sign-change theorem.
* `Papers.«arxiv-2312.03962».hopfLyapunov_pos_iff_scaled` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_iff_scaled` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_div_sqrt_two_div_sq_atBot`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_ge_div_mu`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_ge_scaled`,
  `Papers.«arxiv-2312.03962».stability_diagram_ce_cones_and_strip` : Section `\ref{sec stab diag}`
  , Figure
  `\ref{fig stab diag}` (`stab.pdf`), and Figure `\ref{fig stab diag2}` (`stab-CE.pdf`) stability
  regions and gapless unstable cone.

## Source correspondence

* Section 2.2 (`Theorem \ref{thm CE}`, including `b = 0`) ↔
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_chemnitzEngel`.
* Section 3.3 (`Corollary \ref{cor sigma0}` (i)–(ii) and `Corollary \ref{cor sigma0 2}`) ↔
  `Papers.«arxiv-2312.03962».exists_sigma0_hopfLyapunov_neg_of_pos_mu`,
  `Papers.«arxiv-2312.03962».exists_sigma0_hopfLyapunov_neg_of_pos_mu_abs`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_le`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_neg_of_abs_le`,
  `Papers.«arxiv-2312.03962».exists_k0_hopfLyapunov_neg_of_abs_div_le`,
  `Papers.«arxiv-2312.03962».exists_k0_hopfLyapunov_neg_of_div_le`.
* Section 3.4 (`\label{sec stocbif}` (i)–(iii)) ↔
  `Papers.«arxiv-2312.03962».exists_mu1_lt_mu2_hopfLyapunov_neg`,
  `Papers.«arxiv-2312.03962».exists_k1_c_hopfLyapunov_pos_of_abs_mu_le`,
  `Papers.«arxiv-2312.03962».hopf_bifurcation_destruction_and_sign_change`.
* Section 3.5 (`\label{sec stab diag}`, Figure `\ref{fig stab diag}` (`stab.pdf`), Figure
  `\ref{fig stab diag2}` (`stab-CE.pdf`), line 481) ↔
  `Papers.«arxiv-2312.03962».hopfLyapunov_pos_iff_scaled` ,
  `Papers.«arxiv-2312.03962».hopfLyapunov_neg_iff_scaled` ,
  `Papers.«arxiv-2312.03962».tendsto_hopfJhat_div_sqrt_two_div_sq_atBot`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_ge_div_mu`,
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_ge_scaled`,
  `Papers.«arxiv-2312.03962».stability_diagram_ce_cones_and_strip`.

## Formalization notes

* None beyond the repeated-endpoint typo `c_3 \le b / \mu \le c_3` in Corollary
  `\ref{cor CE unif}`(ii) (`StocHopf_Bax.tex`, line 471; repaired in
  `Papers/arxiv-2312.03962/ChemnitzEngelLimit.lean` and glued to `k₂` in
  `Papers.«arxiv-2312.03962».exists_mu0_hopfLyapunov_pos_of_ge_div_mu`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Small-noise, large-`μ`, and universal small-twist negativity -/

/-- Small-noise negativity for positive `μ`: for fixed `μ > 0`, `a > 0`, `k > 0`,
there exists `σ₀ > 0` such that `hopfLyapunov μ a b σ < 0` for all `0 ≤ b ≤ k` and
`0 < σ ≤ σ₀`. -/
theorem exists_sigma0_hopfLyapunov_neg_of_pos_mu {μ a k : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hk : 0 < k) :
    ∃ σ₀ > 0, ∀ b σ : ℝ, 0 ≤ b → b ≤ k → 0 < σ → σ ≤ σ₀ → hopfLyapunov μ a b σ < 0 := by
  obtain ⟨K, hK_pos, hK⟩ := exists_K_abs_hopfLyapunov_add_le_mul_pow_four hμ ha zero_lt_one hk
  let σ₁ : ℝ := Real.sqrt (a / (4 * μ * K))
  have hσ₁_pos : 0 < σ₁ := Real.sqrt_pos.mpr (by positivity)
  refine ⟨min 1 σ₁, lt_min zero_lt_one hσ₁_pos, fun b σ hb0 hbk hσ hle ↦ ?_⟩
  have hbd := hK b σ hb0 hbk hσ (hle.trans (min_le_left _ _))
  have hσ_le : σ ^ 2 ≤ a / (4 * μ * K) := by
    calc σ ^ 2 ≤ σ₁ ^ 2 := pow_le_pow_left₀ hσ.le (hle.trans (min_le_right _ _)) 2
      _ = a / (4 * μ * K) := Real.sq_sqrt (by positivity)
  have hK_le : K * σ ^ 4 ≤ (a / (4 * μ)) * σ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hσ_le (mul_nonneg hK_pos.le (sq_nonneg σ))
    calc K * σ ^ 4 = K * σ ^ 2 * σ ^ 2 := by ring
      _ ≤ K * σ ^ 2 * (a / (4 * μ * K)) := hm
      _ = (a / (4 * μ)) * σ ^ 2 := by field_simp [hK_pos.ne', hμ.ne']
  have hlead_ge : (a / (2 * μ)) * σ ^ 2 ≤ (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a) := by
    calc (a / (2 * μ)) * σ ^ 2 = a ^ 2 * σ ^ 2 / (2 * μ * a) := by field_simp [ha.ne', hμ.ne']
      _ ≤ (a ^ 2 + b ^ 2) * σ ^ 2 / (2 * μ * a) := by
          gcongr; linarith [sq_nonneg b]
  have hhalf : (a / (2 * μ)) * σ ^ 2 - (a / (4 * μ)) * σ ^ 2 = (a / (4 * μ)) * σ ^ 2 := by ring
  have hlt_neg : hopfLyapunov μ a b σ ≤ -(a / (4 * μ)) * σ ^ 2 := by
    have hupper := (abs_le.mp hbd).2
    linarith
  exact hlt_neg.trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (sq_pos_of_pos hσ))

/-- Reflection-symmetric form of `exists_sigma0_hopfLyapunov_neg_of_pos_mu` for `|b| ≤ k`. -/
theorem exists_sigma0_hopfLyapunov_neg_of_pos_mu_abs {μ a k : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hk : 0 < k) :
    ∃ σ₀ > 0, ∀ b σ : ℝ, |b| ≤ k → 0 < σ → σ ≤ σ₀ → hopfLyapunov μ a b σ < 0 := by
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ := exists_sigma0_hopfLyapunov_neg_of_pos_mu hμ ha hk
  refine ⟨σ₀, hσ₀_pos, fun b σ hb hσ hle ↦ ?_⟩
  rcases le_total 0 b with hb_nn | hb_np
  · exact hσ₀ b σ hb_nn ((abs_of_nonneg hb_nn).symm ▸ hb) hσ hle
  · rw [← hopfLyapunov_neg_b hσ (Or.inl ha)]
    exact hσ₀ (-b) σ (neg_nonneg.mpr hb_np) ((abs_of_nonpos hb_np).symm ▸ hb) hσ hle

/-- Large-`μ` negativity for bounded twist: for fixed `a > 0`, `σ > 0`, `k > 0`,
there exists `μ₀ > 0` such that `hopfLyapunov μ a b σ < 0` whenever `0 ≤ b ≤ k` and `μ₀ ≤ μ`. -/
theorem exists_mu0_hopfLyapunov_neg_of_le {a σ k : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hk : 0 < k) :
    ∃ μ₀ > 0, ∀ μ b : ℝ, 0 ≤ b → b ≤ k → μ₀ ≤ μ → hopfLyapunov μ a b σ < 0 := by
  obtain ⟨σ₀, hσ₀_pos, hσ₀⟩ := exists_sigma0_hopfLyapunov_neg_of_pos_mu zero_lt_one ha hk
  refine ⟨σ / σ₀, div_pos hσ hσ₀_pos, fun μ b hb0 hbk hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := lt_of_lt_of_le (div_pos hσ hσ₀_pos) hμ
  have hσ'_pos : 0 < σ / μ := div_pos hσ hμ_pos
  have hσ'_le : σ / μ ≤ σ₀ := (div_le_iff₀ hμ_pos).mpr
    (by calc σ = (σ / σ₀) * σ₀ := by field_simp [hσ₀_pos.ne']
      _ ≤ μ * σ₀ := mul_le_mul_of_nonneg_right hμ hσ₀_pos.le
      _ = σ₀ * μ := mul_comm _ _)
  have hscale := hopfLyapunov_scale_abs_mu (μ := μ) (a := a) (b := b) (σ := σ)
    hμ_pos.ne' hσ (Or.inl ha)
  rw [abs_of_pos hμ_pos, div_self hμ_pos.ne'] at hscale
  rw [hscale]
  exact mul_neg_of_pos_of_neg hμ_pos (hσ₀ b (σ / μ) hb0 hbk hσ'_pos hσ'_le)

/-- Reflection-symmetric form of `exists_mu0_hopfLyapunov_neg_of_le` for `|b| ≤ k`. -/
theorem exists_mu0_hopfLyapunov_neg_of_abs_le {a σ k : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hk : 0 < k) :
    ∃ μ₀ > 0, ∀ μ b : ℝ, |b| ≤ k → μ₀ ≤ μ → hopfLyapunov μ a b σ < 0 := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := exists_mu0_hopfLyapunov_neg_of_le ha hσ hk
  refine ⟨μ₀, hμ₀_pos, fun μ b hb hμ ↦ ?_⟩
  rcases le_total 0 b with hb_nn | hb_np
  · exact hμ₀ μ b hb_nn ((abs_of_nonneg hb_nn).symm ▸ hb) hμ
  · rw [← hopfLyapunov_neg_b hσ (Or.inl ha)]
    exact hμ₀ μ (-b) (neg_nonneg.mpr hb_np) ((abs_of_nonpos hb_np).symm ▸ hb) hμ

/-- Universal small-twist negativity: there exists an absolute
constant `k₀ > 0` such that `hopfLyapunov μ a b σ < 0` whenever `0 < a`, `0 < σ`, and
`|b| / a ≤ k₀`. -/
theorem exists_k0_hopfLyapunov_neg_of_abs_div_le :
    ∃ k₀ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ → |b| / a ≤ k₀ → hopfLyapunov μ a b σ < 0 := by
  let b₀ : ℝ := 1
  obtain ⟨μ₀, _, hμ₀⟩ := exists_mu0_hopfLyapunov_neg_of_abs_le zero_lt_one zero_lt_one
    (zero_lt_one : 0 < b₀)
  let b₁ : ℝ := hopfJhat (μ₀ / Real.sqrt 2)
  have hb₁_pos : 0 < b₁ := hopfJhat_pos _
  refine ⟨min b₀ b₁, lt_min zero_lt_one hb₁_pos, fun μ a b σ ha hσ hba ↦ ?_⟩
  rw [hopfLyapunov_scale_unit ha hσ]
  have hpref : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  refine mul_neg_of_pos_of_neg hpref ?_
  have hba' : |b / a| ≤ min b₀ b₁ := by rwa [abs_div, abs_of_pos ha]
  set μ' : ℝ := μ / (σ * Real.sqrt a)
  by_cases hμ_le : μ' ≤ μ₀
  · have hJ : |b / a| ≤ 1 * hopfJhat (μ' / Real.sqrt (2 * 1 * 1 ^ 2)) := by
      have hdiv : μ' / Real.sqrt (2 * 1 * 1 ^ 2) ≤ μ₀ / Real.sqrt 2 := by
        rw [show 2 * (1 : ℝ) * 1 ^ 2 = 2 by norm_num]
        exact div_le_div_of_nonneg_right hμ_le (Real.sqrt_nonneg 2)
      calc |b / a| ≤ b₁ := hba'.trans (min_le_right _ _)
        _ ≤ hopfJhat (μ' / Real.sqrt (2 * 1 * 1 ^ 2)) := strictAnti_hopfJhat.antitone hdiv
        _ = 1 * hopfJhat (μ' / Real.sqrt (2 * 1 * 1 ^ 2)) := (one_mul _).symm
    exact hopfLyapunov_neg_of_abs_le_mul_hopfJhat μ' (b / a) zero_lt_one zero_lt_one hJ
  · push Not at hμ_le
    exact hμ₀ μ' (b / a) (hba'.trans (min_le_left _ _)) hμ_le.le

/-- Nonnegative-twist universal negativity: there exists `k₀ > 0` such that
`hopfLyapunov μ a b σ < 0` whenever `0 < a`, `0 < σ`, and `0 ≤ b / a ≤ k₀`. -/
theorem exists_k0_hopfLyapunov_neg_of_div_le :
    ∃ k₀ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ → 0 ≤ b / a → b / a ≤ k₀ →
      hopfLyapunov μ a b σ < 0 := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := exists_k0_hopfLyapunov_neg_of_abs_div_le
  refine ⟨k₀, hk₀_pos, fun μ a b σ ha hσ hb0 hbk ↦ hk₀ μ a b σ ha hσ ?_⟩
  have hb : 0 ≤ b := (div_nonneg_iff.mp hb0).elim (fun h ↦ h.1) (fun h ↦ absurd ha (not_lt.mpr h.2))
  rwa [abs_of_nonneg hb]

/-! ### Part 2: Stochastic bifurcation scenario (Section `\ref{sec stocbif}`) -/

/-- Two-sided extreme-`μ` stability: for any `0 < a`, `0 < σ`,
and `b : ℝ`, there exist `μ₁ < μ₂` such that `hopfLyapunov μ a b σ < 0` for all `μ ≤ μ₁` and
all `μ ≥ μ₂`. -/
theorem exists_mu1_lt_mu2_hopfLyapunov_neg {a b σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ μ₁ μ₂ : ℝ, μ₁ < μ₂ ∧
      (∀ μ : ℝ, μ ≤ μ₁ → hopfLyapunov μ a b σ < 0) ∧
      (∀ μ : ℝ, μ₂ ≤ μ → hopfLyapunov μ a b σ < 0) := by
  have hev : ∀ᶠ z in atBot, |b| / a ≤ hopfJhat z :=
    tendsto_hopfJhat_atBot.eventually (eventually_ge_atTop (|b| / a))
  obtain ⟨z₁, hz₁⟩ := eventually_atBot.mp hev
  let s : ℝ := Real.sqrt (2 * a * σ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  let μ₁ : ℝ := min (-1) (z₁ * s)
  obtain ⟨μ₂_hi, _, hμ₂⟩ := exists_mu0_hopfLyapunov_neg_of_abs_le ha hσ
    (lt_max_of_lt_right zero_lt_one : 0 < max |b| 1)
  let μ₂ : ℝ := max 1 μ₂_hi
  refine ⟨μ₁, μ₂, lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (by norm_num) (le_max_left _ _)),
    fun μ hμ ↦ ?_, fun μ hμ ↦ hμ₂ μ b (le_max_left _ _) ((le_max_right _ _).trans hμ)⟩
  have hz_le : μ / s ≤ z₁ := (div_le_iff₀ hs_pos).mpr (hμ.trans (min_le_right _ _))
  have hJ : |b| ≤ a * hopfJhat (μ / s) := by
    calc |b| = a * (|b| / a) := by field_simp [ha.ne']
      _ ≤ a * hopfJhat (μ / s) := mul_le_mul_of_nonneg_left (hz₁ (μ / s) hz_le) ha.le
  exact hopfLyapunov_neg_of_abs_le_mul_hopfJhat μ b ha hσ hJ

/-- Uniform central-`μ` instability under large shear: there exist absolute
constants `k₁ > 0` and `c > 0` such that `0 < hopfLyapunov μ a b σ` whenever `0 < a`, `0 < σ`,
`|b| / a ≥ k₁`, and `|μ| ≤ c * √a * σ`. -/
theorem exists_k1_c_hopfLyapunov_pos_of_abs_mu_le :
    ∃ k₁ > 0, ∃ c > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      k₁ ≤ |b| / a → |μ| ≤ c * Real.sqrt a * σ → 0 < hopfLyapunov μ a b σ := by
  obtain ⟨k₁, hk₁_pos, k₂, _, k₃, _, hpos⟩ :=
    exists_delrShearBound_hopfLyapunov_pos_of_abs zero_lt_one
  refine ⟨k₁, hk₁_pos, 1, zero_lt_one, fun μ a b σ ha hσ hba hμ ↦ ?_⟩
  have hden_pos : 0 < Real.sqrt a * σ := mul_pos (Real.sqrt_pos.mpr ha) hσ
  have hx_le : |μ / (Real.sqrt a * σ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
    simpa only [one_mul] using hμ
  have hx_Icc := abs_le.mp hx_le
  have hdelr : a * delrShearBound 1 k₁ k₂ k₃ (μ / (Real.sqrt a * σ)) ≤ |b| := by
    rw [delrShearBound_of_mem_Icc hx_Icc.1 hx_Icc.2]
    exact (mul_comm k₁ a) ▸ (le_div_iff₀ ha).mp hba
  exact hpos μ a b σ ha hσ hdelr

/-- Combined stochastic Hopf bifurcation destruction and sign-change theorem:
(i) for `|b| / a ≤ k₀`, `hopfLyapunov μ a b σ < 0` for all `μ ∈ ℝ` (noise destroys the Hopf
bifurcation);
(ii) for `|b| / a ≥ k₁`, as `μ` increases from `-∞` through `0` to `+∞`, `hopfLyapunov μ a b σ`
changes sign from strictly negative (`μ ≤ μ₁`) to strictly positive (`|μ| ≤ c √a σ`) and back to
strictly negative (`μ ≥ μ₂`). -/
theorem hopf_bifurcation_destruction_and_sign_change :
    ∃ k₀ > 0, ∃ k₁ > 0, ∃ c > 0,
      (∀ (μ a b σ : ℝ), 0 < a → 0 < σ → |b| / a ≤ k₀ → hopfLyapunov μ a b σ < 0) ∧
      (∀ (a b σ : ℝ), 0 < a → 0 < σ → k₁ ≤ |b| / a →
        ∃ μ₁ < -(c * Real.sqrt a * σ), ∃ μ₂ > c * Real.sqrt a * σ,
          (∀ μ : ℝ, μ ≤ μ₁ → hopfLyapunov μ a b σ < 0) ∧
          (∀ μ : ℝ, |μ| ≤ c * Real.sqrt a * σ → 0 < hopfLyapunov μ a b σ) ∧
          (∀ μ : ℝ, μ₂ ≤ μ → hopfLyapunov μ a b σ < 0)) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := exists_k0_hopfLyapunov_neg_of_abs_div_le
  obtain ⟨k₁, hk₁_pos, c, hc_pos, hk₁⟩ := exists_k1_c_hopfLyapunov_pos_of_abs_mu_le
  refine ⟨k₀, hk₀_pos, k₁, hk₁_pos, c, hc_pos, hk₀, fun a b σ ha hσ hba ↦ ?_⟩
  obtain ⟨μ₁, μ₂, _, hneg₁, hneg₂⟩ := exists_mu1_lt_mu2_hopfLyapunov_neg (b := b) ha hσ
  let B : ℝ := c * Real.sqrt a * σ
  refine ⟨min μ₁ (-B - 1), lt_of_le_of_lt (min_le_right _ _) (by linarith),
    max μ₂ (B + 1), lt_of_lt_of_le (by linarith) (le_max_right _ _),
    fun μ hμ ↦ hneg₁ μ (hμ.trans (min_le_left _ _)),
    fun μ hμ ↦ hk₁ μ a b σ ha hσ hba hμ,
    fun μ hμ ↦ hneg₂ μ ((le_max_left _ _).trans hμ)⟩

/-! ### Part 3: Stability diagram reductions and gapless unstable cone -/

/-- Exact sign equivalence reducing positivity of `hopfLyapunov μ a b σ` (`0 < a`, `0 < σ`) to
the two-dimensional half-plane parameter `hopfLyapunov (μ / (σ √a)) 1 (|b| / a) 1`. -/
theorem hopfLyapunov_pos_iff_scaled (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    0 < hopfLyapunov μ a b σ ↔
      0 < hopfLyapunov (μ / (σ * Real.sqrt a)) 1 (|b| / a) 1 := by
  have hpos : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  rw [hopfLyapunov_scale_unit ha hσ, mul_pos_iff_of_pos_left hpos]
  rcases le_total 0 b with hb_nn | hb_np
  · rw [abs_of_nonneg hb_nn]
  · rw [abs_of_nonpos hb_np, neg_div, hopfLyapunov_neg_b zero_lt_one (Or.inl zero_lt_one)]

/-- Exact sign equivalence reducing negativity of `hopfLyapunov μ a b σ` (`0 < a`, `0 < σ`) to
the two-dimensional half-plane parameter `hopfLyapunov (μ / (σ √a)) 1 (|b| / a) 1`. -/
theorem hopfLyapunov_neg_iff_scaled (μ : ℝ) {a : ℝ} (b : ℝ) {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    hopfLyapunov μ a b σ < 0 ↔
      hopfLyapunov (μ / (σ * Real.sqrt a)) 1 (|b| / a) 1 < 0 := by
  have hpos : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  rw [hopfLyapunov_scale_unit ha hσ, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hpos, neg_pos]
  rcases le_total 0 b with hb_nn | hb_np
  · rw [abs_of_nonneg hb_nn]
  · rw [abs_of_nonpos hb_np, neg_div, hopfLyapunov_neg_b zero_lt_one (Or.inl zero_lt_one)]

/-- Quadratic asymptote `hopfJhat (μ / √2) ~ μ²` as `μ → -∞` for the lower-left stability
boundary in the stability diagram. -/
theorem tendsto_hopfJhat_div_sqrt_two_div_sq_atBot :
    Tendsto (fun μ : ℝ ↦ hopfJhat (μ / Real.sqrt 2) / μ ^ 2) atBot (𝓝 1) := by
  have hdiv : Tendsto (fun μ : ℝ ↦ μ / Real.sqrt 2) atBot atBot :=
    tendsto_id.atBot_div_const (Real.sqrt_pos.mpr zero_lt_two)
  have hcomp := tendsto_hopfJhat_div_two_mul_sq_atBot.comp hdiv
  refine hcomp.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with μ hμ
  dsimp only [Function.comp_apply]
  have hsq : 2 * (μ / Real.sqrt 2) ^ 2 = μ ^ 2 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    field_simp
  rw [hsq]

/-- Gapless large-`μ` supercritical unstable cone: for any `c₃ > √(2 c_*)`, choosing `c₄` as the
large-shear threshold leaves no gap in the unstable region `c₃ ≤ b / μ`: there exists `μ₀ > 0`
such that `0 < hopfLyapunov μ 1 b 1` whenever `μ₀ ≤ μ` and `c₃ ≤ b / μ`. -/
theorem exists_mu0_hopfLyapunov_pos_of_ge_div_mu {c₃ : ℝ}
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) :
    ∃ μ₀ > 0, ∀ μ b : ℝ, μ₀ ≤ μ → c₃ ≤ b / μ → 0 < hopfLyapunov μ 1 b 1 := by
  obtain ⟨k₂, _, hk₂⟩ := exists_k2_hopfLyapunov_pos_of_pos_mu zero_lt_one zero_lt_one zero_lt_one
  let c₄ : ℝ := max (c₃ + 1) k₂
  obtain ⟨μ₁, hμ₁_pos, hμ₁⟩ := exists_mu0_hopfLyapunov_pos_of_mem_Icc_div_mu hc₃
    (lt_of_lt_of_le (lt_add_one c₃) (le_max_left _ _) : c₃ < c₄)
  refine ⟨max μ₁ 1, lt_max_of_lt_right zero_lt_one, fun μ b hμ hlo ↦ ?_⟩
  have hμ_ge1 : 1 ≤ μ := (le_max_right μ₁ 1).trans hμ
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ_ge1
  by_cases hhi : b / μ ≤ c₄
  · exact hμ₁ μ b ((le_max_left _ _).trans hμ) hlo hhi
  · push Not at hhi
    have hscale := hopfLyapunov_scale_abs_mu (μ := μ) (a := 1) (b := b) (σ := 1)
      hμ_pos.ne' zero_lt_one (Or.inl zero_lt_one)
    rw [abs_of_pos hμ_pos, div_self hμ_pos.ne'] at hscale
    rw [hscale]
    have hσ'_pos : 0 < 1 / μ := one_div_pos.mpr hμ_pos
    have hσ'_le : 1 / μ ≤ 1 := (div_le_one hμ_pos).mpr hμ_ge1
    have hbk₂ : k₂ ≤ b * (1 / μ) := by
      rw [← div_eq_mul_one_div]
      exact (le_max_right (c₃ + 1) k₂).trans hhi.le
    exact mul_pos hμ_pos (hk₂ (1 / μ) b hσ'_pos hσ'_le hbk₂)

/-- Dimensionless scaled gapless large-`μ` supercritical unstable cone: for any `c₃ > √(2 c_*)`,
there exists `μ₀ > 0` such that `0 < hopfLyapunov μ a b σ` whenever `0 < a`, `0 < σ`,
`μ₀ ≤ μ / (σ √a)`, and `c₃ ≤ |b| σ / (μ √a)`. -/
theorem exists_mu0_hopfLyapunov_pos_of_ge_scaled {c₃ : ℝ}
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) :
    ∃ μ₀ > 0, ∀ μ a b σ : ℝ, 0 < a → 0 < σ →
      μ₀ ≤ μ / (σ * Real.sqrt a) → c₃ ≤ |b| * σ / (μ * Real.sqrt a) →
      0 < hopfLyapunov μ a b σ := by
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := exists_mu0_hopfLyapunov_pos_of_ge_div_mu hc₃
  refine ⟨μ₀, hμ₀_pos, fun μ a b σ ha hσ hμ hlo ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hden_pos : 0 < σ * Real.sqrt a := mul_pos hσ hsqrt_pos
  have hμ'_pos : 0 < μ / (σ * Real.sqrt a) := lt_of_lt_of_le hμ₀_pos hμ
  have ha_sq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  have hdiv_eq : (|b| / a) / (μ / (σ * Real.sqrt a)) = |b| * σ / (μ * Real.sqrt a) := by
    calc (|b| / a) / (μ / (σ * Real.sqrt a))
      _ = (|b| * σ * Real.sqrt a) / (μ * a) := by field_simp [ha.ne', hden_pos.ne']
      _ = (|b| * σ * Real.sqrt a) / (μ * (Real.sqrt a * Real.sqrt a)) := by rw [ha_sq]
      _ = |b| * σ / (μ * Real.sqrt a) := by field_simp [hsqrt_pos.ne', hμ'_pos.ne']
  rw [hopfLyapunov_scale_unit ha hσ]
  refine mul_pos hden_pos ?_
  rcases le_total 0 b with hb_nn | hb_np
  · exact hμ₀ (μ / (σ * Real.sqrt a)) (b / a) hμ (by rwa [← abs_of_nonneg hb_nn, hdiv_eq])
  · rw [← hopfLyapunov_neg_b zero_lt_one (Or.inl zero_lt_one), ← neg_div]
    exact hμ₀ (μ / (σ * Real.sqrt a)) (-b / a) hμ
      (by rw [abs_of_nonpos hb_np] at hdiv_eq hlo; rwa [hdiv_eq])

/-- Synthesis of the theoretical stability diagram: for every `0 < c₁ < c₂ < √(2 c_*) < c₃` and
`c > 0`, there exist universal horizontal strip height `k₀ > 0`, DELR thresholds `k₁, k₂, k₃ > 0`,
and cone cutoffs `μ_sub, μ_sup > 0` certifying the stable (`< 0`) and unstable (`> 0`) regions in
`(μ, b)` space with `hopfJhat 0 = √3`. -/
theorem stability_diagram_ce_cones_and_strip {c c₁ c₂ c₃ : ℝ}
    (hc : 0 < c) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < Real.sqrt (2 * chemnitzEngelCrit))
    (hc₃ : Real.sqrt (2 * chemnitzEngelCrit) < c₃) :
    ∃ k₀ > 0, ∃ k₁ > 0, ∃ k₂ > 0, ∃ k₃ > 0, ∃ μ_sub > 0, ∃ μ_sup > 0,
      hopfJhat 0 = Real.sqrt 3 ∧
      (∀ μ b : ℝ, |b| ≤ hopfJhat (μ / Real.sqrt 2) → hopfLyapunov μ 1 b 1 < 0) ∧
      (∀ μ b : ℝ, |b| ≤ k₀ → hopfLyapunov μ 1 b 1 < 0) ∧
      (∀ μ b : ℝ, μ_sub ≤ μ → c₁ ≤ b / μ → b / μ ≤ c₂ → hopfLyapunov μ 1 b 1 < 0) ∧
      (∀ μ b : ℝ, μ_sup ≤ μ → c₃ ≤ b / μ → 0 < hopfLyapunov μ 1 b 1) ∧
      (∀ μ b : ℝ, delrShearBound c k₁ k₂ k₃ μ ≤ |b| → 0 < hopfLyapunov μ 1 b 1) := by
  obtain ⟨k₀, hk₀_pos, hk₀⟩ := exists_k0_hopfLyapunov_neg_of_abs_div_le
  obtain ⟨k₁, hk₁_pos, k₂, hk₂_pos, k₃, hk₃_pos, hdelr⟩ :=
    exists_delrShearBound_hopfLyapunov_pos_of_abs hc
  obtain ⟨μ_sub, hμ_sub_pos, hsub⟩ :=
    exists_mu0_hopfLyapunov_neg_of_mem_Icc_div_mu hc₁ hc₁₂ hc₂
  obtain ⟨μ_sup, hμ_sup_pos, hsup⟩ := exists_mu0_hopfLyapunov_pos_of_ge_div_mu hc₃
  refine ⟨k₀, hk₀_pos, k₁, hk₁_pos, k₂, hk₂_pos, k₃, hk₃_pos, μ_sub, hμ_sub_pos, μ_sup, hμ_sup_pos,
    hopfJhat_zero, fun μ b hb ↦ ?_, fun μ b hb ↦ ?_, hsub, hsup, fun μ b hb ↦ ?_⟩
  · refine hopfLyapunov_neg_of_abs_le_mul_hopfJhat μ b zero_lt_one zero_lt_one ?_
    simpa only [one_mul, mul_one, one_pow, show (2 : ℝ) * 1 * 1 = 2 by norm_num] using hb
  · exact hk₀ μ 1 b 1 zero_lt_one zero_lt_one (by simpa only [div_one] using hb)
  · exact hdelr μ 1 b 1 zero_lt_one zero_lt_one
      (by simpa only [Real.sqrt_one, one_mul, mul_one, div_one] using hb)

/-- Full Chemnitz–Engel limit (`Theorem \ref{thm CE}`, sign-unrestricted and including `b = 0`):
for all `0 < μ`, `0 < a`, `b : ℝ`, and `0 < σ`, `hopfLyapunov μ a (b / ε) (ε * σ)` converges to
`2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a))` as `ε → 0⁺`. -/
theorem tendsto_hopfLyapunov_chemnitzEngel {μ a : ℝ} (b : ℝ) {σ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ ↦ hopfLyapunov μ a (b / ε) (ε * σ)) (𝓝[>] 0)
      (𝓝 (2 * μ * imkellerPsi (b ^ 2 * σ ^ 2 / (2 * μ ^ 2 * a)))) := by
  by_cases hb : b = 0
  · subst hb
    have h0 : Tendsto (fun ε : ℝ ↦ ε * σ) (𝓝 0) (𝓝 (0 * σ)) :=
      (continuous_id'.mul continuous_const).tendsto 0
    rw [zero_mul] at h0
    have hmul : Tendsto (fun ε : ℝ ↦ ε * σ) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using mul_pos hε hσ)
    simpa only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      imkellerPsi_zero, mul_zero, Function.comp_def] using
      (tendsto_hopfLyapunov_zero_b_nhdsGT_zero hμ ha).comp hmul
  · exact tendsto_hopfLyapunov_chemnitzEngel_of_ne_zero hμ ha hb hσ

end Papers.arxiv_2312_03962

end
