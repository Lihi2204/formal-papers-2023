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
public import Papers.arxiv_2312_03962.ShearSecondAdjoint

import Papers.arxiv_2312_03962.RadialConcentration

/-!
# Large-Shear Asymptotics, Uniform Positivity, and Confirmation of DELR Conjecture D

This module proves the large-shear (`b → ∞`) asymptotic and uniform positivity theorems for the
top Lyapunov exponent `Papers.«arxiv-2312.03962».hopfLyapunov` of the stochastic Hopf bifurcation
normal form
studied by Baxendale (`arXiv:2312.03962`, Sections 3.2, 3.3, 6.3, and 7):

1. **Uniform large-shear asymptotic and positivity (`\ref{thm binf unif}`, `\eqref{binf unif}`)**:
   `Papers.«arxiv-2312.03962».exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt` and
   `Papers.«arxiv-2312.03962».exists_k_hopfLyapunov_pos_of_bdd`.
2. **Pointwise large-shear asymptotic (`\ref{thm binf}`, `\eqref{binf asymp}`)**:
   `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_rpow_two_thirds_atTop`,
   `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_asymptotic_atTop`,
   `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos_of_le` , and
   `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos` .
3. **Uniform positivity in three parameter regimes (`\ref{cor binf unif}`)**:
   `Papers.«arxiv-2312.03962».exists_k1_hopfLyapunov_pos_of_abs_mu_le` (`|μ| ≤ μ₀`),
   `Papers.«arxiv-2312.03962».exists_k2_hopfLyapunov_pos_of_pos_mu` (`μ > 0, 0 < σ ≤ σ₀`), and
   `Papers.«arxiv-2312.03962».exists_k3_hopfLyapunov_pos_of_neg_mu` (`μ < 0, 0 < σ ≤ σ₀`).
4. **Confirmation of DELR Conjecture D (`\ref{cor binf unif2}`) and `μ = 0` remark**:
   `Papers.«arxiv-2312.03962».delrShearBound` ,
   `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos` ,
   `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos_of_abs`, and
   `Papers.«arxiv-2312.03962».hopfLyapunov_zero_mu_scale_and_sign`.

## Main declarations

* `Papers.«arxiv-2312.03962».exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt`,
  `Papers.«arxiv-2312.03962».exists_k_hopfLyapunov_pos_of_bdd`: Theorem `\ref{thm binf unif}`.
* `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_rpow_two_thirds_atTop`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_asymptotic_atTop`,
  `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos_of_le`,
  `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos` : Theorem `\ref{thm binf}` and
  `\eqref{binf asymp}` .
* `Papers.«arxiv-2312.03962».exists_k1_hopfLyapunov_pos_of_abs_mu_le`,
  `Papers.«arxiv-2312.03962».exists_k2_hopfLyapunov_pos_of_pos_mu`,
  `Papers.«arxiv-2312.03962».exists_k3_hopfLyapunov_pos_of_neg_mu` : Corollary
  `\ref{cor binf unif}` (i)–(iii).
* `Papers.«arxiv-2312.03962».delrShearBound` ,
  `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos` ,
  `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos_of_abs` : Corollary
  `\ref{cor binf unif2}` .
* `Papers.«arxiv-2312.03962».hopfLyapunov_zero_mu_scale_and_sign` : Section 3.3 `μ = 0` scaling and
  sign remark.

## Source correspondence

* Section 3.2 & Section 7 (`Theorem \ref{thm binf unif}`, `\eqref{binf unif}`) ↔
  `Papers.«arxiv-2312.03962».exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt`,
  `Papers.«arxiv-2312.03962».exists_k_hopfLyapunov_pos_of_bdd`.
* Section 3.2 & Section 6.3 (`Theorem \ref{thm binf}`, `\eqref{binf asymp}`) ↔
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_rpow_two_thirds_atTop`,
  `Papers.«arxiv-2312.03962».tendsto_hopfLyapunov_div_asymptotic_atTop`,
  `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos_of_le` ,
  `Papers.«arxiv-2312.03962».exists_b0_hopfLyapunov_pos` .
* Section 3.2 & Section 7 (`Corollary \ref{cor binf unif}` (i)–(iii)) ↔
  `Papers.«arxiv-2312.03962».exists_k1_hopfLyapunov_pos_of_abs_mu_le`,
  `Papers.«arxiv-2312.03962».exists_k2_hopfLyapunov_pos_of_pos_mu`,
  `Papers.«arxiv-2312.03962».exists_k3_hopfLyapunov_pos_of_neg_mu`.
* Section 3.2 (`Corollary \ref{cor binf unif2}`) ↔
  `Papers.«arxiv-2312.03962».delrShearBound` ,
  `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos` ,
  `Papers.«arxiv-2312.03962».exists_delrShearBound_hopfLyapunov_pos_of_abs`.
* Section 3.3 (Remark following Theorem `\ref{thm sigma0}` for `μ = 0`) ↔
  `Papers.«arxiv-2312.03962».hopfLyapunov_zero_mu_scale_and_sign`.

## Formalization notes

* None in the theorem statements covered here. In the informal proof of Corollary
  `\ref{cor binf unif}`(iii) (`StocHopf_Bax.tex`, line 1107), `0 < σ ≤ σ₀²` is written twice
  where `0 < σ ≤ σ₀` is intended (see also `Papers/arxiv-2312.03962/RadialConcentration.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Uniform large-shear asymptotic and positivity -/

/-- Uniform large-shear asymptotic for `hopfLyapunov`: on any bounded parameter set
`P ⊆ ℝ × (0, ∞) × (0, ∞)` on which `∫ r² dν_{(μ, a, σ)}` and `∫ r^{-2/3} dν_{(μ, a, σ)}` are
bounded above, `hopfLyapunov μ a b σ / (2 b σ)^{2/3}` converges uniformly to
`airyGamma0 * ∫ r^{2/3} dν_{(μ, a, σ)}` as `b * σ → ∞`. -/
theorem exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt
    {P : Set (ℝ × ℝ × ℝ)} (hP_bdd : Bornology.IsBounded P)
    (hP_pos : ∀ p ∈ P, 0 < p.2.1 ∧ 0 < p.2.2)
    (hBdd_sq : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P))
    (hBdd_neg : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k > 0, ∀ (μ a σ : ℝ), (μ, a, σ) ∈ P → ∀ b : ℝ, k ≤ b * σ →
      |hopfLyapunov μ a b σ / (2 * b * σ) ^ ((2 : ℝ) / 3) -
        airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)| < ε := by
  by_cases hP_ne : P.Nonempty
  · obtain ⟨M₀, hM₀⟩ := hP_bdd.exists_norm_le
    obtain ⟨C₀_sq, hC₀_sq⟩ := hBdd_sq
    obtain ⟨C₀_neg, hC₀_neg⟩ := hBdd_neg
    let M_P : ℝ := max 0 M₀
    let C_sq : ℝ := max 0 C₀_sq
    let C_neg : ℝ := max 0 C₀_neg
    obtain ⟨k, hk_pos, hk_bd⟩ := exists_k_abs_integral_hopfQ_div_sub_airyGamma0_lt
      (show 0 ≤ M_P by positivity) (show 0 ≤ C_sq by positivity) (show 0 ≤ C_neg by positivity) hε
    refine ⟨k, hk_pos, fun μ a σ hp b hk_bs ↦ ?_⟩
    obtain ⟨ha, hσ⟩ := hP_pos (μ, a, σ) hp
    have hnorm := (hM₀ (μ, a, σ) hp).trans (le_max_right 0 M₀)
    have hμ_le : |μ| ≤ M_P := (le_max_left ‖μ‖ ‖(a, σ)‖).trans hnorm
    have ha_le : a ≤ M_P :=
      (le_abs_self a).trans ((le_max_left ‖a‖ ‖σ‖).trans ((le_max_right ‖μ‖ ‖(a, σ)‖).trans hnorm))
    have hσ_le : σ ≤ M_P :=
      (le_abs_self σ).trans ((le_max_right ‖a‖ ‖σ‖).trans
        ((le_max_right ‖μ‖ ‖(a, σ)‖).trans hnorm))
    have hCsq : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤ C_sq :=
      (hC₀_sq ⟨(μ, a, σ), hp, rfl⟩).trans (le_max_right 0 C₀_sq)
    have hCneg : (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤ C_neg :=
      (hC₀_neg ⟨(μ, a, σ), hp, rfl⟩).trans (le_max_right 0 C₀_neg)
    rw [hopfLyapunov_def]
    exact hk_bd μ a b σ hμ_le ha ha_le hσ hσ_le hk_bs hCsq hCneg
      (isHopfInvariantProbMeasure_hopfInvariantMeasure hσ (Or.inl ha))
      (map_fst_hopfInvariantMeasure hσ (Or.inl ha))
  · refine ⟨1, zero_lt_one, fun μ a σ hp _ _ ↦ (hP_ne ⟨(μ, a, σ), hp⟩).elim⟩

/-- Uniform large-shear positivity for `hopfLyapunov`: if in addition to the hypotheses
of `exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt`, `∫ r^{2/3} dν_{(μ, a, σ)}` is bounded below
by a positive constant on `P`, then `0 < hopfLyapunov μ a b σ` uniformly for `(μ, a, σ) ∈ P` and
sufficiently large `b * σ`. -/
theorem exists_k_hopfLyapunov_pos_of_bdd
    {P : Set (ℝ × ℝ × ℝ)} (hP_bdd : Bornology.IsBounded P)
    (hP_pos : ∀ p ∈ P, 0 < p.2.1 ∧ 0 < p.2.2)
    (hBdd_sq : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P))
    (hBdd_neg : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P))
    (h_pos : ∃ c > 0, ∀ p ∈ P,
      c ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) :
    ∃ k > 0, ∀ (μ a σ : ℝ), (μ, a, σ) ∈ P → ∀ b : ℝ, k ≤ b * σ →
      0 < hopfLyapunov μ a b σ := by
  obtain ⟨c, hc_pos, hc⟩ := h_pos
  have hε_pos : 0 < airyGamma0 * c := mul_pos airyGamma0_pos hc_pos
  obtain ⟨k, hk_pos, hk_bd⟩ := exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt
    hP_bdd hP_pos hBdd_sq hBdd_neg hε_pos
  refine ⟨k, hk_pos, fun μ a σ hp b hk_bs ↦ ?_⟩
  obtain ⟨_, hσ⟩ := hP_pos (μ, a, σ) hp
  have hbs_pos : 0 < 2 * b * σ := by linarith
  have hpow_pos : 0 < (2 * b * σ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hbs_pos _
  have herr := hk_bd μ a σ hp b hk_bs
  have hlo_int : airyGamma0 * c ≤
      airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
    mul_le_mul_of_nonneg_left (hc (μ, a, σ) hp) airyGamma0_pos.le
  have hdiv_pos : 0 < hopfLyapunov μ a b σ / (2 * b * σ) ^ ((2 : ℝ) / 3) := by
    linarith [(abs_lt.mp herr).1]
  exact (div_pos_iff_of_pos_right hpow_pos).mp hdiv_pos

/-! ### Part 2: Pointwise large-shear asymptotic and positivity -/

/-- Pointwise large-shear asymptotic for `hopfLyapunov`: for fixed `μ : ℝ`, `0 < a`, and
`0 < σ`, `hopfLyapunov μ a b σ / (2 b σ)^{2/3} → airyGamma0 * ∫ r^{2/3} dν_{(μ, a, σ)}` as
`b → ∞`. -/
theorem tendsto_hopfLyapunov_div_rpow_two_thirds_atTop (μ : ℝ) {a σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (fun b : ℝ ↦ hopfLyapunov μ a b σ / (2 * b * σ) ^ ((2 : ℝ) / 3)) atTop
      (𝓝 (airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, _, hk⟩ := exists_k_abs_hopfLyapunov_div_sub_airyGamma0_lt (P := {(μ, a, σ)})
    Bornology.isBounded_singleton (fun p hp ↦ by rcases hp with rfl; exact ⟨ha, hσ⟩)
    (by rw [Set.image_singleton]; exact bddAbove_singleton)
    (by rw [Set.image_singleton]; exact bddAbove_singleton) hε
  refine ⟨k / σ, fun b hb ↦ ?_⟩
  rw [Real.dist_eq]
  exact hk μ a σ rfl b ((div_le_iff₀ hσ).mp hb)

/-- Ratio form of the pointwise large-shear asymptotic:
`hopfLyapunov μ a b σ / ((2 b σ)^{2/3} * airyGamma0 * ∫ r^{2/3} dν_{(μ, a, σ)}) → 1` as
`b → ∞`. -/
theorem tendsto_hopfLyapunov_div_asymptotic_atTop (μ : ℝ) {a σ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) :
    Tendsto (fun b : ℝ ↦ hopfLyapunov μ a b σ /
        ((2 * b * σ) ^ ((2 : ℝ) / 3) * airyGamma0 *
          ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)))
      atTop (𝓝 1) := by
  let L : ℝ := airyGamma0 * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)
  have hI_pos : 0 < ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
    integral_rpow_radialMeasure_pos μ ha hσ (by norm_num)
  have hL_pos : 0 < L := mul_pos airyGamma0_pos hI_pos
  have hdiv := (tendsto_hopfLyapunov_div_rpow_two_thirds_atTop μ ha hσ).div_const L
  rw [div_self hL_pos.ne'] at hdiv
  refine hdiv.congr fun b ↦ ?_
  dsimp only [L]
  rw [div_div, mul_assoc, mul_assoc]

/-- Positivity of `hopfLyapunov` for all sufficiently large `b ≥ b₀`. -/
theorem exists_b0_hopfLyapunov_pos_of_le (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ b₀ > 0, ∀ b : ℝ, b₀ ≤ b → 0 < hopfLyapunov μ a b σ := by
  have hI_pos : 0 < ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) :=
    integral_rpow_radialMeasure_pos μ ha hσ (by norm_num)
  obtain ⟨k, hk_pos, hk⟩ := exists_k_hopfLyapunov_pos_of_bdd (P := {(μ, a, σ)})
    Bornology.isBounded_singleton (fun p hp ↦ by rcases hp with rfl; exact ⟨ha, hσ⟩)
    (by rw [Set.image_singleton]; exact bddAbove_singleton)
    (by rw [Set.image_singleton]; exact bddAbove_singleton)
    ⟨_, hI_pos, fun p hp ↦ by rcases hp with rfl; exact le_rfl⟩
  exact ⟨k / σ, div_pos hk_pos hσ, fun b hb ↦ hk μ a σ rfl b ((div_le_iff₀ hσ).mp hb)⟩

/-- Positivity of `hopfLyapunov` for all sufficiently large shear `|b| ≥ b₀`. -/
theorem exists_b0_hopfLyapunov_pos (μ : ℝ) {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∃ b₀ > 0, ∀ b : ℝ, b₀ ≤ |b| → 0 < hopfLyapunov μ a b σ := by
  obtain ⟨b₀, hb₀_pos, hb₀⟩ := exists_b0_hopfLyapunov_pos_of_le μ ha hσ
  refine ⟨b₀, hb₀_pos, fun b hb ↦ ?_⟩
  rcases le_total 0 b with hb_nn | hb_np
  · exact hb₀ b ((abs_of_nonneg hb_nn).symm ▸ hb)
  · rw [← hopfLyapunov_neg_b hσ (Or.inl ha)]
    exact hb₀ (-b) ((abs_of_nonpos hb_np).symm ▸ hb)

/-! ### Part 3: Uniform positivity across bounded `μ`, small `σ` with `μ > 0`, and `μ < 0` -/

/-- Uniform large-shear positivity for `|μ| ≤ μ₀` with fixed `a > 0` and `σ > 0` (`μ₀ > 0`). -/
theorem exists_k1_hopfLyapunov_pos_of_abs_mu_le {a σ μ₀ : ℝ}
    (ha : 0 < a) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    ∃ k₁ > 0, ∀ μ b : ℝ, -μ₀ ≤ μ → μ ≤ μ₀ → k₁ ≤ b → 0 < hopfLyapunov μ a b σ := by
  let P : Set (ℝ × ℝ × ℝ) := {p | -μ₀ ≤ p.1 ∧ p.1 ≤ μ₀ ∧ p.2.1 = a ∧ p.2.2 = σ}
  have hP_bdd : Bornology.IsBounded P := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max μ₀ (max a σ), fun p ⟨h1, h2, ha_eq, hσ_eq⟩ ↦ ?_⟩
    have hμ_abs : ‖p.1‖ ≤ μ₀ := by rw [Real.norm_eq_abs, abs_le]; exact ⟨h1, h2⟩
    have ha_norm : ‖p.2.1‖ ≤ max a σ := by
      rw [ha_eq, Real.norm_of_nonneg ha.le]; exact le_max_left a σ
    have hσ_norm : ‖p.2.2‖ ≤ max a σ := by
      rw [hσ_eq, Real.norm_of_nonneg hσ.le]; exact le_max_right a σ
    exact max_le (hμ_abs.trans (le_max_left _ _))
      ((max_le ha_norm hσ_norm).trans (le_max_right _ _))
  have hP_pos : ∀ p ∈ P, 0 < p.2.1 ∧ 0 < p.2.2 := fun _ ⟨_, _, ha_eq, hσ_eq⟩ ↦
    ⟨ha_eq ▸ ha, hσ_eq ▸ hσ⟩
  have hBdd_sq : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ₀ a σ), ?_⟩
    rintro _ ⟨⟨μ, a', σ'⟩, ⟨_, hμ_le, rfl, rfl⟩, rfl⟩
    have hmono := integral_rpow_radialMeasure_mono_mu hμ_le ha hσ (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [Real.rpow_two] using hmono
  have hBdd_neg : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure (-μ₀) a σ), ?_⟩
    rintro _ ⟨⟨μ, a', σ'⟩, ⟨hμ_ge, _, rfl, rfl⟩, rfl⟩
    exact integral_rpow_radialMeasure_anti_mu hμ_ge ha hσ (by norm_num) (by norm_num)
  have h_pos : ∃ c > 0, ∀ p ∈ P,
      c ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure (-μ₀) a σ),
      integral_rpow_radialMeasure_pos (-μ₀) ha hσ (by norm_num), ?_⟩
    rintro ⟨μ, a', σ'⟩ ⟨hμ_ge, _, rfl, rfl⟩
    exact integral_rpow_radialMeasure_mono_mu hμ_ge ha hσ (by norm_num : (0 : ℝ) ≤ 2 / 3)
  obtain ⟨k, hk_pos, hk⟩ := exists_k_hopfLyapunov_pos_of_bdd hP_bdd hP_pos hBdd_sq hBdd_neg h_pos
  exact ⟨max (k / σ) μ₀, lt_max_of_lt_right hμ₀, fun μ b h1 h2 hb ↦
    hk μ a σ ⟨h1, h2, rfl, rfl⟩ b ((div_le_iff₀ hσ).mp ((le_max_left _ _).trans hb))⟩

/-- Uniform large-shear positivity for `μ > 0`, `a > 0`, and `0 < σ ≤ σ₀` (`σ₀ > 0`) under
`b * σ ≥ k₂`. -/
theorem exists_k2_hopfLyapunov_pos_of_pos_mu {μ a σ₀ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hσ₀ : 0 < σ₀) :
    ∃ k₂ > 0, ∀ σ b : ℝ, 0 < σ → σ ≤ σ₀ → k₂ ≤ b * σ → 0 < hopfLyapunov μ a b σ := by
  let P : Set (ℝ × ℝ × ℝ) := {p | p.1 = μ ∧ p.2.1 = a ∧ 0 < p.2.2 ∧ p.2.2 ≤ σ₀}
  have hP_bdd : Bornology.IsBounded P := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max μ (max a σ₀), fun p ⟨hμ_eq, ha_eq, hσ_pos, hσ_le⟩ ↦ ?_⟩
    have hμ_norm : ‖p.1‖ ≤ max μ (max a σ₀) := by
      rw [hμ_eq, Real.norm_of_nonneg hμ.le]; exact le_max_left _ _
    have ha_norm : ‖p.2.1‖ ≤ max a σ₀ := by
      rw [ha_eq, Real.norm_of_nonneg ha.le]; exact le_max_left a σ₀
    have hσ_norm : ‖p.2.2‖ ≤ max a σ₀ := by
      rw [Real.norm_of_nonneg hσ_pos.le]; exact hσ_le.trans (le_max_right a σ₀)
    exact max_le hμ_norm ((max_le ha_norm hσ_norm).trans (le_max_right _ _))
  have hP_pos : ∀ p ∈ P, 0 < p.2.1 ∧ 0 < p.2.2 := fun _ ⟨_, ha_eq, hσ_pos, _⟩ ↦
    ⟨ha_eq ▸ ha, hσ_pos⟩
  have hBdd_sq : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    refine ⟨μ / a + Real.sqrt (2 * σ₀ ^ 2 / (Real.pi * a)), ?_⟩
    rintro _ ⟨⟨μ', a', σ⟩, ⟨rfl, rfl, hσ_pos, hσ_le⟩, rfl⟩
    exact integral_sq_radialMeasure_le hμ.le ha hσ_pos hσ_le
  have hBdd_neg : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    obtain ⟨C, _, hC⟩ := exists_integral_rpow_neg_two_thirds_radialMeasure_le hμ ha
    refine ⟨C, ?_⟩
    rintro _ ⟨⟨μ', a', σ⟩, ⟨rfl, rfl, hσ_pos, _⟩, rfl⟩
    exact hC σ hσ_pos
  have h_pos : ∃ c > 0, ∀ p ∈ P,
      c ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2) := by
    refine ⟨(1 / 2 : ℝ) * (μ / a) ^ ((1 : ℝ) / 3), by positivity, ?_⟩
    rintro ⟨μ', a', σ⟩ ⟨rfl, rfl, hσ_pos, _⟩
    exact integral_rpow_two_thirds_radialMeasure_ge hμ.le ha hσ_pos
  obtain ⟨k₂, hk₂_pos, hk₂⟩ := exists_k_hopfLyapunov_pos_of_bdd hP_bdd hP_pos hBdd_sq hBdd_neg h_pos
  exact ⟨max k₂ σ₀, lt_max_of_lt_right hσ₀, fun σ b hσ hσσ₀ hb ↦
    hk₂ μ a σ ⟨rfl, rfl, hσ, hσσ₀⟩ b ((le_max_left _ _).trans hb)⟩

/-- Uniform large-shear positivity for `μ < 0`, `a > 0`, and `0 < σ ≤ σ₀` (`σ₀ > 0`) under
`b * σ² ≥ k₃`. -/
theorem exists_k3_hopfLyapunov_pos_of_neg_mu {μ a σ₀ : ℝ}
    (hμ : μ < 0) (ha : 0 < a) (hσ₀ : 0 < σ₀) :
    ∃ k₃ > 0, ∀ σ b : ℝ, 0 < σ → σ ≤ σ₀ → k₃ ≤ b * σ ^ 2 → 0 < hopfLyapunov μ a b σ := by
  let P : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 = μ ∧ (∃ σ : ℝ, 0 < σ ∧ σ ≤ σ₀ ∧ p.2.1 = a * σ ^ 2) ∧ p.2.2 = 1}
  have hP_bdd : Bornology.IsBounded P := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max |μ| (max (a * σ₀ ^ 2) 1), fun p ⟨hμ_eq, ⟨σ, hσ_pos, hσ_le, ha_eq⟩, h1_eq⟩ ↦ ?_⟩
    have hμ_norm : ‖p.1‖ ≤ max |μ| (max (a * σ₀ ^ 2) 1) := by
      rw [hμ_eq, Real.norm_eq_abs]; exact le_max_left _ _
    have ha_norm : ‖p.2.1‖ ≤ max (a * σ₀ ^ 2) 1 := by
      rw [ha_eq, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_pos.le hσ_le 2) ha.le).trans
        (le_max_left _ _)
    have h1_norm : ‖p.2.2‖ ≤ max (a * σ₀ ^ 2) 1 := by
      rw [h1_eq, norm_one]; exact le_max_right _ _
    exact max_le hμ_norm ((max_le ha_norm h1_norm).trans (le_max_right _ _))
  have hP_pos : ∀ p ∈ P, 0 < p.2.1 ∧ 0 < p.2.2 := fun _ ⟨_, ⟨σ, hσ_pos, _, ha_eq⟩, h1_eq⟩ ↦
    ⟨ha_eq ▸ by positivity, h1_eq ▸ zero_lt_one⟩
  have hBdd_sq : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ 0 1), ?_⟩
    rintro _ ⟨⟨μ', a', σ'⟩, ⟨hμ_eq, ⟨σ, hσ_pos, _, ha_eq⟩, h1_eq⟩, rfl⟩
    dsimp only at hμ_eq ha_eq h1_eq
    rw [hμ_eq, ha_eq, h1_eq]
    have hanti := integral_rpow_radialMeasure_anti_a (μ := μ) (a₁ := 0) (a₂ := a * σ ^ 2)
      (σ := 1) (γ := 2) (by positivity) zero_lt_one (Or.inr ⟨rfl, hμ⟩) (Or.inl (by positivity))
      (by norm_num)
    simpa only [Real.rpow_two] using hanti
  have hBdd_neg : BddAbove ((fun p : ℝ × ℝ × ℝ ↦
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2)) '' P) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ (a * σ₀ ^ 2) 1), ?_⟩
    rintro _ ⟨⟨μ', a', σ'⟩, ⟨hμ_eq, ⟨σ, hσ_pos, hσ_le, ha_eq⟩, h1_eq⟩, rfl⟩
    dsimp only at hμ_eq ha_eq h1_eq
    rw [hμ_eq, ha_eq, h1_eq]
    have ha_le : a * σ ^ 2 ≤ a * σ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_pos.le hσ_le 2) ha.le
    exact integral_rpow_radialMeasure_mono_a ha_le zero_lt_one (Or.inl (by positivity))
      (Or.inl (by positivity)) (by norm_num) (by norm_num)
  have h_pos : ∃ c > 0, ∀ p ∈ P,
      c ≤ ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure p.1 p.2.1 p.2.2) := by
    refine ⟨∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ (a * σ₀ ^ 2) 1),
      integral_rpow_radialMeasure_pos μ (mul_pos ha (sq_pos_of_pos hσ₀)) zero_lt_one (by norm_num),
      ?_⟩
    rintro ⟨μ', a', σ'⟩ ⟨hμ_eq, ⟨σ, hσ_pos, hσ_le, ha_eq⟩, h1_eq⟩
    dsimp only at hμ_eq ha_eq h1_eq
    rw [hμ_eq, ha_eq, h1_eq]
    have ha_le : a * σ ^ 2 ≤ a * σ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ_pos.le hσ_le 2) ha.le
    exact integral_rpow_radialMeasure_anti_a ha_le zero_lt_one (Or.inl (by positivity))
      (Or.inl (by positivity)) (by norm_num)
  obtain ⟨k₃, hk₃_pos, hk₃⟩ :=
    exists_k_hopfLyapunov_pos_of_bdd hP_bdd hP_pos hBdd_sq hBdd_neg h_pos
  refine ⟨k₃, hk₃_pos, fun σ b hσ hσσ₀ hb ↦ ?_⟩
  have hpos_scaled := hk₃ μ (a * σ ^ 2) 1 ⟨rfl, ⟨σ, hσ, hσσ₀, rfl⟩, rfl⟩ (b * σ ^ 2)
    (by linarith)
  have hscale := hopfLyapunov_scale (μ := μ) (a := a) (b := b) (σ := σ) (A := 1) (B := 1 / σ)
    hσ (Or.inl ha) zero_lt_one (one_div_pos.mpr hσ)
  have ha_eq : 1 * a / (1 / σ) ^ 2 = a * σ ^ 2 := by field_simp [hσ.ne']
  have hb_eq : 1 * b / (1 / σ) ^ 2 = b * σ ^ 2 := by field_simp [hσ.ne']
  have hσ_eq : Real.sqrt 1 * (1 / σ) * σ = 1 := by
    rw [Real.sqrt_one, one_mul, one_div_mul_cancel hσ.ne']
  rw [one_mul, ha_eq, hb_eq, hσ_eq, one_mul] at hscale
  rw [← hscale]
  exact hpos_scaled

/-! ### Part 4: Confirmation of DELR Conjecture D and `μ = 0` remark -/

/-- Piecewise dimensionless shear lower-bound curve
`C(x) = k₃ x²` (`x < -c`), `k₁` (`-c ≤ x ≤ c`), `k₂ x` (`x > c`) from DELR Conjecture D. -/
def delrShearBound (c k₁ k₂ k₃ x : ℝ) : ℝ :=
  if x < -c then k₃ * x ^ 2 else if x ≤ c then k₁ else k₂ * x

/-- Definitional expansion of `delrShearBound`. -/
theorem delrShearBound_def (c k₁ k₂ k₃ x : ℝ) :
    delrShearBound c k₁ k₂ k₃ x =
      if x < -c then k₃ * x ^ 2 else if x ≤ c then k₁ else k₂ * x := rfl

/-- Evaluation of `delrShearBound` in the left quadratic region `x < -c`. -/
@[simp, grind =]
theorem delrShearBound_of_lt {c k₁ k₂ k₃ x : ℝ} (hx : x < -c) :
    delrShearBound c k₁ k₂ k₃ x = k₃ * x ^ 2 := by
  rw [delrShearBound_def, ite_eq_left_iff]
  exact fun h ↦ absurd hx h

/-- Evaluation of `delrShearBound` in the central plateau `-c ≤ x ≤ c`. -/
@[simp, grind =]
theorem delrShearBound_of_mem_Icc {c k₁ k₂ k₃ x : ℝ} (hlo : -c ≤ x) (hhi : x ≤ c) :
    delrShearBound c k₁ k₂ k₃ x = k₁ := by
  rw [delrShearBound_def]
  have h1 : ¬ x < -c := not_lt.mpr hlo
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff]
  exact fun h ↦ absurd hhi h

/-- Evaluation of `delrShearBound` in the right linear region `c < x` (for `0 ≤ c`). -/
@[simp, grind =]
theorem delrShearBound_of_gt {c k₁ k₂ k₃ x : ℝ} (hc : 0 ≤ c) (hx : c < x) :
    delrShearBound c k₁ k₂ k₃ x = k₂ * x := by
  rw [delrShearBound_def]
  have h1 : ¬ x < -c := not_lt.mpr (by linarith)
  have h2 : ¬ x ≤ c := not_le.mpr hx
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- Evaluation of `delrShearBound` at `x = 0` for `0 ≤ c`. -/
@[grind =]
theorem delrShearBound_zero {c k₁ k₂ k₃ : ℝ} (hc : 0 ≤ c) :
    delrShearBound c k₁ k₂ k₃ 0 = k₁ :=
  delrShearBound_of_mem_Icc (neg_nonpos.mpr hc) hc

/-- Strict positivity of `delrShearBound` when `0 < c` and `0 < k₁, k₂, k₃`. -/
theorem delrShearBound_pos {c k₁ k₂ k₃ : ℝ} (hc : 0 < c) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) (x : ℝ) : 0 < delrShearBound c k₁ k₂ k₃ x := by
  by_cases hlt : x < -c
  · rw [delrShearBound_of_lt hlt]
    have hx_neg : x < 0 := by linarith
    exact mul_pos hk₃ (sq_pos_of_neg hx_neg)
  · push Not at hlt
    by_cases hle : x ≤ c
    · rwa [delrShearBound_of_mem_Icc hlt hle]
    · push Not at hle
      rw [delrShearBound_of_gt hc.le hle]
      exact mul_pos hk₂ (lt_trans hc hle)

/-- Confirmation of Conjecture D of Doan, Engel, Lamb, and Rasmussen: for every `c > 0`, there
exist `k₁, k₂, k₃ > 0` such that `0 < hopfLyapunov μ a b σ` whenever `0 < a`, `0 < σ`, and
`a * delrShearBound c k₁ k₂ k₃ (μ / (√a σ)) ≤ b`. -/
theorem exists_delrShearBound_hopfLyapunov_pos {c : ℝ} (hc : 0 < c) :
    ∃ k₁ > 0, ∃ k₂ > 0, ∃ k₃ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      a * delrShearBound c k₁ k₂ k₃ (μ / (Real.sqrt a * σ)) ≤ b →
        0 < hopfLyapunov μ a b σ := by
  obtain ⟨k₁, hk₁_pos, hk₁⟩ :=
    exists_k1_hopfLyapunov_pos_of_abs_mu_le zero_lt_one zero_lt_one hc
  obtain ⟨k₂, hk₂_pos, hk₂⟩ :=
    exists_k2_hopfLyapunov_pos_of_pos_mu zero_lt_one zero_lt_one (one_div_pos.mpr hc)
  obtain ⟨k₃, hk₃_pos, hk₃⟩ :=
    exists_k3_hopfLyapunov_pos_of_neg_mu (by norm_num : (-1 : ℝ) < 0) zero_lt_one
      (one_div_pos.mpr hc)
  refine ⟨k₁, hk₁_pos, k₂, hk₂_pos, k₃, hk₃_pos, fun μ a b σ ha hσ hb ↦ ?_⟩
  rw [hopfLyapunov_scale_unit ha hσ]
  have hpref : 0 < σ * Real.sqrt a := mul_pos hσ (Real.sqrt_pos.mpr ha)
  refine mul_pos hpref ?_
  set x : ℝ := μ / (σ * Real.sqrt a)
  have hx_eq : μ / (Real.sqrt a * σ) = x := by dsimp [x]; ring
  rw [hx_eq] at hb
  have hb_div : delrShearBound c k₁ k₂ k₃ x ≤ b / a := (le_div_iff₀ ha).mpr (by linarith)
  by_cases hlt : x < -c
  · rw [delrShearBound_of_lt hlt] at hb_div
    have hx_neg : x < 0 := by linarith
    have hx_ne : x ≠ 0 := hx_neg.ne
    have hσ'_pos : 0 < 1 / (-x) := one_div_pos.mpr (neg_pos.mpr hx_neg)
    have hσ'_le : 1 / (-x) ≤ 1 / c := one_div_le_one_div_of_le hc (by linarith)
    have hk₃_cond : k₃ ≤ (b / a) * (1 / (-x)) ^ 2 := by
      have hx2_pos : 0 < x ^ 2 := sq_pos_of_neg hx_neg
      rw [one_div, inv_pow, neg_sq, ← div_eq_mul_inv, le_div_iff₀ hx2_pos]
      linarith
    have hpos := hk₃ (1 / (-x)) (b / a) hσ'_pos hσ'_le hk₃_cond
    have hscale := hopfLyapunov_scale_abs_mu (μ := x) (a := 1) (b := b / a) (σ := 1)
      hx_ne zero_lt_one (Or.inl zero_lt_one)
    have hx_abs : |x| = -x := abs_of_neg hx_neg
    have hx_div : x / |x| = -1 := by rw [hx_abs, div_neg_self hx_ne]
    rw [hx_div, hx_abs] at hscale
    rw [hscale]
    exact mul_pos (neg_pos.mpr hx_neg) hpos
  · push Not at hlt
    by_cases hle : x ≤ c
    · rw [delrShearBound_of_mem_Icc hlt hle] at hb_div
      exact hk₁ x (b / a) hlt hle hb_div
    · push Not at hle
      rw [delrShearBound_of_gt hc.le hle] at hb_div
      have hx_pos : 0 < x := lt_trans hc hle
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hσ'_pos : 0 < 1 / x := one_div_pos.mpr hx_pos
      have hσ'_le : 1 / x ≤ 1 / c := one_div_le_one_div_of_le hc hle.le
      have hk₂_cond : k₂ ≤ (b / a) * (1 / x) := by
        rw [mul_one_div, le_div_iff₀ hx_pos]; linarith
      have hpos := hk₂ (1 / x) (b / a) hσ'_pos hσ'_le hk₂_cond
      have hscale := hopfLyapunov_scale_abs_mu (μ := x) (a := 1) (b := b / a) (σ := 1)
        hx_ne zero_lt_one (Or.inl zero_lt_one)
      have hx_abs : |x| = x := abs_of_pos hx_pos
      have hx_div : x / |x| = 1 := by rw [hx_abs, div_self hx_ne]
      rw [hx_div, hx_abs] at hscale
      rw [hscale]
      exact mul_pos hx_pos hpos

/-- Symmetric (`|b|`) version of `exists_delrShearBound_hopfLyapunov_pos`. -/
theorem exists_delrShearBound_hopfLyapunov_pos_of_abs {c : ℝ} (hc : 0 < c) :
    ∃ k₁ > 0, ∃ k₂ > 0, ∃ k₃ > 0, ∀ (μ a b σ : ℝ), 0 < a → 0 < σ →
      a * delrShearBound c k₁ k₂ k₃ (μ / (Real.sqrt a * σ)) ≤ |b| →
        0 < hopfLyapunov μ a b σ := by
  obtain ⟨k₁, hk₁_pos, k₂, hk₂_pos, k₃, hk₃_pos, hpos⟩ :=
    exists_delrShearBound_hopfLyapunov_pos hc
  refine ⟨k₁, hk₁_pos, k₂, hk₂_pos, k₃, hk₃_pos, fun μ a b σ ha hσ hb ↦ ?_⟩
  rcases le_total 0 b with hb_nn | hb_np
  · exact hpos μ a b σ ha hσ ((abs_of_nonneg hb_nn).symm ▸ hb)
  · rw [← hopfLyapunov_neg_b hσ (Or.inl ha)]
    exact hpos μ a (-b) σ ha hσ ((abs_of_nonpos hb_np).symm ▸ hb)

/-- Scaling and sign transition at `μ = 0`:
`hopfLyapunov 0 a b σ = √a σ · hopfLyapunov 0 1 (b / a) 1`, which is strictly negative for
`|b| ≤ √3 a` and strictly positive for all sufficiently large `|b| / a`. -/
theorem hopfLyapunov_zero_mu_scale_and_sign :
    (∀ {a σ : ℝ} (b : ℝ), 0 < a → 0 < σ →
      hopfLyapunov 0 a b σ = Real.sqrt a * σ * hopfLyapunov 0 1 (b / a) 1) ∧
    (∀ {a σ : ℝ} (b : ℝ), 0 < a → 0 < σ → |b| ≤ Real.sqrt 3 * a →
      hopfLyapunov 0 a b σ < 0) ∧
    (∃ b₁ > 0, ∀ {a σ : ℝ} (b : ℝ), 0 < a → 0 < σ → b₁ ≤ |b| / a →
      0 < hopfLyapunov 0 a b σ) := by
  refine ⟨fun {a σ} b ha hσ ↦ ?_, fun {a σ} b ha hσ hb ↦ ?_, ?_⟩
  · rw [hopfLyapunov_scale_unit ha hσ, zero_div]
    ring
  · refine hopfLyapunov_neg_of_abs_le_mul_hopfJhat 0 b ha hσ ?_
    rw [zero_div, hopfJhat_zero, mul_comm a (Real.sqrt 3)]
    exact hb
  · obtain ⟨b₁, hb₁_pos, hb₁⟩ := exists_b0_hopfLyapunov_pos 0 zero_lt_one zero_lt_one
    refine ⟨b₁, hb₁_pos, fun {a σ} b ha hσ hba ↦ ?_⟩
    rw [hopfLyapunov_scale_unit ha hσ, zero_div]
    refine mul_pos (mul_pos hσ (Real.sqrt_pos.mpr ha)) (hb₁ (b / a) ?_)
    rwa [abs_div, abs_of_pos ha]

/-- Asymptotic tail domination of the first polar adjoint `hopfAdjointFpolar b σ` (`0 ≤ b`) by the
radial Lyapunov profile `hopfAdjointLyapunovVpolar`, both as `r → ∞` and as
`|hopfAdjointFpolar b σ p| → ∞`. -/
theorem tendsto_abs_hopfAdjointFpolar_div_hopfAdjointLyapunovVpolar {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    Tendsto (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        |hopfAdjointFpolar b σ p| / hopfAdjointLyapunovVpolar p)
      (Filter.comap (fun p ↦ p.1.1) atTop) (𝓝 0) ∧
    Tendsto (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        |hopfAdjointFpolar b σ p| / hopfAdjointLyapunovVpolar p)
      (Filter.comap (fun p ↦ |hopfAdjointFpolar b σ p|) atTop) (𝓝 0) := by
  let c : ℝ := (2 * b / σ ^ 2) ^ ((2 : ℝ) / 3)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have h_rad : Tendsto (fun p : Set.Ioi (0 : ℝ) × AddCircle Real.pi ↦
        |hopfAdjointFpolar b σ p| / hopfAdjointLyapunovVpolar p)
      (Filter.comap (fun p ↦ p.1.1) atTop) (𝓝 0) := by
    have hdom_lim : Tendsto (fun r : ℝ ↦ 3 * (1 + c) * r ^ (-((5 : ℝ) / 9))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 9)).const_mul (3 * (1 + c))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hdom_lim.comp tendsto_comap)
      (Eventually.of_forall fun p ↦
        div_nonneg (abs_nonneg _) (hopfAdjointLyapunovV_pos p.1.1).le) ?_
    filter_upwards [preimage_mem_comap (eventually_ge_atTop (2 : ℝ))] with p (hr2 : 2 ≤ p.1.1)
    set r := p.1.1
    have hr_pos : 0 < r := p.1.2
    have hr1 : 1 ≤ r := by linarith
    have hV : hopfAdjointLyapunovVpolar p = r := hopfAdjointLyapunovV_of_two_le hr2
    have hF_bd : |hopfAdjointFpolar b σ p| ≤ (1 / 2) * Real.log (1 + c * r ^ ((8 : ℝ) / 3)) :=
      abs_hopfAdjointFpolar_le hb σ p
    have hu_pos : 0 < (1 + c * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 6) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hlog_le : Real.log (1 + c * r ^ ((8 : ℝ) / 3)) ≤
        6 * (1 + c) * r ^ ((4 : ℝ) / 9) := by
      have hl : Real.log (1 + c * r ^ ((8 : ℝ) / 3)) =
          6 * Real.log ((1 + c * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 6)) := by
        rw [← Real.log_rpow hu_pos, ← Real.rpow_mul (by positivity)]; norm_num
      have h1_le : 1 ≤ r ^ ((8 : ℝ) / 3) := Real.one_le_rpow hr1 (by positivity)
      have hu_le : (1 + c * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 6) ≤ (1 + c) * r ^ ((4 : ℝ) / 9) := by
        calc (1 + c * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 6)
            ≤ ((1 + c) * r ^ ((8 : ℝ) / 3)) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
          _ = (1 + c) ^ ((1 : ℝ) / 6) * r ^ ((4 : ℝ) / 9) := by
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr_pos.le]
              norm_num
          _ ≤ (1 + c) * r ^ ((4 : ℝ) / 9) := by
              gcongr
              exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
      linarith [Real.log_le_sub_one_of_pos hu_pos]
    rw [hV]
    dsimp only [Function.comp_apply]
    calc |hopfAdjointFpolar b σ p| / r
        ≤ (3 * (1 + c) * r ^ ((4 : ℝ) / 9)) / r := by
          gcongr; linarith
      _ = 3 * (1 + c) * r ^ (-((5 : ℝ) / 9)) := by
          rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one r, ← Real.rpow_add hr_pos]
          norm_num
  refine ⟨h_rad, h_rad.comp ?_⟩
  rw [tendsto_comap_iff]
  refine tendsto_atTop.mpr fun R ↦ ?_
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let M : ℝ := (1 / 2) * Real.log (1 + c * R' ^ ((8 : ℝ) / 3)) + 1
  rw [Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨M, fun y hy p hp_eq ↦ ?_⟩
  subst hp_eq
  by_contra hlt
  push Not at hlt
  have hr_le : p.1.1 ≤ R' := hlt.le.trans (le_max_left R 1)
  have hrpow_nn : 0 ≤ p.1.1 ^ ((8 : ℝ) / 3) := Real.rpow_nonneg p.1.2.le _
  have hrpow_le : p.1.1 ^ ((8 : ℝ) / 3) ≤ R' ^ ((8 : ℝ) / 3) :=
    Real.rpow_le_rpow p.1.2.le hr_le (by positivity)
  have hlog_le : Real.log (1 + c * p.1.1 ^ ((8 : ℝ) / 3)) ≤
      Real.log (1 + c * R' ^ ((8 : ℝ) / 3)) :=
    Real.log_le_log (by linarith [mul_nonneg hc_nn hrpow_nn]) (by nlinarith)
  have hF_le := abs_hopfAdjointFpolar_le hb σ p
  dsimp only [M, c] at hy hlog_le
  linarith

end Papers.arxiv_2312_03962

end
