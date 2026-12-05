module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10082.SmoothConvergence
public import Papers.arxiv_2310_10082.StepsizeSchedules

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Smooth AC-FGM Stepsize Corollaries

Section 2 fixed-`τ` and adaptive-`τ` stepsize corollaries, initial perturbation and first-step
line-search complexity, and locally smooth remark for smooth AC-FGM (`arXiv:2310.10082`, source
`arxiv_20240816.tex`).

## Main declarations

- **Fixed-`τ` stepsize policy, initial perturbation, first-step line search & local smoothness
  (Corollary 1)**: `acfgm_smooth_cor1_last_iterate_le`, `acfgm_smooth_cor1_avg_iterate_le`,
  `acfgm_smooth_cor1_perturbation_rates`, `acfgm_smooth_init_linesearch_exists`,
  `acfgm_smooth_init_linesearch_steps_le`, `acfgm_smooth_cor1_linesearch_rates`,
  `acfgm_smooth_cor1_linesearch_oracle_complexity`, `acfgm_smooth_locally_smooth_cor1`.
- **Adaptive-`τ` stepsize policy (Corollary 2)**:
  `acfgm_smooth_cor2_last_iterate_le`, `acfgm_smooth_cor2_last_iterate_le_one`,
  `acfgm_smooth_cor2_avg_iterate_le`, `acfgm_smooth_cor2_oracle_complexity`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- `\label{main_corollary_1}` (`lines 727-770`): `acfgm_smooth_cor1_last_iterate_le`,
  `acfgm_smooth_cor1_avg_iterate_le`.
- Initial perturbation `\eqref{def_L_0}` (`lines 777-789`):
  `acfgm_smooth_cor1_perturbation_rates`.
- First-step line search and oracle complexity (`lines 791-834`):
  `acfgm_smooth_init_linesearch_exists`, `acfgm_smooth_init_linesearch_steps_le`,
  `acfgm_smooth_cor1_linesearch_rates`, `acfgm_smooth_cor1_linesearch_oracle_complexity`.
- Locally smooth remark (`line 849`): `acfgm_smooth_locally_smooth_cor1`.
- `\label{main_corollary_2}` (`\eqref{coro_2_eq0}`, `\eqref{coro_2_eq1}`, `lines 855-1013`):
  `acfgm_smooth_cor2_last_iterate_le`, `acfgm_smooth_cor2_last_iterate_le_one`,
  `acfgm_smooth_cor2_avg_iterate_le`, `acfgm_smooth_cor2_oracle_complexity`.

## Formalization Notes

- In Corollary 2 (`\label{main_corollary_2}`, `\eqref{coro_2_eq0}`), the last-iterate bound holds
  for all `k ≥ 2` (`acfgm_smooth_cor2_last_iterate_le`), while at `k = 1` the sharp coefficient is
  `2 * \hat L_1` (`acfgm_smooth_cor2_last_iterate_le_one`); for `α ∈ [0, 1)`, `\eqref{coro_2_eq0}`
  can fail at `k = 1` (see `cor2_last_iterate_counterexample_at_one` in `SmoothWitnesses.lean`).
- In the first-step line-search discussion after Corollary 1 (`lines 821-828`),
  `2 / (5 γ L) < η_1` bounds the initial term `1 / (4 (1 - β) η_1)` by `5 γ L / (8 (1 - β))`, so
  `\hat L_t ≤ max {5 γ / (8 (1 - β)), 1} * L` (`acfgm_smooth_cor1_linesearch_rates`); the bound
  `\hat L_t ≤ 5 γ L / (8 (1 - β))` requires `8 (1 - β) / 5 ≤ γ` and fails for smaller `γ > 1`
  (see `cor1_linesearch_hatL_counterexample_small_gamma` in `SmoothWitnesses.lean`).
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

/-! ### Corollary 1: Fixed-`τ` stepsize policy, perturbation, line search, and local smoothness -/

section SmoothCor1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smooth_bracket_scale_eq (βStar η₁ η₂ L₁ d₀ d₁ : ℝ) :
    (1 / (2 * βStar)) * d₀ + (5 * η₂ * L₁ / 4 - η₂ / (2 * η₁)) * d₁ =
      (1 / 2) * ((1 / βStar) * d₀ + η₂ * (5 * L₁ / 2 - 1 / η₁) * d₁) := by ring

private lemma smooth_inv_mul_le_of_le {A B C D : ℝ} (hA : 0 < A) (hAB : A ≤ B) (hC : 0 ≤ C)
    (hD : D ≤ B⁻¹ * C) : D ≤ A⁻¹ * C :=
  hD.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hA hAB) hC)

private lemma smooth_avg_bound_of_sum_lb {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {βStar S₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar) (hk : 1 ≤ k)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0) (hτ_nn : ∀ t, 2 ≤ t → 0 ≤ τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hη2_step : η 2 ≤ (1 - βStar) * η 1) (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1))
    (hS₀_pos : 0 < S₀) (hS₀_le : S₀ ≤ ∑ t ∈ Finset.Icc 2 (k + 1), η t) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (S₀⁻¹ * (1 / 2)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
        η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  have havg := acfgm_smooth_locally_smooth_avg_iterate_le hxStar hk hseq hX hh hf hloc hβ_pos hβ_lt
    hτ1 (fun t ht _ ↦ hτ_nn t ht) hβ1 hβ_eq (fun t ht _ ↦ hη_pos t ht) hη2_step hη2_lip
    (fun t ht _ ↦ hη_step t ht) (fun t ht _ ↦ hη_lip t ht) (fun t ht _ ↦ hτ_step t ht)
  have hbr_nn := acfgm_smooth_locally_smooth_bracket_nonneg hxStar hmin hseq hX hh hf hloc hβ_pos
    hβ_lt hτ1 hβ1 (hβ_eq 2 le_rfl (by omega)) (hη_pos 1 le_rfl) (hη_pos 2 (by omega))
    hη2_step hη2_lip
  have hinv := smooth_inv_mul_le_of_le hS₀_pos hS₀_le hbr_nn havg
  rwa [smooth_bracket_scale_eq, ← mul_assoc] at hinv

private lemma smooth_last_bound_of_prod_lb {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {βStar P₀ : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar) (hk : 1 ≤ k)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hτ1 : τ 1 = 0) (hτ_nn : ∀ t, 2 ≤ t → 0 ≤ τ t)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hη2_step : η 2 ≤ (1 - βStar) * η 1) (hη2_lip : 4 * smoothLocalLip f g x 1 * η 2 ≤ 1)
    (hη_step : ∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1))
    (hη_lip : ∀ t, 3 ≤ t → 4 * smoothLocalLip f g x (t - 1) * η t ≤ τ (t - 1))
    (hτ_step : ∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1))
    (hP₀_pos : 0 < P₀) (hP₀_le : P₀ ≤ (τ k + 1) * η (k + 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      (P₀⁻¹ * (1 / 2)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
        η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  have hlast := acfgm_smooth_locally_smooth_last_iterate_le hxStar hmin hk hseq hX hh hf hloc
    hβ_pos hβ_lt hτ1 (fun t ht _ ↦ hτ_nn t ht) hβ1 hβ_eq (fun t ht _ ↦ hη_pos t ht) hη2_step
    hη2_lip (fun t ht _ ↦ hη_step t ht) (fun t ht _ ↦ hη_lip t ht) (fun t ht _ ↦ hτ_step t ht)
  have hbr_nn := acfgm_smooth_locally_smooth_bracket_nonneg hxStar hmin hseq hX hh hf hloc hβ_pos
    hβ_lt hτ1 hβ1 (hβ_eq 2 le_rfl (by omega)) (hη_pos 1 le_rfl) (hη_pos 2 (by omega))
    hη2_step hη2_lip
  have hinv := smooth_inv_mul_le_of_le hP₀_pos hP₀_le hbr_nn hlast
  rwa [smooth_bracket_scale_eq, ← mul_assoc] at hinv

private lemma smooth_fixed_setup {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {βStar : ℝ}
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hg : IsSubgradOn f g X)
    (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    let L := smoothLocalLip f g x
    βStar < 1 ∧ (∀ t, 1 ≤ t → 0 ≤ L t) ∧ (∀ t, 1 ≤ t → τ t = acfgmFixedTau t) ∧
      (∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (η 1) L t) ∧
      (∀ t, 2 ≤ t → 0 ≤ τ t) ∧ (∀ t, 1 ≤ t → 0 < η t) ∧
      (η 2 ≤ (1 - βStar) * η 1) ∧ (4 * L 1 * η 2 ≤ 1) ∧
      (∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1)) ∧
      (∀ t, 3 ≤ t → 4 * L (t - 1) * η t ≤ τ (t - 1)) ∧
      (∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) := by
  intro L
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmFixedTau t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · rw [hτ1, acfgmFixedTau_one]
    · rw [hτ_ge t ht2, acfgmFixedTau_of_two_le ht2]
  have hτ_nn : ∀ t, 1 ≤ t → 0 ≤ τ t := fun t ht ↦ by rw [hτ_eq t ht]; exact acfgmFixedTau_nonneg t
  have hx_mem : ∀ t, x t ∈ X := hseq.x_mem hX hτ_nn
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ L t := fun t _ ↦
    smoothLocalLip_nonneg hg (hx_mem t) (hx_mem (t - 1))
  have hη_eq : ∀ t, 1 ≤ t → η t = acfgmFixedEta βStar (η 1) L t :=
    eq_acfgmFixedEta_of_rec rfl hη2 hη3 hη4
  have hcond1 := acfgmFixedEta_cond1 (β := βStar) (η₁ := η 1) hL_nn
  refine ⟨hβ_lt, hL_nn, hτ_eq, hη_eq, fun t ht ↦ hτ_nn t (by omega),
    fun t ht ↦ by rw [hη_eq t ht]; exact acfgmFixedEta_pos hη1_pos hβ_lt hL_nn t ht,
    by rw [hη_eq 2 (by omega)]; exact hcond1.1, by rw [hη_eq 2 (by omega)]; exact hcond1.2,
    fun t ht ↦ by
      rw [hη_eq t (by omega), hη_eq (t - 1) (by omega)]
      exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).1,
    fun t ht ↦ by
      rw [hη_eq t (by omega), hτ_eq (t - 1) (by omega)]
      exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).2.1,
    fun t ht ↦ by
      rw [hτ_eq (t - 1) (by omega), hη_eq t (by omega), hτ_eq (t - 2) (by omega),
        hη_eq (t - 1) (by omega)]
      exact (acfgmFixedEta_cond4 hη1_pos hβ_le hL_nn ht).2.2⟩

private theorem acfgm_smooth_cor1_last_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * ((k : ℝ) + 1))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  obtain ⟨hβ_lt, hL_nn, hτ_eq, hη_eq, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_fixed_setup hseq hX (isSubgradOn_of_locally_smooth hf hloc)
      hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv := smooth_last_bound_of_prod_lb
    (P₀ := (k : ℝ) * ((k : ℝ) + 1) / (24 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k))
    hxStar hmin hk hseq hX hh hf hloc hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip
    hη_step hη_lip hτ_step (by positivity)
    (by
      rw [hτ_eq k hk, hη_eq (k + 1) (by omega)]
      exact acfgmFixed_prod_lower_bound hη1_pos hβ_lt hL_nn hk)
  rwa [show ((k : ℝ) * ((k : ℝ) + 1) /
      (24 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k))⁻¹ * (1 / 2) =
      12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * ((k : ℝ) + 1)) by
      field_simp [hhat_pos.ne', hk_pos.ne']; ring] at hinv

private theorem acfgm_smooth_cor1_avg_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1),
          (t : ℝ) / (6 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) (t - 1)))⁻¹ *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  obtain ⟨hβ_lt, hL_nn, _, hη_eq, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_fixed_setup hseq hX (isSubgradOn_of_locally_smooth hf hloc)
      hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hsum_pos : 0 < ∑ t ∈ Finset.Icc 2 (k + 1),
      (t : ℝ) / (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) (t - 1)) :=
    Finset.sum_pos (fun t ht ↦ by
      have ht2 : (0 : ℝ) < t := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp ht).1; omega : 0 < t)
      have hhat := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) (t - 1); positivity)
      ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hinv := smooth_avg_bound_of_sum_lb hxStar hmin hk hseq hX hh hf hloc hβ_pos hβ_lt hτ1
    hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step hsum_pos
    ((acfgmFixed_sum_lower_bound hη1_pos hβ_lt hL_nn k).trans_eq (Finset.sum_congr rfl fun t ht ↦
      (hη_eq t (by have := (Finset.mem_Icc.mp ht).1; omega)).symm))
  rw [show ∑ t ∈ Finset.Icc 2 (k + 1),
        (t : ℝ) / (6 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) (t - 1)) =
      2 * ∑ t ∈ Finset.Icc 2 (k + 1),
        (t : ℝ) / (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) (t - 1)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, mul_comm (1 / 2)]
  exact hinv

private theorem acfgm_smooth_cor1_avg_uniform_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * ((k : ℝ) + 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  obtain ⟨hβ_lt, hL_nn, _, hη_eq, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_fixed_setup hseq hX (isSubgradOn_of_locally_smooth hf hloc)
      hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have havg_inv := smooth_avg_bound_of_sum_lb hxStar hmin hk hseq hX hh hf hloc hβ_pos hβ_lt hτ1
    hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step (by positivity)
    ((acfgmFixed_sum_uniform_lower_bound hη1_pos hβ_lt hL_nn k).trans_eq
      (Finset.sum_congr rfl fun t ht ↦
        (hη_eq t (by have := (Finset.mem_Icc.mp ht).1; omega)).symm))
  rwa [show ((k : ℝ) * ((k : ℝ) + 3) /
      (24 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k))⁻¹ * (1 / 2) =
      12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * ((k : ℝ) + 3)) by
    field_simp [hhat_pos.ne', hk_pos.ne']; ring] at havg_inv

/-- Last-iterate `O(\hat L_k / k^2)` convergence rate for smooth AC-FGM on a convex `L`-smooth
objective `f` under the fixed-`τ` stepsize schedule (`τ₁ = 0`, `τ_t = t / 2` for `t ≥ 2`, and
`βStar ∈ (0, 1 - √6 / 3]`). -/
theorem acfgm_smooth_cor1_last_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * ((k : ℝ) + 1))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_cor1_last_iterate_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4

/-- Averaged-iterate convergence rate for smooth AC-FGM on a convex `L`-smooth objective `f` under
the fixed-`τ` stepsize schedule (`τ₁ = 0`, `τ_t = t / 2` for `t ≥ 2`, and
`βStar ∈ (0, 1 - √6 / 3]`). -/
theorem acfgm_smooth_cor1_avg_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (∑ t ∈ Finset.Icc 2 (k + 1),
          (t : ℝ) / (6 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) (t - 1)))⁻¹ *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_cor1_avg_iterate_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4

/-- Initial-perturbation strategy for fixed-`τ` smooth AC-FGM: given a perturbation `zNeg1` with
`L₀ := ‖g zNeg1 - g (z 0)‖ / ‖zNeg1 - z 0‖ > 0` and `η 1 = ζ / (4 * (1 - βStar) * L₀)` (`ζ > 0`),
the running maximum is bounded by `max (1 / ζ) 1 * L`, giving optimal `O(L ‖z₀ - x*‖² / k²)` rates
when `smoothLocalLip f g x 1 ≤ 8 * (1 - βStar) / (5 * ζ) * L₀` and
`O(L (‖z₀ - x*‖² + ‖z₁ - z₀‖²) / k²)` rates unconditionally. -/
theorem acfgm_smooth_cor1_perturbation_rates {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar zNeg1 : H} {L ζ βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hζ_pos : 0 < ζ)
    (hL0_pos : 0 < ‖g zNeg1 - g (z 0)‖ / ‖zNeg1 - z 0‖)
    (hη1_eq : η 1 = ζ / (4 * (1 - βStar) * (‖g zNeg1 - g (z 0)‖ / ‖zNeg1 - z 0‖)))
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    let L₀ := ‖g zNeg1 - g (z 0)‖ / ‖zNeg1 - z 0‖
    let C := max (1 / ζ) 1
    L₀ ≤ L ∧ runningMaxLip βStar (η 1) (smoothLocalLip f g x) k ≤ C * L ∧
      (smoothLocalLip f g x 1 ≤ 8 * (1 - βStar) / (5 * ζ) * L₀ →
        acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
          (12 * C * L / ((k : ℝ) * ((k : ℝ) + 1) * βStar)) * ‖z 0 - xStar‖ ^ 2 ∧
        acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
          (12 * C * L / ((k : ℝ) * ((k : ℝ) + 3) * βStar)) * ‖z 0 - xStar‖ ^ 2) ∧
      acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
        (12 * C * L / ((k : ℝ) * ((k : ℝ) + 1))) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2) ∧
      acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
        (12 * C * L / ((k : ℝ) * ((k : ℝ) + 3))) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2) := by
  intro L₀ C
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hη1_pos : 0 < η 1 := by rw [hη1_eq]; positivity
  have hL0_le : L₀ ≤ L := by
    by_cases h0 : ‖zNeg1 - z 0‖ = 0
    · simp only [L₀, h0, div_zero]; exact hsmooth.nonneg
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
        (hsmooth.lipschitz zNeg1 (z 0))
  have hL_nn : 0 ≤ L := hsmooth.nonneg
  have hL0_ne : L₀ ≠ 0 := hL0_pos.ne'
  have hbase : 1 / (4 * (1 - βStar) * η 1) = (1 / ζ) * L₀ := by
    rw [hη1_eq]; change 1 / (4 * (1 - βStar) * (ζ / (4 * (1 - βStar) * L₀))) = (1 / ζ) * L₀
    field_simp [h1mβ.ne', hL0_ne, hζ_pos.ne']
  have hhat_le : runningMaxLip βStar (η 1) (smoothLocalLip f g x) k ≤ C * L :=
    runningMaxLip_le_of_forall_le
      (by
        rw [hbase]
        exact (mul_le_mul_of_nonneg_left hL0_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_nn))
      (fun s hs1 _ ↦ (smoothLocalLip_le_of_hasLipschitzGrad hf hsmooth x hs1).trans
        (by nlinarith [le_max_right (1 / ζ) 1]))
  have hg : IsSubgradOn f g X := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
  obtain ⟨_, _, _, _, _, hη_pos, _, hη2_lip, _, _, _⟩ :=
    smooth_fixed_setup hseq hX hg hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have hlast := acfgm_smooth_cor1_last_iterate_le hxStar hmin hk hseq hX hh hf hsmooth hβ_pos
    hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have havg_inv := acfgm_smooth_cor1_avg_uniform_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hbr_le_uncond : (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 ≤
      (1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2 := by
    have hη2_pos : 0 < η 2 := hη_pos 2 (by omega)
    have hcoef : η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) ≤ 5 / 8 := by
      have hdiv : 0 ≤ η 2 / η 1 := div_nonneg hη2_pos.le hη1_pos.le
      have hmul : η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) =
          (5 / 8) * (4 * smoothLocalLip f g x 1 * η 2) - η 2 / η 1 := by
        field_simp [hη1_pos.ne']; ring
      linarith
    nlinarith [sq_nonneg ‖z 1 - z 0‖]
  have hscale_uncond : ∀ d : ℝ, 0 < d →
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ≤
      (12 * C * L / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2) := fun d hd ↦ by
    have h1 := mul_le_mul_of_nonneg_left hbr_le_uncond
      (by positivity : 0 ≤ 12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d))
    have h2 : (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2) ≤
        (12 * (C * L) / ((k : ℝ) * d)) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 + (5 / 8) * ‖z 1 - z 0‖ ^ 2) := by
      gcongr
    exact (h1.trans h2).trans_eq (by ring)
  refine ⟨hL0_le, hhat_le, fun hL1_le ↦ ?_,
    hlast.trans (hscale_uncond ((k : ℝ) + 1) (by positivity)),
    havg_inv.trans (hscale_uncond ((k : ℝ) + 3) (by positivity))⟩
  have hbr_drop : (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 ≤
      (1 / βStar) * ‖z 0 - xStar‖ ^ 2 := by
    have hneg : 5 * smoothLocalLip f g x 1 / 2 - 1 / η 1 ≤ 0 := by
      have h1 : 1 / η 1 = 4 * (1 - βStar) * L₀ / ζ := by
        rw [hη1_eq]; change 1 / (ζ / (4 * (1 - βStar) * L₀)) = 4 * (1 - βStar) * L₀ / ζ
        field_simp [h1mβ.ne', hL0_ne, hζ_pos.ne']
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_left hL1_le (by norm_num : (0 : ℝ) ≤ 5 / 2)
      have h3 : 5 / 2 * (8 * (1 - βStar) / (5 * ζ) * L₀) = 4 * (1 - βStar) * L₀ / ζ := by
        field_simp [hζ_pos.ne']; ring
      linarith
    nlinarith [sq_nonneg ‖z 1 - z 0‖, mul_nonpos_of_nonneg_of_nonpos (hη_pos 2 (by omega)).le hneg]
  have hscale_opt : ∀ d : ℝ, 0 < d →
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ≤
      (12 * C * L / ((k : ℝ) * d * βStar)) * ‖z 0 - xStar‖ ^ 2 := fun d hd ↦ by
    have h1 := mul_le_mul_of_nonneg_left hbr_drop
      (by positivity : 0 ≤ 12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d))
    have h2 : (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) ≤
        (12 * (C * L) / ((k : ℝ) * d)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) := by gcongr
    have h3 : (12 * (C * L) / ((k : ℝ) * d)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) =
        (12 * C * L / ((k : ℝ) * d * βStar)) * ‖z 0 - xStar‖ ^ 2 := by
      field_simp [hk_pos.ne', hd.ne', hβ_pos.ne']
    linarith
  exact ⟨hlast.trans (hscale_opt ((k : ℝ) + 1) (by positivity)),
    havg_inv.trans (hscale_opt ((k : ℝ) + 3) (by positivity))⟩

private lemma init_linesearch_exists_aux {L L₀ γ βStar : ℝ} {L1trial : ℝ → ℝ}
    (hL : 0 < L) (hL₀ : 0 < L₀) (hγ : 1 < γ) (hβ_lt : βStar < 1)
    (hbound : ∀ η > 0, 0 ≤ L1trial η ∧ L1trial η ≤ L) :
    ∃ i : ℕ,
      let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
      5 * ηi i * L1trial (ηi i) ≤ 2 ∧
        (∀ j < i, ¬ 5 * ηi j * L1trial (ηi j) ≤ 2) ∧
        (1 ≤ i → 2 / (5 * γ * L) < ηi i) := by
  classical
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
  have hηi_pos : ∀ j : ℕ, 0 < ηi j := fun j ↦ by
    have : 0 < γ ^ j := pow_pos (by linarith) j; positivity
  have hex : ∃ i : ℕ, 5 * ηi i * L1trial (ηi i) ≤ 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : (0 : ℝ) < 2)
      (by positivity : 0 < 5 * L / (4 * (1 - βStar) * L₀))) (inv_lt_one_of_one_lt₀ hγ)
    refine ⟨n, ?_⟩
    have hγn : 0 < γ ^ n := pow_pos (by linarith) n
    rw [inv_pow] at hn
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 5 * L / (4 * (1 - βStar) * L₀))).mp hn
    have hid : (γ ^ n)⁻¹ * (5 * L / (4 * (1 - βStar) * L₀)) = 5 * ηi n * L := by
      simp only [ηi]; field_simp [h1mβ.ne', hL₀.ne', hγn.ne']
    exact (mul_le_mul_of_nonneg_left (hbound (ηi n) (hηi_pos n)).2
      (by positivity : 0 ≤ 5 * ηi n)).trans (by linarith)
  let i : ℕ := Nat.find hex
  refine ⟨i, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj, fun hi1 ↦ ?_⟩
  have hprev : ¬ 5 * ηi (i - 1) * L1trial (ηi (i - 1)) ≤ 2 := Nat.find_min hex (by omega)
  push Not at hprev
  have h5L : 2 < 5 * ηi (i - 1) * L :=
    lt_of_lt_of_le hprev (mul_le_mul_of_nonneg_left (hbound (ηi (i - 1)) (hηi_pos (i - 1))).2
      (by positivity))
  have hrel : ηi (i - 1) = γ * ηi i := by
    have hγp : γ ^ i = γ * γ ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega]; rw [pow_succ']
    have hγm : 0 < γ ^ (i - 1) := pow_pos (by linarith) (i - 1)
    simp only [ηi, hγp]; field_simp [h1mβ.ne', hL₀.ne', hγm.ne', (show γ ≠ 0 by linarith)]
  rw [hrel] at h5L; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 5 * γ * L)]; linarith

/-- Existence and optimality of a smallest backtracking index `i : ℕ` for the concrete first-step
proximal line search `η₁⁽ʲ⁾ = 1 / (4 (1 - βStar) L₀ γʲ)`,
`z₁⁽ʲ⁾ = acfgmProxStep X h (g z₀) η₁⁽ʲ⁾ z₀`, and `L₁⁽ʲ⁾ = ‖g z₁⁽ʲ⁾ - g z₀‖ / ‖z₁⁽ʲ⁾ - z₀‖`,
satisfying `5 η₁⁽ⁱ⁾ L₁⁽ⁱ⁾ ≤ 2`, `2 / (5 γ L) < η₁⁽ⁱ⁾` when `1 ≤ i`, and the unconditional initial
smoothness bound `1 / (4 (1 - βStar) η₁⁽ⁱ⁾) ≤ max (5 γ / (8 (1 - βStar))) 1 * L`. -/
theorem acfgm_smooth_init_linesearch_exists [CompleteSpace H] {X : Set H} {f h : H → ℝ}
    {g : H → H} {z₀ : H} {L L₀ γ βStar : ℝ}
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (hh_conv : ConvexOn ℝ X h) (hh_lsc : LowerSemicontinuousOn h X) (hz₀ : z₀ ∈ X)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (hL₀ : 0 < L₀) (hL₀_le : L₀ ≤ L)
    (hγ : 1 < γ) (hβ_lt : βStar < 1) :
    let ηi : ℕ → ℝ := fun j ↦ 1 / (4 * (1 - βStar) * L₀ * γ ^ j)
    let z1i : ℕ → H := fun j ↦ acfgmProxStep X h (g z₀) (ηi j) z₀
    let L1i : ℕ → ℝ := fun j ↦ ‖g (z1i j) - g z₀‖ / ‖z1i j - z₀‖
    ∃ i : ℕ,
      (∀ j, z1i j ∈ X ∧ IsMinOn (acfgmProxObj h (g z₀) (ηi j) z₀) X (z1i j)) ∧
        5 * ηi i * L1i i ≤ 2 ∧
        (∀ j < i, ¬ 5 * ηi j * L1i j ≤ 2) ∧
        (1 ≤ i → 2 / (5 * γ * L) < ηi i) ∧
        1 / (4 * (1 - βStar) * ηi i) ≤ max (5 * γ / (8 * (1 - βStar))) 1 * L := by
  intro ηi z1i L1i
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hηi_pos : ∀ j : ℕ, 0 < ηi j := fun j ↦ by
    have : 0 < γ ^ j := pow_pos (by linarith) j; positivity
  let L1trial : ℝ → ℝ := fun η ↦
    ‖g (acfgmProxStep X h (g z₀) η z₀) - g z₀‖ / ‖acfgmProxStep X h (g z₀) η z₀ - z₀‖
  have hbound : ∀ η > 0, 0 ≤ L1trial η ∧ L1trial η ≤ L := fun η _ ↦ by
    refine ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), ?_⟩
    by_cases h0 : ‖acfgmProxStep X h (g z₀) η z₀ - z₀‖ = 0
    · simp only [L1trial, h0, div_zero]; exact hL.le
    · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
        (hsmooth.lipschitz _ z₀)
  obtain ⟨i, hterm, hmin_i, hlo⟩ := init_linesearch_exists_aux hL hL₀ hγ hβ_lt hbound
  refine ⟨i, fun j ↦ ⟨acfgmProxStep_mem hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hηi_pos j).le,
      isMinOn_acfgmProxStep hX_closed ⟨z₀, hz₀⟩ hX_conv hh_conv hh_lsc (hηi_pos j).le⟩,
    hterm, hmin_i, hlo, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have h0 : 1 / (4 * (1 - βStar) * ηi 0) = L₀ := by
      simp only [ηi, pow_zero, mul_one]; field_simp [h1mβ.ne', hL₀.ne']
    rw [h0]
    exact hL₀_le.trans (by nlinarith [le_max_right (5 * γ / (8 * (1 - βStar))) 1])
  · have h1 := one_div_le_one_div_of_le (by positivity : 0 < 4 * (1 - βStar) * (2 / (5 * γ * L)))
      (mul_le_mul_of_nonneg_left (hlo hi1).le (by positivity))
    have h2 : 1 / (4 * (1 - βStar) * (2 / (5 * γ * L))) = (5 * γ / (8 * (1 - βStar))) * L := by
      field_simp [h1mβ.ne', (show γ ≠ 0 by linarith), hL.ne']; ring
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le)

/-- Logarithmic bound on the number of first-step line-search backtracking steps: if `1 ≤ i` and
`2 / (5 * γ * L) < 1 / (4 * (1 - βStar) * L₀ * γ ^ i)`, then
`(i : ℝ) < Real.log (5 * γ / (8 * (1 - βStar)) * (L / L₀)) / Real.log γ`. -/
theorem acfgm_smooth_init_linesearch_steps_le {L L₀ γ βStar : ℝ} {i : ℕ}
    (hL : 0 < L) (hL₀ : 0 < L₀) (hγ : 1 < γ) (hβ_lt : βStar < 1)
    (hlo : 2 / (5 * γ * L) < 1 / (4 * (1 - βStar) * L₀ * γ ^ i)) :
    (i : ℝ) < Real.log (5 * γ / (8 * (1 - βStar)) * (L / L₀)) / Real.log γ := by
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hγ_pos : 0 < γ := by linarith
  have hγi_pos : 0 < γ ^ i := pow_pos hγ_pos i
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ
  have hpow_lt : γ ^ i < 5 * γ / (8 * (1 - βStar)) * (L / L₀) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlo
    have hmul : 8 * (1 - βStar) * L₀ * γ ^ i < 5 * γ * L := by linarith
    have hdiv := (lt_div_iff₀ (by positivity : 0 < 8 * (1 - βStar) * L₀)).mpr
      (by linarith : γ ^ i * (8 * (1 - βStar) * L₀) < 5 * γ * L)
    exact hdiv.trans_eq (by field_simp [h1mβ.ne', hL₀.ne'])
  have hlog_lt := Real.log_lt_log hγi_pos hpow_lt
  rw [Real.log_pow] at hlog_lt
  exact (lt_div_iff₀ hlogγ_pos).mpr hlog_lt

/-- First-step line-search smoothness bound and resulting convergence rates for fixed-`τ` smooth
AC-FGM on a convex `L`-smooth objective `f`: unconditionally for all `γ > 1`, the running maximum
is bounded by `max (5 * γ / (8 * (1 - βStar))) 1 * L`, giving both unconditional `O(L / k^2)`
rates and the simplified `15 * γ * L / (2 k (k + 1) βStar (1 - βStar))` rates when
`8 * (1 - βStar) / 5 ≤ γ`. -/
theorem acfgm_smooth_cor1_linesearch_rates {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L γ βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hL_pos : 0 < L) (hγ : 1 < γ)
    (hη1_lo : 2 / (5 * γ * L) ≤ η 1) (hη1_hi : 5 * η 1 * smoothLocalLip f g x 1 ≤ 2)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    let Mγ := max (5 * γ / (8 * (1 - βStar))) 1
    runningMaxLip βStar (η 1) (smoothLocalLip f g x) k ≤ Mγ * L ∧
      acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
        (12 * Mγ * L / ((k : ℝ) * ((k : ℝ) + 1) * βStar)) * ‖z 0 - xStar‖ ^ 2 ∧
      acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
        (12 * Mγ * L / ((k : ℝ) * ((k : ℝ) + 3) * βStar)) * ‖z 0 - xStar‖ ^ 2 ∧
      (8 * (1 - βStar) / 5 ≤ γ →
        acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
          (15 * γ * L / (2 * (k : ℝ) * ((k : ℝ) + 1) * βStar * (1 - βStar))) *
            ‖z 0 - xStar‖ ^ 2 ∧
        acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
          (15 * γ * L / (2 * (k : ℝ) * ((k : ℝ) + 3) * βStar * (1 - βStar))) *
            ‖z 0 - xStar‖ ^ 2) := by
  intro Mγ
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hη1_pos : 0 < η 1 := lt_of_lt_of_le (by positivity) hη1_lo
  have hg : IsSubgradOn f g X := isSubgradOn_of_convexOn_hasLipschitzGrad hf hsmooth
  have hbase_le : 1 / (4 * (1 - βStar) * η 1) ≤ (5 * γ / (8 * (1 - βStar))) * L := by
    have h1 := one_div_le_one_div_of_le (by positivity : 0 < 4 * (1 - βStar) * (2 / (5 * γ * L)))
      (mul_le_mul_of_nonneg_left hη1_lo (by positivity))
    have h2 : 1 / (4 * (1 - βStar) * (2 / (5 * γ * L))) = (5 * γ / (8 * (1 - βStar))) * L := by
      field_simp [h1mβ.ne', (show γ ≠ 0 by linarith), hL_pos.ne']; ring
    linarith
  have hhat_le : runningMaxLip βStar (η 1) (smoothLocalLip f g x) k ≤ Mγ * L :=
    runningMaxLip_le_of_forall_le
      (hbase_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le))
      (fun s hs1 _ ↦ (smoothLocalLip_le_of_hasLipschitzGrad hf hsmooth x hs1).trans
        (by nlinarith [le_max_right (5 * γ / (8 * (1 - βStar))) 1]))
  obtain ⟨_, _, _, _, _, hη_pos, _, _, _, _, _⟩ :=
    smooth_fixed_setup hseq hX hg hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hdrop : (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 ≤
      (1 / βStar) * ‖z 0 - xStar‖ ^ 2 := by
    have hneg : 5 * smoothLocalLip f g x 1 / 2 - 1 / η 1 ≤ 0 := by
      have : 5 * smoothLocalLip f g x 1 / 2 ≤ 1 / η 1 := (le_div_iff₀ hη1_pos).mpr (by linarith)
      linarith
    nlinarith [sq_nonneg ‖z 1 - z 0‖, mul_nonpos_of_nonneg_of_nonpos (hη_pos 2 (by omega)).le hneg]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have hscale : ∀ d : ℝ, 0 < d →
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ≤
      (12 * Mγ * L / ((k : ℝ) * d * βStar)) * ‖z 0 - xStar‖ ^ 2 := fun d hd ↦ by
    have h1 := mul_le_mul_of_nonneg_left hdrop
      (by positivity : 0 ≤ 12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d))
    have h2 : (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k / ((k : ℝ) * d)) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) ≤
        (12 * (Mγ * L) / ((k : ℝ) * d)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) := by gcongr
    have h3 : (12 * (Mγ * L) / ((k : ℝ) * d)) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) =
        (12 * Mγ * L / ((k : ℝ) * d * βStar)) * ‖z 0 - xStar‖ ^ 2 := by
      field_simp [hk_pos.ne', hd.ne', hβ_pos.ne']
    linarith
  have hlast := (acfgm_smooth_cor1_last_iterate_le hxStar hmin hk hseq hX hh hf hsmooth hβ_pos
    hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4).trans (hscale ((k : ℝ) + 1) (by positivity))
  have havg_inv := acfgm_smooth_cor1_avg_uniform_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have havg := havg_inv.trans (hscale ((k : ℝ) + 3) (by positivity))
  refine ⟨hhat_le, hlast, havg, fun hγ_ge ↦ ?_⟩
  have hMγ_eq : Mγ = 5 * γ / (8 * (1 - βStar)) :=
    max_eq_left (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hsimp : ∀ d : ℝ, 0 < d →
      12 * Mγ * L / ((k : ℝ) * d * βStar) =
        15 * γ * L / (2 * (k : ℝ) * d * βStar * (1 - βStar)) := fun d hd ↦ by
    rw [hMγ_eq]; field_simp [h1mβ.ne', hk_pos.ne', hd.ne', hβ_pos.ne']; ring
  exact ⟨by rwa [hsimp ((k : ℝ) + 1) (by positivity)] at hlast,
    by rwa [hsimp ((k : ℝ) + 3) (by positivity)] at havg⟩

/-- Optimal `O(√(L ‖z₀ - x*‖² / ε))` iteration complexity for smooth AC-FGM with first-step line
search: once `Real.sqrt (12 * max (5 * γ / (8 * (1 - βStar))) 1 * L * ‖z 0 - xStar‖ ^ 2 /
(βStar * ε)) ≤ k`, both `x k` and `acfgmAvgIterate η τ x k` are `ε`-optimal. -/
theorem acfgm_smooth_cor1_linesearch_oracle_complexity {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {L γ βStar ε : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hL_pos : 0 < L) (hγ : 1 < γ)
    (hη1_lo : 2 / (5 * γ * L) ≤ η 1) (hη1_hi : 5 * η 1 * smoothLocalLip f g x 1 ≤ 2)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1)))
    (hk_lb : Real.sqrt (12 * max (5 * γ / (8 * (1 - βStar))) 1 * L * ‖z 0 - xStar‖ ^ 2 /
      (βStar * ε)) ≤ (k : ℝ)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤ ε ∧
      acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤ ε := by
  obtain ⟨_, hlast, havg, _⟩ := acfgm_smooth_cor1_linesearch_rates hxStar hmin hk hseq hX hh hf
    hsmooth hβ_pos hβ_le hβ1 hβ_eq hL_pos hγ hη1_lo hη1_hi hτ1 hτ_ge hη2 hη3 hη4
  set Mγ : ℝ := max (5 * γ / (8 * (1 - βStar))) 1
  have hMγ_pos : 0 < Mγ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : 12 * Mγ * L * ‖z 0 - xStar‖ ^ 2 / (βStar * ε) ≤ (k : ℝ) ^ 2 := by
    have hnn : 0 ≤ 12 * Mγ * L * ‖z 0 - xStar‖ ^ 2 / (βStar * ε) := by positivity
    simpa [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_lb 2
  have hmul_ε : 12 * Mγ * L * ‖z 0 - xStar‖ ^ 2 ≤ (k : ℝ) ^ 2 * βStar * ε := by
    have := (div_le_iff₀ (by positivity : 0 < βStar * ε)).mp hsq; linarith
  have hbound : ∀ d : ℝ, (k : ℝ) ≤ d →
      (12 * Mγ * L / ((k : ℝ) * d * βStar)) * ‖z 0 - xStar‖ ^ 2 ≤ ε := fun d hd ↦ by
    have hd_pos : 0 < d := lt_of_lt_of_le hk_pos hd
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (k : ℝ) * d * βStar)]
    have : (k : ℝ) ^ 2 ≤ (k : ℝ) * d := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ βStar * ε)]
  exact ⟨hlast.trans (hbound ((k : ℝ) + 1) (by linarith)),
    havg.trans (hbound ((k : ℝ) + 3) (by linarith))⟩

/-- Fixed-`τ` AC-FGM convergence and iterate boundedness under local gradient smoothness: when `f`
is convex on `H` and has locally Lipschitz gradients on bounded subsets of `H`, the fixed-`τ`
AC-FGM trajectory `{x t}` is bounded and admits `Lbar > 0` uniformly bounding `runningMaxLip` with
`O(Lbar / k^2)` last-iterate and averaged-iterate rates. -/
theorem acfgm_smooth_locally_smooth_cor1 {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hβ1 : β 1 = 0)
    (hβ_eq : ∀ t, 2 ≤ t → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ_ge : ∀ t, 2 ≤ t → τ t = (t : ℝ) / 2)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : η 3 = minDiv (η 2) 1 (4 * smoothLocalLip f g x 2))
    (hη4 : ∀ t, 4 ≤ t → η t = minDiv (((t : ℝ) / ((t - 1 : ℕ) : ℝ)) * η (t - 1))
      ((t - 1 : ℕ) : ℝ) (8 * smoothLocalLip f g x (t - 1))) :
    Bornology.IsBounded (Set.range x) ∧
      ∃ Lbar > 0, (∀ t, runningMaxLip βStar (η 1) (smoothLocalLip f g x) t ≤ Lbar) ∧
        ∀ k, 1 ≤ k →
          acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
            (12 * Lbar / ((k : ℝ) * ((k : ℝ) + 1))) *
              ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
                η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ∧
          acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
            (12 * Lbar / ((k : ℝ) * ((k : ℝ) + 3))) *
              ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
                η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  have hg : IsSubgradOn f g X := isSubgradOn_of_locally_smooth hf hloc
  have hg_univ : IsSubgradOn f g Set.univ := isSubgradOn_of_locally_smooth hf hloc
  obtain ⟨hβ_lt, _, _, _, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_fixed_setup hseq hX hg hβ_le hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have hx_bd : Bornology.IsBounded (Set.range x) :=
    (acfgm_smooth_locally_smooth_seq_bounded hxStar hmin hseq hX hh hf hloc hβ_pos hβ_lt hτ1 hτ_nn
      hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step).2.2
  obtain ⟨L, hL_pos, hlip, hcoc⟩ :=
    exists_lipschitz_and_cocoercive_on_bounded_of_locally_smooth hf hloc hx_bd
  set Lbar : ℝ := max (1 / (4 * (1 - βStar) * η 1)) L
  have hLbar_pos : 0 < Lbar := lt_of_lt_of_le hL_pos (le_max_right _ _)
  have hhat_le : ∀ t, runningMaxLip βStar (η 1) (smoothLocalLip f g x) t ≤ Lbar := fun t ↦
    runningMaxLip_le_of_forall_le (le_max_left _ _) fun s hs1 _ ↦ le_trans (by
      rcases eq_or_lt_of_le hs1 with rfl | hs2
      · rw [smoothLocalLip_one]
        by_cases h0 : ‖x 1 - x 0‖ = 0
        · rw [h0, div_zero]; exact hL_pos.le
        · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr
            (hlip (x 1) ⟨1, rfl⟩ (x 0) ⟨0, rfl⟩)
      · exact smoothLocalLip_le_of_cocoercive hs2 hL_pos.le
          (hg_univ.bregmanRes_nonneg (Set.mem_univ _) (Set.mem_univ _))
          (hcoc (x s) ⟨s, rfl⟩ (x (s - 1)) ⟨s - 1, rfl⟩)) (le_max_right _ _)
  have hbr_nn := acfgm_smooth_locally_smooth_bracket_nonneg hxStar hmin hseq hX hh hf hloc hβ_pos
    hβ_lt hτ1 hβ1 (hβ_eq 2 le_rfl) hη1_pos (hη_pos 2 (by omega)) hη2_step hη2_lip
  have hbr2_nn : 0 ≤ (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 := by
    rw [smooth_bracket_scale_eq] at hbr_nn; linarith
  refine ⟨hx_bd, Lbar, hLbar_pos, hhat_le, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlast0 := acfgm_smooth_cor1_last_iterate_le_of_bregman hxStar hmin hk hseq hX hh hf hloc
    hβ_pos hβ_le hβ1 (fun t ht _ ↦ hβ_eq t ht) hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  have havg0 := acfgm_smooth_cor1_avg_uniform_le_of_bregman hxStar hmin hk hseq hX hh hf hloc
    hβ_pos hβ_le hβ1 (fun t ht _ ↦ hβ_eq t ht) hη1_pos hτ1 hτ_ge hη2 hη3 hη4
  exact ⟨hlast0.trans (by gcongr; exact hhat_le k), havg0.trans (by gcongr; exact hhat_le k)⟩

end SmoothCor1

/-! ### Corollary 2: Adaptive-`τ` stepsize policy -/

section SmoothCor2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma smooth_adaptive_setup {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {α βStar : ℝ}
    (hseq : IsACFGMSeq X h g β η τ x y z) (hX : Convex ℝ X) (hg : IsSubgradOn f g X)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    let L := smoothLocalLip f g x
    βStar < 1 ∧ (∀ t, 1 ≤ t → 0 ≤ L t) ∧
      (∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar (η 1) L t) ∧
      (∀ t, 1 ≤ t → τ t = acfgmAdaptiveTau α βStar (η 1) L t) ∧
      (∀ t, 2 ≤ t → 0 ≤ τ t) ∧ (∀ t, 1 ≤ t → 0 < η t) ∧
      (η 2 ≤ (1 - βStar) * η 1) ∧ (4 * L 1 * η 2 ≤ 1) ∧
      (∀ t, 3 ≤ t → η t ≤ 2 * (1 - βStar) ^ 2 * η (t - 1)) ∧
      (∀ t, 3 ≤ t → 4 * L (t - 1) * η t ≤ τ (t - 1)) ∧
      (∀ t, 3 ≤ t → τ (t - 1) * η t ≤ (τ (t - 2) + 1) * η (t - 1)) := by
  intro L
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have h1mα : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hjoint :
      ∀ t : ℕ, x t ∈ X ∧ (1 ≤ t → 0 ≤ L t ∧ 0 < η t ∧ 0 ≤ τ t) ∧ (2 ≤ t → 1 ≤ τ t) := fun t ↦ by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      match t with
      | 0 => exact ⟨by rw [hseq.x_zero]; exact hseq.z_zero_mem, fun h ↦ by omega, fun h ↦ by omega⟩
      | 1 =>
        have hx1 : x 1 ∈ X := by rw [hseq.x_one_of_tau_one_zero hτ1]; exact hseq.z_mem le_rfl
        exact ⟨hx1, fun _ ↦ ⟨smoothLocalLip_nonneg hg hx1 (ih 0 (by omega)).1, hη1_pos, hτ1.ge⟩,
          fun h ↦ by omega⟩
      | 2 =>
        have hx1 := (ih 1 (by omega)).1; have hL1 := ((ih 1 (by omega)).2.1 le_rfl).1
        have hx2 : x 2 ∈ X := by
          rw [hseq.x_step (by omega), show (2 : ℕ) - 1 = 1 by omega, hτ2, smul_add, smul_smul]
          exact hX (hseq.z_mem (by omega)) hx1 (by norm_num) (by norm_num) (by norm_num)
        exact ⟨hx2, fun _ ↦ ⟨smoothLocalLip_nonneg hg hx2 hx1,
          by rw [hη2]; exact minDiv_pos (mul_pos h1mβ hη1_pos) zero_lt_one (by linarith),
          by rw [hτ2]; norm_num⟩, fun _ ↦ by rw [hτ2]⟩
      | n + 3 =>
        have hp1 := ih (n + 2) (by omega); have hp2 := ih (n + 1) (by omega)
        have hηp : 0 < η (n + 2) := (hp1.2.1 (by omega)).2.1
        have hLp : 0 ≤ L (n + 2) := (hp1.2.1 (by omega)).1
        have hτp1 : 1 ≤ τ (n + 2) := hp1.2.2 (by omega)
        have hτp_pos : 0 < τ (n + 2) := by linarith
        have hτp2_nn : 0 ≤ τ (n + 1) := (hp2.2.1 (by omega)).2.2
        have hη_pos : 0 < η (n + 3) := by
          rw [hη3 (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega,
            show n + 3 - 2 = n + 1 by omega]
          exact minDiv_pos (lt_min (by linarith) (mul_pos (div_pos (by linarith) hτp_pos) hηp))
            hτp_pos (by linarith)
        have hτ_ge : 1 ≤ τ (n + 3) := by
          rw [hτ3 (n + 3) (by omega), show n + 3 - 1 = n + 2 by omega]
          linarith [show 0 ≤ 2 * (1 - α) * η (n + 3) * L (n + 2) / τ (n + 2) by positivity]
        have hx_mem : x (n + 3) ∈ X := by
          rw [hseq.x_step (by omega), show n + 3 - 1 = n + 2 by omega, smul_add, smul_smul]
          have hden : 0 < 1 + τ (n + 3) := by linarith
          exact hX (hseq.z_mem (by omega)) hp1.1 (inv_nonneg.mpr hden.le)
            (mul_nonneg (inv_nonneg.mpr hden.le) (by linarith)) (by field_simp [hden.ne'])
        exact ⟨hx_mem, fun _ ↦ ⟨smoothLocalLip_nonneg hg hx_mem hp1.1, hη_pos, by linarith⟩,
          fun _ ↦ hτ_ge⟩
  have hL_nn : ∀ t, 1 ≤ t → 0 ≤ L t := fun t ht ↦ ((hjoint t).2.1 ht).1
  have hpair := eq_acfgmAdaptive_of_rec (α := α) (β := βStar) (η₁ := η 1) (L := L)
    rfl hτ1 hη2 hτ2 hη3 hτ3
  have hη_eq : ∀ t, 1 ≤ t → η t = acfgmAdaptiveEta α βStar (η 1) L t := fun t ht ↦ (hpair t ht).1
  have hτ_eq : ∀ t, 1 ≤ t → τ t = acfgmAdaptiveTau α βStar (η 1) L t := fun t ht ↦ (hpair t ht).2
  have hcond1 := acfgmAdaptiveEta_cond1 (α := α) (β := βStar) (η₁ := η 1) hL_nn
  refine ⟨hβ_lt, hL_nn, hη_eq, hτ_eq, fun t ht ↦ ((hjoint t).2.1 (by omega)).2.2,
    fun t ht ↦ ((hjoint t).2.1 ht).2.1,
    by rw [hη_eq 2 (by omega)]; exact hcond1.1, by rw [hη_eq 2 (by omega)]; exact hcond1.2,
    fun t ht ↦ by
      rw [hη_eq t (by omega), hη_eq (t - 1) (by omega)]
      exact (acfgmAdaptiveEta_cond4 hα0 hα1 hη1_pos hβ_le hL_nn ht).1,
    fun t ht ↦ by
      rw [hη_eq t (by omega), hτ_eq (t - 1) (by omega)]
      exact (acfgmAdaptiveEta_cond4 hα0 hα1 hη1_pos hβ_le hL_nn ht).2.1,
    fun t ht ↦ by
      rw [hτ_eq (t - 1) (by omega), hη_eq t (by omega), hτ_eq (t - 2) (by omega),
        hη_eq (t - 1) (by omega)]
      exact (acfgmAdaptiveEta_cond4 hα0 hα1 hη1_pos hβ_le hL_nn ht).2.2⟩

private theorem acfgm_smooth_cor2_last_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {α βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 2 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
          ((α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  obtain ⟨hβ_lt, hL_nn, hη_eq, hτ_eq, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_adaptive_setup hseq hX (isSubgradOn_of_locally_smooth hf hloc)
      hα0 hα1 hβ_le hη1_pos hτ1 hτ2 hη2 hη3 hτ3
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd1 : 0 < α * (k : ℝ) + 4 - 2 * α := by nlinarith
  have hd2 : 0 < α * (k : ℝ) + 3 - 2 * α := by nlinarith
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have hinv := smooth_last_bound_of_prod_lb
    (P₀ := (α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α) /
      (24 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k))
    hxStar hmin (by omega) hseq hX hh hf hloc hβ_pos hβ_lt hτ1 hτ_nn hβ1 hβ_eq hη_pos hη2_step
    hη2_lip hη_step hη_lip hτ_step (by positivity)
    (by rw [hτ_eq k (by omega), hη_eq (k + 1) (by omega)]
        exact acfgmAdaptive_prod_lower_bound hα0 hα1 hη1_pos hβ_le hL_nn hk)
  rwa [show ((α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α) /
      (24 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k))⁻¹ * (1 / 2) =
      12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
        ((α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α)) by
      field_simp [hhat_pos.ne', hd1.ne', hd2.ne']; ring] at hinv

private theorem acfgm_smooth_cor2_last_iterate_le_one_of_bregman {X : Set H} {h f : H → ℝ}
    {g : H → H} {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hβ1 : β 1 = 0) (hβ2 : β 2 = βStar)
    (hη1_pos : 0 < η 1) (hτ1 : τ 1 = 0)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1)) :
    acfgmCompositeObj f h (x 1) - acfgmCompositeObj f h xStar ≤
      (2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  have hg : IsSubgradOn f g X := isSubgradOn_of_locally_smooth hf hloc
  have hL1_nn : 0 ≤ smoothLocalLip f g x 1 := smoothLocalLip_nonneg hg
    (by rw [hseq.x_one_of_tau_one_zero hτ1]; exact hseq.z_mem le_rfl)
    (by rw [hseq.x_zero]; exact hseq.z_zero_mem)
  have hη2_pos : 0 < η 2 := by
    rw [hη2]; exact minDiv_pos (mul_pos (sub_pos.mpr hβ_lt) hη1_pos) zero_lt_one (by linarith)
  have hlast := acfgm_smooth_locally_smooth_last_iterate_le (k := 1) hxStar hmin le_rfl hseq hX hh
    hf hloc hβ_pos hβ_lt hτ1 (fun _ ht1 ht2 ↦ by omega) hβ1
    (fun t ht1 ht2 ↦ (by omega : t = 2) ▸ hβ2)
    (fun t ht1 ht2 ↦ by rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl <;> assumption)
    (by rw [hη2]; exact minDiv_le_left _ _ _)
    (by rw [hη2]; exact mul_minDiv_le _ zero_le_one (by linarith))
    (fun _ ht1 ht2 ↦ by omega) (fun _ ht1 ht2 ↦ by omega) (fun _ ht1 ht2 ↦ by omega)
  have hη2_eq : η 2 = 1 / (4 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1) := by
    rw [hη2, minDiv_eq_inv_four_max hη1_pos hβ_lt hL1_nn, runningMaxLip_succ, runningMaxLip_zero]
  rw [hτ1, zero_add, one_mul, smooth_bracket_scale_eq, ← mul_assoc,
    show (η 2)⁻¹ * (1 / 2) = 2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1 by
      rw [hη2_eq, one_div, inv_inv]; ring] at hlast
  exact hlast

private theorem acfgm_smooth_cor2_avg_iterate_le_of_bregman {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {α βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h) (hf : ConvexOn ℝ Set.univ f)
    (hloc : ∀ s : Set H, Bornology.IsBounded s → ∃ L, Optimization.HasHolderGradOn 1 L f g s)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (6 / ∑ t ∈ Finset.Icc 1 k,
          (3 + α * ((t : ℝ) - 2)) / runningMaxLip βStar (η 1) (smoothLocalLip f g x) t) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ∧
      (6 / ∑ t ∈ Finset.Icc 1 k,
          (3 + α * ((t : ℝ) - 2)) / runningMaxLip βStar (η 1) (smoothLocalLip f g x) t) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) := by
  obtain ⟨hβ_lt, hL_nn, hη_eq, _, hτ_nn, hη_pos, hη2_step, hη2_lip, hη_step, hη_lip, hτ_step⟩ :=
    smooth_adaptive_setup hseq hX (isSubgradOn_of_locally_smooth hf hloc)
      hα0 hα1 hβ_le hη1_pos hτ1 hτ2 hη2 hη3 hτ3
  set A : ℝ := ∑ t ∈ Finset.Icc 1 k,
    (3 + α * ((t : ℝ) - 2)) / runningMaxLip βStar (η 1) (smoothLocalLip f g x) t
  have hA_pos : 0 < A := Finset.sum_pos (fun t ht ↦ by
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp ht).1
    have hnum : 0 < 3 + α * ((t : ℝ) - 2) := by nlinarith
    have hhat := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) t; positivity)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hsum_lb : A / 12 ≤ ∑ t ∈ Finset.Icc 2 (k + 1), η t := by
    rw [show A / 12 = ∑ t ∈ Finset.Icc 1 k,
        (3 + α * ((t : ℝ) - 2)) / (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) t) by
      simp only [A, Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (acfgmAdaptive_sum_lower_bound hα0 hα1 hη1_pos hβ_le hL_nn k).trans_eq
      (Finset.sum_congr rfl fun t ht ↦ (hη_eq t (by have := (Finset.mem_Icc.mp ht).1; omega)).symm)
  have hinv := smooth_avg_bound_of_sum_lb hxStar hmin hk hseq hX hh hf hloc hβ_pos hβ_lt hτ1
    hτ_nn hβ1 hβ_eq hη_pos hη2_step hη2_lip hη_step hη_lip hτ_step (by positivity) hsum_lb
  rw [show (A / 12)⁻¹ * (1 / 2) = 6 / A by field_simp [hA_pos.ne']; ring] at hinv
  have hbr_nn := acfgm_smooth_locally_smooth_bracket_nonneg hxStar hmin hseq hX hh hf hloc hβ_pos
    hβ_lt hτ1 hβ1 (hβ_eq 2 le_rfl (by omega)) hη1_pos (hη_pos 2 (by omega)) hη2_step hη2_lip
  have hbr2_nn : 0 ≤ (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 := by
    rw [smooth_bracket_scale_eq] at hbr_nn; linarith
  have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
  have hsum_lin : ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, (3 + α * ((t : ℝ) - 2)) =
      (6 * (n : ℝ) + α * (n : ℝ) * ((n : ℝ) - 3)) / 2 := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]; push_cast; ring
  have hA_lb : (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) /
      (2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k) ≤ A := by
    rw [show (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) /
        (2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k) =
        ∑ t ∈ Finset.Icc 1 k, (3 + α * ((t : ℝ) - 2)) /
          runningMaxLip βStar (η 1) (smoothLocalLip f g x) k by
      rw [← Finset.sum_div, hsum_lin k]; ring]
    refine Finset.sum_le_sum fun t ht ↦ div_le_div_of_nonneg_left
      (by have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp ht).1; nlinarith)
      (runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) t)
      (runningMaxLip_mono βStar (η 1) (smoothLocalLip f g x) (Finset.mem_Icc.mp ht).2)
  have hdenom_pos : 0 < 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith [acfgmAdaptive_quad_denom_ge hα1 hk]
  have hcoef_le : 6 / A ≤ 12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
      (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) :=
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by positivity) hA_lb).trans_eq
      (by field_simp [hhat_pos.ne', hdenom_pos.ne']; ring)
  exact ⟨hinv, mul_le_mul_of_nonneg_right hcoef_le hbr2_nn⟩

/-- Last-iterate convergence rate for smooth AC-FGM on a convex `L`-smooth objective `f` under the
adaptive-`τ` stepsize schedule for all `2 ≤ k` and `α ∈ [0, 1]`. -/
theorem acfgm_smooth_cor2_last_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L α βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 2 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    acfgmCompositeObj f h (x k) - acfgmCompositeObj f h xStar ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
          ((α * (k : ℝ) + 4 - 2 * α) * (α * (k : ℝ) + 3 - 2 * α))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_cor2_last_iterate_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hα0 hα1 hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ2 hη2 hη3 hτ3

/-- Sharp `k = 1` last-iterate bound for smooth AC-FGM on a convex `L`-smooth objective `f` under
the adaptive-`τ` stepsize schedule, giving coefficient
`2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1`. -/
theorem acfgm_smooth_cor2_last_iterate_le_one {X : Set H} {h f : H → ℝ} {g : H → H}
    {β η τ : ℕ → ℝ} {x y z : ℕ → H} {xStar : H} {L βStar : ℝ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hβ_pos : 0 < βStar) (hβ_lt : βStar < 1) (hβ1 : β 1 = 0) (hβ2 : β 2 = βStar)
    (hη1_pos : 0 < η 1) (hτ1 : τ 1 = 0)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1)) :
    acfgmCompositeObj f h (x 1) - acfgmCompositeObj f h xStar ≤
      (2 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) 1) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_cor2_last_iterate_le_one_of_bregman hxStar hmin hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hβ_pos hβ_lt hβ1 hβ2 hη1_pos hτ1 hη2

/-- Averaged-iterate convergence bounds (both the local-smoothness sum bound and the uniform
running-maximum bound) for smooth AC-FGM on a convex `L`-smooth objective `f` under the
adaptive-`τ` stepsize schedule for all `1 ≤ k` and `α ∈ [0, 1]`. -/
theorem acfgm_smooth_cor2_avg_iterate_le {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L α βStar : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar) (hη1_pos : 0 < η 1)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (6 / ∑ t ∈ Finset.Icc 1 k,
          (3 + α * ((t : ℝ) - 2)) / runningMaxLip βStar (η 1) (smoothLocalLip f g x) t) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ∧
      (6 / ∑ t ∈ Finset.Icc 1 k,
          (3 + α * ((t : ℝ) - 2)) / runningMaxLip βStar (η 1) (smoothLocalLip f g x) t) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) ≤
      (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
          η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2) :=
  acfgm_smooth_cor2_avg_iterate_le_of_bregman hxStar hmin hk hseq hX hh hf
    (fun _ _ ↦ ⟨L, Optimization.HasHolderGradOn.of_hasLipschitzGrad hsmooth⟩)
    hα0 hα1 hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ2 hη2 hη3 hτ3

/-- Oracle complexity under the adaptive-`τ` stepsize schedule with well-scaled initial stepsize
`5 * η 1 * smoothLocalLip f g x 1 ≤ 2` and `(η 1)⁻¹ ≤ C₀ * L`: yields `O(√(L ‖z₀ - x*‖² / ε))`
iterations for `α ∈ (0, 1]` and `O(L ‖z₀ - x*‖² / ε)` iterations for `α = 0`. -/
theorem acfgm_smooth_cor2_oracle_complexity {X : Set H} {h f : H → ℝ} {g : H → H} {β η τ : ℕ → ℝ}
    {x y z : ℕ → H} {xStar : H} {L α βStar C₀ ε : ℝ} {k : ℕ}
    (hxStar : xStar ∈ X) (hmin : IsMinOn (acfgmCompositeObj f h) X xStar)
    (hk : 1 ≤ k) (hε : 0 < ε) (hseq : IsACFGMSeq X h g β η τ x y z)
    (hX : Convex ℝ X) (hh : ConvexOn ℝ X h)
    (hf : ConvexOn ℝ Set.univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < βStar) (hβ_le : βStar ≤ 1 - Real.sqrt 6 / 3)
    (hβ1 : β 1 = 0) (hβ_eq : ∀ t, 2 ≤ t → t ≤ k + 1 → β t = βStar)
    (hL_pos : 0 < L) (hη1_pos : 0 < η 1)
    (hη1_inv : (η 1)⁻¹ ≤ C₀ * L) (hη1_hi : 5 * η 1 * smoothLocalLip f g x 1 ≤ 2)
    (hτ1 : τ 1 = 0) (hτ2 : τ 2 = 1)
    (hη2 : η 2 = minDiv ((1 - βStar) * η 1) 1 (4 * smoothLocalLip f g x 1))
    (hη3 : ∀ t, 3 ≤ t → η t = minDiv
      (min ((4 / 3 : ℝ) * η (t - 1)) (((τ (t - 2) + 1) / τ (t - 1)) * η (t - 1)))
      (τ (t - 1)) (4 * smoothLocalLip f g x (t - 1)))
    (hτ3 : ∀ t, 3 ≤ t → τ t = τ (t - 1) + α / 2 +
      2 * (1 - α) * η t * smoothLocalLip f g x (t - 1) / τ (t - 1)) :
    let M₀ := max (C₀ / (4 * (1 - βStar))) 1
    (0 < α → Real.sqrt (12 * M₀ * L * ‖z 0 - xStar‖ ^ 2 / (α * βStar * ε)) ≤ (k : ℝ) →
        acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤ ε) ∧
      (α = 0 → 2 * M₀ * L * ‖z 0 - xStar‖ ^ 2 / (βStar * ε) ≤ (k : ℝ) →
        acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤ ε) := by
  intro M₀
  have hβ_lt : βStar < 1 := lt_of_le_of_lt hβ_le one_sub_sqrt_six_div_three_lt_one
  have h1mβ : 0 < 1 - βStar := sub_pos.mpr hβ_lt
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have havg_pair := acfgm_smooth_cor2_avg_iterate_le hxStar hmin hk hseq hX hh hf hsmooth hα0 hα1
    hβ_pos hβ_le hβ1 hβ_eq hη1_pos hτ1 hτ2 hη2 hη3 hτ3
  have havg_le := havg_pair.1.trans havg_pair.2
  have hhat_le : runningMaxLip βStar (η 1) (smoothLocalLip f g x) k ≤ M₀ * L := by
    refine runningMaxLip_le_of_forall_le ?_ (fun s hs1 _ ↦
      (smoothLocalLip_le_of_hasLipschitzGrad hf hsmooth x hs1).trans
        (by nlinarith [le_max_right (C₀ / (4 * (1 - βStar))) 1]))
    have h1 : 1 / (4 * (1 - βStar) * η 1) = (1 / (4 * (1 - βStar))) * (η 1)⁻¹ := by
      field_simp [h1mβ.ne', hη1_pos.ne']
    have h2 : (1 / (4 * (1 - βStar))) * (η 1)⁻¹ ≤ (C₀ / (4 * (1 - βStar))) * L :=
      (mul_le_mul_of_nonneg_left hη1_inv (by positivity)).trans_eq (by ring)
    exact (h1.le.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hL_pos.le)
  have hη2_pos : 0 < η 2 := by
    rw [hη2]
    have hL1_nn : 0 ≤ smoothLocalLip f g x 1 := by rw [smoothLocalLip_one]; positivity
    exact minDiv_pos (mul_pos h1mβ hη1_pos) zero_lt_one (by linarith)
  have hdrop : (1 / βStar) * ‖z 0 - xStar‖ ^ 2 +
      η 2 * (5 * smoothLocalLip f g x 1 / 2 - 1 / η 1) * ‖z 1 - z 0‖ ^ 2 ≤
      (1 / βStar) * ‖z 0 - xStar‖ ^ 2 := by
    have hneg : 5 * smoothLocalLip f g x 1 / 2 - 1 / η 1 ≤ 0 := by
      have : 5 * smoothLocalLip f g x 1 / 2 ≤ 1 / η 1 := (le_div_iff₀ hη1_pos).mpr (by linarith)
      linarith
    nlinarith [sq_nonneg ‖z 1 - z 0‖, mul_nonpos_of_nonneg_of_nonpos hη2_pos.le hneg]
  have hdenom_pos : 0 < 6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3) := by
    nlinarith [acfgmAdaptive_quad_denom_ge hα1 hk]
  have hrate : acfgmCompositeObj f h (acfgmAvgIterate η τ x k) - acfgmCompositeObj f h xStar ≤
      (12 * M₀ * L / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) := by
    have hhat_pos := runningMaxLip_pos hβ_lt hη1_pos (smoothLocalLip f g x) k
    have h1 := havg_le.trans (mul_le_mul_of_nonneg_left hdrop (by positivity))
    have h2 : (12 * runningMaxLip βStar (η 1) (smoothLocalLip f g x) k /
          (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) * ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) ≤
        (12 * (M₀ * L) / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) := by gcongr
    exact (h1.trans h2).trans_eq (by ring)
  refine ⟨fun hα_pos hk_lb ↦ ?_, fun hα_eq hk_lb ↦ ?_⟩
  · have hsq : 12 * M₀ * L * ‖z 0 - xStar‖ ^ 2 / (α * βStar * ε) ≤ (k : ℝ) ^ 2 := by
      have hnn : 0 ≤ 12 * M₀ * L * ‖z 0 - xStar‖ ^ 2 / (α * βStar * ε) := by positivity
      simpa [Real.sq_sqrt hnn] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hk_lb 2
    have hmul : 12 * M₀ * L * ‖z 0 - xStar‖ ^ 2 ≤ α * (k : ℝ) ^ 2 * βStar * ε := by
      have := (div_le_iff₀ (by positivity : 0 < α * βStar * ε)).mp hsq; linarith
    have hle_den := acfgmAdaptive_quad_denom_ge hα1 hk
    have hbound : (12 * M₀ * L / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) ≤ ε := by
      rw [show (12 * M₀ * L / (6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3))) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) =
          12 * M₀ * L * ‖z 0 - xStar‖ ^ 2 /
            ((6 * (k : ℝ) + α * (k : ℝ) * ((k : ℝ) - 3)) * βStar) by
          field_simp [hdenom_pos.ne', hβ_pos.ne'],
        div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hle_den (by positivity : 0 ≤ βStar * ε)]
    exact hrate.trans hbound
  · subst hα_eq
    have hmul : 2 * M₀ * L * ‖z 0 - xStar‖ ^ 2 ≤ (k : ℝ) * βStar * ε := by
      have := (div_le_iff₀ (by positivity : 0 < βStar * ε)).mp hk_lb; linarith
    have hbound : (12 * M₀ * L / (6 * (k : ℝ) + 0 * (k : ℝ) * ((k : ℝ) - 3))) *
        ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) ≤ ε := by
      rw [show (12 * M₀ * L / (6 * (k : ℝ) + 0 * (k : ℝ) * ((k : ℝ) - 3))) *
          ((1 / βStar) * ‖z 0 - xStar‖ ^ 2) =
          2 * M₀ * L * ‖z 0 - xStar‖ ^ 2 / ((k : ℝ) * βStar) by
        field_simp [hk_pos.ne', hβ_pos.ne']; ring,
        div_le_iff₀ (by positivity)]
      linarith
    exact hrate.trans hbound

end SmoothCor2

end Papers.arxiv_2310_10082

end
