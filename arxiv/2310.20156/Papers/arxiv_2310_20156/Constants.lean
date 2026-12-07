module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Alternating Proximity Mapping
   Method for Strongly Convex-Strongly Concave Saddle-Point Problems", arXiv:2310.20156 (v1),
   https://arxiv.org/abs/2310.20156. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Parameter Selection and Infimum/Supremum Bounds for APMM

Existence and infimum/supremum inequalities for constant step sizes `τ, σ > 0`, extrapolation
parameters `α > 0` and `β ≥ 0`, and auxiliary Young-inequality weights `η₁, η₂, η₃, η₄ > 0`
for the alternating proximal mapping method (APMM) on strongly convex–strongly concave saddle-point
problems, parametrized over any nonnegative operator-norm bound `normK ≥ 0` (covering both
`normK = 0` and `normK > 0`).

## Main declarations

- `Papers.arxiv_2310_20156.exists_stepSizes_of_pos`: existence of small positive `τ, σ` with
  `normK ^ 2 < (ζ * μ + 1 / τ) / σ` and `normK ^ 2 < (ζ * ν + 1 / σ) / τ`.
- `Papers.arxiv_2310_20156.exists_extrapol_alpha_of_lt`,
  `Papers.arxiv_2310_20156.extrapol_alpha_iSup_mul_lt_one`,
  `Papers.arxiv_2310_20156.extrapol_alpha_iSup_seq_mul_lt_one`: existence of `α ∈ (0, 1)`
  satisfying the strong-convexity lower bounds and `α * τ * σ * normK ^ 2 < 1`, plus
  constant-sequence `⨆` bounds.
- `Papers.arxiv_2310_20156.exists_extrapol_beta_of_lt`: existence of `β ≥ 0` satisfying the
  primal extrapolation bound.
- `Papers.arxiv_2310_20156.strongConvexity_nu_ge_of_alpha_ge`,
  `Papers.arxiv_2310_20156.strongConvexity_nu_ge_of_alpha_ge_norm`,
  `Papers.arxiv_2310_20156.strongConvexity_nu_ge_of_alpha_ge_normSq`,
  `Papers.arxiv_2310_20156.strongConvexity_nu_ge_of_alpha_ge_seq_norm`,
  `Papers.arxiv_2310_20156.strongConvexity_nu_ge_of_alpha_ge_seq_normSq`: dual strong-convexity
  `⨅`/`⨆` lower bounds for both `normK` and `normK ^ 2`.
- `Papers.arxiv_2310_20156.exists_eta4_of_lt`, `Papers.arxiv_2310_20156.eta4_iSup_le`,
  `Papers.arxiv_2310_20156.inv_iSup_sigma_sub_eta4_pos`,
  `Papers.arxiv_2310_20156.eta4_iSup_seq_le`,
  `Papers.arxiv_2310_20156.inv_iSup_sigma_seq_sub_eta4_pos`: existence of `η₄ ≥ τ` with
  `α * σ * η₄ * normK ^ 2 < 1` and `⨆` consequences.
- `Papers.arxiv_2310_20156.exists_eta3_norm`,
  `Papers.arxiv_2310_20156.strongConvexity_mu_ge_of_eta3_norm`,
  `Papers.arxiv_2310_20156.strongConvexity_mu_ge_of_eta3_seq_norm`,
  `Papers.arxiv_2310_20156.exists_eta3_normSq`,
  `Papers.arxiv_2310_20156.strongConvexity_mu_ge_of_eta3_normSq`,
  `Papers.arxiv_2310_20156.strongConvexity_mu_ge_of_eta3_seq_normSq`: existence of `η₃ > 0` and
  primal strong-convexity `⨅`/`⨆` lower bounds in both the `‖K‖` and `‖K‖ ^ 2` regimes.
- `Papers.arxiv_2310_20156.exists_eta1_norm`,
  `Papers.arxiv_2310_20156.eta1_eta3_norm_le_inv_iSup_sigma`,
  `Papers.arxiv_2310_20156.eta1_eta3_norm_le_inv_iSup_sigma_seq`,
  `Papers.arxiv_2310_20156.exists_eta1_normSq`,
  `Papers.arxiv_2310_20156.eta1_eta3_inv_sum_le_inv_iSup_sigma`,
  `Papers.arxiv_2310_20156.eta1_eta3_inv_sum_le_inv_iSup_sigma_seq`: existence of `η₁ > 0` and
  dual step-size `⨆` bounds in both the `‖K‖` and repaired `‖K‖ ^ 2` regimes.
- `Papers.arxiv_2310_20156.exists_eta2_norm`,
  `Papers.arxiv_2310_20156.eta2_norm_le_alpha_div_iSup_tau`,
  `Papers.arxiv_2310_20156.eta2_norm_le_alpha_div_iSup_tau_seq`,
  `Papers.arxiv_2310_20156.exists_eta2_normSq`,
  `Papers.arxiv_2310_20156.eta2_normSq_le_inv_iSup_tau`,
  `Papers.arxiv_2310_20156.eta2_normSq_le_inv_iSup_tau_seq`: existence of `η₂ > 0` and primal
  step-size `⨆` bounds in both the `‖K‖` and repaired `‖K‖ ^ 2` regimes.
- `Papers.arxiv_2310_20156.exists_eta_of_const_params_norm`,
  `Papers.arxiv_2310_20156.exists_eta_of_const_params_normSq`,
  `Papers.arxiv_2310_20156.exists_const_apmm_params_norm`,
  `Papers.arxiv_2310_20156.exists_const_apmm_params_normSq`: joint parameter-existence helpers.

## Source correspondence

Formalizes `Lemma 2.2` and the constant-parameter selection
steps used in `Corollaries 3.1, 3.2, and 4.1` of
`ccspp_proximity_stronglyconvex.tex` (`arXiv:2310.20156v1`, lines 904–1038):

- `Lemma 2.2(i)` (`ccspp_proximity_stronglyconvex.tex:920-923`): `exists_stepSizes_of_pos`.
- `Lemma 2.2(ii)` (`ccspp_proximity_stronglyconvex.tex:924-932`): `exists_extrapol_alpha_of_lt`,
  `extrapol_alpha_iSup_mul_lt_one`, `extrapol_alpha_iSup_seq_mul_lt_one`.
- `Lemma 2.2(iii)` (`ccspp_proximity_stronglyconvex.tex:934-939`): `exists_extrapol_beta_of_lt`.
- `Lemma 2.2(iv)` (`ccspp_proximity_stronglyconvex.tex:941-949`):
  `strongConvexity_nu_ge_of_alpha_ge`, `strongConvexity_nu_ge_of_alpha_ge_norm`,
  `strongConvexity_nu_ge_of_alpha_ge_normSq`.
- `Lemma 2.2(v)` (`ccspp_proximity_stronglyconvex.tex:951-956`): `exists_eta4_of_lt`,
  `eta4_iSup_le`, `inv_iSup_sigma_sub_eta4_pos`.
- `Lemma 2.2(vi)(a)–(b)` (`ccspp_proximity_stronglyconvex.tex:964-988`):
  `exists_eta3_norm`, `strongConvexity_mu_ge_of_eta3_norm`, `exists_eta3_normSq`,
  `strongConvexity_mu_ge_of_eta3_normSq`.
- `Lemma 2.2(vii)–(viii)` (`ccspp_proximity_stronglyconvex.tex:1000-1019`; (viii) repaired):
  `exists_eta1_norm`, `eta1_eta3_norm_le_inv_iSup_sigma`, `exists_eta1_normSq`,
  `eta1_eta3_inv_sum_le_inv_iSup_sigma`.
- `Lemma 2.2(ix)–(x)` (`ccspp_proximity_stronglyconvex.tex:1021-1036`; (x) repaired):
  `exists_eta2_norm`, `eta2_norm_le_alpha_div_iSup_tau`, `exists_eta2_normSq`,
  `eta2_normSq_le_inv_iSup_tau`.

## Formalization Notes

Two statement discrepancies in `Lemma 2.2` of `arXiv:2310.20156v1`
are repaired here so that every declaration holds for all `normK ≥ 0`:

1. **`Lemma 2.2(viii)` (`ccspp_proximity_stronglyconvex.tex:1016`)**: The compiled statement writes
   `η₁ ≥ σ * η₃ / (η₃ - σ * ‖K‖)`, which fails when `‖K‖ ≠ 1` (for instance, `‖K‖ = 2`,
   `σ = 1`, `α = 1 / 8`, `τ = 1`, `η₃ = 2.1` satisfies `1 - α * τ * σ * ‖K‖ ^ 2 = 1 / 2 > 0`
   and `η₃ > 2 = σ / (1 - α * τ * σ * ‖K‖ ^ 2)`, but `η₁ ≥ 2.1 / 0.1 = 21` forces
   `α * τ * η₁ * ‖K‖ ^ 2 ≥ 10.5 > 1`). The source proof (`ccspp_proximity_stronglyconvex.tex:1192`)
   and `Corollaries 3.2 and 4.1` (`ccspp_proximity_stronglyconvex.tex:2379, 3218`) use
   `η₁ ≥ σ * η₃ / (η₃ - σ)`, which is formalized in `exists_eta1_normSq` and
   `eta1_eta3_inv_sum_le_inv_iSup_sigma`.
2. **`Lemma 2.2(x)` (`ccspp_proximity_stronglyconvex.tex:1033`)**: The compiled statement writes
   `η₂ ≥ τ / (α - τ * η₁ * ‖K‖ * α ^ 2)` (missing the exponent `2` on `‖K‖`), which fails when
   `‖K‖ ≠ 1` (for instance, `‖K‖ = 1 / 2`, `α = 1 / 2`, `τ = 1`, `η₁ = 6` satisfies
   `α * τ * η₁ * ‖K‖ ^ 2 = 3 / 4 < 1`, whereas `α - τ * η₁ * ‖K‖ * α ^ 2 = -1 / 4 < 0`). The
   source proof (`ccspp_proximity_stronglyconvex.tex:1222`) and `Corollaries 3.2 and 4.1`
   (`ccspp_proximity_stronglyconvex.tex:2382, 3221`) use
   `η₂ ≥ τ / (α - τ * η₁ * ‖K‖ ^ 2 * α ^ 2) = τ / (α * (1 - α * τ * η₁ * ‖K‖ ^ 2))`, which is
   formalized in `exists_eta2_normSq` and `eta2_normSq_le_inv_iSup_tau`.
-/

public section

namespace Papers.arxiv_2310_20156

private lemma normK_sq_lt_stepSize_ratio {c normK : ℝ} (hc : 0 < c) (hK : 0 ≤ normK) :
    normK ^ 2 < (c + 1 / (1 / (normK + 1))) / (1 / (normK + 1)) := by
  have h1 : 0 < normK + 1 := by linarith
  have h2 : (c + 1 / (1 / (normK + 1))) / (1 / (normK + 1)) =
      (c + normK + 1) * (normK + 1) := by
    field_simp
    ring
  rw [h2]
  have h3 : 0 < c * (normK + 1) + 2 * normK + 1 := by positivity
  nlinarith

/-- Existence of sufficiently small positive step sizes `τ` and `σ` such that
`normK ^ 2 < (ζ * μ + 1 / τ) / σ` and `normK ^ 2 < (ζ * ν + 1 / σ) / τ`. -/
theorem exists_stepSizes_of_pos {μ ν ζ normK : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hζ : 0 < ζ) (hK : 0 ≤ normK) :
    ∃ τ > 0, ∃ σ > 0,
      normK ^ 2 < (ζ * μ + 1 / τ) / σ ∧ normK ^ 2 < (ζ * ν + 1 / σ) / τ := by
  refine ⟨1 / (normK + 1), by positivity, 1 / (normK + 1), by positivity, ?_, ?_⟩
  · exact normK_sq_lt_stepSize_ratio (mul_pos hζ hμ) hK
  · exact normK_sq_lt_stepSize_ratio (mul_pos hζ hν) hK

private lemma inv_add_one_mul_lt_one {c τ σ normK : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hσ : 0 < σ)
    (hK_lt : normK ^ 2 < (c + 1 / τ) / σ) :
    1 / (c * τ + 1) < 1 ∧ 1 / (c * τ + 1) * τ * σ * normK ^ 2 < 1 := by
  have hden : 0 < c * τ + 1 := by positivity
  refine ⟨(div_lt_one hden).mpr (by linarith [mul_pos hc hτ]), ?_⟩
  have hτσ : 0 < τ * σ := mul_pos hτ hσ
  have hmul : normK ^ 2 * (τ * σ) < (c + 1 / τ) / σ * (τ * σ) :=
    mul_lt_mul_of_pos_right hK_lt hτσ
  have hrew : (c + 1 / τ) / σ * (τ * σ) = c * τ + 1 := by field_simp
  rw [hrew] at hmul
  have hval : 1 / (c * τ + 1) * τ * σ * normK ^ 2 = normK ^ 2 * (τ * σ) / (c * τ + 1) := by
    ring
  rw [hval]
  exact (div_lt_one hden).mpr hmul

/-- Existence of an extrapolation parameter `α ∈ (1 / (ζ * μ * τ + 1), 1)` satisfying
`1 / (ζ * ν * σ + 1) ≤ α` and `α * τ * σ * normK ^ 2 < 1`. -/
theorem exists_extrapol_alpha_of_lt {μ ν ζ τ σ normK : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hζ : 0 < ζ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hK : 0 ≤ normK)
    (hKτ : normK ^ 2 < (ζ * μ + 1 / τ) / σ)
    (hKσ : normK ^ 2 < (ζ * ν + 1 / σ) / τ) :
    ∃ α, 1 / (ζ * μ * τ + 1) < α ∧ α < 1 ∧ 1 / (ζ * ν * σ + 1) ≤ α ∧
      α * τ * σ * normK ^ 2 < 1 := by
  obtain ⟨ha₁_lt, ha₁_mul⟩ := inv_add_one_mul_lt_one (mul_pos hζ hμ) hτ hσ hKτ
  obtain ⟨ha₂_lt, ha₂_mul⟩ := inv_add_one_mul_lt_one (mul_pos hζ hν) hσ hτ hKσ
  set a₁ : ℝ := 1 / (ζ * μ * τ + 1)
  set a₂ : ℝ := 1 / (ζ * ν * σ + 1)
  set L : ℝ := max a₁ a₂
  have hL_lt : L < 1 := max_lt ha₁_lt ha₂_lt
  have hL_mul : L * τ * σ * normK ^ 2 < 1 := by
    rcases le_total a₁ a₂ with h12 | h21
    · have hL_eq : L = a₂ := max_eq_right h12
      rw [hL_eq]
      calc a₂ * τ * σ * normK ^ 2
          = a₂ * σ * τ * normK ^ 2 := by ring
        _ < 1 := ha₂_mul
    · have hL_eq : L = a₁ := max_eq_left h21
      rw [hL_eq]
      exact ha₁_mul
  by_cases hK0 : normK = 0
  · refine ⟨(L + 1) / 2, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left a₁ a₂) (by linarith)
    · linarith
    · exact le_trans (le_max_right a₁ a₂) (by linarith)
    · simp [hK0]
  · have hKpos : 0 < normK := lt_of_le_of_ne hK (Ne.symm hK0)
    have hqpos : 0 < τ * σ * normK ^ 2 := by positivity
    have hL_inv : L < 1 / (τ * σ * normK ^ 2) := by
      rw [lt_div_iff₀ hqpos]
      simpa only [mul_assoc] using hL_mul
    set U : ℝ := min 1 (1 / (τ * σ * normK ^ 2))
    have hLU : L < U := lt_min hL_lt hL_inv
    refine ⟨(L + U) / 2, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left a₁ a₂) (by linarith)
    · exact lt_of_lt_of_le (by linarith) (min_le_left 1 (1 / (τ * σ * normK ^ 2)))
    · exact le_trans (le_max_right a₁ a₂) (by linarith)
    · have hα_inv : (L + U) / 2 < 1 / (τ * σ * normK ^ 2) :=
        lt_of_lt_of_le (by linarith) (min_le_right 1 (1 / (τ * σ * normK ^ 2)))
      rw [lt_div_iff₀ hqpos] at hα_inv
      simpa only [mul_assoc] using hα_inv

/-- Constant-sequence supremum bound `α * (⨆ _ : ℕ, τ) * (⨆ _ : ℕ, σ) * normK ^ 2 < 1`. -/
theorem extrapol_alpha_iSup_mul_lt_one {τ σ α normK : ℝ}
    (h : α * τ * σ * normK ^ 2 < 1) :
    α * (⨆ _ : ℕ, τ) * (⨆ _ : ℕ, σ) * normK ^ 2 < 1 := by
  simpa only [ciSup_const] using h

/-- Constant-sequence supremum bound for explicit step-size sequences `τs` and `σs`. -/
theorem extrapol_alpha_iSup_seq_mul_lt_one {τ σ α normK : ℝ} {τs σs : ℕ → ℝ}
    (hτs : ∀ k, τs k = τ) (hσs : ∀ k, σs k = σ)
    (h : α * τ * σ * normK ^ 2 < 1) :
    α * (⨆ k : ℕ, τs k) * (⨆ k : ℕ, σs k) * normK ^ 2 < 1 := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  simpa only [hτeq, hσeq, ciSup_const] using h

/-- Existence of a nonnegative extrapolation parameter `β ≥ 0` satisfying
`σ * normK ^ 2 * β ^ 2 < (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2)`. -/
theorem exists_extrapol_beta_of_lt {μ ζ τ σ α normK : ℝ}
    (hμ : 0 < μ) (hζ : 0 < ζ) (hτ : 0 < τ) (hα : 0 < α)
    (hμα : 1 / (ζ * μ * τ + 1) < α)
    (hασ : α * τ * σ * normK ^ 2 < 1) :
    ∃ β ≥ 0, σ * normK ^ 2 * β ^ 2 <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2) := by
  have hden : 0 < ζ * μ * τ + 1 := by positivity
  have hmul : 1 < α * (ζ * μ * τ + 1) := (div_lt_iff₀ hden).mp hμα
  have hατ : 0 < α * τ := mul_pos hα hτ
  have hleft : 0 < ζ * μ + 1 / τ - 1 / (α * τ) := by
    have hid : ζ * μ + 1 / τ - 1 / (α * τ) = (α * (ζ * μ * τ + 1) - 1) / (α * τ) := by
      field_simp
    rw [hid]
    exact div_pos (by linarith) hατ
  have hright : 0 < 1 - α * τ * σ * normK ^ 2 := sub_pos.mpr hασ
  have hzero : σ * normK ^ 2 * (0 : ℝ) ^ 2 = 0 := by ring
  refine ⟨0, le_rfl, ?_⟩
  rw [hzero]
  exact mul_pos hleft hright

private lemma strongConvexity_nu_ge_of_alpha_ge_aux {ζ ν σ α η₂ normK : ℝ} (i : ℕ)
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    1 / (α * ⨅ _ : ℕ, σ) - 1 / (⨆ _ : ℕ, σ) +
      η₂ * normK ^ i * ⨆ _ : ℕ, (α - α) ^ 2 ≤ ζ * ν := by
  have hden : 0 < ζ * ν * σ + 1 := by positivity
  have hmul : 1 ≤ α * (ζ * ν * σ + 1) := (div_le_iff₀ hden).mp hνα
  have hασ : 0 < α * σ := mul_pos hα hσ
  have hle : 1 / (α * σ) - 1 / σ ≤ ζ * ν := by
    have hid : 1 / (α * σ) - 1 / σ = (1 - α) / (α * σ) := by
      field_simp
    rw [hid, div_le_iff₀ hασ]
    linarith
  have hzero : (α - α) ^ 2 = 0 := by ring
  rw [ciInf_const, ciSup_const, hzero, ciSup_const, mul_zero, add_zero]
  exact hle

/-- Dual strong-convexity `⨅`/`⨆` lower bound for both `normK ^ 1` and `normK ^ 2`. -/
theorem strongConvexity_nu_ge_of_alpha_ge {ζ ν σ α η₂ normK : ℝ}
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    ∀ i ∈ ({1, 2} : Set ℕ),
      1 / (α * ⨅ _ : ℕ, σ) - 1 / (⨆ _ : ℕ, σ) +
        η₂ * normK ^ i * ⨆ _ : ℕ, (α - α) ^ 2 ≤ ζ * ν := by
  intro i _hi
  exact strongConvexity_nu_ge_of_alpha_ge_aux i hζ hν hσ hα hνα

/-- Dual strong-convexity `⨅`/`⨆` lower bound with linear operator-norm weight `normK`. -/
theorem strongConvexity_nu_ge_of_alpha_ge_norm {ζ ν σ α η₂ normK : ℝ}
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    1 / (α * ⨅ _ : ℕ, σ) - 1 / (⨆ _ : ℕ, σ) +
      η₂ * normK * ⨆ _ : ℕ, (α - α) ^ 2 ≤ ζ * ν := by
  simpa only [pow_one] using
    strongConvexity_nu_ge_of_alpha_ge_aux (η₂ := η₂) (normK := normK) 1 hζ hν hσ hα hνα

/-- Dual strong-convexity `⨅`/`⨆` lower bound with squared operator-norm weight `normK ^ 2`. -/
theorem strongConvexity_nu_ge_of_alpha_ge_normSq {ζ ν σ α η₂ normK : ℝ}
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    1 / (α * ⨅ _ : ℕ, σ) - 1 / (⨆ _ : ℕ, σ) +
      η₂ * normK ^ 2 * ⨆ _ : ℕ, (α - α) ^ 2 ≤ ζ * ν :=
  strongConvexity_nu_ge_of_alpha_ge_aux 2 hζ hν hσ hα hνα

/-- Dual strong-convexity `⨅`/`⨆` lower bound for constant sequences `σs` and `αs` with
linear operator-norm weight `normK`. -/
theorem strongConvexity_nu_ge_of_alpha_ge_seq_norm {ζ ν σ α η₂ normK : ℝ} {σs αs : ℕ → ℝ}
    (hσs : ∀ k, σs k = σ) (hαs : ∀ k, αs k = α)
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    1 / (α * ⨅ k : ℕ, σs k) - 1 / (⨆ k : ℕ, σs k) +
      η₂ * normK * ⨆ k : ℕ, (α - αs k) ^ 2 ≤ ζ * ν := by
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  have hαeq : αs = fun _ : ℕ => α := funext hαs
  simpa only [hσeq, hαeq] using
    strongConvexity_nu_ge_of_alpha_ge_norm (η₂ := η₂) (normK := normK) hζ hν hσ hα hνα

/-- Dual strong-convexity `⨅`/`⨆` lower bound for constant sequences `σs` and `αs` with
squared operator-norm weight `normK ^ 2`. -/
theorem strongConvexity_nu_ge_of_alpha_ge_seq_normSq {ζ ν σ α η₂ normK : ℝ} {σs αs : ℕ → ℝ}
    (hσs : ∀ k, σs k = σ) (hαs : ∀ k, αs k = α)
    (hζ : 0 < ζ) (hν : 0 < ν) (hσ : 0 < σ) (hα : 0 < α)
    (hνα : 1 / (ζ * ν * σ + 1) ≤ α) :
    1 / (α * ⨅ k : ℕ, σs k) - 1 / (⨆ k : ℕ, σs k) +
      η₂ * normK ^ 2 * ⨆ k : ℕ, (α - αs k) ^ 2 ≤ ζ * ν := by
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  have hαeq : αs = fun _ : ℕ => α := funext hαs
  simpa only [hσeq, hαeq] using
    strongConvexity_nu_ge_of_alpha_ge_normSq (η₂ := η₂) (normK := normK) hζ hν hσ hα hνα

/-- Existence of `η₄ > 0` satisfying `τ ≤ η₄` and `α * σ * η₄ * normK ^ 2 < 1`. -/
theorem exists_eta4_of_lt {τ σ α normK : ℝ}
    (hτ : 0 < τ) (hασ : α * τ * σ * normK ^ 2 < 1) :
    ∃ η₄ > 0, τ ≤ η₄ ∧ α * σ * η₄ * normK ^ 2 < 1 := by
  refine ⟨τ, hτ, le_rfl, ?_⟩
  linarith

/-- Constant-sequence supremum upper bound `⨆ _ : ℕ, τ ≤ η₄` from `τ ≤ η₄`. -/
theorem eta4_iSup_le {τ η₄ : ℝ} (hτη₄ : τ ≤ η₄) :
    ⨆ _ : ℕ, τ ≤ η₄ := by
  simpa only [ciSup_const] using hτη₄

/-- Constant-sequence positivity `0 < 1 / (⨆ _ : ℕ, σ) - α * η₄ * normK ^ 2`. -/
theorem inv_iSup_sigma_sub_eta4_pos {σ α η₄ normK : ℝ}
    (hσ : 0 < σ) (hασ : α * σ * η₄ * normK ^ 2 < 1) :
    0 < 1 / (⨆ _ : ℕ, σ) - α * η₄ * normK ^ 2 := by
  rw [ciSup_const]
  have hlt : α * η₄ * normK ^ 2 < 1 / σ := by
    rw [lt_div_iff₀ hσ]
    linarith
  linarith

/-- Constant-sequence supremum upper bound `⨆ i : ℕ, τs i ≤ η₄` for sequence `τs`. -/
theorem eta4_iSup_seq_le {τ η₄ : ℝ} {τs : ℕ → ℝ} (hτs : ∀ i, τs i = τ) (hτη₄ : τ ≤ η₄) :
    ⨆ i : ℕ, τs i ≤ η₄ := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  simpa only [hτeq] using eta4_iSup_le hτη₄

/-- Constant-sequence positivity `0 < 1 / (⨆ i : ℕ, σs i) - α * η₄ * normK ^ 2` for `σs`. -/
theorem inv_iSup_sigma_seq_sub_eta4_pos {σ α η₄ normK : ℝ} {σs : ℕ → ℝ}
    (hσs : ∀ i, σs i = σ) (hσ : 0 < σ) (hασ : α * σ * η₄ * normK ^ 2 < 1) :
    0 < 1 / (⨆ i : ℕ, σs i) - α * η₄ * normK ^ 2 := by
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  simpa only [hσeq] using inv_iSup_sigma_sub_eta4_pos hσ hασ

private lemma exists_eta3_between {a b D R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hD : 0 < D) (hR : 0 < R) (hab : a * b < R * D) :
    ∃ η₃ > 0, a / D < η₃ ∧ η₃ * b < R := by
  by_cases hb0 : b = 0
  · refine ⟨a / D + 1, by positivity, by linarith, ?_⟩
    simp [hb0, hR]
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hlt : a / D < R / b := by
      rw [div_lt_div_iff₀ hD hbpos]
      exact hab
    refine ⟨(a / D + R / b) / 2, by positivity, by linarith, ?_⟩
    rw [← lt_div_iff₀ hbpos]
    linarith

/-- Existence of `η₃ > 0` satisfying `σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃` and
`η₃ * normK * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ)` (handling `normK = 0` and `β = 0`). -/
theorem exists_eta3_norm {μ ζ τ σ α β normK : ℝ}
    (hσ : 0 < σ) (hK : 0 ≤ normK)
    (hασ : α * τ * σ * normK ^ 2 < 1)
    (hβ_lt : σ * normK ^ 2 * β ^ 2 <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2)) :
    ∃ η₃ > 0,
      σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
      η₃ * normK * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) := by
  have hD : 0 < 1 - α * τ * σ * normK ^ 2 := sub_pos.mpr hασ
  have hnonneg : 0 ≤ σ * normK ^ 2 * β ^ 2 := by positivity
  have hR : 0 < ζ * μ + 1 / τ - 1 / (α * τ) :=
    pos_of_mul_pos_left (lt_of_le_of_lt hnonneg hβ_lt) hD.le
  have hab : (σ * normK) * (normK * β ^ 2) <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2) := by
    have hsq : (σ * normK) * (normK * β ^ 2) = σ * normK ^ 2 * β ^ 2 := by ring
    rwa [hsq]
  obtain ⟨η₃, hη₃_pos, hη₃_gt, hη₃_lt⟩ :=
    exists_eta3_between (by positivity) (by positivity) hD hR hab
  refine ⟨η₃, hη₃_pos, hη₃_gt, ?_⟩
  simpa only [mul_assoc] using hη₃_lt

/-- Primal strong-convexity `⨅`/`⨆` lower bound from `η₃` in the linear `normK` regime. -/
theorem strongConvexity_mu_ge_of_eta3_norm {μ ζ τ α β η₃ normK : ℝ}
    (h : η₃ * normK * β ^ 2 ≤ ζ * μ + 1 / τ - 1 / (α * τ)) :
    1 / (α * ⨅ _ : ℕ, τ) - 1 / (⨆ _ : ℕ, τ) +
      η₃ * normK * ⨆ _ : ℕ, β ^ 2 ≤ ζ * μ := by
  rw [ciInf_const, ciSup_const, ciSup_const]
  linarith

/-- Primal strong-convexity `⨅`/`⨆` lower bound for constant sequences `τs` and `βs` in the
linear `normK` regime. -/
theorem strongConvexity_mu_ge_of_eta3_seq_norm {μ ζ τ α β η₃ normK : ℝ} {τs βs : ℕ → ℝ}
    (hτs : ∀ k, τs k = τ) (hβs : ∀ k, βs k = β)
    (h : η₃ * normK * β ^ 2 ≤ ζ * μ + 1 / τ - 1 / (α * τ)) :
    1 / (α * ⨅ k : ℕ, τs k) - 1 / (⨆ k : ℕ, τs k) +
      η₃ * normK * ⨆ k : ℕ, βs k ^ 2 ≤ ζ * μ := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  have hβeq : βs = fun _ : ℕ => β := funext hβs
  simpa only [hτeq, hβeq] using strongConvexity_mu_ge_of_eta3_norm h

/-- Existence of `η₃ > 0` satisfying `σ / (1 - α * τ * σ * normK ^ 2) < η₃` and
`η₃ * normK ^ 2 * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ)` (handling `normK = 0` and `β = 0`). -/
theorem exists_eta3_normSq {μ ζ τ σ α β normK : ℝ}
    (hσ : 0 < σ)
    (hασ : α * τ * σ * normK ^ 2 < 1)
    (hβ_lt : σ * normK ^ 2 * β ^ 2 <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2)) :
    ∃ η₃ > 0,
      σ / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
      η₃ * normK ^ 2 * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) := by
  have hD : 0 < 1 - α * τ * σ * normK ^ 2 := sub_pos.mpr hασ
  have hnonneg : 0 ≤ σ * normK ^ 2 * β ^ 2 := by positivity
  have hR : 0 < ζ * μ + 1 / τ - 1 / (α * τ) :=
    pos_of_mul_pos_left (lt_of_le_of_lt hnonneg hβ_lt) hD.le
  have hab : σ * (normK ^ 2 * β ^ 2) <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2) := by
    simpa only [mul_assoc] using hβ_lt
  obtain ⟨η₃, hη₃_pos, hη₃_gt, hη₃_lt⟩ :=
    exists_eta3_between hσ.le (by positivity) hD hR hab
  refine ⟨η₃, hη₃_pos, hη₃_gt, ?_⟩
  simpa only [mul_assoc] using hη₃_lt

/-- Primal strong-convexity `⨅`/`⨆` lower bound from `η₃` in the squared `normK ^ 2` regime. -/
theorem strongConvexity_mu_ge_of_eta3_normSq {μ ζ τ α β η₃ normK : ℝ}
    (h : η₃ * normK ^ 2 * β ^ 2 ≤ ζ * μ + 1 / τ - 1 / (α * τ)) :
    1 / (α * ⨅ _ : ℕ, τ) - 1 / (⨆ _ : ℕ, τ) +
      η₃ * normK ^ 2 * ⨆ _ : ℕ, β ^ 2 ≤ ζ * μ := by
  rw [ciInf_const, ciSup_const, ciSup_const]
  linarith

/-- Primal strong-convexity `⨅`/`⨆` lower bound for constant sequences `τs` and `βs` in the
squared `normK ^ 2` regime. -/
theorem strongConvexity_mu_ge_of_eta3_seq_normSq {μ ζ τ α β η₃ normK : ℝ} {τs βs : ℕ → ℝ}
    (hτs : ∀ k, τs k = τ) (hβs : ∀ k, βs k = β)
    (h : η₃ * normK ^ 2 * β ^ 2 ≤ ζ * μ + 1 / τ - 1 / (α * τ)) :
    1 / (α * ⨅ k : ℕ, τs k) - 1 / (⨆ k : ℕ, τs k) +
      η₃ * normK ^ 2 * ⨆ k : ℕ, βs k ^ 2 ≤ ζ * μ := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  have hβeq : βs = fun _ : ℕ => β := funext hβs
  simpa only [hτeq, hβeq] using strongConvexity_mu_ge_of_eta3_normSq h

private lemma sub_mul_pos_of_div_lt {τ σ α c d η₃ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hD : 0 < 1 - α * τ * σ * (c * d))
    (hη₃ : σ * c / (1 - α * τ * σ * (c * d)) < η₃) :
    0 < η₃ - σ * c := by
  have hprod : 0 ≤ α * τ * σ * (c * d) := by positivity
  have hD_le : 1 - α * τ * σ * (c * d) ≤ 1 := by linarith
  have hsc_le : σ * c ≤ σ * c / (1 - α * τ * σ * (c * d)) := by
    rw [le_div_iff₀ hD]
    exact mul_le_of_le_one_right (by positivity) hD_le
  linarith

private lemma exists_eta1_aux {τ σ α c d η₃ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hD : 0 < 1 - α * τ * σ * (c * d))
    (hη₃ : σ * c / (1 - α * τ * σ * (c * d)) < η₃) :
    ∃ η₁ > 0, σ * c * η₃ / (η₃ - σ * c) ≤ η₁ ∧ α * τ * η₁ * d < 1 := by
  have hsub : 0 < η₃ - σ * c := sub_mul_pos_of_div_lt hτ hσ hα hc hd hD hη₃
  have hη₃_pos : 0 < η₃ := by linarith [mul_nonneg hσ.le hc]
  by_cases hc0 : c = 0
  · have hden : 0 < α * τ * d + 1 := by positivity
    refine ⟨1 / (α * τ * d + 1), by positivity, ?_, ?_⟩
    · simp [hc0, hden.le]
    · have hval : α * τ * (1 / (α * τ * d + 1)) * d = (α * τ * d) / (α * τ * d + 1) := by
        ring
      rw [hval]
      exact (div_lt_one hden).mpr (by linarith)
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    refine ⟨σ * c * η₃ / (η₃ - σ * c), by positivity, le_rfl, ?_⟩
    have hmul : σ * c < η₃ * (1 - α * τ * σ * (c * d)) := (div_lt_iff₀ hD).mp hη₃
    have hval : α * τ * (σ * c * η₃ / (η₃ - σ * c)) * d =
        (α * τ * σ * (c * d) * η₃) / (η₃ - σ * c) := by
      ring
    rw [hval, div_lt_one hsub]
    linarith

private lemma eta1_eta3_aux {σ c η₁ η₃ : ℝ}
    (hσ : 0 < σ) (hc : 0 ≤ c) (hsub : 0 < η₃ - σ * c)
    (hη₁ : σ * c * η₃ / (η₃ - σ * c) ≤ η₁) :
    c * (1 / η₁ + 1 / η₃) ≤ 1 / σ := by
  have hη₃_pos : 0 < η₃ := by linarith [mul_nonneg hσ.le hc]
  by_cases hc0 : c = 0
  · simp [hc0, hσ.le]
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hη₁_pos : 0 < η₁ := lt_of_lt_of_le (by positivity) hη₁
    have hmul : σ * c * η₃ ≤ η₁ * (η₃ - σ * c) := (div_le_iff₀ hsub).mp hη₁
    have hden : 0 < σ * η₁ * η₃ := by positivity
    have hid : c * (1 / η₁ + 1 / η₃) = (c * (η₃ + η₁)) / (η₁ * η₃) := by
      field_simp
    rw [hid, div_le_div_iff₀ (by positivity) hσ]
    linarith

/-- Existence of `η₁ > 0` satisfying `σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁` and
`α * τ * η₁ * normK < 1` (handling `normK = 0` cleanly). -/
theorem exists_eta1_norm {τ σ α η₃ normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hK : 0 ≤ normK)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃) :
    ∃ η₁ > 0,
      σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁ ∧ α * τ * η₁ * normK < 1 := by
  have hD' : 0 < 1 - α * τ * σ * (normK * normK) := by
    simpa only [sq] using hD
  have hη₃' : σ * normK / (1 - α * τ * σ * (normK * normK)) < η₃ := by
    simpa only [sq] using hη₃
  exact exists_eta1_aux hτ hσ hα hK hK hD' hη₃'

/-- Constant-sequence dual step-size `⨆` bound `normK * (1 / η₁ + 1 / η₃) ≤ 1 / (⨆ _ : ℕ, σ)`. -/
theorem eta1_eta3_norm_le_inv_iSup_sigma {τ σ α η₁ η₃ normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hK : 0 ≤ normK)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃)
    (hη₁ : σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁) :
    normK * (1 / η₁ + 1 / η₃) ≤ 1 / (⨆ _ : ℕ, σ) := by
  have hD' : 0 < 1 - α * τ * σ * (normK * normK) := by
    simpa only [sq] using hD
  have hη₃' : σ * normK / (1 - α * τ * σ * (normK * normK)) < η₃ := by
    simpa only [sq] using hη₃
  have hsub : 0 < η₃ - σ * normK := sub_mul_pos_of_div_lt hτ hσ hα hK hK hD' hη₃'
  rw [ciSup_const]
  exact eta1_eta3_aux hσ hK hsub hη₁

/-- Constant-sequence dual step-size `⨆` bound for sequence `σs` in the linear `normK` regime. -/
theorem eta1_eta3_norm_le_inv_iSup_sigma_seq {τ σ α η₁ η₃ normK : ℝ} {σs : ℕ → ℝ}
    (hσs : ∀ i, σs i = σ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hK : 0 ≤ normK)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃)
    (hη₁ : σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁) :
    normK * (1 / η₁ + 1 / η₃) ≤ 1 / (⨆ i : ℕ, σs i) := by
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  simpa only [hσeq] using eta1_eta3_norm_le_inv_iSup_sigma hτ hσ hα hK hD hη₃ hη₁

/-- Existence of `η₁ > 0` satisfying the repaired inequality `σ * η₃ / (η₃ - σ) ≤ η₁` and
`α * τ * η₁ * normK ^ 2 < 1` (handling `normK = 0` cleanly). -/
theorem exists_eta1_normSq {τ σ α η₃ normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ / (1 - α * τ * σ * normK ^ 2) < η₃) :
    ∃ η₁ > 0,
      σ * η₃ / (η₃ - σ) ≤ η₁ ∧ α * τ * η₁ * normK ^ 2 < 1 := by
  have hD' : 0 < 1 - α * τ * σ * (1 * normK ^ 2) := by
    simpa only [one_mul] using hD
  have hη₃' : σ * 1 / (1 - α * τ * σ * (1 * normK ^ 2)) < η₃ := by
    simpa only [mul_one, one_mul] using hη₃
  obtain ⟨η₁, hη₁_pos, hη₁_ge, hη₁_lt⟩ :=
    exists_eta1_aux hτ hσ hα zero_le_one (sq_nonneg normK) hD' hη₃'
  refine ⟨η₁, hη₁_pos, ?_, hη₁_lt⟩
  simpa only [mul_one] using hη₁_ge

/-- Constant-sequence dual step-size `⨆` bound `1 / η₁ + 1 / η₃ ≤ 1 / (⨆ _ : ℕ, σ)` from the
repaired `η₁` condition. -/
theorem eta1_eta3_inv_sum_le_inv_iSup_sigma {τ σ α η₁ η₃ normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ / (1 - α * τ * σ * normK ^ 2) < η₃)
    (hη₁ : σ * η₃ / (η₃ - σ) ≤ η₁) :
    1 / η₁ + 1 / η₃ ≤ 1 / (⨆ _ : ℕ, σ) := by
  have hD' : 0 < 1 - α * τ * σ * (1 * normK ^ 2) := by
    simpa only [one_mul] using hD
  have hη₃' : σ * 1 / (1 - α * τ * σ * (1 * normK ^ 2)) < η₃ := by
    simpa only [mul_one, one_mul] using hη₃
  have hsub : 0 < η₃ - σ * 1 :=
    sub_mul_pos_of_div_lt hτ hσ hα zero_le_one (sq_nonneg normK) hD' hη₃'
  have hη₁' : σ * 1 * η₃ / (η₃ - σ * 1) ≤ η₁ := by
    simpa only [mul_one] using hη₁
  rw [ciSup_const]
  simpa only [one_mul] using eta1_eta3_aux hσ zero_le_one hsub hη₁'

/-- Constant-sequence dual step-size `⨆` bound for sequence `σs` from the repaired `η₁`
condition. -/
theorem eta1_eta3_inv_sum_le_inv_iSup_sigma_seq {τ σ α η₁ η₃ normK : ℝ} {σs : ℕ → ℝ}
    (hσs : ∀ k, σs k = σ)
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α)
    (hD : 0 < 1 - α * τ * σ * normK ^ 2)
    (hη₃ : σ / (1 - α * τ * σ * normK ^ 2) < η₃)
    (hη₁ : σ * η₃ / (η₃ - σ) ≤ η₁) :
    1 / η₁ + 1 / η₃ ≤ 1 / (⨆ k : ℕ, σs k) := by
  have hσeq : σs = fun _ : ℕ => σ := funext hσs
  simpa only [hσeq] using eta1_eta3_inv_sum_le_inv_iSup_sigma hτ hσ hα hD hη₃ hη₁

private lemma exists_eta2_aux {τ α η₁ a b : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (ha : 0 ≤ a)
    (h1 : α * τ * η₁ * b < 1) :
    ∃ η₂ > 0, τ * a / (α - τ * η₁ * b * α ^ 2) ≤ η₂ := by
  have hden : 0 < α - τ * η₁ * b * α ^ 2 := by
    have hid : α - τ * η₁ * b * α ^ 2 = α * (1 - α * τ * η₁ * b) := by ring
    rw [hid]
    exact mul_pos hα (sub_pos.mpr h1)
  by_cases ha0 : a = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    simp [ha0]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    exact ⟨τ * a / (α - τ * η₁ * b * α ^ 2), by positivity, le_rfl⟩

/-- Existence of `η₂ > 0` satisfying `τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂` (handling
`normK = 0` cleanly). -/
theorem exists_eta2_norm {τ α η₁ normK : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hK : 0 ≤ normK)
    (h1 : α * τ * η₁ * normK < 1) :
    ∃ η₂ > 0, τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂ :=
  exists_eta2_aux hτ hα hK h1

/-- Constant-sequence primal step-size `⨆` bound
`normK * (η₁ * α ^ 2 + 1 / η₂) ≤ α / (⨆ _ : ℕ, τ)`. -/
theorem eta2_norm_le_alpha_div_iSup_tau {τ α η₁ η₂ normK : ℝ}
    (hτ : 0 < τ) (hα : 0 < α) (hK : 0 ≤ normK)
    (h1 : α * τ * η₁ * normK < 1)
    (hη₂ : τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂) :
    normK * (η₁ * α ^ 2 + 1 / η₂) ≤ α / (⨆ _ : ℕ, τ) := by
  rw [ciSup_const]
  by_cases hK0 : normK = 0
  · simp [hK0, (div_pos hα hτ).le]
  · have hKpos : 0 < normK := lt_of_le_of_ne hK (Ne.symm hK0)
    have hden : 0 < α - τ * η₁ * normK * α ^ 2 := by
      have hid : α - τ * η₁ * normK * α ^ 2 = α * (1 - α * τ * η₁ * normK) := by ring
      rw [hid]
      exact mul_pos hα (sub_pos.mpr h1)
    have hη₂_pos : 0 < η₂ := lt_of_lt_of_le (by positivity) hη₂
    have hmul : τ * normK ≤ η₂ * (α - τ * η₁ * normK * α ^ 2) := (div_le_iff₀ hden).mp hη₂
    have hid : normK * (η₁ * α ^ 2 + 1 / η₂) = (normK * (η₁ * α ^ 2 * η₂ + 1)) / η₂ := by
      field_simp
    rw [hid, div_le_div_iff₀ hη₂_pos hτ]
    linarith

/-- Constant-sequence primal step-size `⨆` bound for sequence `τs` in the linear `normK`
regime. -/
theorem eta2_norm_le_alpha_div_iSup_tau_seq {τ α η₁ η₂ normK : ℝ} {τs : ℕ → ℝ}
    (hτs : ∀ i, τs i = τ)
    (hτ : 0 < τ) (hα : 0 < α) (hK : 0 ≤ normK)
    (h1 : α * τ * η₁ * normK < 1)
    (hη₂ : τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂) :
    normK * (η₁ * α ^ 2 + 1 / η₂) ≤ α / (⨆ i : ℕ, τs i) := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  simpa only [hτeq] using eta2_norm_le_alpha_div_iSup_tau hτ hα hK h1 hη₂

/-- Existence of `η₂ > 0` satisfying the repaired inequality
`τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂` (handling `normK = 0` cleanly). -/
theorem exists_eta2_normSq {τ α η₁ normK : ℝ}
    (hτ : 0 < τ) (hα : 0 < α)
    (h1 : α * τ * η₁ * normK ^ 2 < 1) :
    ∃ η₂ > 0, τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂ := by
  simpa only [mul_one] using exists_eta2_aux hτ hα zero_le_one h1

/-- Constant-sequence primal step-size `⨆` bound
`η₁ * normK ^ 2 * α + 1 / (η₂ * α) ≤ 1 / (⨆ _ : ℕ, τ)` from the repaired `η₂` condition. -/
theorem eta2_normSq_le_inv_iSup_tau {τ α η₁ η₂ normK : ℝ}
    (hτ : 0 < τ) (hα : 0 < α)
    (h1 : α * τ * η₁ * normK ^ 2 < 1)
    (hη₂ : τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂) :
    η₁ * normK ^ 2 * α + 1 / (η₂ * α) ≤ 1 / (⨆ _ : ℕ, τ) := by
  rw [ciSup_const]
  have hden : 0 < α - τ * η₁ * normK ^ 2 * α ^ 2 := by
    have hid : α - τ * η₁ * normK ^ 2 * α ^ 2 = α * (1 - α * τ * η₁ * normK ^ 2) := by ring
    rw [hid]
    exact mul_pos hα (sub_pos.mpr h1)
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le (by positivity) hη₂
  have hmul : τ ≤ η₂ * (α - τ * η₁ * normK ^ 2 * α ^ 2) := (div_le_iff₀ hden).mp hη₂
  have hη₂α : 0 < η₂ * α := mul_pos hη₂_pos hα
  have hid : η₁ * normK ^ 2 * α + 1 / (η₂ * α) =
      (η₁ * normK ^ 2 * α ^ 2 * η₂ + 1) / (η₂ * α) := by
    field_simp
  rw [hid, div_le_div_iff₀ hη₂α hτ]
  linarith

/-- Constant-sequence primal step-size `⨆` bound for sequence `τs` from the repaired `η₂`
condition. -/
theorem eta2_normSq_le_inv_iSup_tau_seq {τ α η₁ η₂ normK : ℝ} {τs : ℕ → ℝ}
    (hτs : ∀ k, τs k = τ)
    (hτ : 0 < τ) (hα : 0 < α)
    (h1 : α * τ * η₁ * normK ^ 2 < 1)
    (hη₂ : τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂) :
    η₁ * normK ^ 2 * α + 1 / (η₂ * α) ≤ 1 / (⨆ k : ℕ, τs k) := by
  have hτeq : τs = fun _ : ℕ => τ := funext hτs
  simpa only [hτeq] using eta2_normSq_le_inv_iSup_tau hτ hα h1 hη₂

/-- Given `(τ, σ, α, β)` satisfying the strict extrapolation bound on `β`, there exist positive
auxiliary parameters `(η₁, η₂, η₃, η₄)` satisfying all linear-norm `(K)` conditions. -/
theorem exists_eta_of_const_params_norm {μ ζ τ σ α β normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α) (hK : 0 ≤ normK)
    (hασ : α * τ * σ * normK ^ 2 < 1)
    (hβ_lt : σ * normK ^ 2 * β ^ 2 <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2)) :
    ∃ η₁ > 0, ∃ η₂ > 0, ∃ η₃ > 0, ∃ η₄ > 0,
      τ ≤ η₄ ∧
      α * σ * η₄ * normK ^ 2 < 1 ∧
      σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
      η₃ * normK * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) ∧
      σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁ ∧
      α * τ * η₁ * normK < 1 ∧
      τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂ := by
  obtain ⟨η₄, hη₄_pos, hτη₄, hη₄_lt⟩ := exists_eta4_of_lt hτ hασ
  obtain ⟨η₃, hη₃_pos, hη₃_gt, hη₃_lt⟩ :=
    exists_eta3_norm hσ hK hασ hβ_lt
  obtain ⟨η₁, hη₁_pos, hη₁_ge, hη₁_lt⟩ :=
    exists_eta1_norm hτ hσ hα hK (sub_pos.mpr hασ) hη₃_gt
  obtain ⟨η₂, hη₂_pos, hη₂_ge⟩ := exists_eta2_norm hτ hα hK hη₁_lt
  exact ⟨η₁, hη₁_pos, η₂, hη₂_pos, η₃, hη₃_pos, η₄, hη₄_pos,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩

/-- Given `(τ, σ, α, β)` satisfying the strict extrapolation bound on `β`, there exist positive
auxiliary parameters `(η₁, η₂, η₃, η₄)` satisfying all repaired squared-norm `(K^2)`
conditions. -/
theorem exists_eta_of_const_params_normSq {μ ζ τ σ α β normK : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hα : 0 < α)
    (hασ : α * τ * σ * normK ^ 2 < 1)
    (hβ_lt : σ * normK ^ 2 * β ^ 2 <
      (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2)) :
    ∃ η₁ > 0, ∃ η₂ > 0, ∃ η₃ > 0, ∃ η₄ > 0,
      τ ≤ η₄ ∧
      α * σ * η₄ * normK ^ 2 < 1 ∧
      σ / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
      η₃ * normK ^ 2 * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) ∧
      σ * η₃ / (η₃ - σ) ≤ η₁ ∧
      α * τ * η₁ * normK ^ 2 < 1 ∧
      τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂ := by
  obtain ⟨η₄, hη₄_pos, hτη₄, hη₄_lt⟩ := exists_eta4_of_lt hτ hασ
  obtain ⟨η₃, hη₃_pos, hη₃_gt, hη₃_lt⟩ :=
    exists_eta3_normSq hσ hασ hβ_lt
  obtain ⟨η₁, hη₁_pos, hη₁_ge, hη₁_lt⟩ :=
    exists_eta1_normSq hτ hσ hα (sub_pos.mpr hασ) hη₃_gt
  obtain ⟨η₂, hη₂_pos, hη₂_ge⟩ := exists_eta2_normSq hτ hα hη₁_lt
  exact ⟨η₁, hη₁_pos, η₂, hη₂_pos, η₃, hη₃_pos, η₄, hη₄_pos,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩

/-- Simultaneous existence of constant APMM parameters `(τ, σ, α, β, η₁, η₂, η₃, η₄)` for any
`μ, ν, ζ > 0` and `normK ≥ 0` in the linear-norm `(K)` regime. -/
theorem exists_const_apmm_params_norm {μ ν ζ normK : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hζ : 0 < ζ) (hK : 0 ≤ normK) :
    ∃ τ > 0, ∃ σ > 0, ∃ α > 0, ∃ β ≥ 0,
      ∃ η₁ > 0, ∃ η₂ > 0, ∃ η₃ > 0, ∃ η₄ > 0,
        normK ^ 2 < (ζ * μ + 1 / τ) / σ ∧
        normK ^ 2 < (ζ * ν + 1 / σ) / τ ∧
        1 / (ζ * μ * τ + 1) < α ∧
        α < 1 ∧
        1 / (ζ * ν * σ + 1) ≤ α ∧
        α * τ * σ * normK ^ 2 < 1 ∧
        σ * normK ^ 2 * β ^ 2 < (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2) ∧
        τ ≤ η₄ ∧
        α * σ * η₄ * normK ^ 2 < 1 ∧
        σ * normK / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
        η₃ * normK * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) ∧
        σ * normK * η₃ / (η₃ - σ * normK) ≤ η₁ ∧
        α * τ * η₁ * normK < 1 ∧
        τ * normK / (α - τ * η₁ * normK * α ^ 2) ≤ η₂ := by
  obtain ⟨τ, hτ, σ, hσ, hKτ, hKσ⟩ := exists_stepSizes_of_pos hμ hν hζ hK
  obtain ⟨α, hμα, hα1, hνα, hασ⟩ :=
    exists_extrapol_alpha_of_lt hμ hν hζ hτ hσ hK hKτ hKσ
  have hα : 0 < α := lt_trans (by positivity) hμα
  obtain ⟨β, hβ, hβ_lt⟩ := exists_extrapol_beta_of_lt hμ hζ hτ hα hμα hασ
  obtain ⟨η₁, hη₁, η₂, hη₂, η₃, hη₃, η₄, hη₄,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩ :=
    exists_eta_of_const_params_norm hτ hσ hα hK hασ hβ_lt
  exact ⟨τ, hτ, σ, hσ, α, hα, β, hβ, η₁, hη₁, η₂, hη₂, η₃, hη₃, η₄, hη₄,
    hKτ, hKσ, hμα, hα1, hνα, hασ, hβ_lt,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩

/-- Simultaneous existence of constant APMM parameters `(τ, σ, α, β, η₁, η₂, η₃, η₄)` for any
`μ, ν, ζ > 0` and `normK ≥ 0` in the repaired squared-norm `(K^2)` regime. -/
theorem exists_const_apmm_params_normSq {μ ν ζ normK : ℝ}
    (hμ : 0 < μ) (hν : 0 < ν) (hζ : 0 < ζ) (hK : 0 ≤ normK) :
    ∃ τ > 0, ∃ σ > 0, ∃ α > 0, ∃ β ≥ 0,
      ∃ η₁ > 0, ∃ η₂ > 0, ∃ η₃ > 0, ∃ η₄ > 0,
        normK ^ 2 < (ζ * μ + 1 / τ) / σ ∧
        normK ^ 2 < (ζ * ν + 1 / σ) / τ ∧
        1 / (ζ * μ * τ + 1) < α ∧
        α < 1 ∧
        1 / (ζ * ν * σ + 1) ≤ α ∧
        α * τ * σ * normK ^ 2 < 1 ∧
        σ * normK ^ 2 * β ^ 2 < (ζ * μ + 1 / τ - 1 / (α * τ)) * (1 - α * τ * σ * normK ^ 2) ∧
        τ ≤ η₄ ∧
        α * σ * η₄ * normK ^ 2 < 1 ∧
        σ / (1 - α * τ * σ * normK ^ 2) < η₃ ∧
        η₃ * normK ^ 2 * β ^ 2 < ζ * μ + 1 / τ - 1 / (α * τ) ∧
        σ * η₃ / (η₃ - σ) ≤ η₁ ∧
        α * τ * η₁ * normK ^ 2 < 1 ∧
        τ / (α - τ * η₁ * normK ^ 2 * α ^ 2) ≤ η₂ := by
  obtain ⟨τ, hτ, σ, hσ, hKτ, hKσ⟩ := exists_stepSizes_of_pos hμ hν hζ hK
  obtain ⟨α, hμα, hα1, hνα, hασ⟩ :=
    exists_extrapol_alpha_of_lt hμ hν hζ hτ hσ hK hKτ hKσ
  have hα : 0 < α := lt_trans (by positivity) hμα
  obtain ⟨β, hβ, hβ_lt⟩ := exists_extrapol_beta_of_lt hμ hζ hτ hα hμα hασ
  obtain ⟨η₁, hη₁, η₂, hη₂, η₃, hη₃, η₄, hη₄,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩ :=
    exists_eta_of_const_params_normSq hτ hσ hα hασ hβ_lt
  exact ⟨τ, hτ, σ, hσ, α, hα, β, hβ, η₁, hη₁, η₂, hη₂, η₃, hη₃, η₄, hη₄,
    hKτ, hKσ, hμα, hα1, hνα, hασ, hβ_lt,
    hτη₄, hη₄_lt, hη₃_gt, hη₃_lt, hη₁_ge, hη₁_lt, hη₂_ge⟩

end Papers.arxiv_2310_20156
