module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.EntropyAndDensity
import Papers.arxiv_2310_06826.LabelBounds
import Papers.arxiv_2310_06826.LabelUpperBounds
import Papers.arxiv_2310_06826.QueryAmplification
import Papers.arxiv_2310_06826.TupleEncoding

/-!
# Adaptive Clique Size Upper Bounds (`arXiv:2310.06826`)

Proofs under standard Lean axioms of Theorem 1 (`\label{thm:main}`, eq. `\label{eq:gammaub}`),
Corollary 2 (`\label{cor:three_rounds_n_queries}`, eq. `\label{eq:gammaubeta}`), concrete finite-
and infinite-round specializations (`ℓ = 2, 3, 4, ∞`), strict `< 2` separation for `δ < 2`, and
joint intended-domain non-vacuity for Endre Csóka and András Pongrácz, *Finding cliques and dense
subgraphs using edge queries* (`ECs_AP_cliques.tex`,
`arXiv:2310.06826`, DOI: `10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.thm_main_of_gamma_ge`,
  `Papers.arxiv_2310_06826.thm_main_top`,
  `Papers.arxiv_2310_06826.thm_main_two_lo`,
  `Papers.arxiv_2310_06826.thm_main_two_hi`,
  `Papers.arxiv_2310_06826.thm_main`:
  Theorem 1 (`\label{thm:main}`, eq. `\label{eq:gammaub}`), upper bounds on `alphaStarClique δ ℓ`
  for `δ ∈ [1, 2]` and `ℓ ≥ 3` (including `ℓ = ∞`) as well as the piecewise `ℓ = 2` regimes.
- `Papers.arxiv_2310_06826.thm_main_strict_lt_two`:
  strict upper bound `alphaStarClique δ ℓ < 2` for `δ ∈ [1, 2)` and `2 ≤ ℓ`.
- `Papers.arxiv_2310_06826.cor_three_rounds_n_queries`,
  `Papers.arxiv_2310_06826.cor_three_rounds_eq_three`,
  `Papers.arxiv_2310_06826.cor_one_three`,
  `Papers.arxiv_2310_06826.cor_four_rounds`:
  Corollary 2 (`\label{cor:three_rounds_n_queries}`, eq. `\label{eq:gammaubeta}`) and concrete
  `ℓ = 3`, `(δ = 1, ℓ = 3)`, and `ℓ = 4` bounds.
- `Papers.arxiv_2310_06826.cliqueBounds_nonvacuous`:
  joint intended-domain non-vacuity witness at `(δ = 1, ℓ = 3)` and `(δ = 1, ℓ = 2)`.

## Source correspondence

- Section 1, lines 250–294: Theorem `\label{thm:main}`,
  Corollary `\label{cor:three_rounds_n_queries}`, and concrete bounds
  for `ℓ = 2, 3, 4, ∞` and `(δ = 1, ℓ = 3)`.
- Section 3, lines 821–859: Proof of Theorem `\label{thm:main}`.
-/

public section

namespace Papers.arxiv_2310_06826

private theorem alphaStarClique_le_of_critical_bound {δ : ℝ} {ℓ : ℕ∞}
    (hδ : δ ∈ Set.Icc 1 2) (hℓ : 1 ≤ ℓ) (hγ_pos : 0 < gamma ℓ)
    (hm_le : (2 - δ) / (4 * gamma ℓ) ≤
      (1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) / 2) :
    alphaStarClique δ ℓ ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ)) := by
  rcases eq_or_lt_of_le hδ.2 with rfl | _
  · norm_num
    exact alphaStarClique_le_two 2 ℓ
  · set β : ℝ := 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))
    set αs : ℝ := alphaStarClique δ ℓ
    by_contra hlt
    push Not at hlt
    set m₀ : ℝ := (2 - δ) / (4 * gamma ℓ)
    have hm₀_nonneg : 0 ≤ m₀ := div_nonneg (sub_nonneg.mpr hδ.2) (by positivity)
    have hm₀_le : m₀ ≤ αs / 2 := hm_le.trans (by linarith)
    have hineq := prop_ineqcl_alphaStar hℓ ⟨hm₀_nonneg, hm₀_le⟩
    have hγ_ne : gamma ℓ ≠ 0 := hγ_pos.ne'
    have hcalc : αs ^ 2 / 2 - αs - 2 * gamma ℓ * m₀ ^ 2 + (2 - δ) * m₀ =
        ((αs - 1) ^ 2 - (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) / 2 := by
      dsimp only [m₀]
      field_simp
      ring
    have hsq_le : (αs - 1) ^ 2 ≤ 1 - (2 - δ) ^ 2 / (4 * gamma ℓ) := by
      change αs ^ 2 / 2 - αs - 2 * gamma ℓ * m₀ ^ 2 + (2 - δ) * m₀ ≤ 0 at hineq
      rw [hcalc] at hineq
      linarith
    have hsqrt_lt : Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ)) < αs - 1 := by
      dsimp only [β] at hlt
      linarith
    have hrad_lt : 1 - (2 - δ) ^ 2 / (4 * gamma ℓ) < (αs - 1) ^ 2 := by
      have hsq_lt := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      have hrad_nonneg : 0 ≤ 1 - (2 - δ) ^ 2 / (4 * gamma ℓ) :=
        le_trans (sq_nonneg (αs - 1)) hsq_le
      rwa [Real.sq_sqrt hrad_nonneg] at hsq_lt
    linarith

/-- Main upper bound `\label{eq:gammaub}` for any round bound `ℓ ≥ 1` satisfying
`3 / 8 ≤ gamma ℓ`. -/
theorem thm_main_of_gamma_ge {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) (hℓ : 1 ≤ ℓ)
    (hγ : 3 / 8 ≤ gamma ℓ) :
    alphaStarClique δ ℓ ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ)) := by
  have hγ_pos : 0 < gamma ℓ := by linarith
  refine alphaStarClique_le_of_critical_bound hδ hℓ hγ_pos ?_
  have h2mδ : 0 ≤ 2 - δ ∧ 2 - δ ≤ 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have hsq_le : (2 - δ) ^ 2 ≤ 1 := by nlinarith
  have hdiv_le : (2 - δ) ^ 2 / (4 * gamma ℓ) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt_ge : 1 / 3 ≤ Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Fully adaptive (`ℓ = ∞`) upper bound `alphaStarClique δ ⊤ ≤ 1 + √(1 - (2 - δ)^2 / 2)`. -/
theorem thm_main_top {δ : ℝ} (hδ : δ ∈ Set.Icc 1 2) :
    alphaStarClique δ ⊤ ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / 2) := by
  have h := thm_main_of_gamma_ge hδ (le_top : (1 : ℕ∞) ≤ ⊤)
    (by rw [prop_linfty_gamma]; norm_num)
  rw [prop_linfty_gamma] at h
  norm_num at h
  exact h

/-- Two-round low-query regime (`δ ∈ [1, 6 / 5]`): `alphaStarClique δ 2 ≤ 4 * δ / 3`. -/
theorem thm_main_two_lo {δ : ℝ} (hδ : δ ∈ Set.Icc 1 (6 / 5)) :
    alphaStarClique δ 2 ≤ 4 * δ / 3 := by
  set αs : ℝ := alphaStarClique δ 2
  rcases le_or_gt αs 0 with hα0 | hα_pos
  · linarith [hδ.1]
  · have hineq := prop_ineqcl_alphaStar (δ := δ) (ℓ := 2) (m := αs / 2)
      (by norm_num) ⟨by linarith, le_rfl⟩
    rw [gamma_two] at hineq
    have hfac : αs ^ 2 / 2 - αs - 2 * (1 / 4 : ℝ) * (αs / 2) ^ 2 + (2 - δ) * (αs / 2) =
        αs * (3 * αs - 4 * δ) / 8 := by ring
    change αs ^ 2 / 2 - αs - 2 * (1 / 4 : ℝ) * (αs / 2) ^ 2 + (2 - δ) * (αs / 2) ≤ 0 at hineq
    rw [hfac] at hineq
    nlinarith

/-- Two-round high-query regime (`δ ∈ [6 / 5, 2]`):
`alphaStarClique δ 2 ≤ 1 + √(1 - (2 - δ)^2)`. -/
theorem thm_main_two_hi {δ : ℝ} (hδ : δ ∈ Set.Icc (6 / 5) 2) :
    alphaStarClique δ 2 ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2) := by
  have hδ12 : δ ∈ Set.Icc 1 2 := ⟨by linarith [hδ.1], hδ.2⟩
  have hγ_pos : 0 < gamma 2 := by rw [gamma_two]; norm_num
  have hbound : alphaStarClique δ 2 ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma 2)) := by
    refine alphaStarClique_le_of_critical_bound hδ12 (by norm_num) hγ_pos ?_
    rw [gamma_two]
    have hsq : (3 - 2 * δ) ^ 2 ≤ 1 - (2 - δ) ^ 2 := by
      have hid : 1 - (2 - δ) ^ 2 - (3 - 2 * δ) ^ 2 = (5 * δ - 6) * (2 - δ) := by ring
      have hpos : 0 ≤ (5 * δ - 6) * (2 - δ) :=
        mul_nonneg (by linarith [hδ.1]) (by linarith [hδ.2])
      linarith
    have hsqrt := Real.le_sqrt_of_sq_le hsq
    norm_num
    linarith
  rw [gamma_two] at hbound
  norm_num at hbound
  exact hbound

/-- Theorem 1 (`\label{thm:main}`, eq. `\label{eq:gammaub}`): adaptive clique upper bounds for
`δ ∈ [1, 2]` and `ℓ ≥ 3` (including `ℓ = ∞`), plus the piecewise `ℓ = 2` bounds. -/
theorem thm_main {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Icc 1 2) :
    (3 ≤ ℓ → alphaStarClique δ ℓ ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ))) ∧
    (ℓ = 2 → δ ∈ Set.Icc (6 / 5) 2 →
      alphaStarClique δ 2 ≤ 1 + Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma 2))) ∧
    (ℓ = 2 → δ ∈ Set.Icc 1 (6 / 5) → alphaStarClique δ 2 ≤ 4 * δ / 3) := by
  refine ⟨fun hℓ ↦ ?_, fun _ hδ' ↦ ?_, fun _ hδ' ↦ thm_main_two_lo hδ'⟩
  · exact thm_main_of_gamma_ge hδ (le_trans (by norm_num) hℓ)
      (by simpa only [gamma_three] using gamma_mono hℓ)
  · have h := thm_main_two_hi hδ'
    rw [gamma_two]
    simpa using h

/-- For all `δ ∈ [1, 2)` and `2 ≤ ℓ`, `alphaStarClique δ ℓ < 2`. -/
theorem thm_main_strict_lt_two {δ : ℝ} {ℓ : ℕ∞} (hδ : δ ∈ Set.Ico 1 2) (hℓ : 2 ≤ ℓ) :
    alphaStarClique δ ℓ < 2 := by
  have hδ12 : δ ∈ Set.Icc 1 2 := ⟨hδ.1, hδ.2.le⟩
  have hsq_pos : 0 < (2 - δ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hδ.2)
  rcases eq_or_lt_of_le hℓ with rfl | hℓ_gt
  · rcases le_or_gt δ (6 / 5) with hle | hgt
    · exact (thm_main_two_lo ⟨hδ.1, hle⟩).trans_lt (by linarith)
    · have h := thm_main_two_hi ⟨hgt.le, hδ.2.le⟩
      have hsqrt : Real.sqrt (1 - (2 - δ) ^ 2) < 1 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      linarith
  · have h3 : (3 : ℕ∞) ≤ ℓ := by
      cases ℓ with
      | top => exact le_top
      | coe n =>
        have h2n : 2 < n := ENat.natCast_lt_natCast.mp hℓ_gt
        exact_mod_cast (by omega : 3 ≤ n)
    have h := (thm_main hδ12).1 h3
    have hγ_pos : 0 < gamma ℓ := by
      have : (3 / 8 : ℝ) ≤ gamma ℓ := by simpa only [gamma_three] using gamma_mono h3
      linarith
    have hdiv_pos : 0 < (2 - δ) ^ 2 / (4 * gamma ℓ) := div_pos hsq_pos (by positivity)
    have hsqrt : Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma ℓ)) < 1 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith

/-- Corollary 2 (`\label{cor:three_rounds_n_queries}`, eq. `\label{eq:gammaubeta}`):
explicit adaptive clique upper bound for finite round count `ℓ ≥ 3`. -/
theorem cor_three_rounds_n_queries {δ : ℝ} {ℓ : ℕ} (hδ : δ ∈ Set.Icc 1 2) (hℓ : 3 ≤ ℓ) :
    alphaStarClique δ (ℓ : ℕ∞) ≤
      1 + Real.sqrt (1 - (2 - δ) ^ 2 / (2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 3) - (ℓ : ℝ) + 2))) := by
  have hℓ_enat : (3 : ℕ∞) ≤ (ℓ : ℕ∞) := by exact_mod_cast hℓ
  have hmain := (thm_main hδ).1 hℓ_enat
  have hγ_ge : (3 / 8 : ℝ) ≤ gamma (ℓ : ℕ∞) := by
    simpa only [gamma_three] using gamma_mono hℓ_enat
  have hγ_le := gamma_le_of_three_le hℓ
  have hpow_ge : ((ℓ - 3 : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (ℓ - 3) := by
    have hnat : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    exact_mod_cast hnat (ℓ - 3)
  rw [Nat.cast_sub hℓ] at hpow_ge
  push_cast at hpow_ge
  set D : ℝ := 3 * (2 : ℝ) ^ (ℓ - 3) - (ℓ : ℝ) + 2
  have hℓr : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hD_ge : 2 ≤ D := by
    dsimp only [D]
    linarith
  have hD_pos : 0 < D := by linarith
  have hpow_rel : (2 : ℝ) ^ (ℓ - 1) = 4 * (2 : ℝ) ^ (ℓ - 3) := by
    rw [show ℓ - 1 = (ℓ - 3) + 2 by omega, pow_add]
    ring
  have hdenom_eq : 3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8 = 4 * D := by
    dsimp only [D]
    rw [hpow_rel]
    ring
  have h4γ_le : 4 * gamma (ℓ : ℕ∞) ≤ 2 - 1 / D := by
    have hmul : 4 * gamma (ℓ : ℕ∞) ≤
        4 * (1 / 2 - 1 / (3 * (2 : ℝ) ^ (ℓ - 1) - 4 * (ℓ : ℝ) + 8)) := by linarith
    rw [hdenom_eq] at hmul
    have hid : 4 * (1 / 2 - 1 / (4 * D)) = 2 - 1 / D := by
      field_simp
      ring
    linarith
  have h4γ_pos : 0 < 4 * gamma (ℓ : ℕ∞) := by linarith
  have hdiv_le : (2 - δ) ^ 2 / (2 - 1 / D) ≤ (2 - δ) ^ 2 / (4 * gamma (ℓ : ℕ∞)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) h4γ_pos h4γ_le
  have hsqrt_le : Real.sqrt (1 - (2 - δ) ^ 2 / (4 * gamma (ℓ : ℕ∞))) ≤
      Real.sqrt (1 - (2 - δ) ^ 2 / (2 - 1 / D)) :=
    Real.sqrt_le_sqrt (by linarith)
  exact hmain.trans (by linarith)

/-- Concrete 3-round bound: `alphaStarClique δ 3 ≤ 1 + √(1 - 2 / 3 * (2 - δ)^2)`. -/
theorem cor_three_rounds_eq_three {δ : ℝ} (hδ : δ ∈ Set.Icc 1 2) :
    alphaStarClique δ 3 ≤ 1 + Real.sqrt (1 - 2 / 3 * (2 - δ) ^ 2) := by
  have h := cor_three_rounds_n_queries hδ (ℓ := 3) le_rfl
  norm_num at h
  rwa [show (2 - δ) ^ 2 / (3 / 2 : ℝ) = 2 / 3 * (2 - δ) ^ 2 by ring] at h

/-- Concrete `(δ = 1, ℓ = 3)` bound: `alphaStarClique 1 3 ≤ 1 + 1 / √3`. -/
theorem cor_one_three : alphaStarClique 1 3 ≤ 1 + 1 / Real.sqrt 3 := by
  have h := cor_three_rounds_eq_three (δ := 1) ⟨le_rfl, by norm_num⟩
  norm_num at h
  simpa only [one_div, Real.sqrt_inv] using h

/-- Concrete 4-round bound: `alphaStarClique δ 4 ≤ 1 + √(1 - 4 / 7 * (2 - δ)^2)`. -/
theorem cor_four_rounds {δ : ℝ} (hδ : δ ∈ Set.Icc 1 2) :
    alphaStarClique δ 4 ≤ 1 + Real.sqrt (1 - 4 / 7 * (2 - δ) ^ 2) := by
  have h := cor_three_rounds_n_queries hδ (ℓ := 4) (by norm_num)
  norm_num at h
  rwa [show (2 - δ) ^ 2 / (7 / 4 : ℝ) = 4 / 7 * (2 - δ) ^ 2 by ring] at h

/-- Joint intended-domain non-vacuity witness at `(δ = 1, ℓ = 3)` and `(δ = 1, ℓ = 2)`:
`1 / 4 ≤ alphaStarClique 1 3 ≤ 1 + 1 / √3 < 2` and `1 / 4 ≤ alphaStarClique 1 2 ≤ 4 / 3`. -/
theorem cliqueBounds_nonvacuous :
    (1 / 4 ≤ alphaStarClique 1 3 ∧ alphaStarClique 1 3 ≤ 1 + 1 / Real.sqrt 3 ∧
      alphaStarClique 1 3 < 2) ∧
    (1 / 4 ≤ alphaStarClique 1 2 ∧ alphaStarClique 1 2 ≤ 4 / 3) := by
  refine ⟨⟨?_, cor_one_three, thm_main_strict_lt_two ⟨le_rfl, by norm_num⟩ (by norm_num)⟩,
    ⟨?_, ?_⟩⟩
  · simpa using delta_div_four_le_alphaStarClique (δ := 1) (ℓ := 3) ⟨le_rfl, by norm_num⟩
      (by norm_num)
  · simpa using delta_div_four_le_alphaStarClique (δ := 1) (ℓ := 2) ⟨le_rfl, by norm_num⟩
      (by norm_num)
  · simpa using thm_main_two_lo (δ := 1) ⟨le_rfl, by norm_num⟩

end Papers.arxiv_2310_06826
