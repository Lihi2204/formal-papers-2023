module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Blanquicett, Janko Gravner, David
   Sivakoff, Luke Wilson, "Two-dimensional supercritical growth dynamics with one-dimensional
   nucleation", arXiv:2305.04378, https://arxiv.org/abs/2305.04378v1, DOI:
   https://doi.org/10.1214/25-aap2198. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04378.FiniteLThree
public import Papers.arxiv_2305_04378.PrelimBounds
public import Papers.arxiv_2305_04378.ZeroSets

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Papers.arxiv_2305_04378.FiniteLOne
import Papers.arxiv_2305_04378.FiniteLTwo
import Papers.arxiv_2305_04378.GeneralLineLower

/-!
# Lemma `\label{lemma-L4}` and Theorem `\label{thm-L-finite}`: Finite L-Shaped Young Diagrams

This module completes `\label{sec-L-finite}` under standard Lean axioms by proving Lemma
`\label{lemma-L4}` (combining the strip upper bounds of `FiniteLOne` with the asymmetric line-growth
lower bound of `GeneralLineLower`) and assembling all four parts of Theorem `\label{thm-L-finite}`
(with the repaired $2 \le s < r$ hypothesis in Part 3; see `not_isLowerPower_finiteLZeroSet_s_one`
in `FiniteLThree` for the $s = 1$ counterexample).

## Main declarations

- `Papers.arxiv_2305_04378.isPureCriticalPower_preimage_swap_iff`: invariance of pure critical
  powers under coordinate transposition of the zero set.
- `Papers.arxiv_2305_04378.isLowerPower_finiteLZeroSet_left_gt_half`: lower power $s - s / r$
  for `finiteLZeroSet r s 1` when $r < 2 s$ and $s < r$.
- `Papers.arxiv_2305_04378.lemma_L4`: full statement of Lemma `\label{lemma-L4}` for
  `finiteLZeroSet r s 1`.
- `Papers.arxiv_2305_04378.finiteL4_power_gap_le_half`: elementary verification that the upper
  and lower powers in Part 4 differ by at most $1 / 2$.
- `Papers.arxiv_2305_04378.thm_L_finite`: all four parts of Theorem `\label{thm-L-finite}`.

## Source correspondence

`lng2.tex` (`arXiv:2305.04378v1`):
- `\label{thm-L-finite}` (lines 502–528, proof lines 2902–2904): `thm_L_finite`.
- `\label{lemma-L4}` (lines 2880–2900): `lemma_L4`, `isLowerPower_finiteLZeroSet_left_gt_half`.
-/

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2305_04378

public section

/-! ### 1. Zero-set transposition and inclusion helpers -/

/-- Transposing coordinates exchanges the parameters $s_1$ and $s_2$ of `finiteLZeroSet`. -/
theorem finiteLZeroSet_preimage_swap (r s₁ s₂ : ℕ) :
    Prod.swap ⁻¹' finiteLZeroSet r s₁ s₂ = finiteLZeroSet r s₂ s₁ := by
  ext ⟨a, b⟩
  simp only [Set.mem_preimage, Prod.swap_prod_mk, mem_finiteLZeroSet]
  tauto

/-- For $s < r$, `lineGrowthZeroSet r s` is contained in `finiteLZeroSet r 1 s`. -/
theorem lineGrowthZeroSet_subset_finiteLZeroSet_right {r s : ℕ} (hsr : s < r) :
    lineGrowthZeroSet r s ⊆ finiteLZeroSet r 1 s := by
  intro ⟨a, b⟩ h
  rw [mem_lineGrowthZeroSet] at h
  rw [mem_finiteLZeroSet]
  exact ⟨h.1, h.2.trans hsr, Or.inr h.2⟩

/-- For $s < r$, the transposed `lineGrowthZeroSet r s` is contained in `finiteLZeroSet r s 1`. -/
theorem preimage_swap_lineGrowthZeroSet_subset_finiteLZeroSet_left {r s : ℕ} (hsr : s < r) :
    Prod.swap ⁻¹' lineGrowthZeroSet r s ⊆ finiteLZeroSet r s 1 := by
  intro ⟨a, b⟩ h
  rw [Set.mem_preimage, Prod.swap_prod_mk, mem_lineGrowthZeroSet] at h
  rw [mem_finiteLZeroSet]
  exact ⟨h.2.trans hsr, h.1, Or.inl h.2⟩

/-- Pure critical power is invariant under coordinate transposition of the zero set. -/
theorem isPureCriticalPower_preimage_swap_iff (Z : Set (ℕ × ℕ)) (ρ : ℕ) (γ : ℝ) :
    IsPureCriticalPower (Prod.swap ⁻¹' Z) ρ γ ↔ IsPureCriticalPower Z ρ γ := by
  have hbi : Function.Bijective (Prod.swap : ℤ × ℤ → ℤ × ℤ) := Prod.swap_bijective
  have hmeas : Measurable (Set.image (Prod.swap : ℤ × ℤ → ℤ × ℤ)) :=
    ProbabilityTheory.measurable_image_set_of_injective hbi.injective
  have heq_le : ∀ p c a, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
    intro p c a
    have hm : MeasurableSet
        {ξ₀ : Set (ℤ × ℤ) | ennrealLeReal
          (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} :=
      measurableSet_ennrealLeReal
        ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) (c * a)
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}
        = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
            {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image Prod.swap ⁻¹'
              {ξ₀ | ennrealLeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}) :=
            map_measureReal_apply hmeas hm
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | ennrealLeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            congr 1; ext ξ₀; simp [crossOriginHitTime_preimage_swap]
  have heq_ge : ∀ p c a, (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
      {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} =
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
        {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
    intro p c a
    have hm : MeasurableSet
        {ξ₀ : Set (ℤ × ℤ) | ennrealGeReal
          (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} :=
      measurableSet_ennrealGeReal
        ((measurable_of_countable _).comp (measurable_crossOriginHitTime _ _)) (c * a)
    calc
      (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
          {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}
        = ((setBer((Set.univ : Set (ℤ × ℤ)), p)).map (Set.image Prod.swap)).real
            {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            rw [map_image_setBernoulli_univ_of_bijective hbi p]
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            (Set.image Prod.swap ⁻¹'
              {ξ₀ | ennrealGeReal (crossOriginHitTime (Prod.swap ⁻¹' Z) ρ ξ₀ : ℝ≥0∞) (c * a)}) :=
            map_measureReal_apply hmeas hm
      _ = (setBer((Set.univ : Set (ℤ × ℤ)), p)).real
            {ξ₀ | ennrealGeReal (crossOriginHitTime Z ρ ξ₀ : ℝ≥0∞) (c * a)} := by
            congr 1; ext ξ₀; simp [crossOriginHitTime_preimage_swap]
  simp only [isPureCriticalPower_def, isCriticalPower_def, isLowerPower_preimage_swap_iff,
    isUpperPower_preimage_swap_iff, stochAsymp_def, stochLe_def, stochGe_def, heq_le, heq_ge]

/-! ### 2. Lemma `\label{lemma-L4}` -/

/-- **Lemma `\label{lemma-L4}` lower power ($s > r / 2$)**: For $1 \le s < r$ with $r < 2 s$ and
$1 \le \rho$, `finiteLZeroSet r s 1` has lower power $s - s / r$. -/
theorem isLowerPower_finiteLZeroSet_left_gt_half {r s ρ : ℕ}
    (hs : 1 ≤ s) (hsr : s < r) (hgt : r < 2 * s) (hρ : 1 ≤ ρ) :
    IsLowerPower (finiteLZeroSet r s 1) ρ ((s : ℝ) - (s : ℝ) / (r : ℝ)) := by
  have hs2 : 2 ≤ s := by omega
  have hline : IsLowerPower (lineGrowthZeroSet r s) ρ ((s : ℝ) - (s : ℝ) / (r : ℝ)) := by
    simpa [asymLineGamma_eq_sub (by omega : r ≠ 0)] using
      isLowerPower_lineGrowthZeroSet_asym hs2 hsr hρ
  have hswap : IsLowerPower (Prod.swap ⁻¹' lineGrowthZeroSet r s) ρ ((s : ℝ) - (s : ℝ) / (r : ℝ)) :=
    (isLowerPower_preimage_swap_iff (lineGrowthZeroSet r s) ρ _).mpr hline
  have hlow : IsLowerSet (Prod.swap ⁻¹' lineGrowthZeroSet r s) := by
    intro a b hle ha
    exact isLowerSet_lineGrowthZeroSet r s (Prod.mk_le_mk.mpr ⟨hle.2, hle.1⟩) ha
  exact hswap.mono_zeroSet hlow (preimage_swap_lineGrowthZeroSet_subset_finiteLZeroSet_left hsr)

/-- **Lemma `\label{lemma-L4}`**: For `finiteLZeroSet r s 1` (minimal counts $(0, r)$, $(s, 1)$,
$(r, 0)$) with $1 \le s < r \le \rho$:
1. If $2 s \le r$, the pure critical power is $\gamma_c = r / 2$.
2. If $r < 2 s$, $s - s / r$ is a lower power and $s + 1 - (2 s + 1) / (r + 1)$ is an upper
   power. -/
theorem lemma_L4 {r s ρ : ℕ} (hs : 1 ≤ s) (hsr : s < r) (hρ : r ≤ ρ) :
    (2 * s ≤ r → IsPureCriticalPower (finiteLZeroSet r s 1) ρ ((r : ℝ) / 2)) ∧
    (r < 2 * s →
      IsLowerPower (finiteLZeroSet r s 1) ρ ((s : ℝ) - (s : ℝ) / (r : ℝ)) ∧
      IsUpperPower (finiteLZeroSet r s 1) ρ
        ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1))) :=
  ⟨fun hle ↦ isPureCriticalPower_finiteLZeroSet_left_le_half hs hle hρ,
   fun hgt ↦ ⟨isLowerPower_finiteLZeroSet_left_gt_half hs hsr hgt (by omega),
     isUpperPower_finiteLZeroSet_left_gt_half hs hsr hgt hρ⟩⟩

/-- Gap bound in Part 4 of Theorem `\label{thm-L-finite}`: for $s < r < 2 s$, the upper power
$s + 1 - (2 s + 1) / (r + 1)$ and lower power $s - s / r$ differ by at most $1 / 2$. -/
theorem finiteL4_power_gap_le_half {r s : ℕ} (hsr : s < r) (hgt : r < 2 * s) :
    ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)) - ((s : ℝ) - (s : ℝ) / (r : ℝ)) ≤ 1 / 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hgt_r : (r : ℝ) < 2 * (s : ℝ) := by exact_mod_cast hgt
  have hnum : 2 * ((r : ℝ) ^ 2 - (s : ℝ) * (r : ℝ) + (s : ℝ)) ≤ (r : ℝ) * ((r : ℝ) + 1) := by
    nlinarith
  have hdiff : ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)) - ((s : ℝ) - (s : ℝ) / (r : ℝ)) =
      ((r : ℝ) ^ 2 - (s : ℝ) * (r : ℝ) + (s : ℝ)) / ((r : ℝ) * ((r : ℝ) + 1)) := by
    field_simp; ring
  rw [hdiff, div_le_div_iff₀ (mul_pos hr_pos hr1_pos) (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ### 3. Theorem `\label{thm-L-finite}` -/

/-- **Theorem `\label{thm-L-finite}`**: Classification and bounds for finite L-shaped Young
diagrams `finiteLZeroSet r s₁ s₂` (minimal counts $(0, r)$, $(s_1, s_2)$, $(r, 0)$) with
$r \le \rho$:
1. For $s_1 = 1$, $s_2 = s$ with $1 \le s \le r / 2$, the pure critical power is $\gamma_c = r / 2$.
2. For $s_1 = s_2 = 2$ and $r \ge 6$, the pure critical power is $\gamma_c = 2 r / 3$.
3. For $s_1 = s_2 = s$ with $1 \le s < r$, `finiteL3UpperGamma r s` is an upper power, and for
   $2 \le s < r$ (repaired hypothesis; at $s = 1$, `finiteL3LowerGamma r 1 = 0`),
   `finiteL3LowerGamma r s` is a lower power.
4. For $s_1 = 1$, $s_2 = s$ with $r / 2 < s < r$, $s - s / r$ is a lower power and
   $s + 1 - (2 s + 1) / (r + 1)$ is an upper power, differing by at most $1 / 2$. -/
theorem thm_L_finite {r ρ : ℕ} (hrρ : r ≤ ρ) :
    (∀ {s : ℕ}, 1 ≤ s → 2 * s ≤ r →
      IsPureCriticalPower (finiteLZeroSet r 1 s) ρ ((r : ℝ) / 2)) ∧
    (6 ≤ r →
      IsPureCriticalPower (finiteLZeroSet r 2 2) ρ (2 * (r : ℝ) / 3)) ∧
    (∀ {s : ℕ}, 1 ≤ s → s < r →
      (2 ≤ s → IsLowerPower (finiteLZeroSet r s s) ρ (finiteL3LowerGamma r s)) ∧
      IsUpperPower (finiteLZeroSet r s s) ρ (finiteL3UpperGamma r s)) ∧
    (∀ {s : ℕ}, 1 ≤ s → s < r → r < 2 * s →
      IsLowerPower (finiteLZeroSet r 1 s) ρ ((s : ℝ) - (s : ℝ) / (r : ℝ)) ∧
      IsUpperPower (finiteLZeroSet r 1 s) ρ
        ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)) ∧
      ((s : ℝ) + 1 - (2 * (s : ℝ) + 1) / ((r : ℝ) + 1)) -
        ((s : ℝ) - (s : ℝ) / (r : ℝ)) ≤ 1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs hle
    rw [← finiteLZeroSet_preimage_swap r s 1, isPureCriticalPower_preimage_swap_iff]
    exact isPureCriticalPower_finiteLZeroSet_left_le_half hs hle hrρ
  · intro hr6
    exact isPureCriticalPower_finiteLZeroSet_two hr6 hrρ
  · intro s hs hsr
    exact ⟨fun hs2 ↦ isLowerPower_finiteLZeroSet_symm hs2 hsr (by omega),
      isUpperPower_finiteLZeroSet_symm hs hsr hrρ⟩
  · intro s hs hsr hgt
    refine ⟨?_, ?_, finiteL4_power_gap_le_half hsr hgt⟩
    · rw [← finiteLZeroSet_preimage_swap r s 1, isLowerPower_preimage_swap_iff]
      exact isLowerPower_finiteLZeroSet_left_gt_half hs hsr hgt (by omega)
    · rw [← finiteLZeroSet_preimage_swap r s 1, isUpperPower_preimage_swap_iff]
      exact isUpperPower_finiteLZeroSet_left_gt_half hs hsr hgt hrρ

end

end Papers.arxiv_2305_04378
