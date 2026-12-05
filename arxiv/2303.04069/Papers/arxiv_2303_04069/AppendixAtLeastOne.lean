module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Bonnet, Hélène Leman, "Site
   frequency spectrum of a rescued population under rare resistant mutations", arXiv:2303.04069,
   https://arxiv.org/abs/2303.04069. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MarkedLeafDepth
public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2303_04069.LargeFamilyKernels

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Conditional Generation and Appearance-Time Laws Given At Least One Marked Leaf

This module formalizes both the unshifted marked-Galton–Watson generation law and Erlang-mixture
appearance-time density from Appendix Lemma A.3 of `arXiv:2303.04069v1` (`2023-03-07`) and the
repaired laws accounting for root sensitivity (`ω([]) = 2`), together with an exact quantitative
disproof at generation `1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_04069.unshiftedAtLeastOnePMF`,
  `Papers.arxiv_2303_04069.unshiftedAtLeastOneDensity`: unshifted conditional generation PMF
  and closed-form Erlang-mixture density.
* `Papers.arxiv_2303_04069.repairedAtLeastOnePMF`,
  `Papers.arxiv_2303_04069.repairedAtLeastOneDensity`: repaired conditional edge-depth PMF
  (given root division `ω([]) = 2` and at least one marked leaf) and closed-form density.
* `Papers.arxiv_2303_04069.conjBinaryProb_eq_conjDivProb`: bridge equating
  `ProbabilityTheory.conjBinaryProb` at `(p_N, 1 - β_N)` with `conjDivProb`.
* `Papers.arxiv_2303_04069.lemma_TN_annexe_unshifted_pmf`,
  `Papers.arxiv_2303_04069.hasSum_unshiftedAtLeastOneDensity`,
  `Papers.arxiv_2303_04069.hasSum_unshiftedAtLeastOnePMF_one`: unshifted PMF, Erlang
  series sum, and normalization.
* `Papers.arxiv_2303_04069.lemma_TN_annexe_repaired_pmf_markedGW`,
  `Papers.arxiv_2303_04069.lemma_TN_annexe_repaired_pmf_markedGW_zero`,
  `Papers.arxiv_2303_04069.hasSum_repairedAtLeastOneDensity`,
  `Papers.arxiv_2303_04069.hasSum_repairedAtLeastOnePMF_one`,
  `Papers.arxiv_2303_04069.setIntegral_repairedAtLeastOneDensity_Ioi_eq_one`: repaired PMF,
  Erlang series sum, normalization, and unit density integral on `(0, ∞)`.
* `Papers.arxiv_2303_04069.lemma_TN_annexe_literal_ne_repaired_pmf`,
  `Papers.arxiv_2303_04069.lemma_TN_annexe_cond_ne_repaired_cond`: exact gap and inequality
  disproving the unshifted formula for root-sensitive trees.

## Source correspondence

* Appendix Lemma A.3 (`\label{lem:TN_annexe}`, `main.tex:1020-1081`) and conjugate parameter
  `\label{def:pNtilde}` (`main.tex:1023-1025`).

## Formalization Notes

* In `\label{lem:TN_annexe}` (`main.tex:1020-1081`), the proof computes the conditional leaf
  generation law `unshiftedAtLeastOnePMF` on the unconditioned marked binary Galton–Watson tree
  `markedBinaryGWMarkedLeafMeasure p_N β_N` given `K ≥ 1`, omitting the root-sensitivity
  condition `ω([]) = 2` (`\mathcal{E}^{\mathcal{T}_N}`). Unlike the `K = 1` case, conditioning on
  `ω([]) = 2` under `K ≥ 1` changes the distribution (`lemma_TN_annexe_literal_ne_repaired_pmf`
  and `lemma_TN_annexe_cond_ne_repaired_cond`); the exact edge-depth PMF and density on
  `{K ≥ 1, ω([]) = 2}` are `repairedAtLeastOnePMF` and `repairedAtLeastOneDensity`.
-/

public section

namespace Papers.arxiv_2303_04069

open Real MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory Topology

/-! ### Definitions and API lemmas -/

/-- Unshifted conditional marked-leaf generation probability mass function given at least one
marked leaf without root-division conditioning. -/
noncomputable def unshiftedAtLeastOnePMF (p q : ℝ) (g : ℕ) : ℝ :=
  (2 ^ (g - 1) / (p - q)) *
    ((p ^ g - q ^ g) / (g : ℝ) - 2 * (p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1))

theorem unshiftedAtLeastOnePMF_def :
    unshiftedAtLeastOnePMF = fun (p q : ℝ) (g : ℕ) ↦
      (2 ^ (g - 1) / (p - q)) *
        ((p ^ g - q ^ g) / (g : ℝ) - 2 * (p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1)) := by
  rfl

@[simp, grind =]
theorem unshiftedAtLeastOnePMF_apply (p q : ℝ) (g : ℕ) :
    unshiftedAtLeastOnePMF p q g =
      (2 ^ (g - 1) / (p - q)) *
        ((p ^ g - q ^ g) / (g : ℝ) - 2 * (p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1)) := by
  rfl

/-- Repaired conditional marked-leaf edge-depth probability mass function given at least one
marked leaf and root division. -/
noncomputable def repairedAtLeastOnePMF (p q : ℝ) (g : ℕ) : ℝ :=
  (2 ^ g / (p ^ 2 - q ^ 2)) *
    ((p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1) -
      2 * (p ^ (g + 2) - q ^ (g + 2)) / ((g : ℝ) + 2))

theorem repairedAtLeastOnePMF_def :
    repairedAtLeastOnePMF = fun (p q : ℝ) (g : ℕ) ↦
      (2 ^ g / (p ^ 2 - q ^ 2)) *
        ((p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1) -
          2 * (p ^ (g + 2) - q ^ (g + 2)) / ((g : ℝ) + 2)) := by
  rfl

@[simp, grind =]
theorem repairedAtLeastOnePMF_apply (p q : ℝ) (g : ℕ) :
    repairedAtLeastOnePMF p q g =
      (2 ^ g / (p ^ 2 - q ^ 2)) *
        ((p ^ (g + 1) - q ^ (g + 1)) / ((g : ℝ) + 1) -
          2 * (p ^ (g + 2) - q ^ (g + 2)) / ((g : ℝ) + 2)) := by
  rfl

/-- Closed-form Erlang-mixture density of `unshiftedAtLeastOnePMF` at rate `delta0 b₀ d₀`. -/
noncomputable def unshiftedAtLeastOneDensity (b₀ d₀ γ_N t : ℝ) : ℝ :=
  (Real.exp (-t * delta0 b₀ d₀ * (1 - 2 * divProb b₀ d₀ γ_N)) /
      (2 * t * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
    ((1 - Real.exp (-2 * t * delta0 b₀ d₀ * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
        (1 + 1 / (t * delta0 b₀ d₀)) -
      2 * (divProb b₀ d₀ γ_N -
        conjDivProb b₀ d₀ γ_N *
          Real.exp (-2 * t * delta0 b₀ d₀ * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))))

theorem unshiftedAtLeastOneDensity_def :
    unshiftedAtLeastOneDensity = fun (b₀ d₀ γ_N t : ℝ) ↦
      (Real.exp (-t * delta0 b₀ d₀ * (1 - 2 * divProb b₀ d₀ γ_N)) /
          (2 * t * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
        ((1 - Real.exp (-2 * t * delta0 b₀ d₀ * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
            (1 + 1 / (t * delta0 b₀ d₀)) -
          2 * (divProb b₀ d₀ γ_N -
            conjDivProb b₀ d₀ γ_N *
              Real.exp (-2 * t * delta0 b₀ d₀ *
                (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N)))) := by
  rfl

@[simp, grind =]
theorem unshiftedAtLeastOneDensity_apply (b₀ d₀ γ_N t : ℝ) :
    unshiftedAtLeastOneDensity b₀ d₀ γ_N t =
      (Real.exp (-t * delta0 b₀ d₀ * (1 - 2 * divProb b₀ d₀ γ_N)) /
          (2 * t * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
        ((1 - Real.exp (-2 * t * delta0 b₀ d₀ * (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N))) *
            (1 + 1 / (t * delta0 b₀ d₀)) -
          2 * (divProb b₀ d₀ γ_N -
            conjDivProb b₀ d₀ γ_N *
              Real.exp (-2 * t * delta0 b₀ d₀ *
                (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N)))) := by
  rfl

/-- Closed-form Erlang-mixture density of `repairedAtLeastOnePMF` at rate `delta0 b₀ d₀`. -/
noncomputable def repairedAtLeastOneDensity (b₀ d₀ γ_N t : ℝ) : ℝ :=
  (Real.exp (-(t * delta0 b₀ d₀)) /
      (t * (divProb b₀ d₀ γ_N ^ 2 - conjDivProb b₀ d₀ γ_N ^ 2))) *
    ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N - 1) *
          Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 1) -
        ((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N - 1) *
          Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 1)) /
        (2 * (t * delta0 b₀ d₀)) -
      ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) ^ 2 -
            2 * (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 2) *
          Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) - 2) -
        (((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) ^ 2 -
            2 * (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 2) *
          Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) - 2)) /
        (2 * (t * delta0 b₀ d₀) ^ 2))

theorem repairedAtLeastOneDensity_def :
    repairedAtLeastOneDensity = fun (b₀ d₀ γ_N t : ℝ) ↦
      (Real.exp (-(t * delta0 b₀ d₀)) /
          (t * (divProb b₀ d₀ γ_N ^ 2 - conjDivProb b₀ d₀ γ_N ^ 2))) *
        ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N - 1) *
              Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 1) -
            ((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N - 1) *
              Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 1)) /
            (2 * (t * delta0 b₀ d₀)) -
          ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) ^ 2 -
                2 * (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 2) *
              Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) - 2) -
            (((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) ^ 2 -
                2 * (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 2) *
              Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) - 2)) /
            (2 * (t * delta0 b₀ d₀) ^ 2)) := by
  rfl

@[simp, grind =]
theorem repairedAtLeastOneDensity_apply (b₀ d₀ γ_N t : ℝ) :
    repairedAtLeastOneDensity b₀ d₀ γ_N t =
      (Real.exp (-(t * delta0 b₀ d₀)) /
          (t * (divProb b₀ d₀ γ_N ^ 2 - conjDivProb b₀ d₀ γ_N ^ 2))) *
        ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N - 1) *
              Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 1) -
            ((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N - 1) *
              Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 1)) /
            (2 * (t * delta0 b₀ d₀)) -
          ((((2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) ^ 2 -
                2 * (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) + 2) *
              Real.exp (2 * (t * delta0 b₀ d₀) * divProb b₀ d₀ γ_N) - 2) -
            (((2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) ^ 2 -
                2 * (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) + 2) *
              Real.exp (2 * (t * delta0 b₀ d₀) * conjDivProb b₀ d₀ γ_N) - 2)) /
            (2 * (t * delta0 b₀ d₀) ^ 2)) := by
  rfl

/-! ### Parameter bridge -/

/-- Exact identification between `ProbabilityTheory.conjBinaryProb` evaluated at
`(divProb b₀ d₀ γ_N, 1 - leafMarkProb b₀ d₀ γ_N)` and `conjDivProb b₀ d₀ γ_N`. -/
theorem conjBinaryProb_eq_conjDivProb (b₀ d₀ γ_N : ℝ) :
    conjBinaryProb (divProb b₀ d₀ γ_N) (1 - leafMarkProb b₀ d₀ γ_N) = conjDivProb b₀ d₀ γ_N := by
  rw [conjBinaryProb_def, conjDivProb_apply, genParam_apply]

/-! ### Private exponential and telescoping series helpers -/

section SeriesHelpers

private lemma hasSum_exp_series (u : ℝ) :
    HasSum (fun m : ℕ ↦ u ^ m / (m.factorial : ℝ)) (Real.exp u) := by
  have hs := (Real.summable_pow_div_factorial u).hasSum
  rwa [← congrFun NormedSpace.exp_eq_tsum_div u, ← Real.exp_eq_exp_ℝ] at hs

private lemma hasSum_pow_div_factorial_shift_one (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ (k + 1) / ((k + 1).factorial : ℝ)) (Real.exp u - 1) := by
  have h := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ u ^ m / (m.factorial : ℝ)) 1).mpr
    (hasSum_exp_series u)
  simpa [Finset.sum_range_one] using h

private lemma hasSum_pow_div_factorial_shift_two (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k + 2).factorial : ℝ)) (Real.exp u - 1 - u) := by
  have h := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ u ^ m / (m.factorial : ℝ)) 2).mpr
    (hasSum_exp_series u)
  simpa [Finset.sum_range_succ, Finset.sum_range_one, sub_sub] using h

private lemma hasSum_pow_div_factorial_shift_three (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ (k + 3) / ((k + 3).factorial : ℝ))
      (Real.exp u - 1 - u - u ^ 2 / 2) := by
  have h := (hasSum_nat_add_iff' (f := fun m : ℕ ↦ u ^ m / (m.factorial : ℝ)) 3).mpr
    (hasSum_exp_series u)
  simpa [Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_two, sub_sub] using h

private lemma hasSum_phi_series (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ (k + 2) / ((k.factorial : ℝ) * ((k : ℝ) + 2)))
      ((u - 1) * Real.exp u + 1) := by
  have h1 := (hasSum_pow_div_factorial_shift_one u).mul_left u
  have h2 := hasSum_pow_div_factorial_shift_two u
  have hsub := h1.sub h2
  have hval : u * (Real.exp u - 1) - (Real.exp u - 1 - u) = (u - 1) * Real.exp u + 1 := by ring
  rw [hval] at hsub
  refine hsub.congr_fun fun k ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hf1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hf2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; push_cast; ring
  rw [hf1, hf2, pow_succ u (k + 1)]
  field_simp
  ring

private lemma hasSum_psi_series (u : ℝ) :
    HasSum (fun k : ℕ ↦ u ^ (k + 3) / ((k.factorial : ℝ) * ((k : ℝ) + 3)))
      ((u ^ 2 - 2 * u + 2) * Real.exp u - 2) := by
  have h1 := (hasSum_pow_div_factorial_shift_one u).mul_left (u ^ 2)
  have h2 := (hasSum_pow_div_factorial_shift_two u).mul_left (2 * u)
  have h3 := (hasSum_pow_div_factorial_shift_three u).mul_left 2
  have hcomb := (h1.sub h2).add h3
  have hval :
      u ^ 2 * (Real.exp u - 1) - 2 * u * (Real.exp u - 1 - u) +
          2 * (Real.exp u - 1 - u - u ^ 2 / 2) =
        (u ^ 2 - 2 * u + 2) * Real.exp u - 2 := by
    ring
  rw [hval] at hcomb
  refine hcomb.congr_fun fun k ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have hf1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hf2 : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]; push_cast; ring
  have hf3 : ((k + 3).factorial : ℝ) =
      ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul]
    push_cast
    ring
  rw [hf1, hf2, hf3]; simp only [pow_add, pow_one]
  field_simp
  ring

private lemma hasSum_telescoping_pow_div {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {m : ℕ}
    (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ c ^ (k + m) / ((k : ℝ) + (m : ℝ)) -
      c ^ (k + m + 1) / ((k : ℝ) + (m : ℝ) + 1)) (c ^ m / (m : ℝ)) := by
  have hnn : ∀ k : ℕ, 0 ≤ c ^ (k + m) / ((k : ℝ) + (m : ℝ)) -
      c ^ (k + m + 1) / ((k : ℝ) + (m : ℝ) + 1) := fun k ↦ by
    rw [sub_nonneg]
    have hm_pos : (0 : ℝ) < (k : ℝ) + (m : ℝ) := by positivity
    refine div_le_div₀ (pow_nonneg hc0 _) ?_ hm_pos (by linarith)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hc0 _) hc1.le
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.range n,
      (c ^ (k + m) / ((k : ℝ) + (m : ℝ)) - c ^ (k + m + 1) / ((k : ℝ) + (m : ℝ) + 1))) =
      c ^ m / (m : ℝ) - c ^ (n + m) / ((n : ℝ) + (m : ℝ)) := fun n ↦ by
    have hrew : (fun k : ℕ ↦ c ^ (k + m) / ((k : ℝ) + (m : ℝ)) -
        c ^ (k + m + 1) / ((k : ℝ) + (m : ℝ) + 1)) =
        fun k : ℕ ↦ (fun j : ℕ ↦ c ^ (j + m) / ((j : ℝ) + (m : ℝ))) k -
          (fun j : ℕ ↦ c ^ (j + m) / ((j : ℝ) + (m : ℝ))) (k + 1) := by
      ext k
      simp only [Nat.cast_add, Nat.cast_one]
      ring_nf
    rw [hrew, Finset.sum_range_sub']
    simp
  simp_rw [hsum]
  have hlim_pow : Tendsto (fun n : ℕ ↦ c ^ (n + m)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp (tendsto_add_atTop_nat m)
  have hlim_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (m : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_tail : Tendsto (fun n : ℕ ↦ c ^ (n + m) / ((n : ℝ) + (m : ℝ))) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using hlim_pow.mul hlim_inv
  simpa using tendsto_const_nhds.sub hlim_tail

private lemma lintegral_ofReal_gammaPDFReal_Ioi {g : ℕ} (hg : 1 ≤ g) {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal (g : ℝ) r t) = 1 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg
  have h1 := lintegral_gammaPDF_eq_one hg_pos hr
  have hneg : ∫⁻ t in Set.Iio (0 : ℝ), gammaPDF (g : ℝ) r t = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iio fun t (ht : t < 0) ↦ gammaPDF_of_neg ht,
      lintegral_zero]
  rw [← lintegral_add_compl (gammaPDF (g : ℝ) r) measurableSet_Ici, compl_Ici, hneg, add_zero,
    ← setLIntegral_congr Ioi_ae_eq_Ici] at h1
  simpa [gammaPDF] using h1

end SeriesHelpers

/-! ### Unshifted conditional generation law and Erlang-mixture density -/

section UnshiftedLaw

/-- Under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure p_N β_N` conditioned on at least
one marked leaf (`1 ≤ markedLeafCount`), the conditional probability mass function of
`x.2.length + 1 = g` (`1 ≤ g`) equals `unshiftedAtLeastOnePMF p_N q_N g`. -/
theorem lemma_TN_annexe_unshifted_pmf {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))[|
        {x | 1 ≤ markedLeafCount x.1}]).real {x | x.2.length + 1 = g} =
      unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g := by
  have hp := divProb_bounds hb₀ hd₀ hγ
  have hβ := leafMarkProb_bounds hb₀ hd₀ hγ
  rw [markedBinaryGWMarkedLeafMeasure_cond_one_le_gen hp ⟨hβ.1, hβ.2.le⟩ hg,
    conjBinaryProb_eq_conjDivProb, unshiftedAtLeastOnePMF_apply]
  push_cast
  rfl

/-- Exact Erlang-mixture series expansion for `unshiftedAtLeastOneDensity b₀ d₀ γ_N t` when
`0 < b₀ < d₀`, `γ_N ∈ (0, 1)`, and `0 < t`. -/
theorem hasSum_unshiftedAtLeastOneDensity {b₀ d₀ γ_N t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasSum
      (fun g : ℕ ↦
        if 1 ≤ g then
          unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g *
            gammaPDFReal (g : ℝ) (delta0 b₀ d₀) t
        else 0)
      (unshiftedAtLeastOneDensity b₀ d₀ γ_N t) := by
  set p := divProb b₀ d₀ γ_N
  set q := conjDivProb b₀ d₀ γ_N
  set δ := delta0 b₀ d₀
  set s := t * δ
  have hq := conjDivProb_bounds hb₀ hd₀ hγ
  have hδ : 0 < δ := delta0_pos hb₀ hd₀
  have hs : 0 < s := mul_pos ht hδ
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  have hseries : ∀ r : ℝ,
      HasSum
        (fun k : ℕ ↦
          2 ^ k * r ^ (k + 1) / ((k : ℝ) + 1) * (s ^ (k + 1) / (k.factorial : ℝ)) -
            2 * 2 ^ k * r ^ (k + 2) / ((k : ℝ) + 2) * (s ^ (k + 1) / (k.factorial : ℝ)))
        ((1 / 2) * (Real.exp (2 * s * r) - 1) -
          (1 / (2 * s)) * ((2 * s * r - 1) * Real.exp (2 * s * r) + 1)) := by
    intro r
    have hA : HasSum
        (fun k : ℕ ↦ (1 / 2) * ((2 * s * r) ^ (k + 1) / ((k + 1).factorial : ℝ)))
        ((1 / 2) * (Real.exp (2 * s * r) - 1)) :=
      (hasSum_pow_div_factorial_shift_one (2 * s * r)).mul_left (1 / 2)
    have hB : HasSum
        (fun k : ℕ ↦ (1 / (2 * s)) *
          ((2 * s * r) ^ (k + 2) / ((k.factorial : ℝ) * ((k : ℝ) + 2))))
        ((1 / (2 * s)) * ((2 * s * r - 1) * Real.exp (2 * s * r) + 1)) :=
      (hasSum_phi_series (2 * s * r)).mul_left (1 / (2 * s))
    refine (hA.sub hB).congr_fun fun k ↦ ?_
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hf1 : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    rw [hf1, mul_pow, mul_pow]; simp only [pow_add, pow_one]
    field_simp [hs.ne', hk0, hk1, hk2]
    ring
  have hdiff := ((hseries p).sub (hseries q)).mul_left (Real.exp (-s) / (t * (p - q)))
  have hval :
      (Real.exp (-s) / (t * (p - q))) *
          (((1 / 2) * (Real.exp (2 * s * p) - 1) -
              (1 / (2 * s)) * ((2 * s * p - 1) * Real.exp (2 * s * p) + 1)) -
            ((1 / 2) * (Real.exp (2 * s * q) - 1) -
              (1 / (2 * s)) * ((2 * s * q - 1) * Real.exp (2 * s * q) + 1))) =
        unshiftedAtLeastOneDensity b₀ d₀ γ_N t := by
    rw [unshiftedAtLeastOneDensity_apply]
    have hsplit_p : Real.exp (-s) * Real.exp (2 * s * p) =
        Real.exp (-t * δ * (1 - 2 * p)) := by
      rw [← Real.exp_add]; congr 1; simp only [s]; ring
    have hsplit_q : Real.exp (-s) * Real.exp (2 * s * q) =
        Real.exp (-t * δ * (1 - 2 * p)) * Real.exp (-2 * t * δ * (p - q)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [s]; ring
    have hexp_mul :
        Real.exp (-s) *
            (((1 / 2) * (Real.exp (2 * s * p) - 1) -
                (1 / (2 * s)) * ((2 * s * p - 1) * Real.exp (2 * s * p) + 1)) -
              ((1 / 2) * (Real.exp (2 * s * q) - 1) -
                (1 / (2 * s)) * ((2 * s * q - 1) * Real.exp (2 * s * q) + 1))) =
          (1 / 2) * Real.exp (-t * δ * (1 - 2 * p)) *
            ((1 - Real.exp (-2 * t * δ * (p - q))) * (1 + 1 / s) -
              2 * (p - q * Real.exp (-2 * t * δ * (p - q)))) := by
      calc
        Real.exp (-s) *
            (((1 / 2) * (Real.exp (2 * s * p) - 1) -
                (1 / (2 * s)) * ((2 * s * p - 1) * Real.exp (2 * s * p) + 1)) -
              ((1 / 2) * (Real.exp (2 * s * q) - 1) -
                (1 / (2 * s)) * ((2 * s * q - 1) * Real.exp (2 * s * q) + 1)))
          = (1 / 2) * ((Real.exp (-s) * Real.exp (2 * s * p) -
                Real.exp (-s) * Real.exp (2 * s * q)) * (1 + 1 / s) -
              2 * (p * (Real.exp (-s) * Real.exp (2 * s * p)) -
                q * (Real.exp (-s) * Real.exp (2 * s * q)))) := by
              field_simp [hs.ne']; ring
        _ = (1 / 2) * Real.exp (-t * δ * (1 - 2 * p)) *
              ((1 - Real.exp (-2 * t * δ * (p - q))) * (1 + 1 / s) -
                2 * (p - q * Real.exp (-2 * t * δ * (p - q)))) := by
              rw [hsplit_p, hsplit_q]; ring
    calc
      (Real.exp (-s) / (t * (p - q))) *
          (((1 / 2) * (Real.exp (2 * s * p) - 1) -
              (1 / (2 * s)) * ((2 * s * p - 1) * Real.exp (2 * s * p) + 1)) -
            ((1 / 2) * (Real.exp (2 * s * q) - 1) -
              (1 / (2 * s)) * ((2 * s * q - 1) * Real.exp (2 * s * q) + 1)))
        = (Real.exp (-s) *
            (((1 / 2) * (Real.exp (2 * s * p) - 1) -
                (1 / (2 * s)) * ((2 * s * p - 1) * Real.exp (2 * s * p) + 1)) -
              ((1 / 2) * (Real.exp (2 * s * q) - 1) -
                (1 / (2 * s)) * ((2 * s * q - 1) * Real.exp (2 * s * q) + 1)))) /
            (t * (p - q)) := by ring
      _ = ((1 / 2) * Real.exp (-t * δ * (1 - 2 * p)) *
            ((1 - Real.exp (-2 * t * δ * (p - q))) * (1 + 1 / s) -
              2 * (p - q * Real.exp (-2 * t * δ * (p - q))))) / (t * (p - q)) := by
            rw [hexp_mul]
      _ = (Real.exp (-t * δ * (1 - 2 * p)) / (2 * t * (p - q))) *
            ((1 - Real.exp (-2 * t * δ * (p - q))) * (1 + 1 / s) -
              2 * (p - q * Real.exp (-2 * t * δ * (p - q)))) := by
            field_simp [ht.ne', hpq]
  rw [hval] at hdiff
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), sub_zero]
  refine hdiff.congr_fun fun k ↦ ?_
  simp only [Nat.le_add_left, ↓reduceIte, unshiftedAtLeastOnePMF_apply]
  rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega : 1 ≤ k + 1) ht.le]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcast2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  have hpow1 : (k + 1 + 1 : ℕ) = k + 2 := rfl
  rw [hsub, hpow1, hcast1, hcast2]
  have hexp_s : Real.exp (-(δ * t)) = Real.exp (-s) := by simp only [s]; ring_nf
  have hs_eq : s ^ (k + 1) = t * t ^ k * δ ^ (k + 1) := by
    simp only [s, mul_pow, pow_succ t k]; ring
  rw [hs_eq, hexp_s]
  field_simp [ht.ne', hpq, hk0, hk1, hk2]
  ring

/-- Total-mass normalization of `unshiftedAtLeastOnePMF` over `g ≥ 1`. -/
theorem hasSum_unshiftedAtLeastOnePMF_one {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    HasSum
      (fun g : ℕ ↦
        if 1 ≤ g then unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g else 0)
      1 := by
  set p := divProb b₀ d₀ γ_N
  set q := conjDivProb b₀ d₀ γ_N
  have hp := divProb_bounds hb₀ hd₀ hγ
  have hq := conjDivProb_bounds hb₀ hd₀ hγ
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  have h2p0 : 0 ≤ 2 * p := by linarith [hp.1]
  have h2p1 : 2 * p < 1 := by linarith [hp.2]
  have h2q0 : 0 ≤ 2 * q := by linarith [hq.1]
  have h2q1 : 2 * q < 1 := by linarith [hp.2, hq.2]
  have hp_sum := (hasSum_telescoping_pow_div h2p0 h2p1 (le_rfl : 1 ≤ 1)).mul_left (1 / 2)
  have hq_sum := (hasSum_telescoping_pow_div h2q0 h2q1 (le_rfl : 1 ≤ 1)).mul_left (1 / 2)
  simp only [pow_one, Nat.cast_one, div_one] at hp_sum hq_sum
  have hdiff := (hp_sum.sub hq_sum).div_const (p - q)
  rw [show ((1 / 2) * (2 * p) - (1 / 2) * (2 * q)) / (p - q) = 1 by
    field_simp [hpq]] at hdiff
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), sub_zero]
  refine hdiff.congr_fun fun k ↦ ?_
  simp only [Nat.le_add_left, ↓reduceIte, unshiftedAtLeastOnePMF_apply, Nat.add_sub_cancel]
  have hcast1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hcast2 : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
  rw [hcast1, hcast2, show k + 1 + 1 = k + 2 from rfl]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_succ (2 : ℝ) (k + 1), pow_succ (2 : ℝ) k]
  field_simp [hpq, hk1, hk2]
  ring

/-- Nonnegativity of `unshiftedAtLeastOnePMF` for `g ≥ 1`. -/
theorem unshiftedAtLeastOnePMF_nonneg {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) {g : ℕ} (hg : 1 ≤ g) :
    0 ≤ unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g := by
  rw [← lemma_TN_annexe_unshifted_pmf hb₀ hd₀ hγ hg]
  exact measureReal_nonneg

end UnshiftedLaw

/-! ### Repaired conditional edge-depth law and Erlang-mixture density -/

section RepairedLaw

/-- Under `ProbabilityTheory.markedBinaryGWMarkedLeafMeasure p_N β_N` conditioned on at least
one marked leaf and root division (`1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2`), the conditional
probability mass function of `x.2.length = g` (`1 ≤ g`) equals
`repairedAtLeastOnePMF p_N q_N g`. -/
theorem lemma_TN_annexe_repaired_pmf_markedGW {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) {g : ℕ} (hg : 1 ≤ g) :
    ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))[|
        {x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = g} =
      repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g := by
  have hp := divProb_bounds hb₀ hd₀ hγ
  have hβ := leafMarkProb_bounds hb₀ hd₀ hγ
  rw [markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth hp ⟨hβ.1, hβ.2.le⟩ hg,
    conjBinaryProb_eq_conjDivProb, repairedAtLeastOnePMF_apply]
  push_cast
  rfl

/-- At edge depth `0`, the conditional probability under `markedBinaryGWMarkedLeafMeasure` given
at least one marked leaf and root division (`ω([]) = 2`) vanishes. -/
theorem lemma_TN_annexe_repaired_pmf_markedGW_zero {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))[|
        {x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = 0} = 0 := by
  have hp := divProb_bounds hb₀ hd₀ hγ
  exact markedBinaryGWMarkedLeafMeasure_cond_one_le_and_nil_eq_two_depth_zero ⟨hp.1.le, hp.2⟩

/-- Exact Erlang-mixture series expansion for `repairedAtLeastOneDensity b₀ d₀ γ_N t` when
`0 < b₀ < d₀`, `γ_N ∈ (0, 1)`, and `0 < t`. -/
theorem hasSum_repairedAtLeastOneDensity {b₀ d₀ γ_N t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) (ht : 0 < t) :
    HasSum
      (fun g : ℕ ↦
        if 1 ≤ g then
          repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g *
            gammaPDFReal (g : ℝ) (delta0 b₀ d₀) t
        else 0)
      (repairedAtLeastOneDensity b₀ d₀ γ_N t) := by
  set p := divProb b₀ d₀ γ_N
  set q := conjDivProb b₀ d₀ γ_N
  set δ := delta0 b₀ d₀
  set s := t * δ
  have hq := conjDivProb_bounds hb₀ hd₀ hγ
  have hδ : 0 < δ := delta0_pos hb₀ hd₀
  have hs : 0 < s := mul_pos ht hδ
  have hpq2 : p ^ 2 - q ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
  have hseries1 : ∀ r : ℝ,
      HasSum
        (fun k : ℕ ↦ 2 ^ (k + 1) * r ^ (k + 2) / ((k : ℝ) + 2) *
          (s ^ (k + 1) / (k.factorial : ℝ)))
        (((2 * s * r - 1) * Real.exp (2 * s * r) + 1) / (2 * s)) := by
    intro r
    have h := (hasSum_phi_series (2 * s * r)).div_const (2 * s)
    refine h.congr_fun fun k ↦ ?_
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [mul_pow, mul_pow]; simp only [pow_add, pow_one]
    field_simp [hs.ne', hk0, hk2]
    ring
  have hseries2 : ∀ r : ℝ,
      HasSum
        (fun k : ℕ ↦ 2 * 2 ^ (k + 1) * r ^ (k + 3) / ((k : ℝ) + 3) *
          (s ^ (k + 1) / (k.factorial : ℝ)))
        ((((2 * s * r) ^ 2 - 2 * (2 * s * r) + 2) * Real.exp (2 * s * r) - 2) / (2 * s ^ 2)) := by
    intro r
    have h := (hasSum_psi_series (2 * s * r)).div_const (2 * s ^ 2)
    refine h.congr_fun fun k ↦ ?_
    have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
    rw [mul_pow, mul_pow]; simp only [pow_add, pow_one]
    field_simp [hs.ne', hk0, hk3]
    ring
  have hcomb := (((hseries1 p).sub (hseries1 q)).sub ((hseries2 p).sub (hseries2 q))).mul_left
    (Real.exp (-s) / (t * (p ^ 2 - q ^ 2)))
  have hval :
      (Real.exp (-s) / (t * (p ^ 2 - q ^ 2))) *
          ((((2 * s * p - 1) * Real.exp (2 * s * p) + 1) / (2 * s) -
              ((2 * s * q - 1) * Real.exp (2 * s * q) + 1) / (2 * s)) -
            ((((2 * s * p) ^ 2 - 2 * (2 * s * p) + 2) * Real.exp (2 * s * p) - 2) / (2 * s ^ 2) -
              (((2 * s * q) ^ 2 - 2 * (2 * s * q) + 2) * Real.exp (2 * s * q) - 2) /
                (2 * s ^ 2))) =
        repairedAtLeastOneDensity b₀ d₀ γ_N t := by
    rw [repairedAtLeastOneDensity_apply]
    simp only [p, q, δ, s, mul_assoc]
    ring_nf
  rw [hval] at hcomb
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), sub_zero]
  refine hcomb.congr_fun fun k ↦ ?_
  simp only [Nat.le_add_left, ↓reduceIte, repairedAtLeastOnePMF_apply]
  rw [TauCeti.Probability.gammaPDFReal_nat_eq (by omega : 1 ≤ k + 1) ht.le]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
  have hpow2 : k + 1 + 1 = k + 2 := rfl
  have hpow3 : k + 1 + 2 = k + 3 := rfl
  rw [hsub, hpow2, hpow3, hcast1, hcast2]
  have hexp_s : Real.exp (-(δ * t)) = Real.exp (-s) := by simp only [s]; ring_nf
  have hs_eq : s ^ (k + 1) = t * t ^ k * δ ^ (k + 1) := by
    simp only [s, mul_pow, pow_succ t k]; ring
  rw [hs_eq, hexp_s]
  field_simp [ht.ne', hpq2, hk0, hk2, hk3]

/-- Total-mass normalization of `repairedAtLeastOnePMF` over `g ≥ 1`. -/
theorem hasSum_repairedAtLeastOnePMF_one {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    HasSum
      (fun g : ℕ ↦
        if 1 ≤ g then repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g else 0)
      1 := by
  set p := divProb b₀ d₀ γ_N
  set q := conjDivProb b₀ d₀ γ_N
  have hp := divProb_bounds hb₀ hd₀ hγ
  have hq := conjDivProb_bounds hb₀ hd₀ hγ
  have hpq2 : p ^ 2 - q ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
  have h2p0 : 0 ≤ 2 * p := by linarith [hp.1]
  have h2p1 : 2 * p < 1 := by linarith [hp.2]
  have h2q0 : 0 ≤ 2 * q := by linarith [hq.1]
  have h2q1 : 2 * q < 1 := by linarith [hp.2, hq.2]
  have hp_sum := (hasSum_telescoping_pow_div h2p0 h2p1 (by decide : 1 ≤ 2)).mul_left (1 / 2)
  have hq_sum := (hasSum_telescoping_pow_div h2q0 h2q1 (by decide : 1 ≤ 2)).mul_left (1 / 2)
  simp only [Nat.cast_ofNat] at hp_sum hq_sum
  have hdiff := (hp_sum.sub hq_sum).div_const (p ^ 2 - q ^ 2)
  rw [show ((1 / 2) * ((2 * p) ^ 2 / 2) - (1 / 2) * ((2 * q) ^ 2 / 2)) / (p ^ 2 - q ^ 2) = 1 by
    field_simp [hpq2]] at hdiff
  rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), sub_zero]
  refine hdiff.congr_fun fun k ↦ ?_
  simp only [Nat.le_add_left, ↓reduceIte, repairedAtLeastOnePMF_apply]
  have hcast1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
  have hcast2 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  rw [hcast1, hcast2, show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hk3 : (k : ℝ) + 3 ≠ 0 := by positivity
  rw [mul_pow, mul_pow, mul_pow, mul_pow, pow_add (2 : ℝ) k 2, pow_add (2 : ℝ) k 3,
    pow_succ (2 : ℝ) k]
  field_simp [hpq2, hk2, hk3]
  ring

/-- Nonnegativity of `repairedAtLeastOnePMF` for `g ≥ 1`. -/
theorem repairedAtLeastOnePMF_nonneg {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) {g : ℕ} (hg : 1 ≤ g) :
    0 ≤ repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g := by
  rw [← lemma_TN_annexe_repaired_pmf_markedGW hb₀ hd₀ hγ hg]
  exact measureReal_nonneg

/-- Nonnegativity of `repairedAtLeastOneDensity` on `(0, ∞)`. -/
theorem repairedAtLeastOneDensity_nonneg {b₀ d₀ γ_N t : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) (ht : 0 < t) :
    0 ≤ repairedAtLeastOneDensity b₀ d₀ γ_N t := by
  have hsum := hasSum_repairedAtLeastOneDensity hb₀ hd₀ hγ ht
  rw [← hsum.tsum_eq]
  refine tsum_nonneg fun g ↦ ?_
  by_cases hg : 1 ≤ g
  · simp only [hg, ↓reduceIte]
    exact mul_nonneg (repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg)
      (gammaPDFReal_nonneg (Nat.cast_pos.mpr hg) (delta0_pos hb₀ hd₀) t)
  · simp [hg]

private lemma lintegral_ofReal_repairedAtLeastOneDensity_Ioi {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (repairedAtLeastOneDensity b₀ d₀ γ_N t) = 1 := by
  let w : ℕ → ℝ := fun g ↦
    if 1 ≤ g then repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g else 0
  have hw_nn : ∀ g : ℕ, 0 ≤ w g := fun g ↦ by
    by_cases hg : 1 ≤ g
    · simp only [w, hg, ↓reduceIte]
      exact repairedAtLeastOnePMF_nonneg hb₀ hd₀ hγ hg
    · simp [w, hg]
  let F : ℕ → ℝ → ℝ := fun g t ↦ w g * gammaPDFReal (g : ℝ) (delta0 b₀ d₀) t
  have hF_nn : ∀ (g : ℕ) (t : ℝ), 0 ≤ F g t := fun g t ↦ by
    by_cases hg : 1 ≤ g
    · exact mul_nonneg (hw_nn g) (gammaPDFReal_nonneg (Nat.cast_pos.mpr hg) (delta0_pos hb₀ hd₀) t)
    · have : g = 0 := by omega
      subst this; simp [F, w]
  have hF_meas : ∀ g : ℕ, Measurable (fun t : ℝ ↦ ENNReal.ofReal (F g t)) := fun g ↦
    ((measurable_gammaPDFReal (g : ℝ) (delta0 b₀ d₀)).const_mul (w g)).ennreal_ofReal
  have hpoint : ∀ t ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (repairedAtLeastOneDensity b₀ d₀ γ_N t) =
        ∑' g : ℕ, ENNReal.ofReal (F g t) := fun t ht ↦ by
    have hs := hasSum_repairedAtLeastOneDensity hb₀ hd₀ hγ ht
    have hF_eq : (fun g : ℕ ↦ F g t) = fun g : ℕ ↦
        if 1 ≤ g then
          repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) g *
            gammaPDFReal (g : ℝ) (delta0 b₀ d₀) t
        else 0 := by
      ext g; by_cases hg : 1 ≤ g <;> simp [F, w, hg]
    rw [← hs.tsum_eq, ← hF_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun g ↦ hF_nn g t) (by rw [hF_eq]; exact hs.summable)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hpoint,
    lintegral_tsum fun g ↦ (hF_meas g).aemeasurable]
  have hterm : ∀ g : ℕ,
      (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (F g t)) = ENNReal.ofReal (w g) := fun g ↦ by
    by_cases hg : 1 ≤ g
    · have heq : (fun t : ℝ ↦ ENNReal.ofReal (F g t)) =
          fun t ↦ ENNReal.ofReal (w g) * ENNReal.ofReal (gammaPDFReal (g : ℝ) (delta0 b₀ d₀) t) :=
        funext fun t ↦ ENNReal.ofReal_mul (hw_nn g)
      rw [heq, lintegral_const_mul _ (measurable_gammaPDFReal _ _).ennreal_ofReal,
        lintegral_ofReal_gammaPDFReal_Ioi hg (delta0_pos hb₀ hd₀), mul_one]
    · have : g = 0 := by omega
      subst this; simp [F, w]
  simp_rw [hterm]
  have hnorm := hasSum_repairedAtLeastOnePMF_one hb₀ hd₀ hγ
  rw [← ENNReal.ofReal_tsum_of_nonneg hw_nn hnorm.summable, hnorm.tsum_eq, ENNReal.ofReal_one]

/-- Integrability of `repairedAtLeastOneDensity` on `(0, ∞)`. -/
theorem integrableOn_repairedAtLeastOneDensity {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    IntegrableOn (repairedAtLeastOneDensity b₀ d₀ γ_N) (Set.Ioi 0) := by
  have hm : Measurable (repairedAtLeastOneDensity b₀ d₀ γ_N) := by
    rw [repairedAtLeastOneDensity_def]
    fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hae : (fun t ↦ ‖repairedAtLeastOneDensity b₀ d₀ γ_N t‖ₑ) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ ENNReal.ofReal (repairedAtLeastOneDensity b₀ d₀ γ_N t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (repairedAtLeastOneDensity_nonneg hb₀ hd₀ hγ ht)]
  rw [lintegral_congr_ae hae, lintegral_ofReal_repairedAtLeastOneDensity_Ioi hb₀ hd₀ hγ]
  exact ENNReal.one_lt_top

/-- Unit integral of `repairedAtLeastOneDensity` on `(0, ∞)`. -/
theorem setIntegral_repairedAtLeastOneDensity_Ioi_eq_one {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    ∫ t in Set.Ioi (0 : ℝ), repairedAtLeastOneDensity b₀ d₀ γ_N t = 1 := by
  have hm : Measurable (repairedAtLeastOneDensity b₀ d₀ γ_N) := by
    rw [repairedAtLeastOneDensity_def]
    fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] repairedAtLeastOneDensity b₀ d₀ γ_N := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact repairedAtLeastOneDensity_nonneg hb₀ hd₀ hγ ht
  rw [integral_eq_lintegral_of_nonneg_ae hnn hm.aestronglyMeasurable,
    lintegral_ofReal_repairedAtLeastOneDensity_Ioi hb₀ hd₀ hγ, ENNReal.toReal_one]

end RepairedLaw

/-! ### Exact erratum disproof at generation 1 -/

section ErratumDisproof

/-- Exact algebraic discrepancy at generation `1` between the unshifted conditional generation
PMF and the repaired root-dividing conditional edge-depth PMF:
`unshiftedAtLeastOnePMF p_N q_N 1 - repairedAtLeastOnePMF p_N q_N 1 =`
`(p_N - q_N) ^ 2 / (3 * (p_N + q_N))`, which is strictly nonzero whenever `0 < b₀ < d₀` and
`γ_N ∈ (0, 1)`. -/
theorem lemma_TN_annexe_literal_ne_repaired_pmf {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 -
        repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 =
      (divProb b₀ d₀ γ_N - conjDivProb b₀ d₀ γ_N) ^ 2 /
        (3 * (divProb b₀ d₀ γ_N + conjDivProb b₀ d₀ γ_N)) ∧
    unshiftedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 ≠
      repairedAtLeastOnePMF (divProb b₀ d₀ γ_N) (conjDivProb b₀ d₀ γ_N) 1 := by
  set p := divProb b₀ d₀ γ_N
  set q := conjDivProb b₀ d₀ γ_N
  have hq := conjDivProb_bounds hb₀ hd₀ hγ
  have hpq : p - q ≠ 0 := sub_ne_zero.mpr hq.2.ne'
  have hpqp : p + q ≠ 0 := by linarith [hq.1, hq.2]
  have hpq2 : p ^ 2 - q ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
  have hdiff : unshiftedAtLeastOnePMF p q 1 - repairedAtLeastOnePMF p q 1 =
      (p - q) ^ 2 / (3 * (p + q)) := by
    simp only [unshiftedAtLeastOnePMF_apply, repairedAtLeastOnePMF_apply, Nat.sub_self, pow_zero,
      pow_one, Nat.cast_one]
    norm_num
    field_simp [hpq, hpqp, hpq2]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hdiff
  rcases hdiff with hnum | hden
  · exact hpq (sq_eq_zero_iff.mp hnum)
  · exact hpqp (mul_eq_zero.mp hden |>.resolve_left (by norm_num))

/-- Measure-level erratum disproof: the unconditioned marked-GW generation-`1` probability given
at least one marked leaf strictly differs from the root-dividing edge-depth-`1` probability given
at least one marked leaf. -/
theorem lemma_TN_annexe_cond_ne_repaired_cond {b₀ d₀ γ_N : ℝ}
    (hb₀ : 0 < b₀) (hd₀ : b₀ < d₀) (hγ : γ_N ∈ Set.Ioo 0 1) :
    ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))[|
        {x | 1 ≤ markedLeafCount x.1}]).real {x | x.2.length + 1 = 1} ≠
      ((markedBinaryGWMarkedLeafMeasure (divProb b₀ d₀ γ_N) (leafMarkProb b₀ d₀ γ_N))[|
        {x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = 1} := by
  rw [lemma_TN_annexe_unshifted_pmf hb₀ hd₀ hγ le_rfl,
    lemma_TN_annexe_repaired_pmf_markedGW hb₀ hd₀ hγ le_rfl]
  exact (lemma_TN_annexe_literal_ne_repaired_pmf hb₀ hd₀ hγ).2

/-- Concrete parameter non-vacuity witness `(b₀, d₀, γ_N) = (1, 2, 1/2)` showing the
unshifted and repaired conditional generation-`1` probabilities disagree. -/
theorem lemma_TN_annexe_concrete_counterexample :
    ((markedBinaryGWMarkedLeafMeasure (divProb 1 2 (1 / 2)) (leafMarkProb 1 2 (1 / 2)))[|
        {x | 1 ≤ markedLeafCount x.1}]).real {x | x.2.length + 1 = 1} ≠
      ((markedBinaryGWMarkedLeafMeasure (divProb 1 2 (1 / 2)) (leafMarkProb 1 2 (1 / 2)))[|
        {x | 1 ≤ markedLeafCount x.1 ∧ x.1.1 [] = 2}]).real {x | x.2.length = 1} :=
  lemma_TN_annexe_cond_ne_repaired_cond zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩

end ErratumDisproof

end Papers.arxiv_2303_04069
