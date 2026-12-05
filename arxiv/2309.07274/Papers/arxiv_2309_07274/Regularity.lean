module

/-
Source paper attribution (adapted work):
- Author: Sullivan Francis MacDonald
- Title: "Regularity of Singular Solutions to p-Poisson Equations"
- Source: arXiv:2309.07274 (v1), https://arxiv.org/abs/2309.07274
- Copyright © 2023 Sullivan Francis MacDonald. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: the source work is licensed without warranties (CC BY 4.0, Section 5).
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
  preprint; no endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2309_07274.DistributionEstimate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Iterative Regularity of Singular Solutions to `p`-Poisson Equations

This module formalizes Section 4 (Iterative Distribution Approximations and the Upper-Bound Proof)
of Sullivan Francis MacDonald, *Regularity of Singular Solutions to `p`-Poisson Equations*
(`arXiv:2309.07274v1`).

Starting from the recursive distribution-function estimate established in Section 3, we define the
sequence of successive distribution approximations `λ_k(β)` (`iteratedDistBound`) for a nonnegative
measure bound `M`, prove that any nonnegative function bounded above by `M` and satisfying the
normalized distribution recursion lies below `λ_k` for every `k ∈ ℕ`, and establish the dyadic step
inequality choosing `α = β / 2` (`\label{recur}`).

* **Subcritical regime (`1 < q < n / p`):** Introducing the iteration ratio
  `ℓ = (q - 1) n / (q (n - p)) < 1` (`iterRatio`), we iterate the dyadic step inductively, pass to
  `k → ∞` to obtain algebraic tail decay of order `β^{-pPoissonCritExponent n p q}`, and integrate
  via the layer-cake representation on `(0, 2] ∪ (2, ∞)` to prove `u ∈ L^r(Ω)` and
  `‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^q(Ω)}^{1 / (p - 1)}` (`\label{Lp Bound}`) for every
  `0 < r < (p - 1) q n / (n - p q)`.
* **Critical regime (`q = n / p`):** At `ℓ = 1`, we prove the optimal recursive bound
  `λ_k(β) ≤ M (k^k / β^k)^{(p - 1) n / (n - p)}` by choosing `α = k β / (k + 1)`, evaluate at
  `k = ⌊β / e⌋₊` for `β ≥ e` to obtain exponential tail decay, and integrate on `(0, e] ∪ (e, ∞)`
  to establish `u ∈ L^r(Ω)` and `‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^{n / p}(Ω)}^{1 / (p - 1)}` for every
  `0 < r < ∞`.

## Main declarations

* `Papers.«arxiv-2309.07274».iteratedDistBound`, `Papers.«arxiv-2309.07274».iteratedDistBound_zero`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_succ_def`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_of_nonpos`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_succ_of_pos`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_nonneg`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_succ_le_of_mem_Ico`,
  `Papers.«arxiv-2309.07274».le_iteratedDistBound`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_succ_le_half`: successive distribution
  approximations `λ_k(β)`, inductive comparison, and the dyadic recursion step (`\label{recur}`).
* `Papers.«arxiv-2309.07274».iterRatio`, `Papers.«arxiv-2309.07274».iterRatio_def`,
  `Papers.«arxiv-2309.07274».iterRatio_pos`, `Papers.«arxiv-2309.07274».iterRatio_lt_one_iff`,
  `Papers.«arxiv-2309.07274».iterRatio_eq_one`,
  `Papers.«arxiv-2309.07274».exponent_limit_eq_pPoissonCritExponent`,
  `Papers.«arxiv-2309.07274».iteratedDistBound_dyadic_le`,
  `Papers.«arxiv-2309.07274».le_min_rpow_subcritical`: iteration ratio `ℓ`, dyadic iteration bound,
  and `k → ∞` algebraic tail bound in the subcritical regime `1 < q < n / p`.
* `Papers.«arxiv-2309.07274».iteratedDistBound_critical_le`,
  `Papers.«arxiv-2309.07274».le_mul_exp_critical`: critical `q = n / p` recursion bound
  `M (k^k / β^k)^{(p - 1) n / (n - p)}` and exponential tail decay for `β ≥ e`.
* `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_subcritical_finrank`,
  `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_subcritical`: coordinate-free and Euclidean
  `L^r(Ω)` membership and norm bound `‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^q(Ω)}^{1 / (p - 1)}` for
  `1 < q < n / p` and `0 < r < pPoissonCritExponent n p q`.
* `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_critical_finrank`,
  `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_critical`,
  `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_of_eq_div`: coordinate-free and Euclidean
  `L^r(Ω)` membership and norm bound for the critical source exponent `q = n / p` and every
  `0 < r < ∞`.

## Source correspondence

* `arXiv.tex`, Section 1 & Section 4 (`arXiv:2309.07274v1`):
  * Lines 161–168 (successive approximations `λ_k` and comparison `λ_v ≤ λ_k`):
    `Papers.«arxiv-2309.07274».iteratedDistBound`, `Papers.«arxiv-2309.07274».le_iteratedDistBound`.
  * Equation `\label{recur}` (lines 171–174):
    `Papers.«arxiv-2309.07274».iteratedDistBound_succ_le_half`.
  * Lines 175–192 (subcritical iteration ratio `ℓ` and algebraic tail decay):
    `Papers.«arxiv-2309.07274».iterRatio`,
    `Papers.«arxiv-2309.07274».exponent_limit_eq_pPoissonCritExponent`,
    `Papers.«arxiv-2309.07274».iteratedDistBound_dyadic_le`,
    `Papers.«arxiv-2309.07274».le_min_rpow_subcritical`.
  * Lines 204–227 (critical `q = n / p` iteration and exponential tail decay):
    `Papers.«arxiv-2309.07274».iteratedDistBound_critical_le`,
    `Papers.«arxiv-2309.07274».le_mul_exp_critical`.
  * Theorem 1, `\label{main}`, and Equation `\label{Lp Bound}` (lines 63–69, 193–201, 228–241):
    `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_subcritical_finrank`,
    `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_subcritical`,
    `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_critical_finrank`,
    `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_critical`,
    `Papers.«arxiv-2309.07274».exists_memLp_and_norm_le_of_eq_div`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_07274

/-! ### 1. Successive distribution approximations and dyadic step -/

section IteratedDistBound

/-- Successive recursive upper approximations `λ_k(β)` (`k ∈ ℕ`) of a distribution function bounded
above by `M`, defined by `λ_0(β) = M` and, for `β > 0`,
`λ_{k + 1}(β) = inf_{0 ≤ α < β} (λ_k(α)^{(q - 1) / q} / (β - α)^{p - 1})^{n / (n - p)}`. -/
@[expose] def iteratedDistBound (M p q : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => M
  | k + 1, β =>
      if β ≤ 0 then M
      else sInf ((fun α : ℝ ↦
        (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
          ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β)

/-- Base value `iteratedDistBound M p q n 0 β = M`. -/
@[simp, grind =] theorem iteratedDistBound_zero (M p q : ℝ) (n : ℕ) (β : ℝ) :
    iteratedDistBound M p q n 0 β = M := rfl

/-- Definitional recursion formula for `iteratedDistBound M p q n (k + 1) β`. -/
theorem iteratedDistBound_succ_def (M p q : ℝ) (n : ℕ) (k : ℕ) (β : ℝ) :
    iteratedDistBound M p q n (k + 1) β =
      if β ≤ 0 then M
      else sInf ((fun α : ℝ ↦
        (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
          ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β) := rfl

/-- For `β ≤ 0`, every iterate `iteratedDistBound M p q n k β` equals `M`. -/
theorem iteratedDistBound_of_nonpos (M p q : ℝ) (n : ℕ) (k : ℕ) {β : ℝ} (hβ : β ≤ 0) :
    iteratedDistBound M p q n k β = M := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [iteratedDistBound_succ_def]
    split_ifs
    rfl

/-- For `0 < β`, `iteratedDistBound M p q n (k + 1) β` is the infimum over `α ∈ [0, β)` of the
one-step distribution functional applied to `iteratedDistBound M p q n k`. -/
theorem iteratedDistBound_succ_of_pos (M p q : ℝ) (n : ℕ) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    iteratedDistBound M p q n (k + 1) β =
      sInf ((fun α : ℝ ↦
        (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
          ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β) := by
  rw [iteratedDistBound_succ_def]
  split_ifs with h
  · exact absurd hβ (not_lt.mpr h)
  · rfl

/-- Nonnegativity of `iteratedDistBound M p q n k β` whenever `0 ≤ M`. -/
theorem iteratedDistBound_nonneg {M p q : ℝ} {n : ℕ} (hM : 0 ≤ M) (k : ℕ) (β : ℝ) :
    0 ≤ iteratedDistBound M p q n k β := by
  induction k generalizing β with
  | zero => exact hM
  | succ k ih =>
    rcases le_or_gt β 0 with hβ | hβ
    · rw [iteratedDistBound_of_nonpos M p q n (k + 1) hβ]
      exact hM
    · rw [iteratedDistBound_succ_of_pos M p q n k hβ]
      have hne : ((fun α : ℝ ↦
          (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
            ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β).Nonempty :=
        ⟨_, ⟨0, ⟨le_rfl, hβ⟩, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨α, ⟨-, hαβ⟩, rfl⟩
      have hnum : 0 ≤ iteratedDistBound M p q n k α ^ ((q - 1) / q) :=
        Real.rpow_nonneg (ih α) _
      have hden : 0 ≤ (β - α) ^ (p - 1) :=
        Real.rpow_nonneg (sub_pos.mpr hαβ).le _
      exact Real.rpow_nonneg (div_nonneg hnum hden) _

private lemma bddBelow_iteratedDistBound_image {M p q : ℝ} {n : ℕ} (hM : 0 ≤ M) (k : ℕ) (β : ℝ) :
    BddBelow ((fun α : ℝ ↦
      (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
        ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨α, ⟨-, hαβ⟩, rfl⟩
  exact Real.rpow_nonneg
    (div_nonneg (Real.rpow_nonneg (iteratedDistBound_nonneg hM k α) _)
      (Real.rpow_nonneg (sub_pos.mpr hαβ).le _)) _

/-- Upper bound on `iteratedDistBound M p q n (k + 1) β` obtained by evaluating at any admissible
threshold `α ∈ [0, β)` when `0 ≤ M`. -/
theorem iteratedDistBound_succ_le_of_mem_Ico {M p q : ℝ} {n : ℕ} (hM : 0 ≤ M) (k : ℕ)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    iteratedDistBound M p q n (k + 1) β ≤
      (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
        ((n : ℝ) / ((n : ℝ) - p)) := by
  rw [iteratedDistBound_succ_of_pos M p q n k (hα.trans_lt hαβ)]
  exact csInf_le (bddBelow_iteratedDistBound_image hM k β) ⟨α, ⟨hα, hαβ⟩, rfl⟩

/-- **Inductive comparison with `iteratedDistBound`.** For `1 < p < n` and `1 < q`, any function
`g : ℝ → ℝ` satisfying `0 ≤ g(β) ≤ M` on `[0, ∞)` and the normalized distribution recursion
`g(β) ≤ (g(α)^{(q - 1) / q} / (β - α)^{p - 1})^{n / (n - p)}` for `0 ≤ α < β` satisfies
`g(β) ≤ iteratedDistBound M p q n k β` for all `k ∈ ℕ` and `0 ≤ β`. -/
theorem le_iteratedDistBound {M p q : ℝ} {n : ℕ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hq1 : 1 < q) {g : ℝ → ℝ} (hg : ∀ {β : ℝ}, 0 ≤ β → 0 ≤ g β ∧ g β ≤ M)
    (hstep : ∀ {α β : ℝ}, 0 ≤ α → α < β →
      g β ≤ (g α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)))
    (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    g β ≤ iteratedDistBound M p q n k β := by
  have hn0 : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans hp1).trans hpn
  have hγ_nn : 0 ≤ (n : ℝ) / ((n : ℝ) - p) := div_nonneg hn0.le (sub_pos.mpr hpn).le
  have hq_exp_nn : 0 ≤ (q - 1) / q :=
    div_nonneg (sub_nonneg.mpr hq1.le) (zero_lt_one.trans hq1).le
  induction k generalizing β with
  | zero => exact (hg hβ).2
  | succ k ih =>
    rcases eq_or_lt_of_le hβ with rfl | hβ_pos
    · rw [iteratedDistBound_of_nonpos M p q n (k + 1) le_rfl]
      exact (hg le_rfl).2
    · rw [iteratedDistBound_succ_of_pos M p q n k hβ_pos]
      have hne : ((fun α : ℝ ↦
          (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
            ((n : ℝ) / ((n : ℝ) - p))) '' Ico 0 β).Nonempty :=
        ⟨_, ⟨0, ⟨le_rfl, hβ_pos⟩, rfl⟩⟩
      refine le_csInf hne ?_
      rintro _ ⟨α, ⟨hα, hαβ⟩, rfl⟩
      have hden_nn : 0 ≤ (β - α) ^ (p - 1) := Real.rpow_nonneg (sub_pos.mpr hαβ).le _
      have hgα_nn : 0 ≤ g α := (hg hα).1
      calc g β
          ≤ (g α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)) :=
            hstep hα hαβ
        _ ≤ (iteratedDistBound M p q n k α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^
              ((n : ℝ) / ((n : ℝ) - p)) := by
            refine Real.rpow_le_rpow
              (div_nonneg (Real.rpow_nonneg hgα_nn _) hden_nn)
              (div_le_div_of_nonneg_right
                (Real.rpow_le_rpow hgα_nn (ih hα) hq_exp_nn) hden_nn)
              hγ_nn

/-- **Dyadic step inequality (`\label{recur}`).** Choosing `α = β / 2 ∈ [0, β)` for `0 < β` and
`0 ≤ M` yields
`λ_{k + 1}(β) ≤ (2 / β)^{(p - 1) n / (n - p)} λ_k(β / 2)^{((q - 1) / q) (n / (n - p))}`. -/
theorem iteratedDistBound_succ_le_half {M p q : ℝ} {n : ℕ} (hM : 0 ≤ M) (k : ℕ) {β : ℝ}
    (hβ : 0 < β) :
    iteratedDistBound M p q n (k + 1) β ≤
      (2 / β) ^ ((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) *
        iteratedDistBound M p q n k (β / 2) ^ (((q - 1) / q) * ((n : ℝ) / ((n : ℝ) - p))) := by
  have hhalf_pos : 0 < β / 2 := half_pos hβ
  have hle := iteratedDistBound_succ_le_of_mem_Ico (p := p) (q := q) (n := n) hM k
    hhalf_pos.le (half_lt_self hβ)
  have hsub : β - β / 2 = β / 2 := sub_half β
  set X : ℝ := iteratedDistBound M p q n k (β / 2)
  have hX : 0 ≤ X := iteratedDistBound_nonneg hM k (β / 2)
  set γ : ℝ := (n : ℝ) / ((n : ℝ) - p)
  rw [hsub] at hle
  refine hle.trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg hX _) (Real.rpow_nonneg hhalf_pos.le _),
    ← Real.rpow_mul hX, div_eq_mul_inv, mul_comm (X ^ _),
    ← Real.inv_rpow (Real.rpow_nonneg hhalf_pos.le _), ← Real.inv_rpow hhalf_pos.le,
    inv_div, ← Real.rpow_mul (div_nonneg zero_le_two hβ.le)]

end IteratedDistBound

/-! ### 2. Subcritical iteration ratio and algebraic tail bound (`1 < q < n / p`) -/

section SubcriticalIteration

/-- The iteration exponent ratio `ℓ = (q - 1) * n / (q * (n - p))` governing successive
distribution-function approximations. -/
@[expose] def iterRatio (n : ℕ) (p q : ℝ) : ℝ :=
  (q - 1) * (n : ℝ) / (q * ((n : ℝ) - p))

/-- Definitional formula for `iterRatio n p q`. -/
theorem iterRatio_def (n : ℕ) (p q : ℝ) :
    iterRatio n p q = (q - 1) * (n : ℝ) / (q * ((n : ℝ) - p)) := rfl

private lemma mul_div_eq_iterRatio (n : ℕ) (p q : ℝ) :
    ((q - 1) / q) * ((n : ℝ) / ((n : ℝ) - p)) = iterRatio n p q :=
  div_mul_div_comm (q - 1) q (n : ℝ) ((n : ℝ) - p)

/-- Strict positivity of `iterRatio n p q` for `1 < p < n` and `1 < q`. -/
theorem iterRatio_pos {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hq1 : 1 < q) :
    0 < iterRatio n p q := by
  have hn0 : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans hp1).trans hpn
  exact div_pos (mul_pos (sub_pos.mpr hq1) hn0)
    (mul_pos (zero_lt_one.trans hq1) (sub_pos.mpr hpn))

/-- For `1 < p < n` and `1 < q`, the iteration ratio satisfies `iterRatio n p q < 1` if and only if
`q < n / p`. -/
theorem iterRatio_lt_one_iff {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hq1 : 1 < q) :
    iterRatio n p q < 1 ↔ q < (n : ℝ) / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hden : 0 < q * ((n : ℝ) - p) := mul_pos (zero_lt_one.trans hq1) (sub_pos.mpr hpn)
  rw [iterRatio_def, div_lt_one hden, lt_div_iff₀ hp0]
  constructor <;> intro h <;> linarith

/-- At the critical source exponent `q = n / p` (`1 < p < n`), `iterRatio n p (n / p) = 1`. -/
theorem iterRatio_eq_one {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    iterRatio n p ((n : ℝ) / p) = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (n : ℝ) := hp0.trans hpn
  have hnp : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  rw [iterRatio_def]
  field_simp [hp0.ne', hn0.ne', hnp]

/-- In the subcritical range `1 < p < n` and `1 < q < n / p`, the limiting geometric series
exponent `(p - 1) q / (q - 1) * (ℓ / (1 - ℓ))` equals `pPoissonCritExponent n p q`. -/
theorem exponent_limit_eq_pPoissonCritExponent {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hq1 : 1 < q) (hqn : q < (n : ℝ) / p) :
    (p - 1) * q / (q - 1) * (iterRatio n p q / (1 - iterRatio n p q)) =
      pPoissonCritExponent n p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq1_ne : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
  have hnp_ne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  have hpq_ne : (n : ℝ) - p * q ≠ 0 :=
    (sub_pos.mpr (by linarith [(lt_div_iff₀ hp0).mp hqn])).ne'
  have hℓ_ne : 1 - iterRatio n p q ≠ 0 :=
    (sub_pos.mpr ((iterRatio_lt_one_iff hp1 hpn hq1).mpr hqn)).ne'
  rw [pPoissonCritExponent_def]
  have h1 : 1 - iterRatio n p q = ((n : ℝ) - p * q) / (q * ((n : ℝ) - p)) := by
    rw [iterRatio_def]
    field_simp [hq0.ne', hnp_ne]
    ring
  rw [h1, iterRatio_def]
  field_simp [hq0.ne', hq1_ne, hnp_ne, hpq_ne]

private lemma div_one_sub_iterRatio_eq_pPoissonCritExponent {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hq1 : 1 < q) (hqn : q < (n : ℝ) / p) :
    ((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) / (1 - iterRatio n p q) =
      pPoissonCritExponent n p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hnp_ne : (n : ℝ) - p ≠ 0 := (sub_pos.mpr hpn).ne'
  have hpq_ne : (n : ℝ) - p * q ≠ 0 :=
    (sub_pos.mpr (by linarith [(lt_div_iff₀ hp0).mp hqn])).ne'
  have h1 : 1 - iterRatio n p q = ((n : ℝ) - p * q) / (q * ((n : ℝ) - p)) := by
    rw [iterRatio_def]
    field_simp [hq0.ne', hnp_ne]
    ring
  rw [h1, pPoissonCritExponent_def]
  field_simp [hq0.ne', hnp_ne, hpq_ne]

private lemma one_sub_mul_sum_geom (x : ℝ) (k : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range k, x ^ j) = 1 - x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma one_sub_mul_sum_succ_mul_pow (x : ℝ) (k : ℕ) :
    (1 - x) * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * x ^ j) =
      (∑ j ∈ Finset.range k, x ^ j) - (k : ℝ) * x ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, Nat.cast_add_one, pow_succ]
    ring

private lemma sum_succ_mul_pow_le_div_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (k : ℕ) :
    (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * x ^ j) ≤ 1 / (1 - x) ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [le_div_iff₀' (sq_pos_of_pos h1x)]
  have hid : (1 - x) ^ 2 * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * x ^ j) =
      1 - x ^ k - (1 - x) * (k : ℝ) * x ^ k := by
    calc (1 - x) ^ 2 * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * x ^ j)
        = (1 - x) * ((1 - x) * (∑ j ∈ Finset.range k, ((j : ℝ) + 1) * x ^ j)) := by ring
      _ = (1 - x) * ((∑ j ∈ Finset.range k, x ^ j) - (k : ℝ) * x ^ k) := by
          rw [one_sub_mul_sum_succ_mul_pow]
      _ = (1 - x) * (∑ j ∈ Finset.range k, x ^ j) - (1 - x) * (k : ℝ) * x ^ k := by ring
      _ = 1 - x ^ k - (1 - x) * (k : ℝ) * x ^ k := by rw [one_sub_mul_sum_geom]
  rw [hid]
  have hxk : 0 ≤ x ^ k := pow_nonneg hx0 k
  have hrem : 0 ≤ (1 - x) * (k : ℝ) * x ^ k :=
    mul_nonneg (mul_nonneg h1x.le (Nat.cast_nonneg k)) hxk
  linarith

/-- **Inductive dyadic upper bound on `iteratedDistBound`.** For `0 < M`, `1 < p < n`, `1 < q`,
`k ∈ ℕ`, and `0 < β`, iterating `α = β / 2` yields
`λ_k(β) ≤ M^{ℓ^k} 2^{a ∑_{j=0}^{k-1} (j + 1) ℓ^j} β^{-a ∑_{j=0}^{k-1} ℓ^j}` with
`a = (p - 1) n / (n - p)` and `ℓ = iterRatio n p q`. -/
theorem iteratedDistBound_dyadic_le {M p q : ℝ} {n : ℕ} (hM : 0 < M) (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hq1 : 1 < q) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    iteratedDistBound M p q n k β ≤
      M ^ (iterRatio n p q ^ k) *
        2 ^ (((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) *
          ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * iterRatio n p q ^ j) *
        β ^ (-(((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) *
          ∑ j ∈ Finset.range k, iterRatio n p q ^ j)) := by
  set a : ℝ := (p - 1) * ((n : ℝ) / ((n : ℝ) - p))
  set ℓ : ℝ := iterRatio n p q
  have hℓ_pos : 0 < ℓ := iterRatio_pos hp1 hpn hq1
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    have hhalf_pos : 0 < β / 2 := half_pos hβ
    have hstep1 := iteratedDistBound_succ_le_half (p := p) (q := q) (n := n) hM.le k hβ
    rw [mul_div_eq_iterRatio] at hstep1
    have hih := ih hhalf_pos
    set S₂ : ℝ := ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ℓ ^ j
    set S₁ : ℝ := ∑ j ∈ Finset.range k, ℓ ^ j
    have h2β_nn : 0 ≤ (2 / β) ^ a := Real.rpow_nonneg (div_nonneg zero_le_two hβ.le) _
    have hstep2 : iteratedDistBound M p q n (k + 1) β ≤
        (2 / β) ^ a * (M ^ (ℓ ^ k) * 2 ^ (a * S₂) * (β / 2) ^ (-(a * S₁))) ^ ℓ :=
      hstep1.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (iteratedDistBound_nonneg hM.le k (β / 2)) hih hℓ_pos.le) h2β_nn)
    refine hstep2.trans_eq ?_
    have h2β : (2 / β) ^ a = 2 ^ a * β ^ (-a) := by
      rw [Real.div_rpow zero_le_two hβ.le, div_eq_mul_inv, Real.rpow_neg hβ.le]
    have hβ2 : (β / 2) ^ (-(a * S₁)) = 2 ^ (a * S₁) * β ^ (-(a * S₁)) := by
      rw [Real.rpow_neg hhalf_pos.le, ← Real.inv_rpow hhalf_pos.le, inv_div,
        Real.div_rpow zero_le_two hβ.le, div_eq_mul_inv, Real.rpow_neg hβ.le]
    have hM_nn : 0 ≤ M ^ (ℓ ^ k) := Real.rpow_nonneg hM.le _
    have h2S₂_nn : 0 ≤ (2 : ℝ) ^ (a * S₂) := Real.rpow_nonneg zero_le_two _
    have h2S₁_nn : 0 ≤ (2 : ℝ) ^ (a * S₁) := Real.rpow_nonneg zero_le_two _
    have hβS₁_nn : 0 ≤ β ^ (-(a * S₁)) := Real.rpow_nonneg hβ.le _
    rw [h2β, hβ2,
      Real.mul_rpow (mul_nonneg hM_nn h2S₂_nn) (mul_nonneg h2S₁_nn hβS₁_nn),
      Real.mul_rpow hM_nn h2S₂_nn, Real.mul_rpow h2S₁_nn hβS₁_nn,
      ← Real.rpow_mul hM.le, ← pow_succ,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hβ.le]
    have hprod_rearr : 2 ^ a * β ^ (-a) *
          (M ^ (ℓ ^ (k + 1)) * 2 ^ (a * S₂ * ℓ) * (2 ^ (a * S₁ * ℓ) * β ^ (-(a * S₁) * ℓ))) =
        M ^ (ℓ ^ (k + 1)) * (2 ^ a * 2 ^ (a * S₂ * ℓ) * 2 ^ (a * S₁ * ℓ)) *
          (β ^ (-a) * β ^ (-(a * S₁) * ℓ)) := by ring
    rw [hprod_rearr, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add hβ]
    have hsum1 : 1 + S₁ * ℓ = ∑ j ∈ Finset.range (k + 1), ℓ ^ j := by
      rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.sum_mul]
      simp_rw [pow_succ]
    have hsum2 : 1 + S₂ * ℓ + S₁ * ℓ =
        ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * ℓ ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Nat.cast_zero, zero_add, mul_one,
        show 1 + S₂ * ℓ + S₁ * ℓ = (S₂ * ℓ + S₁ * ℓ) + 1 by ring]
      congr 1
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.cast_add_one, pow_succ]
      ring
    congr 2
    · congr 1
      rw [← hsum2]
      ring
    · rw [← hsum1]
      ring

/-- **Uniform subcritical distribution bound (`k → ∞`).** For `0 < M`, `1 < p < n`, and
`1 < q < n / p`, any function `g` satisfying `0 ≤ g(β) ≤ M` on `[0, ∞)` and the normalized
distribution recursion satisfies
`g(β) ≤ min M (2^{((p - 1) n / (n - p)) / (1 - ℓ)^2} β^{-pPoissonCritExponent n p q})`
for all `0 < β`. -/
theorem le_min_rpow_subcritical {M p q : ℝ} {n : ℕ} (hM : 0 < M) (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (hq1 : 1 < q) (hqn : q < (n : ℝ) / p) {g : ℝ → ℝ}
    (hg : ∀ {β : ℝ}, 0 ≤ β → 0 ≤ g β ∧ g β ≤ M)
    (hstep : ∀ {α β : ℝ}, 0 ≤ α → α < β →
      g β ≤ (g α ^ ((q - 1) / q) / (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)))
    {β : ℝ} (hβ : 0 < β) :
    g β ≤ min M
      (2 ^ (((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) / (1 - iterRatio n p q) ^ 2) *
        β ^ (-pPoissonCritExponent n p q)) := by
  refine le_min (hg hβ.le).2 ?_
  set a : ℝ := (p - 1) * ((n : ℝ) / ((n : ℝ) - p))
  set ℓ : ℝ := iterRatio n p q
  have hn0 : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans hp1).trans hpn
  have ha_pos : 0 < a := mul_pos (sub_pos.mpr hp1) (div_pos hn0 (sub_pos.mpr hpn))
  have hℓ_pos : 0 < ℓ := iterRatio_pos hp1 hpn hq1
  have hℓ_lt1 : ℓ < 1 := (iterRatio_lt_one_iff hp1 hpn hq1).mpr hqn
  have h1ℓ_pos : 0 < 1 - ℓ := sub_pos.mpr hℓ_lt1
  have hbound_k : ∀ k : ℕ, g β ≤
      M ^ (ℓ ^ k) * 2 ^ (a / (1 - ℓ) ^ 2) *
        β ^ (-(a * ((1 - ℓ ^ k) / (1 - ℓ)))) := fun k ↦ by
    have hk1 := le_iteratedDistBound hp1 hpn hq1 hg hstep k hβ.le
    have hk2 := iteratedDistBound_dyadic_le (p := p) (q := q) (n := n) hM hp1 hpn hq1 k hβ
    have hgeom : ∑ j ∈ Finset.range k, ℓ ^ j = (1 - ℓ ^ k) / (1 - ℓ) := by
      rw [eq_div_iff h1ℓ_pos.ne', mul_comm, one_sub_mul_sum_geom]
    have h2_le : (2 : ℝ) ^ (a * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ℓ ^ j) ≤
        2 ^ (a / (1 - ℓ) ^ 2) := by
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      calc a * ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * ℓ ^ j
          ≤ a * (1 / (1 - ℓ) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_succ_mul_pow_le_div_sq hℓ_pos.le hℓ_lt1 k) ha_pos.le
        _ = a / (1 - ℓ) ^ 2 := mul_one_div a _
    rw [hgeom] at hk2
    exact (hk1.trans hk2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2_le (Real.rpow_nonneg hM.le _))
      (Real.rpow_nonneg hβ.le _))
  have hpow_lim : Tendsto (fun k : ℕ ↦ ℓ ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hℓ_pos.le hℓ_lt1
  have hM_lim : Tendsto (fun k : ℕ ↦ M ^ (ℓ ^ k)) atTop (𝓝 (1 : ℝ)) := by
    have h := ((Real.continuous_const_rpow hM.ne').tendsto 0).comp hpow_lim
    simpa only [Function.comp_def, Real.rpow_zero] using h
  have hexp_lim : Tendsto (fun k : ℕ ↦ -(a * ((1 - ℓ ^ k) / (1 - ℓ)))) atTop
      (𝓝 (-pPoissonCritExponent n p q)) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - ℓ ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpow_lim
    have h2 : Tendsto (fun k : ℕ ↦ -(a * ((1 - ℓ ^ k) / (1 - ℓ)))) atTop
        (𝓝 (-(a * ((1 - 0) / (1 - ℓ))))) :=
      ((h1.div_const (1 - ℓ)).const_mul a).neg
    have hlim_eq : -(a * ((1 - 0) / (1 - ℓ))) = -pPoissonCritExponent n p q := by
      rw [sub_zero, one_div, ← div_eq_mul_inv,
        div_one_sub_iterRatio_eq_pPoissonCritExponent hp1 hpn hq1 hqn]
    exact hlim_eq ▸ h2
  have hβ_lim : Tendsto (fun k : ℕ ↦ β ^ (-(a * ((1 - ℓ ^ k) / (1 - ℓ))))) atTop
      (𝓝 (β ^ (-pPoissonCritExponent n p q))) :=
    ((Real.continuous_const_rpow hβ.ne').tendsto _).comp hexp_lim
  have hrhs_lim : Tendsto
      (fun k : ℕ ↦ M ^ (ℓ ^ k) * 2 ^ (a / (1 - ℓ) ^ 2) *
        β ^ (-(a * ((1 - ℓ ^ k) / (1 - ℓ))))) atTop
      (𝓝 (2 ^ (a / (1 - ℓ) ^ 2) * β ^ (-pPoissonCritExponent n p q))) := by
    simpa only [one_mul] using (hM_lim.mul tendsto_const_nhds).mul hβ_lim
  exact ge_of_tendsto' hrhs_lim hbound_k

end SubcriticalIteration

/-! ### 3. Borderline / critical iteration and exponential tail bound (`q = n / p`) -/

section CriticalIteration

private lemma iteratedDistBound_critical_succ_le_of_mem_Ico {M p : ℝ} {n : ℕ}
    (hM : 0 ≤ M) (hp1 : 1 < p) (hpn : p < (n : ℝ)) (k : ℕ) {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α < β) :
    iteratedDistBound M p ((n : ℝ) / p) n (k + 1) β ≤
      iteratedDistBound M p ((n : ℝ) / p) n k α /
        (β - α) ^ ((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) := by
  have hle := iteratedDistBound_succ_le_of_mem_Ico (p := p) (q := (n : ℝ) / p) (n := n)
    hM k hα hαβ
  refine hle.trans_eq ?_
  set X : ℝ := iteratedDistBound M p ((n : ℝ) / p) n k α
  have hX : 0 ≤ X := iteratedDistBound_nonneg hM k α
  have hsub : 0 ≤ β - α := (sub_pos.mpr hαβ).le
  rw [Real.div_rpow (Real.rpow_nonneg hX _) (Real.rpow_nonneg hsub _),
    ← Real.rpow_mul hX, ← Real.rpow_mul hsub, mul_div_eq_iterRatio,
    iterRatio_eq_one hp1 hpn, Real.rpow_one]

/-- **Critical recursion bound (`q = n / p`).** For `0 ≤ M`, `1 < p < n`, `k ∈ ℕ`, and `0 < β`,
`iteratedDistBound M p (n / p) n k β ≤ M * (k^k / β^k)^{(p - 1) n / (n - p)}`. -/
theorem iteratedDistBound_critical_le {M p : ℝ} {n : ℕ} (hM : 0 ≤ M) (hp1 : 1 < p)
    (hpn : p < (n : ℝ)) (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    iteratedDistBound M p ((n : ℝ) / p) n k β ≤
      M * ((k : ℝ) ^ k / β ^ k) ^ ((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) := by
  set a : ℝ := (p - 1) * ((n : ℝ) / ((n : ℝ) - p))
  induction k generalizing β with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      have h1 := iteratedDistBound_critical_succ_le_of_mem_Ico hM hp1 hpn 0 le_rfl hβ
      refine h1.trans_eq ?_
      rw [iteratedDistBound_zero, sub_zero, Nat.cast_one, pow_one, pow_one, one_div]
      change M / β ^ a = M * β⁻¹ ^ a
      rw [div_eq_mul_inv, Real.inv_rpow hβ.le]
    | succ m =>
      set k1 : ℕ := m + 1
      have hk1_pos : 0 < (k1 : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hk2_pos : 0 < (k1 : ℝ) + 1 := add_pos hk1_pos zero_lt_one
      set α : ℝ := (k1 : ℝ) * β / ((k1 : ℝ) + 1)
      have hα_pos : 0 < α := div_pos (mul_pos hk1_pos hβ) hk2_pos
      have hsub_eq : β - α = β / ((k1 : ℝ) + 1) := by
        dsimp only [α]
        field_simp [hk2_pos.ne']
        ring
      have hsub_pos : 0 < β - α := by
        rw [hsub_eq]
        exact div_pos hβ hk2_pos
      have hαβ : α < β := sub_pos.mp hsub_pos
      have hstep := iteratedDistBound_critical_succ_le_of_mem_Ico hM hp1 hpn k1 hα_pos.le hαβ
      have hih := ih hα_pos
      have hden_pos : 0 < (β - α) ^ a := Real.rpow_pos_of_pos hsub_pos a
      have hquot_nn : 0 ≤ (k1 : ℝ) ^ k1 / α ^ k1 :=
        div_nonneg (pow_nonneg hk1_pos.le _) (pow_nonneg hα_pos.le _)
      calc iteratedDistBound M p ((n : ℝ) / p) n (k1 + 1) β
          ≤ (M * ((k1 : ℝ) ^ k1 / α ^ k1) ^ a) / (β - α) ^ a :=
            hstep.trans (div_le_div_of_nonneg_right hih hden_pos.le)
        _ = M * (((k1 : ℝ) ^ k1 / α ^ k1) / (β - α)) ^ a := by
            rw [mul_div_assoc, ← Real.div_rpow hquot_nn hsub_pos.le]
        _ = M * (((k1 + 1 : ℕ) : ℝ) ^ (k1 + 1) / β ^ (k1 + 1)) ^ a := by
            congr 2
            have hα_pow : α ^ k1 = (k1 : ℝ) ^ k1 * β ^ k1 / ((k1 : ℝ) + 1) ^ k1 := by
              rw [div_pow, mul_pow]
            have hk_pow_ne : (k1 : ℝ) ^ k1 ≠ 0 := pow_ne_zero _ hk1_pos.ne'
            have hβ_pow_ne : β ^ k1 ≠ 0 := pow_ne_zero _ hβ.ne'
            have hk2_pow_ne : ((k1 : ℝ) + 1) ^ k1 ≠ 0 := pow_ne_zero _ hk2_pos.ne'
            rw [hα_pow, hsub_eq, Nat.cast_add_one k1, pow_succ ((k1 : ℝ) + 1), pow_succ β]
            have hleft_eq : (k1 : ℝ) ^ k1 / ((k1 : ℝ) ^ k1 * β ^ k1 / ((k1 : ℝ) + 1) ^ k1) /
                (β / ((k1 : ℝ) + 1)) =
                ((k1 : ℝ) + 1) ^ k1 * ((k1 : ℝ) + 1) / (β ^ k1 * β) := by
              field_simp [hk_pow_ne, hβ_pow_ne, hk2_pow_ne, hk2_pos.ne', hβ.ne']
            exact hleft_eq

/-- **Exponential tail bound in the critical regime (`q = n / p`, `β ≥ e`).** For `1 < p < n`, any
function `g` satisfying `0 ≤ g(β) ≤ M` on `[0, ∞)` and the critical `q = n / p` distribution
recursion obeys
`g(β) ≤ M * exp(a) * exp(-(a / e) * β)` for all `β ≥ e`, where `a = (p - 1) n / (n - p)`. -/
theorem le_mul_exp_critical {M p : ℝ} {n : ℕ} (hp1 : 1 < p) (hpn : p < (n : ℝ))
    {g : ℝ → ℝ} (hg : ∀ {β : ℝ}, 0 ≤ β → 0 ≤ g β ∧ g β ≤ M)
    (hstep : ∀ {α β : ℝ}, 0 ≤ α → α < β →
      g β ≤ (g α ^ ((((n : ℝ) / p) - 1) / ((n : ℝ) / p)) / (β - α) ^ (p - 1)) ^
        ((n : ℝ) / ((n : ℝ) - p)))
    {β : ℝ} (hβ : Real.exp 1 ≤ β) :
    g β ≤ M * Real.exp ((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) *
      Real.exp (-(((p - 1) * ((n : ℝ) / ((n : ℝ) - p))) / Real.exp 1) * β) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (n : ℝ) := hp0.trans hpn
  have hq1 : 1 < (n : ℝ) / p := (one_lt_div hp0).mpr hpn
  have hM : 0 ≤ M := (hg le_rfl).1.trans (hg le_rfl).2
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hβ_pos : 0 < β := he_pos.trans_le hβ
  set a : ℝ := (p - 1) * ((n : ℝ) / ((n : ℝ) - p))
  have ha_pos : 0 < a := mul_pos (sub_pos.mpr hp1) (div_pos hn0 (sub_pos.mpr hpn))
  set k : ℕ := ⌊β / Real.exp 1⌋₊
  have hk_le : (k : ℝ) ≤ β / Real.exp 1 := Nat.floor_le (div_nonneg hβ_pos.le he_pos.le)
  have hk_gt : β / Real.exp 1 - 1 < (k : ℝ) := Nat.sub_one_lt_floor (β / Real.exp 1)
  have hquot_le : (k : ℝ) / β ≤ Real.exp (-1) := by
    rw [Real.exp_neg, div_le_iff₀ hβ_pos]
    calc (k : ℝ) ≤ β / Real.exp 1 := hk_le
      _ = (Real.exp 1)⁻¹ * β := by rw [div_eq_inv_mul]
  have hpow_le : (k : ℝ) ^ k / β ^ k ≤ Real.exp (1 - β / Real.exp 1) := by
    rw [← div_pow]
    calc ((k : ℝ) / β) ^ k
        ≤ Real.exp (-1) ^ k :=
          pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg k) hβ_pos.le) hquot_le k
      _ = Real.exp (-(k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.exp_mul, neg_one_mul]
      _ ≤ Real.exp (1 - β / Real.exp 1) :=
          Real.exp_le_exp.mpr (by linarith)
  have hrpow_le : ((k : ℝ) ^ k / β ^ k) ^ a ≤
      Real.exp a * Real.exp (-(a / Real.exp 1) * β) := by
    calc ((k : ℝ) ^ k / β ^ k) ^ a
        ≤ Real.exp (1 - β / Real.exp 1) ^ a :=
          Real.rpow_le_rpow (div_nonneg (pow_nonneg (Nat.cast_nonneg k) k)
            (pow_nonneg hβ_pos.le k)) hpow_le ha_pos.le
      _ = Real.exp ((1 - β / Real.exp 1) * a) := (Real.exp_mul _ _).symm
      _ = Real.exp (a + -(a / Real.exp 1) * β) := by congr 1; ring
      _ = Real.exp a * Real.exp (-(a / Real.exp 1) * β) := Real.exp_add _ _
  calc g β
      ≤ iteratedDistBound M p ((n : ℝ) / p) n k β :=
        le_iteratedDistBound hp1 hpn hq1 hg hstep k hβ_pos.le
    _ ≤ M * ((k : ℝ) ^ k / β ^ k) ^ a :=
        iteratedDistBound_critical_le hM hp1 hpn k hβ_pos
    _ ≤ M * (Real.exp a * Real.exp (-(a / Real.exp 1) * β)) :=
        mul_le_mul_of_nonneg_left hrpow_le hM
    _ = M * Real.exp a * Real.exp (-(a / Real.exp 1) * β) := (mul_assoc _ _ _).symm

end CriticalIteration

/-! ### 4. Layer-cake integration and `L^r(Ω)` upper bounds -/

section LpRegularity

private lemma integrableOn_Ioc_rpow_absDistFun {E : Type*} [MeasureSpace E]
    {Ω : Set E} (hΩ : volume Ω ≠ ∞) (f : E → ℝ) {M c r : ℝ}
    (hM : volume.real Ω ≤ M) (hc : 0 < c) (hr : 0 < r) :
    IntegrableOn (fun α ↦ r * α ^ (r - 1) * absDistFun Ω f α) (Ioc 0 c) volume ∧
      ∫ α in Ioc (0 : ℝ) c, r * α ^ (r - 1) * absDistFun Ω f α ≤ M * c ^ r := by
  have hM_nn : 0 ≤ M := measureReal_nonneg.trans hM
  have hint_pow : IntegrableOn (fun α : ℝ ↦ α ^ (r - 1)) (Ioc 0 c) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hint_dom : IntegrableOn (fun α : ℝ ↦ r * M * α ^ (r - 1)) (Ioc 0 c) volume :=
    hint_pow.const_mul (r * M)
  have hmeas : Measurable (fun α ↦ r * α ^ (r - 1) * absDistFun Ω f α) :=
    (measurable_const.mul (measurable_id.pow_const (r - 1))).mul (measurable_absDistFun Ω f)
  have hpt : ∀ α ∈ Ioc (0 : ℝ) c,
      0 ≤ r * α ^ (r - 1) * absDistFun Ω f α ∧
        r * α ^ (r - 1) * absDistFun Ω f α ≤ r * M * α ^ (r - 1) := by
    rintro α ⟨hα0, -⟩
    have hrpow_nn : 0 ≤ α ^ (r - 1) := Real.rpow_nonneg hα0.le _
    refine ⟨mul_nonneg (mul_nonneg hr.le hrpow_nn) (absDistFun_nonneg Ω f α), ?_⟩
    calc r * α ^ (r - 1) * absDistFun Ω f α
        ≤ r * α ^ (r - 1) * M :=
          mul_le_mul_of_nonneg_left ((absDistFun_le_measureReal hΩ f α).trans hM)
            (mul_nonneg hr.le hrpow_nn)
      _ = r * M * α ^ (r - 1) := by ring
  have hint : IntegrableOn (fun α ↦ r * α ^ (r - 1) * absDistFun Ω f α) (Ioc 0 c) volume := by
    refine hint_dom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (hpt α hα).1]
    exact (hpt α hα).2
  refine ⟨hint, ?_⟩
  have heval : ∫ α in Ioc (0 : ℝ) c, r * M * α ^ (r - 1) = M * c ^ r := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hc.le,
      integral_rpow (Or.inl (by linarith : -1 < r - 1))]
    have hadd : r - 1 + 1 = r := sub_add_cancel r 1
    rw [hadd, Real.zero_rpow hr.ne', sub_zero]
    field_simp [hr.ne']
  exact (setIntegral_mono_on hint hint_dom measurableSet_Ioc fun α hα ↦ (hpt α hα).2).trans_eq
    heval

private lemma exists_memLp_and_norm_le_of_unit_dist_bound
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}
    {p q r B : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    (hq1 : 1 < q) (hr0 : 0 < r) (hB : 0 < B)
    (hunit : ∀ {v : W1p0 volume Ω (ENNReal.ofReal p)},
      (∀ {α β : ℝ}, 0 ≤ α → α < β →
        absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) β ≤
          (absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
            (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p))) →
      IntegrableOn (fun α ↦ r * α ^ (r - 1) *
        absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α) (Ioi 0) volume ∧
      ∫ α in Ioi (0 : ℝ), r * α ^ (r - 1) *
        absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ≤ B ^ r) :
    ∃ C > 0, ∀ {f : E → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp1_sub : 0 < p - 1 := sub_pos.mpr hp1
  have hexp_pos : 0 < 1 / (p - 1) := one_div_pos.mpr hp1_sub
  have hd : 1 ≤ finrank ℝ E := by
    have : (1 : ℝ) < (finrank ℝ E : ℝ) := hp1.trans hpn
    exact_mod_cast this.le
  have hp_enn : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp1
  have hΩ_fin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  set μ := volume.restrict (Ω : Set E)
  set C₀ : ℝ := distBoundConst E p
  have hC₀_pos : 0 < C₀ := distBoundConst_pos E p
  set C : ℝ := B * C₀ ^ (1 / (p - 1))
  have hC_pos : 0 < C := mul_pos hB (Real.rpow_pos_of_pos hC₀_pos _)
  refine ⟨C, hC_pos, ?_⟩
  intro f u hf hu
  set Nf : ℝ := (eLpNorm f (ENNReal.ofReal q) μ).toReal
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ Nf) with hNf0 | hNf_pos
  · have hq_pos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr (zero_lt_one.trans hq1)
    have heLp0 : eLpNorm f (ENNReal.ofReal q) μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp hNf0.symm).resolve_right hf.eLpNorm_lt_top.ne
    have hf_ae0 : f =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff hq_pos.ne').mp heLp0
    have hu0 : u = 0 := hu.eq_zero_of_ae_zero hd hp_enn ENNReal.ofReal_ne_top hΩ hf_ae0
    have hval0 : W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) = 0 := by
      rw [hu0, Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    have hcoe0 : ⇑(W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) =ᵐ[μ] 0 := by
      rw [hval0]
      exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) μ
    refine ⟨MemLp.zero.ae_eq hcoe0.symm, ?_⟩
    change (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) μ).toReal ≤ C * Nf ^ (1 / (p - 1))
    have hNf_zero : Nf = 0 := hNf0.symm
    rw [eLpNorm_congr_ae hcoe0, eLpNorm_zero, ENNReal.toReal_zero, hNf_zero,
      Real.zero_rpow hexp_pos.ne', mul_zero]
  · set K : ℝ := C₀ * Nf
    have hK_pos : 0 < K := mul_pos hC₀_pos hNf_pos
    set c : ℝ := K ^ (-(1 / (p - 1)))
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hK_pos _
    set v : W1p0 volume Ω (ENNReal.ofReal p) := c • u
    have hc_pow : c ^ ((ENNReal.ofReal p).toReal - 1) = K⁻¹ := by
      rw [ENNReal.toReal_ofReal hp0.le, ← Real.rpow_mul hK_pos.le,
        neg_mul, one_div_mul_cancel hp1_sub.ne', Real.rpow_neg_one]
    have hv_sol : IsWeakPPoissonSol Ω (ENNReal.ofReal p) (K⁻¹ • f) v := by
      simpa only [hc_pow] using hu.smul_of_pos hp_enn ENNReal.ofReal_ne_top hc_pos
    have hK_norm : C₀ * (eLpNorm (K⁻¹ • f) (ENNReal.ofReal q) μ).toReal = 1 := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (inv_pos.mpr hK_pos), ENNReal.toReal_ofReal (inv_nonneg.mpr hK_pos.le)]
      change C₀ * (K⁻¹ * Nf) = 1
      calc C₀ * (K⁻¹ * Nf)
          = C₀ * (Nf * K⁻¹) := by ring
        _ = K * K⁻¹ := by dsimp only [K]; ring
        _ = 1 := mul_inv_cancel₀ hK_pos.ne'
    have hv_dist : ∀ {α β : ℝ}, 0 ≤ α → α < β →
        absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) β ≤
          (absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
            (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
      intro α β hα hαβ
      have h := absDistFun_le_distBoundConst hp1 hpn hΩ hq1 (hf.const_smul K⁻¹) hv_sol hα hαβ
      change absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) β ≤
          (C₀ * (eLpNorm (K⁻¹ • f) (ENNReal.ofReal q) μ).toReal *
            absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
            (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) at h
      rwa [hK_norm, one_mul] at h
    obtain ⟨hint_v, hle_v⟩ := hunit hv_dist
    obtain ⟨hmem_v, hnorm_v⟩ := toReal_eLpNorm_le_of_integral_absDistFun_le hΩ_fin
      (Lp.aestronglyMeasurable (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))))
      hr0 hB.le hint_v hle_v
    have hu_eq : u = c⁻¹ • v := (inv_smul_smul₀ hc_pos.ne' u).symm
    have hval_u : W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) =
        c⁻¹ • W1p.value (v : W1p volume Ω (ENNReal.ofReal p)) := by
      conv_lhs => rw [hu_eq]
      rw [Submodule.coe_smul, ← W1p.valueL_apply, map_smul, W1p.valueL_apply]
    have hcoe_u : ⇑(W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) =ᵐ[μ]
        c⁻¹ • ⇑(W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) := by
      rw [hval_u]
      exact Lp.coeFn_smul c⁻¹ (W1p.value (v : W1p volume Ω (ENNReal.ofReal p)))
    refine ⟨(hmem_v.const_smul c⁻¹).ae_eq hcoe_u.symm, ?_⟩
    have hcinv : c⁻¹ = C₀ ^ (1 / (p - 1)) * Nf ^ (1 / (p - 1)) := by
      dsimp only [c, K]
      rw [← Real.rpow_neg hK_pos.le, neg_neg, Real.mul_rpow hC₀_pos.le hNf_pos.le]
    rw [eLpNorm_congr_ae hcoe_u, eLpNorm_const_smul, ENNReal.toReal_mul,
      Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hc_pos),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), hcinv]
    calc C₀ ^ (1 / (p - 1)) * Nf ^ (1 / (p - 1)) *
            (eLpNorm (W1p.value (v : W1p volume Ω (ENNReal.ofReal p)))
              (ENNReal.ofReal r) μ).toReal
        ≤ C₀ ^ (1 / (p - 1)) * Nf ^ (1 / (p - 1)) * B :=
          mul_le_mul_of_nonneg_left hnorm_v
            (mul_nonneg (Real.rpow_nonneg hC₀_pos.le _) (Real.rpow_nonneg hNf_pos.le _))
      _ = C * Nf ^ (1 / (p - 1)) := by dsimp only [C]; ring

private lemma integrableOn_Ioi_rpow_absDistFun_of_tail
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E} (hΩ_fin : volume (Ω : Set E) ≠ ∞)
    {p r M c T : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hc : 0 < c) (hr0 : 0 < r)
    (hM : volume.real (Ω : Set E) ≤ M) (v : W1p0 volume Ω (ENNReal.ofReal p)) {tail : ℝ → ℝ}
    (hpt : ∀ α ∈ Ioi c,
      absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ≤ tail α)
    (hint_le : ∫ α in Ioi c, r * α ^ (r - 1) * tail α ≤ T)
    (htail_dom_int : IntegrableOn (fun α ↦ r * α ^ (r - 1) * tail α) (Ioi c) volume) :
    IntegrableOn (fun α ↦ r * α ^ (r - 1) *
      absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α) (Ioi 0) volume ∧
      ∫ α in Ioi (0 : ℝ), r * α ^ (r - 1) *
        absDistFun Ω (W1p.value (v : W1p volume Ω (ENNReal.ofReal p))) α ≤
        M * c ^ r + T := by
  set fv : E → ℝ := ⇑(W1p.value (v : W1p volume Ω (ENNReal.ofReal p)))
  obtain ⟨hint_left, hle_left⟩ := integrableOn_Ioc_rpow_absDistFun hΩ_fin fv hM hc hr0
  have hmeas : Measurable (fun α ↦ r * α ^ (r - 1) * absDistFun Ω fv α) :=
    (measurable_const.mul (measurable_id.pow_const (r - 1))).mul (measurable_absDistFun Ω fv)
  have hpt_all : ∀ α ∈ Ioi c,
      0 ≤ r * α ^ (r - 1) * absDistFun Ω fv α ∧
        r * α ^ (r - 1) * absDistFun Ω fv α ≤ r * α ^ (r - 1) * tail α := by
    intro α hα
    have hα_pos : 0 < α := hc.trans (mem_Ioi.mp hα)
    have hcoef : 0 ≤ r * α ^ (r - 1) := mul_nonneg hr0.le (Real.rpow_nonneg hα_pos.le _)
    exact ⟨mul_nonneg hcoef (absDistFun_nonneg Ω fv α), mul_le_mul_of_nonneg_left (hpt α hα) hcoef⟩
  have hint_right : IntegrableOn (fun α ↦ r * α ^ (r - 1) * absDistFun Ω fv α) (Ioi c) volume := by
    refine htail_dom_int.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    rw [Real.norm_of_nonneg (hpt_all α hα).1]
    exact (hpt_all α hα).2
  have hle_right : ∫ α in Ioi c, r * α ^ (r - 1) * absDistFun Ω fv α ≤ T :=
    (setIntegral_mono_on hint_right htail_dom_int measurableSet_Ioi
      fun α hα ↦ (hpt_all α hα).2).trans hint_le
  have hunion : Ioc (0 : ℝ) c ∪ Ioi c = Ioi 0 := Ioc_union_Ioi_eq_Ioi hc.le
  refine ⟨by rw [← hunion]; exact hint_left.union hint_right, ?_⟩
  rw [← hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right]
  exact add_le_add hle_left hle_right

/-- **Coordinate-free subcritical `L^r(Ω)` regularity and norm bound.** On a bounded open set `Ω`
in a finite-dimensional real inner product space `E` with `1 < p < dim E`, `1 < q < dim E / p`, and
`0 < r < pPoissonCritExponent (dim E) p q`, there exists `C > 0` such that every weak `p`-Poisson
solution `u ∈ W^{1,p}_0(Ω)` for `f ∈ L^q(Ω)` belongs to `L^r(Ω)` and satisfies
`‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^q(Ω)}^{1 / (p - 1)}`. -/
theorem exists_memLp_and_norm_le_subcritical_finrank {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {q : ℝ} (hq1 : 1 < q) (hqn : q < (finrank ℝ E : ℝ) / p)
    {r : ℝ} (hr0 : 0 < r) (hr : r < pPoissonCritExponent (finrank ℝ E) p q) :
    ∃ C > 0, ∀ {f : E → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  have hΩ_fin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  set d : ℕ := finrank ℝ E
  set M : ℝ := max (volume.real (Ω : Set E)) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  set γ : ℝ := pPoissonCritExponent d p q
  have hγr_pos : 0 < γ - r := sub_pos.mpr hr
  set K₂ : ℝ :=
    2 ^ (((p - 1) * ((d : ℝ) / ((d : ℝ) - p))) / (1 - iterRatio d p q) ^ 2)
  have hK₂_pos : 0 < K₂ := Real.rpow_pos_of_pos two_pos _
  set T : ℝ := r * K₂ * ((2 : ℝ) ^ (r - γ) / (γ - r))
  set W : ℝ := M * (2 : ℝ) ^ r + T
  have hW_pos : 0 < W := add_pos (mul_pos hM_pos (Real.rpow_pos_of_pos two_pos r))
    (mul_pos (mul_pos hr0 hK₂_pos) (div_pos (Real.rpow_pos_of_pos two_pos _) hγr_pos))
  set B : ℝ := W ^ (1 / r)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hW_pos _
  refine exists_memLp_and_norm_le_of_unit_dist_bound hp1 hpn hΩ hq1 hr0 hB_pos ?_
  intro v hv_step
  set fv : E → ℝ := ⇑(W1p.value (v : W1p volume Ω (ENNReal.ofReal p)))
  have hgv_bounds : ∀ {β : ℝ}, 0 ≤ β → 0 ≤ absDistFun Ω fv β ∧ absDistFun Ω fv β ≤ M :=
    fun _ ↦ ⟨absDistFun_nonneg Ω fv _,
      (absDistFun_le_measureReal hΩ_fin fv _).trans (le_max_left _ _)⟩
  have hexp_lt : r - 1 - γ < -1 := by linarith
  have htail_dom_eq :
      (fun α : ℝ ↦ r * α ^ (r - 1) * (K₂ * α ^ (-γ))) =ᶠ[ae (volume.restrict (Ioi 2))]
      fun α : ℝ ↦ r * K₂ * α ^ (r - 1 - γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    have hα_pos : 0 < α := two_pos.trans (mem_Ioi.mp hα)
    calc r * α ^ (r - 1) * (K₂ * α ^ (-γ))
        = r * K₂ * (α ^ (r - 1) * α ^ (-γ)) := by ring
      _ = r * K₂ * α ^ (r - 1 - γ) := by rw [← Real.rpow_add hα_pos, sub_eq_add_neg (r - 1) γ]
  have hint_pow_dom : IntegrableOn (fun α : ℝ ↦ r * K₂ * α ^ (r - 1 - γ)) (Ioi 2) volume :=
    (integrableOn_Ioi_rpow_of_lt hexp_lt two_pos).const_mul (r * K₂)
  have hint_dom : IntegrableOn (fun α : ℝ ↦ r * α ^ (r - 1) * (K₂ * α ^ (-γ))) (Ioi 2) volume :=
    Integrable.congr hint_pow_dom htail_dom_eq.symm
  have hint_le : ∫ α in Ioi (2 : ℝ), r * α ^ (r - 1) * (K₂ * α ^ (-γ)) ≤ T := by
    rw [integral_congr_ae htail_dom_eq, integral_const_mul, integral_Ioi_rpow_of_lt hexp_lt two_pos]
    refine le_of_eq ?_
    dsimp only [T]
    congr 1
    have h1 : r - 1 - γ + 1 = r - γ := by ring
    rw [h1]
    field_simp [(sub_ne_zero.mpr hr.ne), hγr_pos.ne']
    ring
  have hBr : B ^ r = M * (2 : ℝ) ^ r + T := by
    dsimp only [B, W]
    rw [← Real.rpow_mul hW_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  simpa only [hBr] using integrableOn_Ioi_rpow_absDistFun_of_tail hΩ_fin two_pos hr0
    (le_max_left _ _) v (tail := fun α ↦ K₂ * α ^ (-γ))
    (fun α hα ↦ (le_min_rpow_subcritical hM_pos hp1 hpn hq1 hqn hgv_bounds hv_step
      (two_pos.trans (mem_Ioi.mp hα))).trans (min_le_right _ _))
    hint_le hint_dom

/-- **Subcritical `L^r(Ω)` regularity and norm bound on `ℝ^n` (`\label{main}`,
`\label{Lp Bound}`).** Let `Ω ⊆ ℝ^n` be a bounded open set, `1 < p`, `1 < q < n / p`, and
`0 < r < (p - 1) q n / (n - p q)`. There exists `C > 0` depending only on `(Ω, p, q, r)` such that
every weak `p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` for `f ∈ L^q(Ω)` satisfies `u ∈ L^r(Ω)` and
`‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^q(Ω)}^{1 / (p - 1)}`. -/
theorem exists_memLp_and_norm_le_subcritical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {q : ℝ} (hq1 : 1 < q) (hqn : q < (n : ℝ) / p)
    {r : ℝ} (hr0 : 0 < r) (hr : r < pPoissonCritExponent n p q) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpn : p < (n : ℝ) := by
    calc p = 1 * p := (one_mul p).symm
      _ < q * p := mul_lt_mul_of_pos_right hq1 hp0
      _ < (n : ℝ) := (lt_div_iff₀ hp0).mp hqn
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpn' : p < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by rwa [hfin]
  have hqn' : q < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / p := by rwa [hfin]
  have hr' : r < pPoissonCritExponent (finrank ℝ (EuclideanSpace ℝ (Fin n))) p q := by rwa [hfin]
  exact exists_memLp_and_norm_le_subcritical_finrank hp1 hpn' hΩ hq1 hqn' hr0 hr'

/-- **Coordinate-free critical `L^r(Ω)` regularity and norm bound (`q = dim E / p`).** On a bounded
open set `Ω` in a finite-dimensional real inner product space `E` with `1 < p < dim E` and any
`0 < r < ∞`, there exists `C > 0` such that every weak `p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` for
`f ∈ L^{dim E / p}(Ω)` belongs to `L^r(Ω)` and satisfies
`‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^{dim E / p}(Ω)}^{1 / (p - 1)}`. -/
theorem exists_memLp_and_norm_le_critical_finrank {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {Ω : Opens E} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p)
    (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {r : ℝ} (hr0 : 0 < r) :
    ∃ C > 0, ∀ {f : E → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal ((finrank ℝ E : ℝ) / p)) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal ((finrank ℝ E : ℝ) / p))
            (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (finrank ℝ E : ℝ) := hp0.trans hpn
  have hq1 : 1 < (finrank ℝ E : ℝ) / p := (one_lt_div hp0).mpr hpn
  have hΩ_fin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  set d : ℕ := finrank ℝ E
  set M : ℝ := max (volume.real (Ω : Set E)) 1
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  set a : ℝ := (p - 1) * ((d : ℝ) / ((d : ℝ) - p))
  have ha_pos : 0 < a := mul_pos (sub_pos.mpr hp1) (div_pos hn0 (sub_pos.mpr hpn))
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set b : ℝ := a / Real.exp 1
  have hb_pos : 0 < b := div_pos ha_pos he_pos
  have hcont_pow : ContinuousOn (fun α : ℝ ↦ α ^ (r - 1)) (Ici (Real.exp 1)) := fun α hα ↦
    (Real.continuousAt_rpow_const α (r - 1)
      (Or.inl (he_pos.trans_le (mem_Ici.mp hα)).ne')).continuousWithinAt
  have hint_exp_pow : IntegrableOn (fun α : ℝ ↦ Real.exp (-b * α) * α ^ (r - 1))
      (Ioi (Real.exp 1)) volume :=
    (integrableOn_exp_neg_mul_of_isBigO_exp
      (hcont_pow.locallyIntegrableOn measurableSet_Ici)
      (isLittleO_rpow_exp_pos_mul_atTop (r - 1) (half_pos hb_pos)).isBigO
      (half_lt_self hb_pos)).mono_set Ioi_subset_Ici_self
  set J : ℝ := ∫ α in Ioi (Real.exp 1), Real.exp (-b * α) * α ^ (r - 1)
  have hJ_nn : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun α hα ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (he_pos.trans (mem_Ioi.mp hα)).le _)
  set T : ℝ := r * M * Real.exp a * J
  set W : ℝ := M * Real.exp 1 ^ r + T
  have hW_pos : 0 < W := add_pos_of_pos_of_nonneg
    (mul_pos hM_pos (Real.rpow_pos_of_pos he_pos r))
    (mul_nonneg (mul_nonneg (mul_nonneg hr0.le hM_pos.le) (Real.exp_pos a).le) hJ_nn)
  set B : ℝ := W ^ (1 / r)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hW_pos _
  refine exists_memLp_and_norm_le_of_unit_dist_bound hp1 hpn hΩ hq1 hr0 hB_pos ?_
  intro v hv_step
  set fv : E → ℝ := ⇑(W1p.value (v : W1p volume Ω (ENNReal.ofReal p)))
  have hgv_bounds : ∀ {β : ℝ}, 0 ≤ β → 0 ≤ absDistFun Ω fv β ∧ absDistFun Ω fv β ≤ M :=
    fun _ ↦ ⟨absDistFun_nonneg Ω fv _,
      (absDistFun_le_measureReal hΩ_fin fv _).trans (le_max_left _ _)⟩
  have hint_dom : IntegrableOn (fun α : ℝ ↦ r * α ^ (r - 1) * (M * Real.exp a * Real.exp (-b * α)))
      (Ioi (Real.exp 1)) volume :=
    IntegrableOn.congr_fun (hint_exp_pow.const_mul (r * M * Real.exp a)) (fun α _ ↦ by ring)
      measurableSet_Ioi
  have hint_le : ∫ α in Ioi (Real.exp 1),
      r * α ^ (r - 1) * (M * Real.exp a * Real.exp (-b * α)) ≤ T := by
    have heq : (fun α : ℝ ↦ r * α ^ (r - 1) * (M * Real.exp a * Real.exp (-b * α))) =
        fun α ↦ r * M * Real.exp a * (Real.exp (-b * α) * α ^ (r - 1)) := funext fun α ↦ by ring
    rw [heq, integral_const_mul]
  have hBr : B ^ r = M * Real.exp 1 ^ r + T := by
    dsimp only [B, W]
    rw [← Real.rpow_mul hW_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  simpa only [hBr] using integrableOn_Ioi_rpow_absDistFun_of_tail hΩ_fin he_pos hr0
    (le_max_left _ _) v (tail := fun α ↦ M * Real.exp a * Real.exp (-b * α))
    (fun α hα ↦ le_mul_exp_critical hp1 hpn hgv_bounds hv_step (mem_Ioi.mp hα).le)
    hint_le hint_dom

/-- **Critical `L^r(Ω)` regularity and norm bound on `ℝ^n` (`q = n / p`, `\label{main}`).**
Let `Ω ⊆ ℝ^n` be a bounded open set, `1 < p < n`, and `0 < r < ∞`. There exists `C > 0` depending
only on `(Ω, p, r)` such that every weak `p`-Poisson solution `u ∈ W^{1,p}_0(Ω)` for
`f ∈ L^{n / p}(Ω)` satisfies `u ∈ L^r(Ω)` and `‖u‖_{L^r(Ω)} ≤ C ‖f‖_{L^{n / p}(Ω)}^{1 / (p - 1)}`.
-/
theorem exists_memLp_and_norm_le_critical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) {r : ℝ} (hr0 : 0 < r) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal ((n : ℝ) / p)) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal ((n : ℝ) / p))
            (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpn' : p < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by rwa [hfin]
  simpa only [hfin] using exists_memLp_and_norm_le_critical_finrank hp1 hpn' hΩ hr0

/-- Critical `L^r(Ω)` regularity and norm bound on `ℝ^n` parameterized by `{q : ℝ}` with
`hq : q = n / p`. -/
theorem exists_memLp_and_norm_le_of_eq_div {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hq : q = (n : ℝ) / p)
    {r : ℝ} (hr0 : 0 < r) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal r) (volume.restrict Ω) ∧
        (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
          (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ (1 / (p - 1)) := by
  subst hq
  exact exists_memLp_and_norm_le_critical hp1 hpn hΩ hr0

end LpRegularity

end Papers.arxiv_2309_07274

end
