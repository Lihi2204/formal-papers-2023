module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chen, C. Deng, M. H. Duong, T. A. Han,
   "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas",
   arXiv:2303.16558 (v1), https://arxiv.org/abs/2303.16558. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16558.RandomT
public import Papers.arxiv_2303_16558.RandomS

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Compiled-Source Discrepancies and Sharp Repaired Statements

This module records compiling counterexamples on genuine Gaussian and finite-simplex
social-dilemma models and sharp repaired statements for eight mathematical compiled-source
discrepancies in Chen, Deng, Duong, and Han (`arXiv:2303.16558v1`).

## Main declarations

* `Papers.«arxiv-2303.16558».unrepairedP2FormulaS`,
  `Papers.«arxiv-2303.16558».unrepairedP2FormulaS_def`,
  `Papers.«arxiv-2303.16558».erratum1_counterexample`,
  `Papers.«arxiv-2303.16558».erratum1_repaired`: sign of $S_0$ in the closed-form formula for
  $p_2$ when $S \sim \mathcal{N}(S_0, \eta^2)$.
* `Papers.«arxiv-2303.16558».erratum2a_counterexample`,
  `Papers.«arxiv-2303.16558».erratum2a_repaired`,
  `Papers.«arxiv-2303.16558».erratum2b_counterexample`,
  `Papers.«arxiv-2303.16558».erratum2b_repaired`: direction of the threshold inequality between
  $(q - 1)S$ and $q$ for discriminant solvability and the single-branch $p_3$ regime.
* `Papers.«arxiv-2303.16558».erratum3a_counterexample`,
  `Papers.«arxiv-2303.16558».erratum3a_repaired_left`,
  `Papers.«arxiv-2303.16558».erratum3a_repaired_right`,
  `Papers.«arxiv-2303.16558».erratum3b_counterexample`,
  `Papers.«arxiv-2303.16558».erratum3b_deriv_sign_varies`: monotonicity intervals of $p_3(q)$ at
  $S = -1 / 2$ on $(0, (2 - \sqrt{2}) / 2)$ and $((2 - \sqrt{2}) / 2, 1 / 3)$, and variance
  dependence of the sign of $p_3'(8 / 25)$.
* `Papers.«arxiv-2303.16558».erratum4_counterexample`,
  `Papers.«arxiv-2303.16558».erratum4_repaired`: boundary behavior at $T_0 = 0$ in Harmony games
  and validity of the random-$S$ analysis beyond $T_0 < 1$.
* `Papers.«arxiv-2303.16558».erratum5_counterexample`,
  `Papers.«arxiv-2303.16558».erratum5_repaired`: range of $S$-roots of the reduced discriminant
  $\Delta = 0$ in the $q + a - c < 0$ regime.
* `Papers.«arxiv-2303.16558».erratum6_counterexample`,
  `Papers.«arxiv-2303.16558».erratum6_repaired`: row-stochasticity versus column-stochasticity of
  the mutation matrix $Q$ in Eq. (1) and mass conservation on the simplex.
* `Papers.«arxiv-2303.16558».erratum7a_counterexample`,
  `Papers.«arxiv-2303.16558».erratum7a_repaired`,
  `Papers.«arxiv-2303.16558».unrepairedRatioS₂`,
  `Papers.«arxiv-2303.16558».unrepairedRatioS₂_def`,
  `Papers.«arxiv-2303.16558».erratum7b_counterexample`,
  `Papers.«arxiv-2303.16558».erratum7b_repaired`: Section 4.1 Case `(C2)` ($\Delta > 0, c \ge 0$)
  and the comparison ratio between $-q T_0 / (1 - q)$ and $S_2(T_0, q)$.
* `Papers.«arxiv-2303.16558».erratum8a_counterexample`,
  `Papers.«arxiv-2303.16558».erratum8a_repaired`,
  `Papers.«arxiv-2303.16558».erratum8b_counterexample`,
  `Papers.«arxiv-2303.16558».erratum8b_repaired`: jump discontinuity at $q = 0$ on $[0, 1 / 2]$
  versus sharp $(0, 1 / 2]$ monotonicity, and the degenerate line $T + S - 1 = 0$ at $q = 0, 1/2$.

## Source correspondence

* Item 1: Section 2.3 (Theorem 2, line 175) and Section 4.3 (line 712) of `main3AMC.tex`.
* Item 2: Section 3.1 (lines 275, 290) and Section 3.3 (Case (C1), line 396) of `main3AMC.tex`.
* Item 3: Section 3.3 (Example 1, lines 471–483) of `main3AMC.tex`.
* Item 4: Section 4 (line 547), Section 4.1 (line 586), Section 2.3 (Theorem 2, lines 184–186),
  and Section 4.2 (Lemma 2, lines 610–624) of `main3AMC.tex`.
* Item 5: Section 4.1 (Case (C1), line 568) of `main3AMC.tex`.
* Item 6: Section 2.1 (Eq. (1), lines 90–97) of `main3AMC.tex`.
* Item 7: Section 4.1 (Case (C2), line 572, and ratio comparison, lines 594–600) of
  `main3AMC.tex`.
* Item 8: Section 2.3 (lines 160–165, 184–186), Section 3.1 (lines 224–228), Section 3.2 (Lemma 1,
  lines 320–330), and Section 4.2 (Lemma 2, lines 611–623) of `main3AMC.tex`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2303_16558

/-! ### Item 1: Sign of $S_0$ in $p_2$ when $S$ is random -/

/-- Unrepaired expression for $p_2$ when $S \sim \mathcal{N}(S_0, \eta^2)$, in which the
numerator inside `TauCeti.Real.erf` carries $+S_0$ rather than $-S_0$. -/
def unrepairedP2FormulaS (T₀ S₀ η q : ℝ) : ℝ :=
  1 / 2 - 1 / 2 * TauCeti.Real.erf (-((q * T₀ / (1 - q) - S₀) / (Real.sqrt 2 * η)))

/-- Unfolding lemma for `unrepairedP2FormulaS`. -/
theorem unrepairedP2FormulaS_def (T₀ S₀ η q : ℝ) :
    unrepairedP2FormulaS T₀ S₀ η q =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-((q * T₀ / (1 - q) - S₀) / (Real.sqrt 2 * η))) := by
  rfl

/-- Counterexample on the benchmark Stag Hunt Gaussian model ($T_0 = 1 / 2$, $S_0 = -1 / 2$,
$\eta = 1$, $q = 1 / 4$, satisfying `example2_sh_params : IsStagHunt (1 / 2) (-(1 / 2))`): the
true probability $p_2$ is strictly below $1 / 2$, whereas `unrepairedP2FormulaS` is strictly
above $1 / 2$. -/
theorem erratum1_counterexample :
    probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩)
      id (1 / 2) (1 / 4) 2 < 1 / 2 ∧
    1 / 2 < unrepairedP2FormulaS (1 / 2) (-(1 / 2)) 1 (1 / 4) ∧
    probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩)
      id (1 / 2) (1 / 4) 2 ≠ unrepairedP2FormulaS (1 / 2) (-(1 / 2)) 1 (1 / 4) := by
  have h1 :
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (1 / 2) (1 / 4) 2 < 1 / 2 :=
    (example2_sh_bounds (by norm_num) (by norm_num) ProbabilityTheory.HasLaw.id).1.2
  have h2 : 1 / 2 < unrepairedP2FormulaS (1 / 2) (-(1 / 2)) 1 (1 / 4) := by
    rw [unrepairedP2FormulaS_def, TauCeti.Real.erf_neg]
    have harg : 0 < ((1 / 4 : ℝ) * (1 / 2) / (1 - 1 / 4) - -(1 / 2)) / (Real.sqrt 2 * 1) := by
      positivity
    linarith [TauCeti.Real.erf_pos harg]
  exact ⟨h1, h2, ne_of_lt (h1.trans h2)⟩

/-- Repaired formula for $p_2$ when $S \sim \mathcal{N}(S_0, \eta^2)$ with $\eta > 0$ and
$0 < q < 1 / 2$. -/
theorem erratum1_repaired {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    probEqS P S T₀ q 2 = p2FormulaS T₀ S₀ η q :=
  probEqS_two hη hq0 hq1 hS

/-! ### Item 2: Direction of the threshold inequality between $(q - 1)S$ and $q$ -/

/-- Counterexample for discriminant solvability at $q = 1 / 4 \in (0, 1 / 2)$ and $S = 1 / 2$
(compatible with `example2_sd_params : IsSnowDrift (3 / 2) (1 / 2)` and
`example2_h_params : IsHarmony (1 / 2) (1 / 2)`): $(q - 1)S \le q$ holds, yet
$\Delta(T, S, q) \ne 0$ for every $T \in \mathbb{R}$. -/
theorem erratum2a_counterexample :
    (1 / 4 - 1) * (1 / 2) ≤ (1 / 4 : ℝ) ∧ ∀ T : ℝ, reducedDiscrim T (1 / 2) (1 / 4) ≠ 0 := by
  refine ⟨by norm_num, fun T => ?_⟩
  have hS : threshS₂ (1 / 4) < 1 / 2 := by rw [threshS₂_def]; norm_num
  exact (reducedDiscrim_pos_of_gt_threshS₂ (by norm_num) (by norm_num) hS T).ne'

/-- Repaired solvability characterization for $\Delta(T, S, q) = 0$ in $T$ when $0 < q < 1 / 2$:
a real root $T$ exists if and only if $q \le (q - 1)S$. -/
theorem erratum2a_repaired {S q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (∃ T : ℝ, reducedDiscrim T S q = 0) ↔ q ≤ (q - 1) * S := by
  have hq_sub : q - 1 < 0 := by linarith
  have hiff : S ≤ threshS₂ q ↔ q ≤ (q - 1) * S := by
    rw [threshS₂_def, le_div_iff_of_neg hq_sub, mul_comm]
  constructor
  · rintro ⟨T, hT⟩
    rw [← hiff]
    by_contra hlt
    push Not at hlt
    exact (reducedDiscrim_pos_of_gt_threshS₂ hq0 hq1 hlt T).ne' hT
  · intro hle
    have hS : S ≤ threshS₂ q := hiff.2 hle
    refine ⟨threshT₁ S q, ?_⟩
    rw [reducedDiscrim_eq_mul_sub_threshT (by linarith)
      (discrimT_nonneg_of_le_threshS₂ hq0 hq1 hS) (threshT₁ S q)]
    ring

/-- Counterexample for the single-branch $p_3$ regime on the benchmark Prisoner's Dilemma model
($T_0 = 3 / 2$, $S = -1 / 2$, $\sigma = 1$, $q = 1 / 4$, satisfying
`example2_pd_params : IsPrisonersDilemma (3 / 2) (-(1 / 2))`): $(q - 1)S > q$ holds, yet
$p_3 < \mathbb{P}(T < T_3)$. -/
theorem erratum2b_counterexample :
    (1 / 4 - 1) * (-(1 / 2)) > (1 / 4 : ℝ) ∧
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) (1 / 4) 3 <
        (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩).real
          {ω | id ω < threshT₃ (-(1 / 2)) (1 / 4)} ∧
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) (1 / 4) 3 ≠
        (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩).real
          {ω | id ω < threshT₃ (-(1 / 2)) (1 / 4)} := by
  have hS1 : -(1 / 2 : ℝ) ≤ threshS₁ (1 / 4) := by rw [threshS₁_def]; norm_num
  have h1 := probEqT_three_of_le_threshS₁ (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num)
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩))
    hS1
  have h2 := probReal_lt_of_hasLaw_gaussianReal (by norm_num : (0 : ℝ) < 1)
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩))
    (threshT₃ (-(1 / 2)) (1 / 4))
  have ht1 : threshT₁ (-(1 / 2)) (1 / 4) = 1 / 2 := by
    rw [threshT₁_def]
    have hrad :
        2 * (1 / 4 : ℝ) ^ 3 - (1 / 4) ^ 2 -
          (2 * (1 / 4) ^ 3 - 3 * (1 / 4) ^ 2 + 1 / 4) * (-(1 / 2)) = (1 / 8) ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  have ht3 : threshT₃ (-(1 / 2)) (1 / 4) = 3 / 2 := by rw [threshT₃_def]; norm_num
  rw [ht1] at h1
  rw [ht3] at h2 ⊢
  have harg : (1 / 2 - 3 / 2) / (1 * Real.sqrt 2) < (3 / 2 - 3 / 2) / (1 * Real.sqrt 2) :=
    div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hlt :
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) (1 / 4) 3 <
        (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩).real
          {ω | id ω < 3 / 2} := by
    linarith [TauCeti.Real.strictMono_erf harg]
  exact ⟨by norm_num, hlt, ne_of_lt hlt⟩

/-- Repaired single-branch characterization for $p_3$ when $0 < q < 1 / 2$: $(q - 1)S < q$ is
equivalent to $s_2(q) < S$, and implies $p_3 = \mathbb{P}(T < T_3)$. -/
theorem erratum2b_repaired {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {T : Ω → ℝ} {T₀ σ S q : ℝ} (hσ : 0 < σ) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hT : ProbabilityTheory.HasLaw T
      (ProbabilityTheory.gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    ((q - 1) * S < q ↔ threshS₂ q < S) ∧
      ((q - 1) * S < q → probEqT P T S q 3 = P.real {ω | T ω < threshT₃ S q}) := by
  have hiff : (q - 1) * S < q ↔ threshS₂ q < S := by
    rw [threshS₂_def, div_lt_iff_of_neg (by linarith), mul_comm]
  refine ⟨hiff, fun hS => ?_⟩
  rw [probEqT_three_of_gt_threshS₂ hσ hq0 hq1 hT (hiff.1 hS),
    probReal_lt_of_hasLaw_gaussianReal hσ hT (threshT₃ S q)]
  ring

/-! ### Item 3: Monotonicity of $p_3(q)$ at $S = -1 / 2$ -/

private lemma critQ₁_neg_half_lt_third : (2 - Real.sqrt 2) / 2 < 1 / 3 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

private lemma deriv_threshT₁_neg_half_neg {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    (1 - 9 * q) / (2 * (1 - q) ^ 3) -
      (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
        (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3) < 0 := by
  set D : ℝ := 3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q
  set s : ℝ := Real.sqrt D
  have hD_pos : 0 < D := by
    have hfac : D = 1 / 2 * q * (1 - 2 * q) * (1 - 3 * q) := by dsimp [D]; ring
    rw [hfac]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hq0) (by linarith)) (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  have h1q : 0 < 1 - q := by linarith
  have hid : ((1 - 9 * q) * s) ^ 2 - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) ^ 2 =
      1 / 2 * (1 - q) ^ 3 * (4 * q - 1) * (6 * q - 1) * (3 * q - 2) := by
    rw [mul_pow, hs_sq]; dsimp [D]; ring
  have hnum : (1 - 9 * q) * s < 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 := by
    rcases le_or_gt q (1 / 6) with hle | hgt
    · have hB : 0 < 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 := by
        have hB_eq : 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 =
            (1 - 6 * q) * (1 - q) + 2 * q ^ 2 + 6 * q ^ 3 := by ring
        have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq0
        have hq3 : 0 < q ^ 3 := pow_pos hq0 3
        nlinarith
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hA : (1 - 9 * (1 / 6 : ℝ)) * s < 0 := mul_neg_of_neg_of_pos (by norm_num) hs_pos
        linarith
      · have hdiff : ((1 - 9 * q) * s) ^ 2 < (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) ^ 2 := by
          rw [← sub_neg, hid]
          exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
            (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos h1q 3)) (by linarith))
            (by linarith)) (by linarith)
        nlinarith
    · have hA : (1 - 9 * q) * s < 0 := mul_neg_of_neg_of_pos (by linarith) hs_pos
      have hdiff : (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) ^ 2 < ((1 - 9 * q) * s) ^ 2 := by
        rw [← sub_pos, hid]
        exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pow_pos h1q 3)) (by linarith))
          (by linarith)) (by linarith)
      nlinarith
  have hden_pos : 0 < 2 * s * (1 - q) ^ 3 := by positivity
  have hquot : ((1 - 9 * q) * s - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1)) /
      (2 * s * (1 - q) ^ 3) < 0 := div_neg_of_neg_of_pos (sub_neg.2 hnum) hden_pos
  have heq : (1 - 9 * q) / (2 * (1 - q) ^ 3) -
      (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) / (2 * s * (1 - q) ^ 3) =
      ((1 - 9 * q) * s - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1)) / (2 * s * (1 - q) ^ 3) := by
    field_simp [hs_pos.ne', h1q.ne']
  rwa [heq]

private lemma deriv_threshT₁_neg_half_pos {q : ℝ} (hq0 : 1 / 4 < q) (hq1 : q < 1 / 3) :
    0 < (1 - 9 * q) / (2 * (1 - q) ^ 3) -
      (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
        (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3) := by
  set D : ℝ := 3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q
  set s : ℝ := Real.sqrt D
  have hq_pos : 0 < q := by linarith
  have hD_pos : 0 < D := by
    have hfac : D = 1 / 2 * q * (1 - 2 * q) * (1 - 3 * q) := by dsimp [D]; ring
    rw [hfac]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hq_pos) (by linarith)) (by linarith)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hD_pos
  have hs_sq : s ^ 2 = D := Real.sq_sqrt hD_pos.le
  have h1q : 0 < 1 - q := by linarith
  have hid : ((1 - 9 * q) * s) ^ 2 - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) ^ 2 =
      1 / 2 * (1 - q) ^ 3 * (4 * q - 1) * (6 * q - 1) * (3 * q - 2) := by
    rw [mul_pow, hs_sq]; dsimp [D]; ring
  have hB : 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 < 0 := by
    have hB_eq : 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 =
        (q - 1 / 4) * (6 * q ^ 2 + 19 / 2 * q - 37 / 8) - 5 / 32 := by ring
    have hquad_neg : 6 * q ^ 2 + 19 / 2 * q - 37 / 8 < 0 := by nlinarith
    nlinarith
  have hdiff : ((1 - 9 * q) * s) ^ 2 < (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) ^ 2 := by
    rw [← sub_neg, hid]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h1q 3))
      (by linarith)) (by linarith)) (by linarith)
  have hnum : 6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1 < (1 - 9 * q) * s := by nlinarith
  have hden_pos : 0 < 2 * s * (1 - q) ^ 3 := by positivity
  have hquot : 0 < ((1 - 9 * q) * s - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1)) /
      (2 * s * (1 - q) ^ 3) := div_pos (sub_pos.2 hnum) hden_pos
  have heq : (1 - 9 * q) / (2 * (1 - q) ^ 3) -
      (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) / (2 * s * (1 - q) ^ 3) =
      ((1 - 9 * q) * s - (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1)) / (2 * s * (1 - q) ^ 3) := by
    field_simp [hs_pos.ne', h1q.ne']
  rwa [heq]

/-- Counterexample on the left subinterval $(0, (2 - \sqrt{2}) / 2)$ for $S = -1 / 2$,
$T_0 = 3 / 2$, $\sigma = 1$
(satisfying `example2_pd_params : IsPrisonersDilemma (3 / 2) (-(1 / 2))`):
at $q_1 = 1 / 4$ and $q_2 = 7 / 25$, $p_3(q_1) < p_3(q_2)$ and $p_3'(q_2) > 0$. -/
theorem erratum3a_counterexample :
    1 / 4 ∈ Set.Ioo (0 : ℝ) ((2 - Real.sqrt 2) / 2) ∧
      7 / 25 ∈ Set.Ioo (0 : ℝ) ((2 - Real.sqrt 2) / 2) ∧
      (1 / 4 : ℝ) < 7 / 25 ∧
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) (1 / 4) 3 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
          id (-(1 / 2)) (7 / 25) 3 ∧
      0 < deriv (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) q' 3) (7 / 25) := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h1_4 : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) ((2 - Real.sqrt 2) / 2) := ⟨by norm_num, by nlinarith⟩
  have h7_25 : (7 / 25 : ℝ) ∈ Set.Ioo (0 : ℝ) ((2 - Real.sqrt 2) / 2) :=
    ⟨by norm_num, by nlinarith⟩
  have hcrit : (2 - Real.sqrt 2) / 2 < 1 / 2 := critQ₁_neg_half_lt_third.trans (by norm_num)
  have hneg_half : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have hp1 := example1_probEqT_three (by norm_num : (0 : ℝ) < 1) h1_4.1 (h1_4.2.trans hcrit)
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩))
  have hp2 := example1_probEqT_three (by norm_num : (0 : ℝ) < 1) h7_25.1 (h7_25.2.trans hcrit)
    (ProbabilityTheory.HasLaw.id (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩))
  rw [ite_eq_left h1_4.2.le] at hp1
  rw [ite_eq_left h7_25.2.le] at hp2
  have ht1_a : threshT₁ (-1 / 2) (1 / 4) = 1 / 2 := by
    rw [threshT₁_def]
    have hrad :
        2 * (1 / 4 : ℝ) ^ 3 - (1 / 4) ^ 2 -
          (2 * (1 / 4) ^ 3 - 3 * (1 / 4) ^ 2 + 1 / 4) * (-1 / 2) = (1 / 8) ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num
  have ht1_b : threshT₁ (-1 / 2) (7 / 25) = (289 - 10 * Real.sqrt 154) / 324 := by
    rw [threshT₁_def]
    have hrad :
        2 * (7 / 25 : ℝ) ^ 3 - (7 / 25) ^ 2 -
          (2 * (7 / 25) ^ 3 - 3 * (7 / 25) ^ 2 + 7 / 25) * (-1 / 2) = 154 / 125 ^ 2 := by
      norm_num
    rw [hrad, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have ht1_lt : threshT₁ (-1 / 2) (1 / 4) < threshT₁ (-1 / 2) (7 / 25) := by
    rw [ht1_a, ht1_b]
    have h154_sq : Real.sqrt 154 ^ 2 = 154 := Real.sq_sqrt (by norm_num)
    have h154_pos : 0 < Real.sqrt 154 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  have herf : TauCeti.Real.erf ((threshT₁ (-1 / 2) (1 / 4) - 3 / 2) / (1 * Real.sqrt 2)) <
      TauCeti.Real.erf ((threshT₁ (-1 / 2) (7 / 25) - 3 / 2) / (1 * Real.sqrt 2)) :=
    TauCeti.Real.strictMono_erf (div_lt_div_of_pos_right (by linarith) (by positivity))
  have hprob_lt :
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) (1 / 4) 3 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
          id (-(1 / 2)) (7 / 25) 3 := by
    rw [hneg_half]; linarith
  have hderiv :
      0 < deriv (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) q' 3) (7 / 25) := by
    have hd := (example1_hasDerivAt_probEqT_three_left (by norm_num : (0 : ℝ) < 1)
      h7_25.1 h7_25.2
      (ProbabilityTheory.HasLaw.id
        (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩))).deriv
    have hfun : (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) q' 3) =
        fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
          id (-1 / 2) q' 3 := by
      funext q'; rw [hneg_half]
    rw [hfun, hd]
    exact mul_pos (by positivity)
      (deriv_threshT₁_neg_half_pos (by norm_num) (h7_25.2.trans critQ₁_neg_half_lt_third))
  exact ⟨h1_4, h7_25, by norm_num, hprob_lt, hderiv⟩

/-- Repaired monotonicity of $p_3(q)$ at $S = -1 / 2$ on $(0, 1 / 4)$: for every
$T_0 \in \mathbb{R}$ and $\sigma > 0$, $p_3$ is strictly decreasing on $(0, 1 / 4)$. -/
theorem erratum3a_repaired_left {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {T : Ω → ℝ} {T₀ σ : ℝ} (hσ : 0 < σ)
    (hT : ProbabilityTheory.HasLaw T
      (ProbabilityTheory.gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    StrictAntiOn (fun q' ↦ probEqT P T (-1 / 2) q' 3) (Set.Ioo 0 (1 / 4)) := by
  have hint : interior (Set.Ioo (0 : ℝ) (1 / 4)) = Set.Ioo 0 (1 / 4) := interior_Ioo
  have h1_4_lt : (1 / 4 : ℝ) < (2 - Real.sqrt 2) / 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    nlinarith
  have hd : ∀ q ∈ Set.Ioo (0 : ℝ) (1 / 4),
      HasDerivAt (fun q' ↦ probEqT P T (-1 / 2) q' 3)
        (1 / (σ * Real.sqrt (2 * Real.pi)) *
          Real.exp (-((threshT₁ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
          ((1 - 9 * q) / (2 * (1 - q) ^ 3) -
            (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
              (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3))) q :=
    fun q hq => example1_hasDerivAt_probEqT_three_left hσ hq.1 (hq.2.trans h1_4_lt) hT
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 (1 / 4))
    (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hd q (hint ▸ hq)).hasDerivWithinAt)
    (fun q hq => by
      rw [hint] at hq
      exact mul_neg_of_pos_of_neg (by positivity) (deriv_threshT₁_neg_half_neg hq.1 hq.2))

/-- Repaired monotonicity of $p_3(q)$ at $S = -1 / 2$ on $(1 / 4, (2 - \sqrt{2}) / 2)$: for every
$T_0 \in \mathbb{R}$ and $\sigma > 0$, $p_3$ is strictly increasing on
$(1 / 4, (2 - \sqrt{2}) / 2)$. -/
theorem erratum3a_repaired_right {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {T : Ω → ℝ} {T₀ σ : ℝ} (hσ : 0 < σ)
    (hT : ProbabilityTheory.HasLaw T
      (ProbabilityTheory.gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    StrictMonoOn (fun q' ↦ probEqT P T (-1 / 2) q' 3)
      (Set.Ioo (1 / 4) ((2 - Real.sqrt 2) / 2)) := by
  have hint : interior (Set.Ioo (1 / 4 : ℝ) ((2 - Real.sqrt 2) / 2)) =
      Set.Ioo (1 / 4) ((2 - Real.sqrt 2) / 2) := interior_Ioo
  have hd : ∀ q ∈ Set.Ioo (1 / 4 : ℝ) ((2 - Real.sqrt 2) / 2),
      HasDerivAt (fun q' ↦ probEqT P T (-1 / 2) q' 3)
        (1 / (σ * Real.sqrt (2 * Real.pi)) *
          Real.exp (-((threshT₁ (-1 / 2) q - T₀) ^ 2 / (2 * σ ^ 2))) *
          ((1 - 9 * q) / (2 * (1 - q) ^ 3) -
            (6 * q ^ 3 + 8 * q ^ 2 - 7 * q + 1) /
              (2 * Real.sqrt (3 * q ^ 3 - 5 / 2 * q ^ 2 + 1 / 2 * q) * (1 - q) ^ 3))) q :=
    fun q hq => example1_hasDerivAt_probEqT_three_left hσ (by linarith [hq.1]) hq.2 hT
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo (1 / 4) ((2 - Real.sqrt 2) / 2))
    (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hd q (hint ▸ hq)).hasDerivWithinAt)
    (fun q hq => by
      rw [hint] at hq
      exact mul_pos (by positivity)
        (deriv_threshT₁_neg_half_pos hq.1 (hq.2.trans critQ₁_neg_half_lt_third)))

private lemma deriv_probEqT_three_eight_twentyfifths {σ : ℝ} (hσ : 0 < σ) :
    deriv (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨σ ^ 2, sq_nonneg σ⟩)
      id (-(1 / 2)) q' 3) (8 / 25) =
      1 / (σ * Real.sqrt (2 * Real.pi)) *
        (Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * σ ^ 2))) * (261625 / 58956) +
          Real.exp (-(((17 / 16 - 3 / 2 : ℝ) ^ 2) / (2 * σ ^ 2))) * (-625 / 128) +
          Real.exp (-(((1 - 3 / 2 : ℝ) ^ 2) / (2 * σ ^ 2))) * (614125 / 58956)) := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hqd : (8 / 25 : ℝ) ∈ Set.Ioo ((2 - Real.sqrt 2) / 2) (1 / 3) :=
    ⟨by nlinarith, by norm_num⟩
  have hneg_half : -(1 / 2 : ℝ) = -1 / 2 := by norm_num
  have hfun :
      (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨σ ^ 2, sq_nonneg σ⟩)
        id (-(1 / 2)) q' 3) =
        fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨σ ^ 2, sq_nonneg σ⟩)
          id (-1 / 2) q' 3 := by
    funext q'; rw [hneg_half]
  have hd := (example1_hasDerivAt_probEqT_three_mid hσ hqd.1 hqd.2
    (ProbabilityTheory.HasLaw.id
      (μ := ProbabilityTheory.gaussianReal (3 / 2) ⟨σ ^ 2, sq_nonneg σ⟩))).deriv
  have hrad : 3 * (8 / 25 : ℝ) ^ 3 - 5 / 2 * (8 / 25) ^ 2 + 1 / 2 * (8 / 25) =
      (6 / 125) ^ 2 := by
    norm_num
  have hrad' : 2 * (8 / 25 : ℝ) ^ 3 - (8 / 25) ^ 2 -
      (2 * (8 / 25) ^ 3 - 3 * (8 / 25) ^ 2 + 8 / 25) * (-1 / 2) = (6 / 125) ^ 2 := by
    norm_num
  have ht1 : threshT₁ (-1 / 2) (8 / 25) = 169 / 289 := by
    rw [threshT₁_def, hrad', Real.sqrt_sq (by norm_num)]; norm_num
  have ht2 : threshT₂ (-1 / 2) (8 / 25) = 1 := by
    rw [threshT₂_def, hrad', Real.sqrt_sq (by norm_num)]; norm_num
  have ht3 : threshT₃ (-1 / 2) (8 / 25) = 17 / 16 := by rw [threshT₃_def]; norm_num
  have hsqrt_rad : Real.sqrt (3 * (8 / 25 : ℝ) ^ 3 - 5 / 2 * (8 / 25) ^ 2 + 1 / 2 * (8 / 25)) =
      6 / 125 := by
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hd1 : (1 - 9 * (8 / 25 : ℝ)) / (2 * (1 - 8 / 25) ^ 3) -
      (6 * (8 / 25) ^ 3 + 8 * (8 / 25) ^ 2 - 7 * (8 / 25) + 1) /
        (2 * (6 / 125) * (1 - 8 / 25) ^ 3) = 261625 / 58956 := by
    norm_num
  have hd2 : (1 - 9 * (8 / 25 : ℝ)) / (2 * (1 - 8 / 25) ^ 3) +
      (6 * (8 / 25) ^ 3 + 8 * (8 / 25) ^ 2 - 7 * (8 / 25) + 1) /
        (2 * (6 / 125) * (1 - 8 / 25) ^ 3) = -(614125 / 58956) := by
    norm_num
  have hd3 : (-1 : ℝ) / (2 * (8 / 25) ^ 2) = -625 / 128 := by norm_num
  rw [hfun, hd, ht1, ht2, ht3, hsqrt_rad, hd1, hd2, hd3]
  ring

private lemma deriv_probEqT_three_eight_twentyfifths_tenth_neg :
    deriv (fun q' ↦ probEqT
      (ProbabilityTheory.gaussianReal (3 / 2) ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩)
      id (-(1 / 2)) q' 3) (8 / 25) < 0 := by
  rw [deriv_probEqT_three_eight_twentyfifths (by norm_num : (0 : ℝ) < 1 / 10)]
  have hexp1 : Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2))) ≤
      Real.exp (-25 / 2) :=
    Real.exp_le_exp.mpr (by norm_num)
  have hexp2 : -(((1 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2)) = -25 / 2 := by norm_num
  have hexp3 : -(((17 / 16 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2)) = -1225 / 128 := by norm_num
  have hquad := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 375 / 128)
  have hgt8 : (8 : ℝ) < Real.exp (375 / 128) := by linarith
  have hexp_split : Real.exp (-1225 / 128) = Real.exp (-25 / 2) * Real.exp (375 / 128) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hpos_exp : 0 < Real.exp (-25 / 2) := Real.exp_pos _
  have hbound : Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2))) *
        (261625 / 58956) +
      Real.exp (-(((17 / 16 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2))) * (-625 / 128) +
      Real.exp (-(((1 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2))) * (614125 / 58956) < 0 := by
    rw [hexp2, hexp3, hexp_split]
    have h1 : Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * (1 / 10) ^ 2))) *
        (261625 / 58956) ≤ Real.exp (-25 / 2) * (261625 / 58956) := by gcongr
    have h2 : Real.exp (-25 / 2) * Real.exp (375 / 128) * (-625 / 128) <
        Real.exp (-25 / 2) * 8 * (-625 / 128) := by
      nlinarith [mul_lt_mul_of_pos_left hgt8 hpos_exp]
    have h3 : Real.exp (-25 / 2) * (261625 / 58956) + Real.exp (-25 / 2) * 8 * (-625 / 128) +
        Real.exp (-25 / 2) * (614125 / 58956) =
        Real.exp (-25 / 2) * (-(5708875 / 235824)) := by ring
    nlinarith
  exact mul_neg_of_pos_of_neg (by positivity) hbound

/-- Counterexample on the middle subinterval $((2 - \sqrt{2}) / 2, 1 / 3)$ for $S = -1 / 2$,
$T_0 = 3 / 2$, $\sigma = 1 / 10$
(satisfying `example2_pd_params : IsPrisonersDilemma (3 / 2) (-(1 / 2))`):
at $q_c = 3 / 10 < 8 / 25 = q_d$, we have $p_3(q_d) < p_3(q_c)$ and $p_3'(8 / 25) < 0$. -/
theorem erratum3b_counterexample :
    3 / 10 ∈ Set.Ioo ((2 - Real.sqrt 2) / 2) (1 / 3) ∧
      8 / 25 ∈ Set.Ioo ((2 - Real.sqrt 2) / 2) (1 / 3) ∧
      (3 / 10 : ℝ) < 8 / 25 ∧
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩)
        id (-(1 / 2)) (8 / 25) 3 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩)
          id (-(1 / 2)) (3 / 10) 3 ∧
      deriv (fun q' ↦ probEqT
          (ProbabilityTheory.gaussianReal (3 / 2) ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩)
          id (-(1 / 2)) q' 3) (8 / 25) < 0 := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hqc : (3 / 10 : ℝ) ∈ Set.Ioo ((2 - Real.sqrt 2) / 2) (1 / 3) :=
    ⟨by nlinarith, by norm_num⟩
  have hqd : (8 / 25 : ℝ) ∈ Set.Ioo ((2 - Real.sqrt 2) / 2) (1 / 3) :=
    ⟨by nlinarith, by norm_num⟩
  let v : ℝ≥0 := ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩
  let P : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal (3 / 2) v
  have hv_val : (v : ℝ) = (1 / 10) ^ 2 := rfl
  have hv : v ≠ 0 := fun h => by
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [hv_val] at this
    norm_num at this
  have hS1_c : threshS₁ (3 / 10) < -(1 / 2) := by rw [threshS₁_def]; norm_num
  have hS2_c : -(1 / 2 : ℝ) < threshS₂ (3 / 10) := by rw [threshS₂_def]; norm_num
  have hset_c := setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂
    (by norm_num : (0 : ℝ) < 3 / 10) (by norm_num) hS1_c hS2_c
  have hT2_c : threshT₂ (-(1 / 2)) (3 / 10) < 1164 / 1000 := by
    rw [threshT₂_def]
    set D : ℝ := 2 * (3 / 10) ^ 3 - (3 / 10) ^ 2 -
      (2 * (3 / 10) ^ 3 - 3 * (3 / 10) ^ 2 + 3 / 10) * (-(1 / 2))
    have hD_eq : D = 3 / 500 := by norm_num [D]
    have hsqrt_lt : Real.sqrt D < 971 / 12500 := by
      rw [hD_eq, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 971 / 12500)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [show (1 - 3 / 10 : ℝ) ^ 2 = 49 / 100 by norm_num]
    linarith
  have hT3_c : threshT₃ (-(1 / 2)) (3 / 10) = 7 / 6 := by rw [threshT₃_def]; norm_num
  have hsub_c : Set.Ioo (1164 / 1000 : ℝ) (7 / 6) ⊆
      {ω : ℝ | equilibriumCount (socialDilemmaMatrix (id ω) (-(1 / 2)))
        (twoStrategyMutation (3 / 10)) = 3} := by
    intro ω hω
    change ω ∈ {T : ℝ | equilibriumCount (socialDilemmaMatrix T (-(1 / 2)))
      (twoStrategyMutation (3 / 10)) = 3}
    rw [hset_c]
    exact Or.inr ⟨hT2_c.trans hω.1, hT3_c ▸ hω.2⟩
  have hpdf_lb : ∀ x ∈ Set.Ioo (1164 / 1000 : ℝ) (7 / 6),
      ProbabilityTheory.gaussianPDFReal (3 / 2) v (1164 / 1000) ≤
        ProbabilityTheory.gaussianPDFReal (3 / 2) v x := by
    intro x hx
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hsq : (x - 3 / 2) ^ 2 ≤ (1164 / 1000 - 3 / 2) ^ 2 := by nlinarith [hx.1, hx.2]
    have hv_pos : (0 : ℝ) < v := by rw [hv_val]; norm_num
    gcongr
  have hint_lb : ProbabilityTheory.gaussianPDFReal (3 / 2) v (1164 / 1000) * (1 / 375) ≤
      P.real (Set.Ioo (1164 / 1000) (7 / 6)) := by
    have hlen : MeasureTheory.volume.real (Set.Ioo (1164 / 1000 : ℝ) (7 / 6)) = 1 / 375 := by
      rw [Real.volume_real_Ioo_of_le (by norm_num)]; norm_num
    calc ProbabilityTheory.gaussianPDFReal (3 / 2) v (1164 / 1000) * (1 / 375)
        = ProbabilityTheory.gaussianPDFReal (3 / 2) v (1164 / 1000) *
            MeasureTheory.volume.real (Set.Ioo (1164 / 1000) (7 / 6)) := by rw [hlen]
      _ ≤ ∫ x in Set.Ioo (1164 / 1000) (7 / 6), ProbabilityTheory.gaussianPDFReal (3 / 2) v x :=
          MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioo
            measure_Ioo_lt_top.ne hpdf_lb
            (ProbabilityTheory.integrable_gaussianPDFReal (3 / 2) v).integrableOn
      _ = P.real (Set.Ioo (1164 / 1000) (7 / 6)) := by
          rw [MeasureTheory.measureReal_def,
            ProbabilityTheory.gaussianReal_apply_eq_integral (3 / 2) hv,
            ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg measurableSet_Ioo
              fun x _ => ProbabilityTheory.gaussianPDFReal_nonneg (3 / 2) v x)]
  have hpdf_eval : ProbabilityTheory.gaussianPDFReal (3 / 2) v (1164 / 1000) * (1 / 375) =
      (2 / 75) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3528 / 625) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    rw [hv_val]
    have hsqrt_v :
        Real.sqrt (2 * Real.pi * (1 / 10 : ℝ) ^ 2) = Real.sqrt (2 * Real.pi) * (1 / 10) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hexp_eq : -(1164 / 1000 - 3 / 2) ^ 2 / (2 * (1 / 10 : ℝ) ^ 2) = -3528 / 625 := by
      norm_num
    rw [hsqrt_v, hexp_eq, mul_inv]
    ring
  have hlb_c : (2 / 75) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3528 / 625) ≤
      probEqT P id (-(1 / 2)) (3 / 10) 3 := by
    rw [probEqT_def, ← hpdf_eval]
    exact hint_lb.trans (MeasureTheory.measureReal_mono hsub_c)
  have hS1_d : threshS₁ (8 / 25) < -(1 / 2) := by rw [threshS₁_def]; norm_num
  have hS2_d : -(1 / 2 : ℝ) < threshS₂ (8 / 25) := by rw [threshS₂_def]; norm_num
  have hset_d := setOf_equilibriumCount_eq_three_of_between_threshS₁_threshS₂
    (by norm_num : (0 : ℝ) < 8 / 25) (by norm_num) hS1_d hS2_d
  have hT12_d := threshT₁_lt_threshT₂_of_lt_threshS₂ (by norm_num : (0 : ℝ) < 8 / 25)
    (by norm_num) hS2_d
  have hT23_d := threshT₂_le_threshT₃_of_le_threshS₂ (by norm_num : (0 : ℝ) < 8 / 25)
    (by norm_num) hS2_d.le
  have hT3_d : threshT₃ (-(1 / 2)) (8 / 25) = 17 / 16 := by rw [threshT₃_def]; norm_num
  have hsub_d :
      {ω : ℝ | equilibriumCount (socialDilemmaMatrix (id ω) (-(1 / 2)))
        (twoStrategyMutation (8 / 25)) = 3} ⊆ Set.Iic (17 / 16) := by
    intro ω hω
    change ω ∈ {T : ℝ | equilibriumCount (socialDilemmaMatrix T (-(1 / 2)))
      (twoStrategyMutation (8 / 25)) = 3} at hω
    rw [hset_d] at hω
    rw [Set.mem_Iic, ← hT3_d]
    rcases hω with h1 | ⟨_, h3⟩
    · exact (h1.trans (hT12_d.trans_le hT23_d)).le
    · exact h3.le
  have hcdf_eq : P.real (Set.Iic (17 / 16)) = ProbabilityTheory.gaussianQ (35 / 8) := by
    have hsqrt_v : Real.sqrt (v : ℝ) = 1 / 10 := by
      rw [hv_val, Real.sqrt_sq (by norm_num)]
    have harg : (17 / 16 - 3 / 2) / Real.sqrt (v : ℝ) = -(35 / 8) := by rw [hsqrt_v]; norm_num
    rw [← ProbabilityTheory.cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (3 / 2) hv (17 / 16), harg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      ← ProbabilityTheory.gaussianQ_eq_one_sub_cdf]
  have hub_d : probEqT P id (-(1 / 2)) (8 / 25) 3 <
      (8 / 35) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128) := by
    have hq := ProbabilityTheory.mul_gaussianQ_lt_gaussianPDFReal (35 / 8)
    rw [ProbabilityTheory.gaussianPDFReal_def] at hq
    dsimp only at hq
    have hexp_eq : -(35 / 8 - 0 : ℝ) ^ 2 / (2 * 1) = -1225 / 128 := by norm_num
    rw [NNReal.coe_one, mul_one, hexp_eq] at hq
    have hle : probEqT P id (-(1 / 2)) (8 / 25) 3 ≤ ProbabilityTheory.gaussianQ (35 / 8) := by
      rw [probEqT_def, ← hcdf_eq]
      exact MeasureTheory.measureReal_mono hsub_d
    linarith
  have hexp_cmp : (8 / 35) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128) <
      (2 / 75) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-3528 / 625) := by
    have hquad := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 314041 / 80000)
    have hgt : (60 / 7 : ℝ) < Real.exp (314041 / 80000) := by linarith
    have hexp_split : Real.exp (-3528 / 625) =
        Real.exp (-1225 / 128) * Real.exp (314041 / 80000) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have hpos_fac : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128) := by positivity
    rw [hexp_split]
    have hlin : (8 / 35 : ℝ) < (2 / 75) * Real.exp (314041 / 80000) := by linarith
    calc (8 / 35) * (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128)
        = (8 / 35) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128)) := by ring
      _ < ((2 / 75) * Real.exp (314041 / 80000)) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1225 / 128)) :=
          mul_lt_mul_of_pos_right hlin hpos_fac
      _ = (2 / 75) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-1225 / 128) * Real.exp (314041 / 80000)) := by ring
  exact ⟨hqc, hqd, by norm_num, hub_d.trans (hexp_cmp.trans_le hlb_c),
    deriv_probEqT_three_eight_twentyfifths_tenth_neg⟩

/-- At $S = -1 / 2$, $T_0 = 3 / 2$, and $q = 8 / 25 \in ((2 - \sqrt{2}) / 2, 1 / 3)$, the sign of
$p_3'(8 / 25)$ depends on the standard deviation $\sigma$: it is strictly positive at $\sigma = 1$,
whereas it is strictly negative at $\sigma = 1 / 10$. -/
theorem erratum3b_deriv_sign_varies :
    0 < deriv (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id (-(1 / 2)) q' 3) (8 / 25) ∧
      deriv (fun q' ↦ probEqT
          (ProbabilityTheory.gaussianReal (3 / 2) ⟨(1 / 10) ^ 2, sq_nonneg (1 / 10)⟩)
          id (-(1 / 2)) q' 3) (8 / 25) < 0 := by
  refine ⟨?_, deriv_probEqT_three_eight_twentyfifths_tenth_neg⟩
  rw [deriv_probEqT_three_eight_twentyfifths (by norm_num : (0 : ℝ) < 1)]
  have hexp1_pos : 0 < Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2))) *
      (261625 / 58956) := by positivity
  have hexp2_eq : -(((1 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2)) = -1 / 8 := by norm_num
  have hexp3_eq : -(((17 / 16 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2)) = -1225 / 12800 := by norm_num
  have hexp2_lb : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by
    have := Real.add_one_le_exp (-1 / 8 : ℝ)
    linarith
  have hexp3_ub : Real.exp (-1225 / 12800) ≤ 12800 / 14025 := by
    have hpos_exp : 0 < Real.exp (1225 / 12800) := Real.exp_pos _
    have hlb : (14025 / 12800 : ℝ) ≤ Real.exp (1225 / 12800) := by
      have := Real.add_one_le_exp (1225 / 12800 : ℝ)
      linarith
    rw [show (-1225 : ℝ) / 12800 = -(1225 / 12800) by ring, Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ hpos_exp).2 (by nlinarith)
  have hsum_pos : 0 <
      Real.exp (-(((169 / 289 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2))) * (261625 / 58956) +
        Real.exp (-(((17 / 16 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2))) * (-625 / 128) +
        Real.exp (-(((1 - 3 / 2 : ℝ) ^ 2) / (2 * 1 ^ 2))) * (614125 / 58956) := by
    rw [hexp2_eq, hexp3_eq]
    nlinarith
  exact mul_pos (by positivity) hsum_pos

/-! ### Item 4: Boundary $T_0 = 0$ in Harmony games and $T_0 < 1$ domain restriction -/

/-- Counterexample at the Harmony boundary $T_0 = 0$, $S_0 = 1 / 2$, $\eta = 1$:
`IsHarmony 0 (1 / 2)` holds, the $S$-discriminant $16 q^2 T_0 (1 - 2 q)$ vanishes, $p_2(q)$ is
constant in $q$ (with $p_2(1 / 4) = p_2(1 / 3)$, failing `StrictMonoOn`, and $p_2'(1 / 4) = 0$),
both endpoint bounds hold with equality, and Prisoner's Dilemma parameters such as
$(3 / 2, -1 / 2)$ violate $T_0 < 1$. -/
theorem erratum4_counterexample :
    IsHarmony 0 (1 / 2) ∧
      16 * (1 / 4 : ℝ) ^ 2 * 0 * (1 - 2 * (1 / 4)) = 0 ∧
      probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id 0 (1 / 4) 2 =
        probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
          id 0 (1 / 3) 2 ∧
      ¬ StrictMonoOn
        (fun q' ↦ probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
          id 0 q' 2)
        (Set.Ioo 0 (1 / 2)) ∧
      deriv (fun q' ↦ probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id 0 q' 2) (1 / 4) = 0 ∧
      probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id 0 (1 / 4) 2 =
        1 / 2 - 1 / 2 * TauCeti.Real.erf (-(1 / 2) / (Real.sqrt 2 * 1)) ∧
      probEqS (ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
        id 0 (1 / 4) 2 =
        1 / 2 - 1 / 2 * TauCeti.Real.erf ((-0 - 1 / 2) / (Real.sqrt 2 * 1)) ∧
      IsPrisonersDilemma (3 / 2) (-(1 / 2)) ∧ ¬ ((3 / 2 : ℝ) < 1) := by
  have hh : IsHarmony 0 (1 / 2) := by rw [isHarmony_iff]; norm_num
  let P := ProbabilityTheory.gaussianReal (1 / 2) ⟨1 ^ 2, sq_nonneg 1⟩
  have hLaw : ProbabilityTheory.HasLaw (id : ℝ → ℝ) P P := ProbabilityTheory.HasLaw.id
  have hp1 : probEqS P id 0 (1 / 4) 2 =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(1 / 2) / (Real.sqrt 2 * 1)) := by
    rw [probEqS_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) hLaw, p2FormulaS_def]
    congr 3; ring
  have hp2 : probEqS P id 0 (1 / 3) 2 =
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(1 / 2) / (Real.sqrt 2 * 1)) := by
    rw [probEqS_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) hLaw, p2FormulaS_def]
    congr 3; ring
  have heq := hp1.trans hp2.symm
  have hnot_sm : ¬ StrictMonoOn (fun q' ↦ probEqS P id 0 q' 2) (Set.Ioo 0 (1 / 2)) :=
    fun hsm => (hsm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 4 : ℝ) < 1 / 3)).ne heq
  have hderiv : deriv (fun q' ↦ probEqS P id 0 q' 2) (1 / 4) = 0 := by
    rw [(hasDerivAt_probEqS_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num)
      hLaw).deriv]
    ring
  have hp1_alt : probEqS P id 0 (1 / 4) 2 =
      1 / 2 - 1 / 2 * TauCeti.Real.erf ((-0 - 1 / 2) / (Real.sqrt 2 * 1)) := by
    rw [hp1]; congr 3; ring
  exact ⟨hh, by norm_num, heq, hnot_sm, hderiv, hp1, hp1_alt, example2_pd_params, by norm_num⟩

/-- Repaired monotonicity and endpoint bounds for $p_2(q)$: weak monotonicity and non-strict
bounds hold for all $0 \le T_0$ (covering all Harmony games via `isHarmony_T_nonneg`), while
strict monotonicity and strict bounds hold for all $0 < T_0$, without restricting $T_0 < 1$. -/
theorem erratum4_repaired {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hη : 0 < η) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hS : ProbabilityTheory.HasLaw S
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P) :
    (0 ≤ T₀ →
      MonotoneOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo 0 (1 / 2)) ∧
        (1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤ probEqS P S T₀ q 2 ∧
          probEqS P S T₀ q 2 ≤
            1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)))) ∧
    (0 < T₀ →
      StrictMonoOn (fun q' ↦ probEqS P S T₀ q' 2) (Set.Ioo 0 (1 / 2)) ∧
        (1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) < probEqS P S T₀ q 2 ∧
          probEqS P S T₀ q 2 <
            1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η)))) :=
  ⟨fun hT => ⟨monotoneOn_probEqS_two_of_nonneg hT hη hS,
      probEqS_two_bounds_of_nonneg hT hη hq0 hq1 hS⟩,
    fun hT => ⟨strictMonoOn_probEqS_two_of_pos hT hη hS,
      probEqS_two_bounds_of_pos hT hη hq0 hq1 hS⟩⟩

/-! ### Item 5: Range of $S$-roots of $\Delta = 0$ in the $q + a - c < 0$ regime -/

/-- Counterexample at $T_0 = 1 / 2 \in (0, 1)$ and $q = 1 / 4 \in (0, 1 / 2)$: the lower root
$S_1(1 / 2, 1 / 4) = -17 / 2$ satisfies $\Delta = 0$ and $X(T_0 - 1, S) < 0$, yet lies strictly
below $(-1 - (T_0 - 1)q) / (1 - q) = -7 / 6$. -/
theorem erratum5_counterexample :
    reducedDiscrim (1 / 2) (threshS₁_of_T (1 / 2) (1 / 4)) (1 / 4) = 0 ∧
      auxX (1 / 2) (threshS₁_of_T (1 / 2) (1 / 4)) (1 / 4) < 0 ∧
      threshS₁_of_T (1 / 2) (1 / 4) < (-1 - (1 / 2 - 1) * (1 / 4)) / (1 - 1 / 4) := by
  have hΔ : reducedDiscrim (1 / 2) (threshS₁_of_T (1 / 2) (1 / 4)) (1 / 4) = 0 := by
    rw [reducedDiscrim_eq_mul_sub_threshS (by norm_num) (by norm_num) (by norm_num)]; ring
  have hS1 : threshS₁_of_T (1 / 2) (1 / 4) = -(17 / 2) := by
    rw [threshS₁_of_T_def]
    have hsqrt : Real.sqrt (1 / 2 - 2 * (1 / 4) * (1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) - 2 * (1 / 4) * (1 / 2) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; norm_num
  exact ⟨hΔ, by rw [hS1, auxX_def]; norm_num, by rw [hS1]; norm_num⟩

/-- Repaired upper bound on $S$-roots of $\Delta(T_0, S, q) = 0$ for $T_0 \ge 0$ and
$0 < q < 1 / 2$: any root satisfies $S \le -q T_0 / (1 - q)$, with strict inequality
$S < -q T_0 / (1 - q)$ whenever $X(T_0 - 1, S) < 0$ or $T_0 < 1$. -/
theorem erratum5_repaired {T₀ S q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q) (hq1 : q < 1 / 2)
    (hΔ : reducedDiscrim T₀ S q = 0) :
    S ≤ -q * T₀ / (1 - q) ∧
      (auxX T₀ S q < 0 → S < -q * T₀ / (1 - q)) ∧
      (T₀ < 1 → S < -q * T₀ / (1 - q)) := by
  have hfac := reducedDiscrim_eq_mul_sub_threshS hT hq0 hq1 S
  rw [hΔ] at hfac
  have hroots : S = threshS₁_of_T T₀ q ∨ S = threshS₂_of_T T₀ q := by
    rcases mul_eq_zero.1 hfac.symm with h1 | h2
    · exact Or.inl (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hq0.ne')))
    · exact Or.inr (sub_eq_zero.1 h2)
  have h12 := threshS₁_of_T_le_threshS₂_of_T hT hq0 hq1
  have h2_le := threshS₂_of_T_le_neg_q_mul_div hT hq0 hq1
  have hle : S ≤ -q * T₀ / (1 - q) := by
    rcases hroots with rfl | rfl
    · exact h12.trans h2_le
    · exact h2_le
  refine ⟨hle, fun hX => ?_, fun hT1 => ?_⟩
  · have hxy := reducedDiscrim_eq_auxXY T₀ S q
    rw [hΔ, auxY_def] at hxy
    have hX2 : 0 < auxX T₀ S q ^ 2 := sq_pos_of_neg hX
    have h1q : 0 < 1 - q := by linarith
    have hlin : (1 - q) * S < -q * T₀ := by nlinarith
    exact (lt_div_iff₀ h1q).2 (by linarith)
  · have h12q : 0 < 1 - 2 * q := by linarith
    have hgt1 : 1 < (1 - q) ^ 2 / (1 - 2 * q) := by
      rw [lt_div_iff₀ h12q]
      nlinarith [sq_pos_of_pos hq0]
    have h2_lt := threshS₂_of_T_lt_neg_q_mul_div hT hq0 hq1 (by linarith)
    rcases hroots with rfl | rfl
    · exact h12.trans_lt h2_lt
    · exact h2_lt

/-! ### Item 6: Row-stochasticity versus column-stochasticity of mutation matrix $Q$ -/

/-- Counterexample for column- vs. row-stochasticity in Eq. (1) (`main3AMC.tex:90–97`):
a nonnegative column-stochastic matrix $Q$ need not preserve total simplex mass under
`replicatorMutatorField`. -/
theorem erratum6_counterexample :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 2], ![0, 0]]
    let x := simplexOfUnit ⟨1 / 2, by norm_num, by norm_num⟩
    (∀ j i, 0 ≤ Q j i) ∧ (∀ i, ∑ j, Q j i = 1) ∧
      ∑ i, replicatorMutatorField (matrixFitness A) Q x i ≠ 0 := by
  intro Q A x
  refine ⟨fun j i => ?_, fun i => ?_, ?_⟩
  · fin_cases j <;> fin_cases i <;> simp [Q]
  · fin_cases i <;> simp [Q, Fin.sum_univ_two]
  · rw [Fin.sum_univ_two, replicatorMutatorField_def, replicatorMutatorField_def, meanFitness_def]
    simp only [Fin.sum_univ_two]
    rw [matrixFitness_apply, matrixFitness_apply]
    simp only [Fin.sum_univ_two]
    dsimp [Q, A, x]
    simp only [simplexOfUnit_weights_zero, simplexOfUnit_weights_one]
    norm_num

/-- Repaired mass-conservation characterization (`main3AMC.tex:90–97`, Eq. (1)): for `1 ≤ n`, a
nonnegative mutation matrix $Q$ preserves total simplex mass for every fitness map $f$ and
simplex state $x$ if and only if $Q$ is row-stochastic (`IsStochasticMutation Q`). -/
theorem erratum6_repaired {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    1 ≤ n →
      (IsStochasticMutation Q ↔
        (∀ j i, 0 ≤ Q j i) ∧
          ∀ (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Convexity.StdSimplex ℝ (Fin n)),
            ∑ i, replicatorMutatorField f Q x i = 0) := by
  intro _
  rw [isStochasticMutation_iff]
  constructor
  · rintro ⟨hnn, hrow⟩
    exact ⟨hnn, fun f x => sum_replicatorMutatorField_eq_zero f Q x hrow⟩
  · rintro ⟨hnn, hsum⟩
    refine ⟨hnn, fun j => ?_⟩
    classical
    let x : Convexity.StdSimplex ℝ (Fin n) := Convexity.StdSimplex.single j
    let f : (Fin n → ℝ) → (Fin n → ℝ) := fun _ k => if k = j then 1 else 0
    have h0 := hsum f x
    have hxw : ∀ k : Fin n, x.weights k = if k = j then 1 else 0 := by
      intro k
      simp [x, Convexity.StdSimplex.single, Finsupp.single_apply, eq_comm]
    have hmean : meanFitness f x.weights = 1 := by
      rw [meanFitness_def]
      simp [hxw, f]
    have hsum_eq : ∑ i : Fin n, replicatorMutatorField f Q x i = (∑ i : Fin n, Q j i) - 1 := by
      simp only [replicatorMutatorField_def, hmean, mul_one, Finset.sum_sub_distrib]
      have h1 : (∑ i : Fin n, ∑ k : Fin n, x.weights k * f x.weights k * Q k i) =
          ∑ i : Fin n, Q j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hxw, f]
      have h2 : ∑ i : Fin n, x.weights i = 1 := x.total_of_fintype
      rw [h1, h2]
    linarith

/-! ### Item 7: Section 4.1 Case `(C2)` and the $-q T_0 / (1 - q)$ vs. $S_2$ comparison -/

/-- Counterexample to Section 4.1 Case `(C2)` (`main3AMC.tex:572`): at $T_0 = 2$, $S = -2 / 3$,
$q = 1 / 4$ (a genuine Prisoner's Dilemma), $\Delta > 0$ and $c \ge 0$ (equivalently
$Y \ge -1 / 4$) both hold, yet the game has only $1$ equilibrium ($c = 0$ and
$-q - a + c < 0$). -/
theorem erratum7a_counterexample :
    IsPrisonersDilemma 2 (-(2 / 3)) ∧
      0 < reducedDiscrim 2 (-(2 / 3)) (1 / 4) ∧
      0 ≤ coeffC 2 (-(2 / 3)) (1 / 4) ∧
      -(1 / 4) ≤ auxY 2 (-(2 / 3)) (1 / 4) ∧
      equilibriumCount (socialDilemmaMatrix 2 (-(2 / 3))) (twoStrategyMutation (1 / 4)) = 1 ∧
      equilibriumCount (socialDilemmaMatrix 2 (-(2 / 3))) (twoStrategyMutation (1 / 4)) ≠ 2 := by
  have h1 :
      equilibriumCount (socialDilemmaMatrix 2 (-(2 / 3))) (twoStrategyMutation (1 / 4)) = 1 := by
    have hq0 : (0 : ℝ) < 1 / 4 := by norm_num
    rw [equilibriumCount_eq_one_iff hq0, ne_eq, ne_eq,
      equilibriumCount_eq_two_iff (T := 2) (S := -(2 / 3)) hq0,
      equilibriumCount_eq_three_iff (T := 2) (S := -(2 / 3)) hq0]
    simp only [reducedDiscrim_def, coeffA_def, coeffC_def]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨-, h, -⟩) <;> norm_num at h
    · rintro ⟨-, -, h⟩; norm_num at h
  refine ⟨by rw [isPrisonersDilemma_iff]; norm_num, ?_, ?_, ?_, h1, by omega⟩
  · rw [reducedDiscrim_def, coeffA_def, coeffC_def]; norm_num
  · rw [coeffC_def]; norm_num
  · rw [auxY_def]; norm_num

/-- Sharp repaired characterization of Section 4.1 Case `(C2)` (`main3AMC.tex:572`): for $q > 0$,
$\Delta > 0 \land c \ge 0 \land N_{\mathrm{eq}} = 2$ holds iff $c > 0$ or
$(c = 0 \land -q - a + c > 0)$; moreover, for $0 < q < 1 / 2$ and Gaussian $S$, the event
$\{\Delta > 0 \land c \ge 0\}$ still has measure equal to $p_2$. -/
theorem erratum7a_repaired {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {S : Ω → ℝ} {T₀ S₀ η q : ℝ} (hq0 : 0 < q) :
    (∀ s : ℝ,
      (0 < reducedDiscrim T₀ s q ∧ 0 ≤ coeffC T₀ s q ∧
          equilibriumCount (socialDilemmaMatrix T₀ s) (twoStrategyMutation q) = 2) ↔
        (0 < coeffC T₀ s q ∨
          (coeffC T₀ s q = 0 ∧ 0 < -q - coeffA T₀ s + coeffC T₀ s q))) ∧
    (q < 1 / 2 → 0 < η →
      ProbabilityTheory.HasLaw S
        (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P →
      P.real {ω | 0 < reducedDiscrim T₀ (S ω) q ∧ 0 ≤ coeffC T₀ (S ω) q} =
        probEqS P S T₀ q 2) := by
  refine ⟨fun s => ?_, fun hq1 hη hS => ?_⟩
  · constructor
    · rintro ⟨hΔ, -, heq⟩
      rcases (equilibriumCount_eq_two_iff hq0).1 heq with hC | ⟨hC0, hB⟩ | ⟨hΔ0, -⟩
      · exact Or.inl hC
      · exact Or.inr ⟨hC0, hB⟩
      · linarith
    · intro h
      have hC_nn : 0 ≤ coeffC T₀ s q := by
        rcases h with hC | ⟨hC0, _⟩
        · exact hC.le
        · exact hC0.ge
      have hΔ : 0 < reducedDiscrim T₀ s q := by
        rw [reducedDiscrim_def]
        rcases h with hC | ⟨hC0, hB⟩
        · have h4qC : 0 < 4 * q * coeffC T₀ s q := mul_pos (by linarith) hC
          nlinarith [sq_nonneg (-q - coeffA T₀ s + coeffC T₀ s q)]
        · rw [hC0] at hB
          rw [hC0, mul_zero, add_zero]
          exact sq_pos_of_pos hB
      have heq : equilibriumCount (socialDilemmaMatrix T₀ s) (twoStrategyMutation q) = 2 := by
        rw [equilibriumCount_eq_two_iff hq0]
        rcases h with hC | ⟨hC0, hB⟩
        · exact Or.inl hC
        · exact Or.inr (Or.inl ⟨hC0, hB⟩)
      exact ⟨hΔ, hC_nn, heq⟩
  · let E : Set ℝ := {s : ℝ | 0 < reducedDiscrim T₀ s q ∧ 0 ≤ coeffC T₀ s q}
    have hcontΔ : Continuous fun s : ℝ => reducedDiscrim T₀ s q := by
      rw [show (fun s : ℝ => reducedDiscrim T₀ s q) =
          fun s : ℝ => q ^ 2 * s ^ 2 + 2 * q * (1 - q) * (T₀ + 1) * s +
            (4 * q ^ 2 * T₀ + (1 - q) ^ 2 * (T₀ - 1) ^ 2) from
        funext fun s => reducedDiscrim_eq_quadratic_S T₀ s q]
      fun_prop
    have hcontC : Continuous fun s : ℝ => coeffC T₀ s q := by
      rw [show (fun s : ℝ => coeffC T₀ s q) = fun s : ℝ => s + q * (T₀ - s) from
        funext fun s => coeffC_def T₀ s q]
      fun_prop
    have hE_meas : MeasurableSet E :=
      (measurableSet_lt measurable_const hcontΔ.measurable).inter
        (measurableSet_le measurable_const hcontC.measurable)
    have h1q : 0 < 1 - q := by linarith
    have hfin : (symmDiff E (Set.Ioi (-q * T₀ / (1 - q)))).Finite := by
      refine (Set.finite_singleton (-q * T₀ / (1 - q))).subset fun s hs => ?_
      rw [Set.mem_symmDiff] at hs
      simp only [E, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_singleton_iff] at hs ⊢
      have hC_pos : 0 < coeffC T₀ s q ↔ -q * T₀ / (1 - q) < s := by
        rw [coeffC_def, show s + q * (T₀ - s) = (1 - q) * s + q * T₀ by ring, div_lt_iff₀ h1q]
        constructor <;> intro h <;> linarith
      have hC_eq : coeffC T₀ s q = 0 ↔ s = -q * T₀ / (1 - q) := by
        rw [coeffC_def, show s + q * (T₀ - s) = (1 - q) * s + q * T₀ by ring,
          eq_div_iff h1q.ne']
        constructor <;> intro h <;> linarith
      rcases hs with ⟨⟨_, hC_nn⟩, hnot⟩ | ⟨hgt, hnot⟩
      · have hnot_pos : ¬ (0 < coeffC T₀ s q) := fun h => hnot (hC_pos.1 h)
        exact hC_eq.1 (le_antisymm (not_lt.1 hnot_pos) hC_nn)
      · exfalso
        have hC : 0 < coeffC T₀ s q := hC_pos.2 hgt
        have hΔ : 0 < reducedDiscrim T₀ s q := by
          rw [reducedDiscrim_def]
          have h4qC : 0 < 4 * q * coeffC T₀ s q := mul_pos (by linarith) hC
          nlinarith [sq_nonneg (-q - coeffA T₀ s + coeffC T₀ s q)]
        exact hnot ⟨hΔ, hC.le⟩
    change P.real {ω | S ω ∈ E} = _
    rw [probReal_congr_set_of_hasLaw_gaussianReal hη hS hE_meas measurableSet_Ioi hfin,
      probEqS_two hη hq0 hq1 hS, p2FormulaS_def]
    change P.real {ω | -q * T₀ / (1 - q) < S ω} = _
    rw [probReal_gt_of_hasLaw_gaussianReal hη hS (-q * T₀ / (1 - q)), mul_comm η (Real.sqrt 2)]

/-- Unrepaired ratio formula from Section 4.1 (`main3AMC.tex:596`) comparing $-q T_0 / (1 - q)$
with $S_2(T_0, q)$, in which $(1 - q)$ was omitted from the radical term and the sign of the
radical term was inverted. -/
def unrepairedRatioS₂ (T₀ q : ℝ) : ℝ :=
  q ^ 2 * T₀ /
    (q ^ 2 * T₀ + (q - 1) ^ 2 + (1 - 2 * q) * T₀ + 2 * Real.sqrt (T₀ - 2 * q * T₀))

/-- Unfolding lemma for `unrepairedRatioS₂`. -/
theorem unrepairedRatioS₂_def (T₀ q : ℝ) :
    unrepairedRatioS₂ T₀ q =
      q ^ 2 * T₀ /
        (q ^ 2 * T₀ + (q - 1) ^ 2 + (1 - 2 * q) * T₀ + 2 * Real.sqrt (T₀ - 2 * q * T₀)) := by
  rfl

/-- Counterexample for Section 4.1 (`main3AMC.tex:594–600`): at $T_0 = 9 / 8$, $q = 1 / 4$
(compatible with `IsPrisonersDilemma (9 / 8) (-(1 / 2))` and `IsSnowDrift (9 / 8) (1 / 2)`),
$-q T_0 / (1 - q) = S_2(T_0, q) = -3 / 8$, so the true ratio is $1$ rather than
`unrepairedRatioS₂ (9 / 8) (1 / 4) = 3 / 115 < 1`, and neither strict inequality holds; at the
Harmony boundary $T_0 = 0$, $-q T_0 / (1 - q) = 0$ is not negative. -/
theorem erratum7b_counterexample :
    IsPrisonersDilemma (9 / 8) (-(1 / 2)) ∧
      IsSnowDrift (9 / 8) (1 / 2) ∧
      (-(1 / 4 : ℝ) * (9 / 8) / (1 - 1 / 4) < 0 ∧ threshS₂_of_T (9 / 8) (1 / 4) < 0) ∧
      (-(1 / 4 : ℝ) * (9 / 8) / (1 - 1 / 4)) / threshS₂_of_T (9 / 8) (1 / 4) ≠
        unrepairedRatioS₂ (9 / 8) (1 / 4) ∧
      ¬ ((-(1 / 4 : ℝ) * (9 / 8) / (1 - 1 / 4)) / threshS₂_of_T (9 / 8) (1 / 4) < 1) ∧
      ¬ (threshS₂_of_T (9 / 8) (1 / 4) < -(1 / 4 : ℝ) * (9 / 8) / (1 - 1 / 4)) ∧
      IsHarmony 0 (1 / 2) ∧
      ¬ (-(1 / 4 : ℝ) * 0 / (1 - 1 / 4) < 0) := by
  have hsqrt : Real.sqrt (9 / 8 - 2 * (1 / 4) * (9 / 8) : ℝ) = 3 / 4 := by
    rw [show (9 / 8 : ℝ) - 2 * (1 / 4) * (9 / 8) = (3 / 4) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : threshS₂_of_T (9 / 8) (1 / 4) = -(3 / 8) := by
    rw [threshS₂_of_T_def, hsqrt]; norm_num
  have hqT : -(1 / 4 : ℝ) * (9 / 8) / (1 - 1 / 4) = -(3 / 8) := by norm_num
  have hunrep : unrepairedRatioS₂ (9 / 8) (1 / 4) = 3 / 115 := by
    rw [unrepairedRatioS₂_def, hsqrt]; norm_num
  refine ⟨by rw [isPrisonersDilemma_iff]; norm_num, by rw [isSnowDrift_iff]; norm_num,
    ⟨by norm_num, by rw [hs2]; norm_num⟩, ?_, ?_, ?_,
    by rw [isHarmony_iff]; norm_num, by norm_num⟩
  · rw [hs2, hqT, hunrep]; norm_num
  · rw [hs2, hqT]; norm_num
  · rw [hs2, hqT]; norm_num

/-- Sharp repaired ratio identity and comparison (`main3AMC.tex:594–600`) for $T_0 \ge 0$ and
$0 < q < 1 / 2$. -/
theorem erratum7b_repaired {T₀ q : ℝ} (hT : 0 ≤ T₀) (hq0 : 0 < q) (hq1 : q < 1 / 2) :
    (0 < T₀ →
      (-q * T₀ / (1 - q)) / threshS₂_of_T T₀ q =
        q ^ 2 * T₀ /
          (q ^ 2 * T₀ + (q - 1) ^ 2 + (1 - 2 * q) * T₀ -
            2 * (1 - q) * Real.sqrt (T₀ - 2 * q * T₀))) ∧
      threshS₂_of_T T₀ q ≤ -q * T₀ / (1 - q) ∧
      (threshS₂_of_T T₀ q < -q * T₀ / (1 - q) ↔ T₀ ≠ (1 - q) ^ 2 / (1 - 2 * q)) ∧
      (0 < T₀ → T₀ ≠ (1 - q) ^ 2 / (1 - 2 * q) →
        (-q * T₀ / (1 - q)) / threshS₂_of_T T₀ q < 1) := by
  have hle := threshS₂_of_T_le_neg_q_mul_div hT hq0 hq1
  have heq_iff := threshS₂_of_T_eq_neg_q_mul_div_iff hT hq0 hq1
  have hlt_iff : threshS₂_of_T T₀ q < -q * T₀ / (1 - q) ↔ T₀ ≠ (1 - q) ^ 2 / (1 - 2 * q) := by
    constructor
    · intro hlt heq
      exact hlt.ne (heq_iff.2 heq)
    · exact threshS₂_of_T_lt_neg_q_mul_div hT hq0 hq1
  refine ⟨fun hTpos => ?_, hle, hlt_iff, fun hTpos hTne => ?_⟩
  · have h1q : 0 < 1 - q := by linarith
    have hqT_neg : -q * T₀ / (1 - q) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hq0) hTpos) h1q
    have hs2_neg : threshS₂_of_T T₀ q < 0 := hle.trans_lt hqT_neg
    rw [threshS₂_of_T_def] at hs2_neg ⊢
    set s := Real.sqrt (T₀ - 2 * q * T₀)
    have hnum_neg : (q - 1) * (T₀ + 1) + 2 * s < 0 := by
      by_contra hge
      push Not at hge
      exact absurd (div_nonneg hge hq0.le) (not_le.2 hs2_neg)
    have hden_eq :
        q ^ 2 * T₀ + (q - 1) ^ 2 + (1 - 2 * q) * T₀ - 2 * (1 - q) * s =
          -((1 - q) * ((q - 1) * (T₀ + 1) + 2 * s)) := by ring
    change (-q * T₀ / (1 - q)) / (((q - 1) * (T₀ + 1) + 2 * s) / q) =
      q ^ 2 * T₀ / (q ^ 2 * T₀ + (q - 1) ^ 2 + (1 - 2 * q) * T₀ - 2 * (1 - q) * s)
    rw [hden_eq]
    field_simp [hq0.ne', h1q.ne', hnum_neg.ne]
  · have h1q : 0 < 1 - q := by linarith
    have hqT_neg : -q * T₀ / (1 - q) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.2 hq0) hTpos) h1q
    have hs2_neg : threshS₂_of_T T₀ q < 0 := hle.trans_lt hqT_neg
    rw [div_lt_iff_of_neg hs2_neg, one_mul]
    exact hlt_iff.2 hTne

/-! ### Item 8: Jump discontinuity at $q = 0$ and the degenerate line $T + S - 1 = 0$ -/

/-- Counterexample for the $q = 0$ jump discontinuity on $[0, 1 / 2]$ (`main3AMC.tex:160–165,
184–186, 320–330, 611–623`): global monotonicity on $[0, 1 / 2]$ fails for $p_2(q)$ in both
the random-$T$ and random-$S$ settings when $T_0 > 1$. -/
theorem erratum8a_counterexample :
    probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) 0 2 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) (1 / 4) 2 ∧
      ¬ AntitoneOn
        (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) q' 2)
        (Set.Icc 0 (1 / 2)) ∧
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) (1 / 4) 2 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) 0 2 ∧
      ¬ MonotoneOn
        (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) q' 2)
        (Set.Icc 0 (1 / 2)) ∧
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) 0 2 ≠
        1 / 2 - 1 / 2 * TauCeti.Real.erf (-(-(1 / 2)) / (Real.sqrt 2 * 1)) ∧
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) (1 / 4) 2 <
        probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) 0 2 ∧
      ¬ MonotoneOn
        (fun q' ↦ probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) q' 2)
        (Set.Icc 0 (1 / 2)) := by
  have h1eq : (1 : ℝ≥0) = ⟨1 ^ 2, sq_nonneg 1⟩ := by apply Subtype.ext; norm_num
  have hLawT : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      (ProbabilityTheory.gaussianReal (3 / 2) ⟨1 ^ 2, sq_nonneg 1⟩)
      (ProbabilityTheory.gaussianReal (3 / 2) 1) := by
    rw [← h1eq]; exact ProbabilityTheory.HasLaw.id
  have hLawS : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
      (ProbabilityTheory.gaussianReal (-(1 / 2)) ⟨1 ^ 2, sq_nonneg 1⟩)
      (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) := by
    rw [← h1eq]; exact ProbabilityTheory.HasLaw.id
  have hT_sd_0 :
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) 0 2 < 1 / 2 := by
    rw [probEqT_two_zero (by norm_num : (0 : ℝ) < 1) hLawT, p2FormulaT_def]
    simp only [le_rfl, ↓reduceIte, show (0 : ℝ) < 1 / 2 by norm_num]
    have harg : (1 - 3 / 2 : ℝ) / (1 * Real.sqrt 2) = -((1 / 2) / Real.sqrt 2) := by ring
    rw [harg, TauCeti.Real.erf_neg]
    have hpos : 0 < (1 / 2 : ℝ) / Real.sqrt 2 := by positivity
    linarith [TauCeti.Real.erf_pos hpos]
  have hT_sd_q :
      1 / 2 < probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) (1 / 4) 2 := by
    rw [probEqT_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) hLawT,
      p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num), threshT₃_def]
    have harg :
        ((1 / 4 - 1) * (1 / 2) / (1 / 4) - 3 / 2 : ℝ) / (1 * Real.sqrt 2) =
          -(3 / Real.sqrt 2) := by
      ring
    rw [harg, TauCeti.Real.erf_neg]
    have hpos : 0 < 3 / Real.sqrt 2 := by positivity
    linarith [TauCeti.Real.erf_pos hpos]
  have hT_sd_lt := hT_sd_0.trans hT_sd_q
  have hnot_anti : ¬ AntitoneOn
      (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (1 / 2) q' 2)
      (Set.Icc 0 (1 / 2)) := by
    intro hanti
    have hle := hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤
      1 / 4)
    linarith
  have hT_pd_q :
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) (1 / 4) 2 = 1 / 2 := by
    rw [probEqT_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) hLawT,
      p2FormulaT_def, ite_eq_right_iff.mpr (by norm_num), threshT₃_def]
    have harg :
        ((1 / 4 - 1) * -(1 / 2) / (1 / 4) - 3 / 2 : ℝ) / (1 * Real.sqrt 2) = 0 := by
      ring
    rw [harg, TauCeti.Real.erf_zero]
    ring
  have hT_pd_0 :
      1 / 2 < probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) 0 2 := by
    rw [probEqT_two_zero (by norm_num : (0 : ℝ) < 1) hLawT, p2FormulaT_def]
    simp only [le_rfl, ↓reduceIte, show ¬ (0 : ℝ) < -(1 / 2) by norm_num,
      show (-(1 / 2) : ℝ) < 0 by norm_num]
    have harg : (1 - 3 / 2 : ℝ) / (1 * Real.sqrt 2) = -((1 / 2) / Real.sqrt 2) := by ring
    rw [harg, TauCeti.Real.erf_neg]
    have hpos : 0 < (1 / 2 : ℝ) / Real.sqrt 2 := by positivity
    linarith [TauCeti.Real.erf_pos hpos]
  have hT_pd_lt :
      probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) (1 / 4) 2 <
        probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) 0 2 := by
    linarith
  have hnot_monoT : ¬ MonotoneOn
      (fun q' ↦ probEqT (ProbabilityTheory.gaussianReal (3 / 2) 1) id (-(1 / 2)) q' 2)
      (Set.Icc 0 (1 / 2)) := by
    intro hmono
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤
      1 / 4)
    linarith
  have hS_0 :
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) 0 2 =
        1 / 2 + 1 / 2 * TauCeti.Real.erf (-(-(1 / 2)) / (Real.sqrt 2 * 1)) :=
    probEqS_two_zero_of_gt_one (by norm_num : (0 : ℝ) < 1) (by norm_num) hLawS
  have hS_0_gt :
      1 / 2 < probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) 0 2 := by
    rw [hS_0]
    have hpos : 0 < -(-(1 / 2 : ℝ)) / (Real.sqrt 2 * 1) := by positivity
    linarith [TauCeti.Real.erf_pos hpos]
  have hS_rhs_lt :
      1 / 2 - 1 / 2 * TauCeti.Real.erf (-(-(1 / 2)) / (Real.sqrt 2 * 1)) < 1 / 2 := by
    have hpos : 0 < -(-(1 / 2 : ℝ)) / (Real.sqrt 2 * 1) := by positivity
    linarith [TauCeti.Real.erf_pos hpos]
  have hS_q :
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) (1 / 4) 2 = 1 / 2 := by
    rw [probEqS_two (by norm_num : (0 : ℝ) < 1) (by norm_num) (by norm_num) hLawS,
      p2FormulaS_def]
    have harg :
        (-(1 / 4 : ℝ) * (3 / 2) / (1 - 1 / 4) - -(1 / 2)) / (Real.sqrt 2 * 1) = 0 := by
      ring
    rw [harg, TauCeti.Real.erf_zero]
    ring
  have hS_lt :
      probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) (1 / 4) 2 <
        probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) 0 2 := by
    linarith
  have hnot_monoS : ¬ MonotoneOn
      (fun q' ↦ probEqS (ProbabilityTheory.gaussianReal (-(1 / 2)) 1) id (3 / 2) q' 2)
      (Set.Icc 0 (1 / 2)) := by
    intro hmono
    have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤
      1 / 4)
    linarith
  exact ⟨hT_sd_lt, hnot_anti, hT_pd_lt, hnot_monoT, (hS_rhs_lt.trans hS_0_gt).ne',
    hS_lt, hnot_monoS⟩

/-- Sharp repaired monotonicity, bounds, and $q \to 0^+$ limit statements for $p_2(q)$ on
$(0, 1 / 2]$ (for both random $T$ and random $S$, and on $[0, 1 / 2]$ when $0 \le T_0 < 1$). -/
theorem erratum8a_repaired {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : MeasureTheory.Measure Ω₁} {P₂ : MeasureTheory.Measure Ω₂}
    {T : Ω₁ → ℝ} {S_rv : Ω₂ → ℝ} {T₀ S₀ S_det σ η q : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hq : q ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hT : ProbabilityTheory.HasLaw T
      (ProbabilityTheory.gaussianReal T₀ ⟨σ ^ 2, sq_nonneg σ⟩) P₁)
    (hS : ProbabilityTheory.HasLaw S_rv
      (ProbabilityTheory.gaussianReal S₀ ⟨η ^ 2, sq_nonneg η⟩) P₂) :
    (0 < S_det →
      StrictAntiOn (fun q' ↦ probEqT P₁ T S_det q' 2) (Set.Ioc 0 (1 / 2)) ∧
        Filter.Tendsto (fun q' ↦ probEqT P₁ T S_det q' 2) (𝓝[>] 0) (𝓝 1) ∧
        (0 < S_det + T₀ →
          1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S_det + T₀) / (σ * Real.sqrt 2)) ≤
            probEqT P₁ T S_det q 2 ∧
          1 / 2 < 1 / 2 - 1 / 2 * TauCeti.Real.erf (-(S_det + T₀) / (σ * Real.sqrt 2)))) ∧
    (S_det < 0 →
      StrictMonoOn (fun q' ↦ probEqT P₁ T S_det q' 2) (Set.Ioc 0 (1 / 2)) ∧
        Filter.Tendsto (fun q' ↦ probEqT P₁ T S_det q' 2) (𝓝[>] 0) (𝓝 0)) ∧
    (0 ≤ T₀ →
      MonotoneOn (fun q' ↦ probEqS P₂ S_rv T₀ q' 2) (Set.Ioc 0 (1 / 2)) ∧
        1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤
          probEqS P₂ S_rv T₀ q 2 ∧
        probEqS P₂ S_rv T₀ q 2 ≤
          1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η))) ∧
    (0 < T₀ →
      StrictMonoOn (fun q' ↦ probEqS P₂ S_rv T₀ q' 2) (Set.Ioc 0 (1 / 2)) ∧
        1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) <
          probEqS P₂ S_rv T₀ q 2 ∧
        probEqS P₂ S_rv T₀ q 2 ≤
          1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η))) ∧
    Filter.Tendsto (fun q' ↦ probEqS P₂ S_rv T₀ q' 2) (𝓝[>] 0)
      (𝓝 (1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)))) ∧
    (0 ≤ T₀ → T₀ < 1 →
      MonotoneOn (fun q' ↦ probEqS P₂ S_rv T₀ q' 2) (Set.Icc 0 (1 / 2)) ∧
        ∀ q' ∈ Set.Icc (0 : ℝ) (1 / 2),
          1 / 2 - 1 / 2 * TauCeti.Real.erf (-S₀ / (Real.sqrt 2 * η)) ≤
            probEqS P₂ S_rv T₀ q' 2 ∧
          probEqS P₂ S_rv T₀ q' 2 ≤
            1 / 2 - 1 / 2 * TauCeti.Real.erf ((-T₀ - S₀) / (Real.sqrt 2 * η))) ∧
    (0 < T₀ → T₀ < 1 →
      StrictMonoOn (fun q' ↦ probEqS P₂ S_rv T₀ q' 2) (Set.Icc 0 (1 / 2))) :=
  ⟨fun hSp => ⟨strictAntiOn_probEqT_two_Ioc_of_pos hσ hT hSp,
      tendsto_probEqT_two_nhdsGT_zero_of_pos hσ hT hSp,
      fun hST => probEqT_two_ge_bound_of_pos hσ hq hT hSp hST⟩,
    fun hSn => ⟨strictMonoOn_probEqT_two_Ioc_of_neg hσ hT hSn,
      tendsto_probEqT_two_nhdsGT_zero_of_neg hσ hT hSn⟩,
    fun hT0 => ⟨monotoneOn_probEqS_two_Ioc_of_nonneg hT0 hη hS,
      probEqS_two_Ioc_bounds_of_nonneg hT0 hη hq hS⟩,
    fun hT0 => ⟨strictMonoOn_probEqS_two_Ioc_of_pos hT0 hη hS,
      probEqS_two_Ioc_bounds_of_pos hT0 hη hq hS⟩,
    tendsto_probEqS_two_nhdsGT_zero hη hS,
    fun hT0 hT1 => ⟨monotoneOn_probEqS_two_Icc_of_nonneg_lt_one hT0 hT1 hη hS,
      fun _ hq' => probEqS_two_Icc_bounds_of_nonneg_lt_one hT0 hT1 hη hq' hS⟩,
    fun hT0 hT1 => strictMonoOn_probEqS_two_Icc_of_pos_lt_one hT0 hT1 hη hS⟩

/-- Counterexample on the degenerate line $T + S - 1 = 0$ (`main3AMC.tex:224–228`): at both
$(3 / 2, -1 / 2)$ (Prisoner's Dilemma) and $(1 / 2, 1 / 2)$ (Harmony), the linear factors
$(T + S - 1)x - S$ (at $q = 0$) and $(T + S - 1)x - (T + S)$ (at $q = 1 / 2$) have no real
roots, so neither $x^* = S / (S + T - 1)$ nor $x_2 = (T + S) / (T + S - 1)$ solves the cubic
factor. -/
theorem erratum8b_counterexample :
    IsPrisonersDilemma (3 / 2) (-(1 / 2)) ∧
      ((3 / 2 : ℝ) + -(1 / 2) - 1 = 0) ∧
      (∀ x : ℝ, ((3 / 2 : ℝ) + -(1 / 2) - 1) * x - -(1 / 2) ≠ 0) ∧
      (∀ x : ℝ, ((3 / 2 : ℝ) + -(1 / 2) - 1) * x - (3 / 2 + -(1 / 2)) ≠ 0) ∧
      IsHarmony (1 / 2) (1 / 2) ∧
      ((1 / 2 : ℝ) + 1 / 2 - 1 = 0) ∧
      (∀ x : ℝ, ((1 / 2 : ℝ) + 1 / 2 - 1) * x - 1 / 2 ≠ 0) ∧
      (∀ x : ℝ, ((1 / 2 : ℝ) + 1 / 2 - 1) * x - (1 / 2 + 1 / 2) ≠ 0) :=
  ⟨example2_pd_params, by norm_num, fun _ => by norm_num, fun _ => by norm_num,
    example2_h_params, by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩

/-- Sharp boundary equilibrium counts on the degenerate line $T + S - 1 = 0$ with $S \neq 0$:
both $q = 0$ and $q = 1 / 2$ yield exactly $2$ equilibria. -/
theorem erratum8b_repaired {T S : ℝ} (hsum : T + S - 1 = 0) (hS : S ≠ 0) :
    equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation 0) = 2 ∧
      equilibriumCount (socialDilemmaMatrix T S) (twoStrategyMutation (1 / 2)) = 2 :=
  ⟨equilibriumCount_socialDilemma_zero_eq_two_of_add_sub_one_eq_zero (by linarith) hS,
    equilibriumCount_socialDilemma_half_eq_two_of_nonneg (by linarith)⟩

end Papers.arxiv_2303_16558
