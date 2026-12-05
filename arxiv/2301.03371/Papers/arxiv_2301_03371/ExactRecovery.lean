module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debamita Ghosh, Manjesh K. Hanawal, Nikola
   Zlatanov, "Learning Optimal Phase-Shifts of Holographic Metasurface Transceivers",
   arXiv:2301.03371 (v1), https://arxiv.org/abs/2301.03371. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03371.ChannelModel

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Five-Sample Exact Recovery and Two-Stage Phase-Shift Estimation Algorithm

This module formalizes the five-point exploration set `ℬ`, the closed-form four-branch candidate
root solver and minimum-distance selector, the exact noiseless/known-mean recovery theorem,
local continuity of the estimator at the true expected RSS vector, and the Two-Stage Phase-Shifts
Estimation Algorithm from pilot RSS samples.

## Main declarations

* `Papers.arxiv_2301_03371.clampUnit`, `Papers.arxiv_2301_03371.explorationSet`:
  unit-interval boundary clamping and the five-element exploration set `ℬ`.
* `Papers.arxiv_2301_03371.candidateRatio`, `Papers.arxiv_2301_03371.candidateRootPlus₁`,
  `Papers.arxiv_2301_03371.candidateRootPlus₂`, `Papers.arxiv_2301_03371.candidateRootMinus₁`,
  `Papers.arxiv_2301_03371.candidateRootMinus₂`: the four candidate root formulas per axis.
* `Papers.arxiv_2301_03371.selectClosestMidpoint`, `Papers.arxiv_2301_03371.estimateAxis`,
  `Papers.arxiv_2301_03371.estimatePhaseShifts`: minimum-distance midpoint selection and joint
  phase-shift estimator.
* `Papers.arxiv_2301_03371.empiricalMeanRSS`,
  `Papers.arxiv_2301_03371.twoStagePhaseShiftEstimate`: empirical epoch mean and Two-Stage
  Phase-Shifts Estimation Algorithm.
* `Papers.arxiv_2301_03371.thm_actualmeansestimate`: exact recovery `(β₁*, β₂*) = (α₁, α₂)`
  from the five true expected RSS values `μ(β₁, β₂)` on `ℬ`.
* `Papers.arxiv_2301_03371.continuousAt_estimatePhaseShifts`: continuity of the phase-shift
  estimator at the true expected RSS five-tuple under the non-degeneracy conditions.

## Source correspondence

* `EstimationStrategy.tex`: Section III.B, Eq., Theorem 1, Eqs.–;
  Section III.C, Eq., Algorithm 1, and
  Eqs.–.

## Formalization Notes

* In `EstimationStrategy.tex` (lines 50–51, unnumbered displays below Eq. (9) of Theorem 1),
  the numerators of `α₂^{(1)/(2)}` and `α₂^{(3)/(4)}` are printed as `v` instead of `w`,
  whereas the proof (lines 102 and 106, Eqs. (20)–(21)) and Section IV (`Analysis.tex`,
  lines 70–71 and 77–78) use `w`. `estimatePhaseShifts` and `thm_actualmeansestimate` use `w` on
  the second axis.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2301_03371

/-! ### 1. Unit-interval clamping and five-point exploration set `ℬ` -/

/-- Clamps a real phase-shift parameter to `[-1, 1]`. -/
def clampUnit (x : ℝ) : ℝ :=
  max (-1) (min 1 x)

/-- Definitional unfolding of `clampUnit`. -/
lemma clampUnit_def (x : ℝ) : clampUnit x = max (-1) (min 1 x) := rfl

/-- `clampUnit x` always lies in `[-1, 1]`. -/
theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Icc (-1) 1 := by
  rw [clampUnit_def]
  exact ⟨le_max_left (-1) (min 1 x), max_le (by norm_num) (min_le_left 1 x)⟩

/-- When `|x| ≤ 1`, clamping leaves `x` unchanged. -/
theorem clampUnit_eq_self {x : ℝ} (hx : |x| ≤ 1) : clampUnit x = x := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [clampUnit_def, min_eq_right hhi, max_eq_right hlo]

/-- Five-point exploration set `ℬ` around `(β₁₀, β₂₀)` with step sizes `(v, w)` and boundary
clamping to `[-1, 1]`. -/
def explorationSet (β₁₀ β₂₀ v w : ℝ) : Fin 5 → ℝ × ℝ
  | 0 => (β₁₀, β₂₀)
  | 1 => (clampUnit (β₁₀ + v), β₂₀)
  | 2 => (clampUnit (β₁₀ - v), β₂₀)
  | 3 => (β₁₀, clampUnit (β₂₀ + w))
  | 4 => (β₁₀, clampUnit (β₂₀ - w))

/-- Definitional unfolding of `explorationSet` at index `0`. -/
@[simp, grind =]
lemma explorationSet_zero (β₁₀ β₂₀ v w : ℝ) :
    explorationSet β₁₀ β₂₀ v w 0 = (β₁₀, β₂₀) := rfl

/-- Definitional unfolding of `explorationSet` at index `1`. -/
@[simp, grind =]
lemma explorationSet_one (β₁₀ β₂₀ v w : ℝ) :
    explorationSet β₁₀ β₂₀ v w 1 = (clampUnit (β₁₀ + v), β₂₀) := rfl

/-- Definitional unfolding of `explorationSet` at index `2`. -/
@[simp, grind =]
lemma explorationSet_two (β₁₀ β₂₀ v w : ℝ) :
    explorationSet β₁₀ β₂₀ v w 2 = (clampUnit (β₁₀ - v), β₂₀) := rfl

/-- Definitional unfolding of `explorationSet` at index `3`. -/
@[simp, grind =]
lemma explorationSet_three (β₁₀ β₂₀ v w : ℝ) :
    explorationSet β₁₀ β₂₀ v w 3 = (β₁₀, clampUnit (β₂₀ + w)) := rfl

/-- Definitional unfolding of `explorationSet` at index `4`. -/
@[simp, grind =]
lemma explorationSet_four (β₁₀ β₂₀ v w : ℝ) :
    explorationSet β₁₀ β₂₀ v w 4 = (β₁₀, clampUnit (β₂₀ - w)) := rfl

/-! ### 2. Candidate root formulas and minimum-distance midpoint selector -/

/-- Square-root signal-above-noise ratio `√(|(m₀ - σ²) / (m₁ - σ²)|)`. -/
def candidateRatio (m₀ m₁ σ_sq : ℝ) : ℝ :=
  Real.sqrt |(m₀ - σ_sq) / (m₁ - σ_sq)|

/-- Definitional unfolding of `candidateRatio`. -/
lemma candidateRatio_def (m₀ m₁ σ_sq : ℝ) :
    candidateRatio m₀ m₁ σ_sq = Real.sqrt |(m₀ - σ_sq) / (m₁ - σ_sq)| := rfl

/-- First forward-step candidate root `β₀ + step / (1 + R_+)`. -/
def candidateRootPlus₁ (β₀ step m₀ m_plus σ_sq : ℝ) : ℝ :=
  β₀ + step / (1 + candidateRatio m₀ m_plus σ_sq)

/-- Definitional unfolding of `candidateRootPlus₁`. -/
lemma candidateRootPlus₁_def (β₀ step m₀ m_plus σ_sq : ℝ) :
    candidateRootPlus₁ β₀ step m₀ m_plus σ_sq =
      β₀ + step / (1 + candidateRatio m₀ m_plus σ_sq) := rfl

/-- Second forward-step candidate root `β₀ + step / (1 - R_+)`. -/
def candidateRootPlus₂ (β₀ step m₀ m_plus σ_sq : ℝ) : ℝ :=
  β₀ + step / (1 - candidateRatio m₀ m_plus σ_sq)

/-- Definitional unfolding of `candidateRootPlus₂`. -/
lemma candidateRootPlus₂_def (β₀ step m₀ m_plus σ_sq : ℝ) :
    candidateRootPlus₂ β₀ step m₀ m_plus σ_sq =
      β₀ + step / (1 - candidateRatio m₀ m_plus σ_sq) := rfl

/-- First backward-step candidate root `β₀ - step / (1 + R_-)`. -/
def candidateRootMinus₁ (β₀ step m₀ m_minus σ_sq : ℝ) : ℝ :=
  β₀ - step / (1 + candidateRatio m₀ m_minus σ_sq)

/-- Definitional unfolding of `candidateRootMinus₁`. -/
lemma candidateRootMinus₁_def (β₀ step m₀ m_minus σ_sq : ℝ) :
    candidateRootMinus₁ β₀ step m₀ m_minus σ_sq =
      β₀ - step / (1 + candidateRatio m₀ m_minus σ_sq) := rfl

/-- Second backward-step candidate root `β₀ - step / (1 - R_-)`. -/
def candidateRootMinus₂ (β₀ step m₀ m_minus σ_sq : ℝ) : ℝ :=
  β₀ - step / (1 - candidateRatio m₀ m_minus σ_sq)

/-- Definitional unfolding of `candidateRootMinus₂`. -/
lemma candidateRootMinus₂_def (β₀ step m₀ m_minus σ_sq : ℝ) :
    candidateRootMinus₂ β₀ step m₀ m_minus σ_sq =
      β₀ - step / (1 - candidateRatio m₀ m_minus σ_sq) := rfl

/-- Selects whichever pair `(x, y)` has smaller absolute discrepancy `|x - y|`. -/
def pickCloserPair (p q : ℝ × ℝ) : ℝ × ℝ :=
  if |p.1 - p.2| ≤ |q.1 - q.2| then p else q

/-- Definitional unfolding of `pickCloserPair`. -/
lemma pickCloserPair_def (p q : ℝ × ℝ) :
    pickCloserPair p q = if |p.1 - p.2| ≤ |q.1 - q.2| then p else q := rfl

private lemma pickCloserPair_mem (p q : ℝ × ℝ) :
    pickCloserPair p q = p ∨ pickCloserPair p q = q := by
  rw [pickCloserPair_def]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma pickCloserPair_dist_le_left (p q : ℝ × ℝ) :
    |(pickCloserPair p q).1 - (pickCloserPair p q).2| ≤ |p.1 - p.2| := by
  rw [pickCloserPair_def]
  split_ifs with h
  · exact le_rfl
  · exact (not_le.mp h).le

private lemma pickCloserPair_dist_le_right (p q : ℝ × ℝ) :
    |(pickCloserPair p q).1 - (pickCloserPair p q).2| ≤ |q.1 - q.2| := by
  rw [pickCloserPair_def]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Returns `(x + y) / 2` for a pair `(x, y) ∈ {a₁, a₂} × {a₃, a₄}` minimizing `|x - y|`. -/
def selectClosestMidpoint (a₁ a₂ a₃ a₄ : ℝ) : ℝ :=
  let best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
    (pickCloserPair (a₂, a₃) (a₂, a₄))
  (best.1 + best.2) / 2

/-- Definitional unfolding of `selectClosestMidpoint`. -/
lemma selectClosestMidpoint_def (a₁ a₂ a₃ a₄ : ℝ) :
    selectClosestMidpoint a₁ a₂ a₃ a₄ =
      let best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
        (pickCloserPair (a₂, a₃) (a₂, a₄))
      (best.1 + best.2) / 2 := rfl

private lemma best_pair_cases (a₁ a₂ a₃ a₄ : ℝ) :
    let best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
      (pickCloserPair (a₂, a₃) (a₂, a₄))
    (best = (a₁, a₃) ∨ best = (a₁, a₄) ∨ best = (a₂, a₃) ∨ best = (a₂, a₄)) ∧
      |best.1 - best.2| ≤ |a₁ - a₃| ∧ |best.1 - best.2| ≤ |a₁ - a₄| ∧
      |best.1 - best.2| ≤ |a₂ - a₃| ∧ |best.1 - best.2| ≤ |a₂ - a₄| := by
  dsimp only
  set p₁ := pickCloserPair (a₁, a₃) (a₁, a₄)
  set p₂ := pickCloserPair (a₂, a₃) (a₂, a₄)
  set best := pickCloserPair p₁ p₂
  have hmem : best = (a₁, a₃) ∨ best = (a₁, a₄) ∨ best = (a₂, a₃) ∨ best = (a₂, a₄) := by
    rcases pickCloserPair_mem p₁ p₂ with h | h
    · have hbest : best = p₁ := h
      rw [hbest]
      rcases pickCloserPair_mem (a₁, a₃) (a₁, a₄) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · have hbest : best = p₂ := h
      rw [hbest]
      rcases pickCloserPair_mem (a₂, a₃) (a₂, a₄) with h' | h'
      · exact Or.inr (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inr h'))
  have hd₁ : |best.1 - best.2| ≤ |p₁.1 - p₁.2| := pickCloserPair_dist_le_left p₁ p₂
  have hd₂ : |best.1 - best.2| ≤ |p₂.1 - p₂.2| := pickCloserPair_dist_le_right p₁ p₂
  exact ⟨hmem,
    hd₁.trans (pickCloserPair_dist_le_left _ _),
    hd₁.trans (pickCloserPair_dist_le_right _ _),
    hd₂.trans (pickCloserPair_dist_le_left _ _),
    hd₂.trans (pickCloserPair_dist_le_right _ _)⟩

/-- If `a₁ = a₃` and `a₂ ≠ a₄`, `selectClosestMidpoint` returns `a₁`. -/
theorem selectClosestMidpoint_of_eq_one_three {a₁ a₂ a₃ a₄ : ℝ}
    (h13 : a₁ = a₃) (h24 : a₂ ≠ a₄) :
    selectClosestMidpoint a₁ a₂ a₃ a₄ = a₁ := by
  rw [selectClosestMidpoint_def]
  obtain ⟨hmem, hd13, _, _, _⟩ := best_pair_cases a₁ a₂ a₃ a₄
  set best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
    (pickCloserPair (a₂, a₃) (a₂, a₄))
  have hzero : best.1 = best.2 := by
    rw [h13, sub_self, abs_zero] at hd13
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd13)
  rcases hmem with h | h | h | h
  · rw [h]; dsimp only; linarith
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · exfalso; rw [h] at hzero; exact h24 hzero

/-- If `a₁ = a₄` and `a₂ ≠ a₃`, `selectClosestMidpoint` returns `a₁`. -/
theorem selectClosestMidpoint_of_eq_one_four {a₁ a₂ a₃ a₄ : ℝ}
    (h14 : a₁ = a₄) (h23 : a₂ ≠ a₃) :
    selectClosestMidpoint a₁ a₂ a₃ a₄ = a₁ := by
  rw [selectClosestMidpoint_def]
  obtain ⟨hmem, _, hd14, _, _⟩ := best_pair_cases a₁ a₂ a₃ a₄
  set best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
    (pickCloserPair (a₂, a₃) (a₂, a₄))
  have hzero : best.1 = best.2 := by
    rw [h14, sub_self, abs_zero] at hd14
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd14)
  rcases hmem with h | h | h | h
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · rw [h]; dsimp only; linarith
  · exfalso; rw [h] at hzero; exact h23 hzero
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith

/-- If `a₂ = a₃` and `a₁ ≠ a₄`, `selectClosestMidpoint` returns `a₂`. -/
theorem selectClosestMidpoint_of_eq_two_three {a₁ a₂ a₃ a₄ : ℝ}
    (h23 : a₂ = a₃) (h14 : a₁ ≠ a₄) :
    selectClosestMidpoint a₁ a₂ a₃ a₄ = a₂ := by
  rw [selectClosestMidpoint_def]
  obtain ⟨hmem, _, _, hd23, _⟩ := best_pair_cases a₁ a₂ a₃ a₄
  set best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
    (pickCloserPair (a₂, a₃) (a₂, a₄))
  have hzero : best.1 = best.2 := by
    rw [h23, sub_self, abs_zero] at hd23
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd23)
  rcases hmem with h | h | h | h
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · exfalso; rw [h] at hzero; exact h14 hzero
  · rw [h]; dsimp only; linarith
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith

/-- If `a₂ = a₄` and `a₁ ≠ a₃`, `selectClosestMidpoint` returns `a₂`. -/
theorem selectClosestMidpoint_of_eq_two_four {a₁ a₂ a₃ a₄ : ℝ}
    (h24 : a₂ = a₄) (h13 : a₁ ≠ a₃) :
    selectClosestMidpoint a₁ a₂ a₃ a₄ = a₂ := by
  rw [selectClosestMidpoint_def]
  obtain ⟨hmem, _, _, _, hd24⟩ := best_pair_cases a₁ a₂ a₃ a₄
  set best := pickCloserPair (pickCloserPair (a₁, a₃) (a₁, a₄))
    (pickCloserPair (a₂, a₃) (a₂, a₄))
  have hzero : best.1 = best.2 := by
    rw [h24, sub_self, abs_zero] at hd24
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hd24)
  rcases hmem with h | h | h | h
  · exfalso; rw [h] at hzero; exact h13 hzero
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · rw [h] at hzero ⊢; dsimp only at hzero ⊢; linarith
  · rw [h]; dsimp only; linarith

private lemma nhds_lt_of_continuous {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) {x : X} (h : f x < g x) :
    {y | f y < g y} ∈ 𝓝 x := by
  have hmem : {y | 0 < g y - f y} ∈ 𝓝 x :=
    ((hg.sub hf).isOpen_preimage _ isOpen_Ioi).mem_nhds (sub_pos.mpr h)
  simpa only [mem_ofPred_eq, sub_pos] using hmem

/-- `selectClosestMidpoint` is continuous at any point where a unique pair attains the strict
minimum pairwise discrepancy. -/
theorem continuousAt_selectClosestMidpoint_of_unique_zero {a₁ a₂ a₃ a₄ : ℝ}
    (hunique :
      (a₁ = a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄) ∨
      (a₁ = a₄ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄) ∨
      (a₂ = a₃ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₄) ∨
      (a₂ = a₄ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃)) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℝ ↦
      selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2) (a₁, a₂, a₃, a₄) := by
  have hcont_diff (f g : ℝ × ℝ × ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p ↦ |f p - g p|) := (hf.sub hg).abs
  have hc13 := hcont_diff (fun p ↦ p.1) (fun p ↦ p.2.2.1) continuous_fst
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc14 := hcont_diff (fun p ↦ p.1) (fun p ↦ p.2.2.2) continuous_fst
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hc23 := hcont_diff (fun p ↦ p.2.1) (fun p ↦ p.2.2.1)
    (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hc24 := hcont_diff (fun p ↦ p.2.1) (fun p ↦ p.2.2.2)
    (continuous_fst.comp continuous_snd)
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
  rcases hunique with ⟨heq, hn1, hn2, hn3⟩ | ⟨heq, hn1, hn2, hn3⟩ |
      ⟨heq, hn1, hn2, hn3⟩ | ⟨heq, hn1, hn2, hn3⟩
  · have h0 : |a₁ - a₃| = 0 := by rw [heq, sub_self, abs_zero]
    have hlt1 : |a₁ - a₃| < |a₁ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn1)
    have hlt2 : |a₁ - a₃| < |a₂ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn2)
    have hlt3 : |a₁ - a₃| < |a₂ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn3)
    have hev :
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2) =ᶠ[
          𝓝 (a₁, a₂, a₃, a₄)]
        fun p ↦ (p.1 + p.2.2.1) / 2 := by
      filter_upwards [nhds_lt_of_continuous hc13 hc14 hlt1,
        nhds_lt_of_continuous hc13 hc23 hlt2,
        nhds_lt_of_continuous hc13 hc24 hlt3] with p h1' h2' h3'
      rw [selectClosestMidpoint_def, pickCloserPair_def, pickCloserPair_def, pickCloserPair_def]
      split_ifs <;> first | rfl | (exfalso; linarith)
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have h0 : |a₁ - a₄| = 0 := by rw [heq, sub_self, abs_zero]
    have hlt1 : |a₁ - a₄| < |a₁ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn1)
    have hlt2 : |a₁ - a₄| < |a₂ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn2)
    have hlt3 : |a₁ - a₄| < |a₂ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn3)
    have hev :
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2) =ᶠ[
          𝓝 (a₁, a₂, a₃, a₄)]
        fun p ↦ (p.1 + p.2.2.2) / 2 := by
      filter_upwards [nhds_lt_of_continuous hc14 hc13 hlt1,
        nhds_lt_of_continuous hc14 hc23 hlt2,
        nhds_lt_of_continuous hc14 hc24 hlt3] with p h1' h2' h3'
      rw [selectClosestMidpoint_def, pickCloserPair_def, pickCloserPair_def, pickCloserPair_def]
      split_ifs <;> first | rfl | (exfalso; linarith)
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have h0 : |a₂ - a₃| = 0 := by rw [heq, sub_self, abs_zero]
    have hlt1 : |a₂ - a₃| < |a₁ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn1)
    have hlt2 : |a₂ - a₃| < |a₁ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn2)
    have hlt3 : |a₂ - a₃| < |a₂ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn3)
    have hev :
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2) =ᶠ[
          𝓝 (a₁, a₂, a₃, a₄)]
        fun p ↦ (p.2.1 + p.2.2.1) / 2 := by
      filter_upwards [nhds_lt_of_continuous hc23 hc13 hlt1,
        nhds_lt_of_continuous hc23 hc14 hlt2,
        nhds_lt_of_continuous hc23 hc24 hlt3] with p h1' h2' h3'
      rw [selectClosestMidpoint_def, pickCloserPair_def, pickCloserPair_def, pickCloserPair_def]
      split_ifs <;> first | rfl | (exfalso; linarith)
    exact ContinuousAt.congr (by fun_prop) hev.symm
  · have h0 : |a₂ - a₄| = 0 := by rw [heq, sub_self, abs_zero]
    have hlt1 : |a₂ - a₄| < |a₁ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn1)
    have hlt2 : |a₂ - a₄| < |a₁ - a₄| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn2)
    have hlt3 : |a₂ - a₄| < |a₂ - a₃| := by rw [h0]; exact abs_pos.mpr (sub_ne_zero.mpr hn3)
    have hev :
        (fun p : ℝ × ℝ × ℝ × ℝ ↦ selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2) =ᶠ[
          𝓝 (a₁, a₂, a₃, a₄)]
        fun p ↦ (p.2.1 + p.2.2.2) / 2 := by
      filter_upwards [nhds_lt_of_continuous hc24 hc13 hlt1,
        nhds_lt_of_continuous hc24 hc14 hlt2,
        nhds_lt_of_continuous hc24 hc23 hlt3] with p h1' h2' h3'
      rw [selectClosestMidpoint_def, pickCloserPair_def, pickCloserPair_def, pickCloserPair_def]
      split_ifs <;> first | rfl | (exfalso; linarith)
    exact ContinuousAt.congr (by fun_prop) hev.symm

/-! ### 3. Single-axis estimator, joint phase-shift estimator, and Two-Stage Algorithm -/

/-- Closed-form single-axis parameter estimator from `(m₀, m_plus, m_minus)`. -/
def estimateAxis (β₀ step m₀ m_plus m_minus σ_sq : ℝ) : ℝ :=
  selectClosestMidpoint
    (candidateRootPlus₁ β₀ step m₀ m_plus σ_sq)
    (candidateRootPlus₂ β₀ step m₀ m_plus σ_sq)
    (candidateRootMinus₁ β₀ step m₀ m_minus σ_sq)
    (candidateRootMinus₂ β₀ step m₀ m_minus σ_sq)

/-- Definitional unfolding of `estimateAxis`. -/
lemma estimateAxis_def (β₀ step m₀ m_plus m_minus σ_sq : ℝ) :
    estimateAxis β₀ step m₀ m_plus m_minus σ_sq =
      selectClosestMidpoint
        (candidateRootPlus₁ β₀ step m₀ m_plus σ_sq)
        (candidateRootPlus₂ β₀ step m₀ m_plus σ_sq)
        (candidateRootMinus₁ β₀ step m₀ m_minus σ_sq)
        (candidateRootMinus₂ β₀ step m₀ m_minus σ_sq) := rfl

/-- Joint phase-shift estimator `(β₁*, β₂*)` from the five RSS measurements `m : Fin 5 → ℝ` on
the exploration set `ℬ`. -/
def estimatePhaseShifts (β₁₀ β₂₀ v w σ_sq : ℝ) (m : Fin 5 → ℝ) : ℝ × ℝ :=
  (estimateAxis β₁₀ v (m 0) (m 1) (m 2) σ_sq,
   estimateAxis β₂₀ w (m 0) (m 3) (m 4) σ_sq)

/-- Definitional unfolding of `estimatePhaseShifts`. -/
lemma estimatePhaseShifts_def (β₁₀ β₂₀ v w σ_sq : ℝ) (m : Fin 5 → ℝ) :
    estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m =
      (estimateAxis β₁₀ v (m 0) (m 1) (m 2) σ_sq,
       estimateAxis β₂₀ w (m 0) (m 3) (m 4) σ_sq) := rfl

/-- Empirical epoch average `μ̂_k = (1 / n) ∑_{i=1}^n r_i(β₁^{(k)}, β₂^{(k)})` of `n` received
signal squared samples. -/
def empiricalMeanRSS {n : ℕ} (samples : Fin 5 → Fin n → ℝ) (k : Fin 5) : ℝ :=
  (∑ i : Fin n, samples k i) / (n : ℝ)

/-- Definitional unfolding of `empiricalMeanRSS`. -/
lemma empiricalMeanRSS_def {n : ℕ} (samples : Fin 5 → Fin n → ℝ) (k : Fin 5) :
    empiricalMeanRSS samples k = (∑ i : Fin n, samples k i) / (n : ℝ) := rfl

/-- Stage 2 output `(β̂₁*, β̂₂*)` of the Two-Stage Phase-Shifts Estimation Algorithm. -/
def twoStagePhaseShiftEstimate (β₁₀ β₂₀ v w σ_sq : ℝ) {n : ℕ}
    (samples : Fin 5 → Fin n → ℝ) : ℝ × ℝ :=
  estimatePhaseShifts β₁₀ β₂₀ v w σ_sq (empiricalMeanRSS samples)

/-- Definitional unfolding of `twoStagePhaseShiftEstimate`. -/
lemma twoStagePhaseShiftEstimate_def (β₁₀ β₂₀ v w σ_sq : ℝ) {n : ℕ}
    (samples : Fin 5 → Fin n → ℝ) :
    twoStagePhaseShiftEstimate β₁₀ β₂₀ v w σ_sq samples =
      estimatePhaseShifts β₁₀ β₂₀ v w σ_sq (empiricalMeanRSS samples) := rfl

/-! ### 4. Exact recovery from true expected RSS (Theorem 1) and local continuity -/

private lemma sin_ne_zero_of_div_pi_not_int {x : ℝ} (hx : ∀ m : ℤ, x ≠ (m : ℝ)) :
    Real.sin (x * Real.pi) ≠ 0 := by
  intro hsin
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
  apply hx m
  exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)

private lemma abs_sin_sub_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.sin (y - (k : ℝ) * Real.pi)| = |Real.sin y| := by
  have h : y - (k : ℝ) * Real.pi = y + ((-k : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [h, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma abs_sin_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.sin (y + (k : ℝ) * Real.pi)| = |Real.sin y| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma sinc_sq_ratio_of_int_step {K α β₀ step : ℝ} {k : ℤ}
    (hK : 0 < K) (hstep_int : K * step = (k : ℝ))
    (hnonint : ∀ m : ℤ, K * (α - β₀) ≠ (m : ℝ)) :
    |Real.sinc (K * Real.pi * (α - β₀)) ^ 2 /
        Real.sinc (K * Real.pi * (α - (β₀ + step))) ^ 2| =
      ((α - (β₀ + step)) / (α - β₀)) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : α - β₀ ≠ 0 := by
    intro h0; exact hnonint 0 (by simp [h0])
  have hx1 : α - (β₀ + step) ≠ 0 := by
    intro h0
    apply hnonint k
    have heq : α - β₀ = step := by linarith
    rw [heq, hstep_int]
  have harg0 : K * Real.pi * (α - β₀) ≠ 0 := by positivity
  have harg1 : K * Real.pi * (α - (β₀ + step)) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero hK.ne' hpi.ne') hx1
  have hsin0 : |Real.sin (K * Real.pi * (α - β₀))| ≠ 0 := by
    apply abs_ne_zero.mpr
    convert sin_ne_zero_of_div_pi_not_int hnonint using 2
    ring
  have hshift :
      K * Real.pi * (α - (β₀ + step)) = K * Real.pi * (α - β₀) - (k : ℝ) * Real.pi := by
    calc
      K * Real.pi * (α - (β₀ + step))
        = K * Real.pi * (α - β₀) - (K * step) * Real.pi := by ring
      _ = K * Real.pi * (α - β₀) - (k : ℝ) * Real.pi := by rw [hstep_int]
  rw [Real.sinc_of_ne_zero harg0, Real.sinc_of_ne_zero harg1, abs_div, abs_pow, abs_pow,
    abs_div, abs_div, hshift, abs_sin_sub_int_mul_pi]
  have hKpi : |K * Real.pi| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hK.ne' hpi.ne')
  have habs_x0 : |α - β₀| ≠ 0 := abs_ne_zero.mpr hx0
  have habs_x1 : |α - (β₀ + step)| ≠ 0 := abs_ne_zero.mpr hx1
  rw [abs_mul, abs_mul]
  field_simp [hsin0, hKpi, habs_x0, habs_x1]
  simp only [abs_of_pos hpi, sq_abs]
  have hlin : K * (α - β₀) - (k : ℝ) = K * (α - (β₀ + step)) := by
    rw [← hstep_int]
    ring
  rw [hlin]
  ring

private lemma candidateRatio_one_axis {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ step : ℝ} {k : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (hstep_int : electricalSize Lx lam * step = (k : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ)) :
    candidateRatio
        (expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀)
        (expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq (β₁₀ + step) β₂₀) σ_sq =
      |1 - step / (α₁ - β₁₀)| := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hKx : 0 < electricalSize Lx lam := by rw [electricalSize_def]; positivity
  have hKy : 0 < electricalSize Ly lam := by rw [electricalSize_def]; positivity
  have hy0 : α₂ - β₂₀ ≠ 0 := by intro h0; exact hy_nonint 0 (by simp [h0])
  have hyarg : electricalSize Ly lam * Real.pi * (α₂ - β₂₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hKy.ne' hpi.ne') hy0
  have hysinc : Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂₀)) ^ 2 ≠ 0 := by
    rw [Real.sinc_of_ne_zero hyarg]
    refine pow_ne_zero 2 (div_ne_zero ?_ hyarg)
    convert sin_ne_zero_of_div_pi_not_int hy_nonint using 2
    ring
  have hpref : P * (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) ^ 2 ≠ 0 := by
    positivity
  rw [candidateRatio_def, expectedRSS_def, expectedRSS_def,
    norm_farFieldChannel_eq hF hLx hLy hlam hd₀,
    norm_farFieldChannel_eq hF hLx hLy hlam hd₀]
  have hsub1 :
      P * ((Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) *
          |Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁₀))| *
          |Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂₀))|) ^ 2 + σ_sq - σ_sq =
        (P * (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) ^ 2 *
          Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂₀)) ^ 2) *
          Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁₀)) ^ 2 := by
    simp only [mul_pow, sq_abs]; ring
  have hsub2 :
      P * ((Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) *
          |Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - (β₁₀ + step)))| *
          |Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂₀))|) ^ 2 + σ_sq - σ_sq =
        (P * (Real.sqrt F * lam * (Lx * Ly) / (4 * Real.pi * d₀)) ^ 2 *
          Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂₀)) ^ 2) *
          Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - (β₁₀ + step))) ^ 2 := by
    simp only [mul_pow, sq_abs]; ring
  rw [hsub1, hsub2, mul_div_mul_left _ _ (mul_ne_zero hpref hysinc),
    sinc_sq_ratio_of_int_step hKx hstep_int hx_nonint, Real.sqrt_sq_eq_abs]
  have hx0 : α₁ - β₁₀ ≠ 0 := by intro h0; exact hx_nonint 0 (by simp [h0])
  congr 1
  field_simp [hx0]
  ring

private lemma four_branch_unique_target {β₀ step x : ℝ}
    (hstep : step ≠ 0) (hx0 : x ≠ 0) (hx_ne_step : x ≠ step) (hx_ne_neg_step : x ≠ -step)
    (hxhalf_pos : x ≠ step / 2) (hxhalf_neg : x ≠ -(step / 2)) :
    let r₁ := |1 - step / x|
    let r₂ := |1 + step / x|
    let a₁ := β₀ + step / (1 + r₁)
    let a₂ := β₀ + step / (1 - r₁)
    let a₃ := β₀ - step / (1 + r₂)
    let a₄ := β₀ - step / (1 - r₂)
    selectClosestMidpoint a₁ a₂ a₃ a₄ = β₀ + x ∧
      ((a₁ = a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄) ∨
       (a₁ = a₄ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ a₂ ≠ a₄) ∨
       (a₂ = a₃ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₄) ∨
       (a₂ = a₄ ∧ a₁ ≠ a₃ ∧ a₁ ≠ a₄ ∧ a₂ ≠ a₃)) := by
  dsimp only
  set u := step / x
  have hu0 : u ≠ 0 := div_ne_zero hstep hx0
  have hu1 : u ≠ 1 := by
    intro h; apply hx_ne_step
    have : step = 1 * x := (div_eq_iff hx0).mp h
    linarith
  have hum1 : u ≠ -1 := by
    intro h; apply hx_ne_neg_step
    have : step = (-1) * x := (div_eq_iff hx0).mp h
    linarith
  have hu2 : u ≠ 2 := by
    intro h; apply hxhalf_pos
    have : step = 2 * x := (div_eq_iff hx0).mp h
    linarith
  have hum2 : u ≠ -2 := by
    intro h; apply hxhalf_neg
    have : step = (-2) * x := (div_eq_iff hx0).mp h
    linarith
  have hstep_eq : step = u * x := (div_eq_iff hx0).mp (rfl : step / x = u)
  rcases lt_trichotomy u (-1) with hu_lt_m1 | hu_eq_m1 | hu_gt_m1
  · -- Case `u < -1`: `1 - u > 0`, `1 + u < 0`, so `a₂ = a₃ = β₀ + x`
    have hr₁ : |1 - u| = 1 - u := abs_of_pos (by linarith)
    have hr₂ : |1 + u| = -(1 + u) := abs_of_neg (by linarith)
    have ha₁ : β₀ + step / (1 + |1 - u|) = β₀ + step / (2 - u) := by rw [hr₁]; ring_nf
    have ha₂ : β₀ + step / (1 - |1 - u|) = β₀ + x := by
      rw [hr₁, hstep_eq]
      have hden : 1 - (1 - u) = u := by ring
      rw [hden]
      field_simp [hu0]
    have ha₃ : β₀ - step / (1 + |1 + u|) = β₀ + x := by
      rw [hr₂, hstep_eq]
      have hden : 1 + -(1 + u) = -u := by ring
      rw [hden]
      field_simp [hu0]
      ring
    have ha₄ : β₀ - step / (1 - |1 + u|) = β₀ - step / (2 + u) := by rw [hr₂]; ring_nf
    have h2mu : 2 - u ≠ 0 := by linarith
    have h2pu : 2 + u ≠ 0 := fun h ↦ hum2 (by linarith)
    have hn1 : β₀ + step / (1 + |1 - u|) ≠ β₀ - step / (1 + |1 + u|) := by
      rw [ha₁, ha₃, hstep_eq]
      intro h
      have h1 : u * x / (2 - u) = x := by linarith
      have h2 : u * x = x * (2 - u) := (div_eq_iff h2mu).mp h1
      have h3 : x * (2 * u - 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with hx_z | hu_z
      · exact hx0 hx_z
      · linarith
    have hn2 : β₀ + step / (1 + |1 - u|) ≠ β₀ - step / (1 - |1 + u|) := by
      rw [ha₁, ha₄]
      intro h
      have h' : step / (2 - u) = (-step) / (2 + u) := by
        have : step / (2 - u) = -(step / (2 + u)) := by linarith
        rwa [← neg_div] at this
      have h'' : step * (2 + u) = (-step) * (2 - u) := (div_eq_div_iff h2mu h2pu).mp h'
      have h4 : 4 * step = 0 := by linear_combination h''
      exact hstep (by linarith)
    have hn3 : β₀ + step / (1 - |1 - u|) ≠ β₀ - step / (1 - |1 + u|) := by
      rw [ha₂, ha₄, hstep_eq]
      intro h
      have h1 : u * x / (2 + u) = -x := by linarith
      have h2 : u * x = (-x) * (2 + u) := (div_eq_iff h2pu).mp h1
      have h3 : x * (2 * u + 2) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with hx_z | hu_z
      · exact hx0 hx_z
      · linarith
    exact ⟨(selectClosestMidpoint_of_eq_two_three (ha₂.trans ha₃.symm) hn2).trans ha₂,
      Or.inr (Or.inr (Or.inl ⟨ha₂.trans ha₃.symm, hn1, hn2, hn3⟩))⟩
  · exact absurd hu_eq_m1 hum1
  · rcases lt_trichotomy u 1 with hu_lt_1 | hu_eq_1 | hu_gt_1
    · -- Case `-1 < u < 1` (`u ≠ 0`): `1 - u > 0`, `1 + u > 0`, so `a₂ = a₄ = β₀ + x`
      have hr₁ : |1 - u| = 1 - u := abs_of_pos (by linarith)
      have hr₂ : |1 + u| = 1 + u := abs_of_pos (by linarith)
      have ha₁ : β₀ + step / (1 + |1 - u|) = β₀ + step / (2 - u) := by rw [hr₁]; ring_nf
      have ha₂ : β₀ + step / (1 - |1 - u|) = β₀ + x := by
        rw [hr₁, hstep_eq]
        have hden : 1 - (1 - u) = u := by ring
        rw [hden]
        field_simp [hu0]
      have ha₃ : β₀ - step / (1 + |1 + u|) = β₀ - step / (2 + u) := by rw [hr₂]; ring_nf
      have ha₄ : β₀ - step / (1 - |1 + u|) = β₀ + x := by
        rw [hr₂, hstep_eq]
        have hden : 1 - (1 + u) = -u := by ring
        rw [hden]
        field_simp [hu0]
        ring
      have h2mu : 2 - u ≠ 0 := by linarith
      have h2pu : 2 + u ≠ 0 := by linarith
      have hn1 : β₀ + step / (1 + |1 - u|) ≠ β₀ - step / (1 + |1 + u|) := by
        rw [ha₁, ha₃]
        intro h
        have h' : step / (2 - u) = (-step) / (2 + u) := by
          have : step / (2 - u) = -(step / (2 + u)) := by linarith
          rwa [← neg_div] at this
        have h'' : step * (2 + u) = (-step) * (2 - u) := (div_eq_div_iff h2mu h2pu).mp h'
        have h4 : 4 * step = 0 := by linear_combination h''
        exact hstep (by linarith)
      have hn2 : β₀ + step / (1 + |1 - u|) ≠ β₀ - step / (1 - |1 + u|) := by
        rw [ha₁, ha₄, hstep_eq]
        intro h
        have h1 : u * x / (2 - u) = x := by linarith
        have h2 : u * x = x * (2 - u) := (div_eq_iff h2mu).mp h1
        have h3 : x * (2 * u - 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with hx_z | hu_z
        · exact hx0 hx_z
        · linarith
      have hn3 : β₀ + step / (1 - |1 - u|) ≠ β₀ - step / (1 + |1 + u|) := by
        rw [ha₂, ha₃, hstep_eq]
        intro h
        have h1 : u * x / (2 + u) = -x := by linarith
        have h2 : u * x = (-x) * (2 + u) := (div_eq_iff h2pu).mp h1
        have h3 : x * (2 * u + 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with hx_z | hu_z
        · exact hx0 hx_z
        · linarith
      exact ⟨(selectClosestMidpoint_of_eq_two_four (ha₂.trans ha₄.symm) hn1).trans ha₂,
        Or.inr (Or.inr (Or.inr ⟨ha₂.trans ha₄.symm, hn1, hn2, hn3⟩))⟩
    · exact absurd hu_eq_1 hu1
    · -- Case `u > 1`: `1 - u < 0`, `1 + u > 0`, so `a₁ = a₄ = β₀ + x`
      have hr₁ : |1 - u| = -(1 - u) := abs_of_neg (by linarith)
      have hr₂ : |1 + u| = 1 + u := abs_of_pos (by linarith)
      have ha₁ : β₀ + step / (1 + |1 - u|) = β₀ + x := by
        rw [hr₁, hstep_eq]
        have hden : 1 + -(1 - u) = u := by ring
        rw [hden]
        field_simp [hu0]
      have ha₂ : β₀ + step / (1 - |1 - u|) = β₀ + step / (2 - u) := by rw [hr₁]; ring_nf
      have ha₃ : β₀ - step / (1 + |1 + u|) = β₀ - step / (2 + u) := by rw [hr₂]; ring_nf
      have ha₄ : β₀ - step / (1 - |1 + u|) = β₀ + x := by
        rw [hr₂, hstep_eq]
        have hden : 1 - (1 + u) = -u := by ring
        rw [hden]
        field_simp [hu0]
        ring
      have h2mu : 2 - u ≠ 0 := fun h ↦ hu2 (by linarith)
      have h2pu : 2 + u ≠ 0 := by linarith
      have hn1 : β₀ + step / (1 + |1 - u|) ≠ β₀ - step / (1 + |1 + u|) := by
        rw [ha₁, ha₃, hstep_eq]
        intro h
        have h1 : u * x / (2 + u) = -x := by linarith
        have h2 : u * x = (-x) * (2 + u) := (div_eq_iff h2pu).mp h1
        have h3 : x * (2 * u + 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with hx_z | hu_z
        · exact hx0 hx_z
        · linarith
      have hn2 : β₀ + step / (1 - |1 - u|) ≠ β₀ - step / (1 + |1 + u|) := by
        rw [ha₂, ha₃]
        intro h
        have h' : step / (2 - u) = (-step) / (2 + u) := by
          have : step / (2 - u) = -(step / (2 + u)) := by linarith
          rwa [← neg_div] at this
        have h'' : step * (2 + u) = (-step) * (2 - u) := (div_eq_div_iff h2mu h2pu).mp h'
        have h4 : 4 * step = 0 := by linear_combination h''
        exact hstep (by linarith)
      have hn3 : β₀ + step / (1 - |1 - u|) ≠ β₀ - step / (1 - |1 + u|) := by
        rw [ha₂, ha₄, hstep_eq]
        intro h
        have h1 : u * x / (2 - u) = x := by linarith
        have h2 : u * x = x * (2 - u) := (div_eq_iff h2mu).mp h1
        have h3 : x * (2 * u - 2) = 0 := by linear_combination h2
        rcases mul_eq_zero.mp h3 with hx_z | hu_z
        · exact hx0 hx_z
        · linarith
      exact ⟨(selectClosestMidpoint_of_eq_one_four (ha₁.trans ha₄.symm) hn2).trans ha₁,
        Or.inr (Or.inl ⟨ha₁.trans ha₄.symm, hn1, hn2, hn3⟩)⟩

private lemma estimateAxis_eq_and_continuousAt
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ step : ℝ} {k : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (hstep : step ≠ 0) (hstep_int : electricalSize Lx lam * step = (k : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ step / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(step / 2)) :
    let m₀ := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀
    let m_plus := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq (β₁₀ + step) β₂₀
    let m_minus := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq (β₁₀ - step) β₂₀
    estimateAxis β₁₀ step m₀ m_plus m_minus σ_sq = α₁ ∧
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ estimateAxis β₁₀ step q.1 q.2.1 q.2.2 σ_sq)
        (m₀, m_plus, m_minus) := by
  dsimp only
  set m₀ := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀
  set m_plus := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq (β₁₀ + step) β₂₀
  set m_minus := expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq (β₁₀ - step) β₂₀
  have hr_plus : candidateRatio m₀ m_plus σ_sq = |1 - step / (α₁ - β₁₀)| :=
    candidateRatio_one_axis hF hLx hLy hlam hd₀ hP hstep_int hx_nonint hy_nonint
  have hneg_step_int : electricalSize Lx lam * (-step) = ((-k : ℤ) : ℝ) := by
    push_cast; linarith
  have hr_minus : candidateRatio m₀ m_minus σ_sq = |1 + step / (α₁ - β₁₀)| := by
    have h := candidateRatio_one_axis (σ_sq := σ_sq) hF hLx hLy hlam hd₀ hP
      hneg_step_int hx_nonint hy_nonint
    have hsub : β₁₀ + -step = β₁₀ - step := by ring
    have hdiv : 1 - -step / (α₁ - β₁₀) = 1 + step / (α₁ - β₁₀) := by ring
    rwa [hsub, hdiv] at h
  have hx0 : α₁ - β₁₀ ≠ 0 := by intro h0; exact hx_nonint 0 (by simp [h0])
  have hx_ne_step : α₁ - β₁₀ ≠ step := by
    intro h0; apply hx_nonint k; rw [h0, hstep_int]
  have hx_ne_neg_step : α₁ - β₁₀ ≠ -step := by
    intro h0; apply hx_nonint (-k); rw [h0, hneg_step_int]
  have hmain := four_branch_unique_target (β₀ := β₁₀) hstep hx0 hx_ne_step hx_ne_neg_step
    hxhalf_pos hxhalf_neg
  have heq : estimateAxis β₁₀ step m₀ m_plus m_minus σ_sq = α₁ := by
    rw [estimateAxis_def, candidateRootPlus₁_def, candidateRootPlus₂_def,
      candidateRootMinus₁_def, candidateRootMinus₂_def, hr_plus, hr_minus]
    linarith [hmain.1]
  refine ⟨heq, ?_⟩
  -- Prove `ContinuousAt` of each candidate root at `(m₀, m_plus, m_minus)`.
  have hpi : 0 < Real.pi := Real.pi_pos
  have hKx : 0 < electricalSize Lx lam := by rw [electricalSize_def]; positivity
  have hKy : 0 < electricalSize Ly lam := by rw [electricalSize_def]; positivity
  have hy0 : α₂ - β₂₀ ≠ 0 := by intro h0; exact hy_nonint 0 (by simp [h0])
  have hmp_sub_ne : m_plus - σ_sq ≠ 0 := by
    dsimp [m_plus]
    rw [expectedRSS_def, add_sub_cancel_right]
    refine mul_ne_zero hP.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
    rw [farFieldChannel_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · refine div_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr hF).ne' hlam.ne')
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.ofReal_ne_zero.mpr (mul_pos hLx hLy).ne'
    · have hx1 : α₁ - (β₁₀ + step) ≠ 0 := by
        intro h0
        apply hx_nonint k
        have hstep_eq : α₁ - β₁₀ = step := by linarith
        rw [hstep_eq, hstep_int]
      have ha1 : electricalSize Lx lam * Real.pi * (α₁ - (β₁₀ + step)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hKx.ne' hpi.ne') hx1
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [Real.sinc_of_ne_zero ha1]
      refine div_ne_zero (fun hsin ↦ ?_) ha1
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      apply hx_nonint (m + k)
      have h1 : electricalSize Lx lam * (α₁ - (β₁₀ + step)) = m :=
        mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      push_cast; linarith
    · have ha2 : electricalSize Ly lam * Real.pi * (α₂ - β₂₀) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hKy.ne' hpi.ne') hy0
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [Real.sinc_of_ne_zero ha2]
      refine div_ne_zero ?_ ha2
      convert sin_ne_zero_of_div_pi_not_int hy_nonint using 2
      ring
  have hmm_sub_ne : m_minus - σ_sq ≠ 0 := by
    dsimp [m_minus]
    rw [expectedRSS_def, add_sub_cancel_right]
    refine mul_ne_zero hP.ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_))
    rw [farFieldChannel_def]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · refine div_ne_zero (mul_ne_zero ?_ (Complex.exp_ne_zero _)) ?_
      · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Real.sqrt_pos.mpr hF).ne' hlam.ne')
      · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact Complex.ofReal_ne_zero.mpr (mul_pos hLx hLy).ne'
    · have hx2 : α₁ - (β₁₀ - step) ≠ 0 := by
        intro h0
        apply hx_nonint (-k)
        have hstep_eq : α₁ - β₁₀ = -step := by linarith
        rw [hstep_eq, hneg_step_int]
      have ha2 : electricalSize Lx lam * Real.pi * (α₁ - (β₁₀ - step)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hKx.ne' hpi.ne') hx2
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [Real.sinc_of_ne_zero ha2]
      refine div_ne_zero (fun hsin ↦ ?_) ha2
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
      apply hx_nonint (m - k)
      have h1 : electricalSize Lx lam * (α₁ - (β₁₀ - step)) = m :=
        mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      push_cast; linarith
    · have ha2 : electricalSize Ly lam * Real.pi * (α₂ - β₂₀) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hKy.ne' hpi.ne') hy0
      refine Complex.ofReal_ne_zero.mpr ?_
      rw [Real.sinc_of_ne_zero ha2]
      refine div_ne_zero ?_ ha2
      convert sin_ne_zero_of_div_pi_not_int hy_nonint using 2
      ring
  have hrp_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRatio q.1 q.2.1 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRatio_def]
    exact (((continuous_fst.sub continuous_const).continuousAt.div
      ((continuous_fst.comp continuous_snd).sub continuous_const).continuousAt hmp_sub_ne).abs).sqrt
  have hrm_cont : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRatio q.1 q.2.2 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRatio_def]
    exact (((continuous_fst.sub continuous_const).continuousAt.div
      ((continuous_snd.comp continuous_snd).sub continuous_const).continuousAt hmm_sub_ne).abs).sqrt
  have hrp_ne_one : 1 - candidateRatio m₀ m_plus σ_sq ≠ 0 := by
    rw [hr_plus]
    intro h0
    have habs : |1 - step / (α₁ - β₁₀)| = 1 := by linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h
    · have : step / (α₁ - β₁₀) = 0 := by linarith
      exact hstep ((div_eq_zero_iff.mp this).resolve_right hx0)
    · apply hxhalf_pos
      have : step / (α₁ - β₁₀) = 2 := by linarith
      have : step = 2 * (α₁ - β₁₀) := (div_eq_iff hx0).mp this
      linarith
  have hrm_ne_one : 1 - candidateRatio m₀ m_minus σ_sq ≠ 0 := by
    rw [hr_minus]
    intro h0
    have habs : |1 + step / (α₁ - β₁₀)| = 1 := by linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h | h
    · have : step / (α₁ - β₁₀) = 0 := by linarith
      exact hstep ((div_eq_zero_iff.mp this).resolve_right hx0)
    · apply hxhalf_neg
      have : step / (α₁ - β₁₀) = -2 := by linarith
      have : step = (-2) * (α₁ - β₁₀) := (div_eq_iff hx0).mp this
      linarith
  have hp1_nonneg : 0 ≤ candidateRatio m₀ m_plus σ_sq := Real.sqrt_nonneg _
  have hm1_nonneg : 0 ≤ candidateRatio m₀ m_minus σ_sq := Real.sqrt_nonneg _
  have hc1 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRootPlus₁ β₁₀ step q.1 q.2.1 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRootPlus₁_def]
    exact continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.add hrp_cont) (by linarith))
  have hc2 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRootPlus₂ β₁₀ step q.1 q.2.1 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRootPlus₂_def]
    exact continuousAt_const.add
      (continuousAt_const.div (continuousAt_const.sub hrp_cont) hrp_ne_one)
  have hc3 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRootMinus₁ β₁₀ step q.1 q.2.2 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRootMinus₁_def]
    exact continuousAt_const.sub
      (continuousAt_const.div (continuousAt_const.add hrm_cont) (by linarith))
  have hc4 : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ candidateRootMinus₂ β₁₀ step q.1 q.2.2 σ_sq)
      (m₀, m_plus, m_minus) := by
    simp only [candidateRootMinus₂_def]
    exact continuousAt_const.sub
      (continuousAt_const.div (continuousAt_const.sub hrm_cont) hrm_ne_one)
  have htuple : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦
      (candidateRootPlus₁ β₁₀ step q.1 q.2.1 σ_sq,
       candidateRootPlus₂ β₁₀ step q.1 q.2.1 σ_sq,
       candidateRootMinus₁ β₁₀ step q.1 q.2.2 σ_sq,
       candidateRootMinus₂ β₁₀ step q.1 q.2.2 σ_sq)) (m₀, m_plus, m_minus) :=
    hc1.prodMk (hc2.prodMk (hc3.prodMk hc4))
  set r₁ := candidateRatio m₀ m_plus σ_sq
  set r₂ := candidateRatio m₀ m_minus σ_sq
  set c₁ := candidateRootPlus₁ β₁₀ step m₀ m_plus σ_sq
  set c₂ := candidateRootPlus₂ β₁₀ step m₀ m_plus σ_sq
  set c₃ := candidateRootMinus₁ β₁₀ step m₀ m_minus σ_sq
  set c₄ := candidateRootMinus₂ β₁₀ step m₀ m_minus σ_sq
  have hunique :
      (c₁ = c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄) ∨
      (c₁ = c₄ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄) ∨
      (c₂ = c₃ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₄) ∨
      (c₂ = c₄ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃) := by
    simpa only [c₁, c₂, c₃, c₄, r₁, r₂, candidateRootPlus₁_def, candidateRootPlus₂_def,
      candidateRootMinus₁_def, candidateRootMinus₂_def, hr_plus, hr_minus] using hmain.2
  exact ContinuousAt.comp
    (g := fun p : ℝ × ℝ × ℝ × ℝ ↦ selectClosestMidpoint p.1 p.2.1 p.2.2.1 p.2.2.2)
    (f := fun q : ℝ × ℝ × ℝ ↦
      (candidateRootPlus₁ β₁₀ step q.1 q.2.1 σ_sq,
       candidateRootPlus₂ β₁₀ step q.1 q.2.1 σ_sq,
       candidateRootMinus₁ β₁₀ step q.1 q.2.2 σ_sq,
       candidateRootMinus₂ β₁₀ step q.1 q.2.2 σ_sq))
    (continuousAt_selectClosestMidpoint_of_unique_zero hunique) htuple

private lemma expectedRSS_swap_axes (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) :
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      expectedRSS F Ly Lx lam d₀ α₂ α₁ P σ_sq β₂ β₁ := by
  rw [expectedRSS_def, expectedRSS_def, farFieldChannel_def, farFieldChannel_def]
  congr 2
  have hcomm :
      ((Real.sqrt F * lam : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ)) /
          ((4 * Real.pi * d₀ : ℝ) : ℂ) *
        ((Lx * Ly : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁)) : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂)) : ℝ) : ℂ) =
      ((Real.sqrt F * lam : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((waveNumber lam * d₀ : ℝ) : ℂ)) /
          ((4 * Real.pi * d₀ : ℝ) : ℂ) *
        ((Ly * Lx : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Ly lam * Real.pi * (α₂ - β₂)) : ℝ) : ℂ) *
        ((Real.sinc (electricalSize Lx lam * Real.pi * (α₁ - β₁)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcomm]

/-- **Theorem 1 (`thm:actualmeansestimate`)**: When the expected RSS `μ(β₁, β₂)` is known at the
five exploration pairs in `ℬ` (`explorationSet β₁₀ β₂₀ v w`) under non-degenerate step sizes
`(v, w)`, the closed-form estimator `estimatePhaseShifts` recovers `(β₁*, β₂*) = (α₁, α₂)`
exactly. -/
theorem thm_actualmeansestimate
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    estimatePhaseShifts β₁₀ β₂₀ v w σ_sq
      (fun k : Fin 5 ↦
        let pair := explorationSet β₁₀ β₂₀ v w k
        expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2) = (α₁, α₂) := by
  have h1 := (estimateAxis_eq_and_continuousAt (σ_sq := σ_sq) hF hLx hLy hlam hd₀ hP
    hv hkx hx_nonint hy_nonint hxhalf_pos hxhalf_neg).1
  have h2 := (estimateAxis_eq_and_continuousAt (σ_sq := σ_sq) hF hLy hLx hlam hd₀ hP
    hw hky hy_nonint hx_nonint hyhalf_pos hyhalf_neg).1
  rw [estimatePhaseShifts_def]
  simp only [explorationSet_zero, explorationSet_one, explorationSet_two,
    explorationSet_three, explorationSet_four, clampUnit_eq_self hv_hi, clampUnit_eq_self hv_lo,
    clampUnit_eq_self hw_hi, clampUnit_eq_self hw_lo]
  ext
  · exact h1
  · dsimp only
    rw [expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀,
      expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ (β₂₀ + w),
      expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ (β₂₀ - w)]
    exact h2

/-- Continuity of `estimatePhaseShifts β₁₀ β₂₀ v w σ_sq` at the true expected RSS five-tuple
under the non-degeneracy conditions of Theorem 1. -/
theorem continuousAt_estimatePhaseShifts
    {F Lx Ly lam d₀ P σ_sq α₁ α₂ β₁₀ β₂₀ v w : ℝ} {kx ky : ℤ}
    (hF : 0 < F) (hLx : 0 < Lx) (hLy : 0 < Ly) (hlam : 0 < lam) (hd₀ : 0 < d₀) (hP : 0 < P)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hv_lo : |β₁₀ - v| ≤ 1) (hv_hi : |β₁₀ + v| ≤ 1)
    (hw_lo : |β₂₀ - w| ≤ 1) (hw_hi : |β₂₀ + w| ≤ 1)
    (hkx : electricalSize Lx lam * v = (kx : ℝ))
    (hky : electricalSize Ly lam * w = (ky : ℝ))
    (hx_nonint : ∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ))
    (hy_nonint : ∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ))
    (hxhalf_pos : α₁ - β₁₀ ≠ v / 2) (hxhalf_neg : α₁ - β₁₀ ≠ -(v / 2))
    (hyhalf_pos : α₂ - β₂₀ ≠ w / 2) (hyhalf_neg : α₂ - β₂₀ ≠ -(w / 2)) :
    ContinuousAt (estimatePhaseShifts β₁₀ β₂₀ v w σ_sq)
      (fun k : Fin 5 ↦
        let pair := explorationSet β₁₀ β₂₀ v w k
        expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2) := by
  have hc1 := (estimateAxis_eq_and_continuousAt (σ_sq := σ_sq) hF hLx hLy hlam hd₀ hP
    hv hkx hx_nonint hy_nonint hxhalf_pos hxhalf_neg).2
  have hc2 := (estimateAxis_eq_and_continuousAt (σ_sq := σ_sq) hF hLy hLx hlam hd₀ hP
    hw hky hy_nonint hx_nonint hyhalf_pos hyhalf_neg).2
  set μ_vec : Fin 5 → ℝ := fun k ↦
    let pair := explorationSet β₁₀ β₂₀ v w k
    expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
  have hproj1 : Continuous (fun m : Fin 5 → ℝ ↦ (m 0, m 1, m 2)) :=
    (continuous_apply 0).prodMk ((continuous_apply 1).prodMk (continuous_apply 2))
  have hproj2 : Continuous (fun m : Fin 5 → ℝ ↦ (m 0, m 3, m 4)) :=
    (continuous_apply 0).prodMk ((continuous_apply 3).prodMk (continuous_apply 4))
  have hc1_at : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ estimateAxis β₁₀ v q.1 q.2.1 q.2.2 σ_sq)
      (μ_vec 0, μ_vec 1, μ_vec 2) := by
    simpa only [μ_vec, explorationSet_zero, explorationSet_one, explorationSet_two,
      clampUnit_eq_self hv_hi, clampUnit_eq_self hv_lo] using hc1
  have hc2_at : ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ estimateAxis β₂₀ w q.1 q.2.1 q.2.2 σ_sq)
      (μ_vec 0, μ_vec 3, μ_vec 4) := by
    simpa only [μ_vec, explorationSet_zero, explorationSet_three, explorationSet_four,
      clampUnit_eq_self hw_hi, clampUnit_eq_self hw_lo,
      expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀,
      expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ (β₂₀ + w),
      expectedRSS_swap_axes F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ (β₂₀ - w)] using hc2
  have hcomp1 : ContinuousAt (fun m : Fin 5 → ℝ ↦ estimateAxis β₁₀ v (m 0) (m 1) (m 2) σ_sq)
      μ_vec :=
    ContinuousAt.comp
      (g := fun q : ℝ × ℝ × ℝ ↦ estimateAxis β₁₀ v q.1 q.2.1 q.2.2 σ_sq)
      (f := fun m : Fin 5 → ℝ ↦ (m 0, m 1, m 2))
      hc1_at hproj1.continuousAt
  have hcomp2 : ContinuousAt (fun m : Fin 5 → ℝ ↦ estimateAxis β₂₀ w (m 0) (m 3) (m 4) σ_sq)
      μ_vec :=
    ContinuousAt.comp
      (g := fun q : ℝ × ℝ × ℝ ↦ estimateAxis β₂₀ w q.1 q.2.1 q.2.2 σ_sq)
      (f := fun m : Fin 5 → ℝ ↦ (m 0, m 3, m 4))
      hc2_at hproj2.continuousAt
  have hest_fn : estimatePhaseShifts β₁₀ β₂₀ v w σ_sq =
      fun m : Fin 5 → ℝ ↦
        (estimateAxis β₁₀ v (m 0) (m 1) (m 2) σ_sq,
         estimateAxis β₂₀ w (m 0) (m 3) (m 4) σ_sq) :=
    funext fun m ↦ estimatePhaseShifts_def β₁₀ β₂₀ v w σ_sq m
  rw [hest_fn]
  exact hcomp1.prodMk hcomp2

end Papers.arxiv_2301_03371
