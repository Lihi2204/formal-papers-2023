module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Jafar, Omar Ajebbar, Elhoucien
   Elqorachi, "A Kannappan-sine addition law on semigroups", arXiv:2304.14146 (v1),
   https://arxiv.org/abs/2304.14146v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Mathlib.Topology.Algebra.Constructions
public import Papers.arxiv_2304_14146.Defs

import Mathlib.Topology.MetricSpace.Basic

/-!
# Formalization Notes Counterexamples

This module formalizes counterexamples on topological semigroups illustrating the boundary role of
the non-vanishing condition `f ≠ 0` in the topological continuity clauses of Proposition 4.3 and
Theorem 4.4 of Ahmed Jafar, Omar Ajebbar, and Elhoucien
Elqorachi, *A Kannappan-sine addition law on semigroups* (`arXiv:2304.14146v1`).

## Main declarations

- `Papers.arxiv_2304_14146.prop_t2_zero_continuity_counterexample`: on the multiplicative
  topological semigroup `(ℝ, *)` with `z₀ = 1`, `f = 0` is a continuous solution of
  `IsKannappanSpecialSineLaw 1 χ 0` for the discontinuous exponential
  `χ(x) = if x = 0 then 0 else 1`.
- `Papers.arxiv_2304_14146.thm_t1_zero_continuity_counterexample`: on the multiplicative
  topological semigroup `(ℝ, *)` with `z₀ = 0`, `(0, g)` solves `IsKannappanSineLaw 0 0 g` with `0`
  continuous and `g(x) = if x = 0 then 1 else 0` discontinuous.

## Source correspondence

- **Section 4, Proposition 4.3** (`\label{t2}`, lines 370–372, proof line 488):
  `prop_t2_zero_continuity_counterexample`.
- **Section 4, Theorem 4.4** (`\label{t1}`, lines 547–549, proof line 686):
  `thm_t1_zero_continuity_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2304_14146

section ContinuityBoundaryCounterexamples

/-- Indicator-like multiplicative character on `(ℝ, *)` vanishing only at `0`. -/
private noncomputable def realNonzeroChar (x : ℝ) : ℂ := by
  classical
  exact if x = 0 then 0 else 1

private lemma realNonzeroChar_zero : realNonzeroChar 0 = 0 := by
  classical
  simp [realNonzeroChar]

private lemma realNonzeroChar_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realNonzeroChar x = 1 := by
  classical
  simp [realNonzeroChar, hx]

private lemma realNonzeroChar_isExponential : IsExponential realNonzeroChar := by
  refine ⟨?_, ?_⟩
  · rw [isMultiplicative_iff]
    intro x y
    by_cases hx : x = 0
    · subst hx
      simp [realNonzeroChar_zero]
    · by_cases hy : y = 0
      · subst hy
        simp [realNonzeroChar_zero]
      · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
        simp [realNonzeroChar_of_ne_zero hx, realNonzeroChar_of_ne_zero hy,
          realNonzeroChar_of_ne_zero hxy]
  · intro h0
    have h1 := congrFun h0 (1 : ℝ)
    simp [realNonzeroChar_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0)] at h1

private lemma not_continuous_realNonzeroChar : ¬ Continuous realNonzeroChar := by
  intro hcont
  have hclosed : IsClosed (realNonzeroChar ⁻¹' ({1} : Set ℂ)) :=
    isClosed_singleton.preimage hcont
  have hpre : realNonzeroChar ⁻¹' ({1} : Set ℂ) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
    by_cases hx : x = 0
    · subst hx
      simp [realNonzeroChar_zero]
    · simp [realNonzeroChar_of_ne_zero hx, hx]
  rw [hpre, isClosed_compl_iff] at hclosed
  have h0 : (0 : ℝ) ∈ ({0} : Set ℝ) := Set.mem_singleton 0
  rw [Metric.isOpen_iff] at hclosed
  obtain ⟨ε, hε, hball⟩ := hclosed 0 h0
  have hpt : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have heq : ε / 2 = 0 := Set.mem_singleton_iff.1 (hball hpt)
  linarith

/-- Continuity boundary counterexample for the exponential-parameterized Kannappan-sine law:
on the topological semigroup `(ℝ, *)` with `z₀ = 1`, the zero function `f = 0` is continuous and
satisfies `IsKannappanSpecialSineLaw 1 χ 0` for the exponential `χ = realNonzeroChar` with
`χ 1 ≠ 0`, yet `χ` is not continuous (`f ≠ 0` is necessary for continuity of `χ`). -/
theorem prop_t2_zero_continuity_counterexample :
    ∃ (χ : ℝ → ℂ),
      IsExponential χ ∧
      χ (1 : ℝ) ≠ 0 ∧
      IsKannappanSpecialSineLaw (1 : ℝ) χ (0 : ℝ → ℂ) ∧
      Continuous (0 : ℝ → ℂ) ∧
      ¬ Continuous χ := by
  refine ⟨realNonzeroChar, realNonzeroChar_isExponential, ?_, ?_, continuous_zero,
    not_continuous_realNonzeroChar⟩
  · simp [realNonzeroChar_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0)]
  · rw [isKannappanSpecialSineLaw_iff]
    intro x y
    simp

/-- Point-mass function on `ℝ` equal to `1` at `0` and `0` elsewhere. -/
private noncomputable def realOriginBump (x : ℝ) : ℂ := by
  classical
  exact if x = 0 then 1 else 0

private lemma realOriginBump_zero : realOriginBump 0 = 1 := by
  classical
  simp [realOriginBump]

private lemma realOriginBump_of_ne_zero {x : ℝ} (hx : x ≠ 0) : realOriginBump x = 0 := by
  classical
  simp [realOriginBump, hx]

private lemma not_continuous_realOriginBump : ¬ Continuous realOriginBump := by
  intro hcont
  have hclosed : IsClosed (realOriginBump ⁻¹' ({(0 : ℂ)} : Set ℂ)) :=
    isClosed_singleton.preimage hcont
  have hpre : realOriginBump ⁻¹' ({(0 : ℂ)} : Set ℂ) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
    by_cases hx : x = 0
    · subst hx
      simp [realOriginBump_zero]
    · simp [realOriginBump_of_ne_zero hx, hx]
  rw [hpre, isClosed_compl_iff] at hclosed
  rw [Metric.isOpen_iff] at hclosed
  obtain ⟨δ, hδ, hb⟩ := hclosed 0 (Set.mem_singleton 0)
  have hp : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have heq : δ / 2 = 0 := Set.mem_singleton_iff.1 (hb hp)
  linarith

/-- Continuity boundary counterexample for the general Kannappan-sine addition law:
on the topological semigroup `(ℝ, *)` with `z₀ = 0`, the pair `(0, g)` where `g` is the indicator
of `{0}` solves `IsKannappanSineLaw 0 0 g` and `0` is continuous, yet `g` is not continuous (`f ≠ 0`
is necessary for continuity of `g`). -/
theorem thm_t1_zero_continuity_counterexample :
    ∃ (g : ℝ → ℂ),
      IsKannappanSineLaw (0 : ℝ) (0 : ℝ → ℂ) g ∧
      Continuous (0 : ℝ → ℂ) ∧
      ¬ Continuous g := by
  refine ⟨realOriginBump, ?_, continuous_zero, not_continuous_realOriginBump⟩
  rw [isKannappanSineLaw_iff]
  intro x y
  simp

end ContinuityBoundaryCounterexamples

end Papers.arxiv_2304_14146
