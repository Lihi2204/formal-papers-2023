module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Nietner, "Unifying (Quantum)
   Statistical and Parametrized (Quantum) Algorithms", arXiv:2310.17716,
   https://arxiv.org/abs/2310.17716. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Topology.MetricSpace.Basic

/-!
# Boostable Learning Problems and Exact Learning (Appendix A)

Formalization of Appendix A (`\label{app:boostable}`, `main.tex`,
lines 812–852) of Alexander Nietner, *Unifying (Quantum) Statistical and Parametrized (Quantum)
Algorithms* (`arXiv:2310.17716`).

## Main definitions

* `Papers.arxiv_2310_17716.paramSet`: the parameter interval `I = [ε₀, ε₁]` (or `[ε₀, ∞)` when
  `ε₁ = ⊤`) from Definition A.1 (`def:boostablelearning`).
* `Papers.arxiv_2310_17716.boostedParam`: the rescaled accuracy parameter
  `c * min ε (c⁻¹ * ε₁)`.
* `Papers.arxiv_2310_17716.IsBoostableWith`, `Papers.arxiv_2310_17716.IsBoostable`,
  `Papers.arxiv_2310_17716.IsExactLearningProblem`: Definition A.1 (`def:boostablelearning`).
* `Papers.arxiv_2310_17716.decisionProblem`: the decision problem `Dec(S, s*)` from Example A.1.
* `Papers.arxiv_2310_17716.metricOpenBallProblem`,
  `Papers.arxiv_2310_17716.metricClosedBallProblem`: metric-ball learning problems from
  Example A.1.
* `Papers.arxiv_2310_17716.pacLearningOpenProblem`,
  `Papers.arxiv_2310_17716.pacLearningClosedProblem`,
  `Papers.arxiv_2310_17716.sqDisagreementClosedProblem`: PAC learning problems linked to
  `Cslib.MachineLearning.PACLearning.error` and
  `Cslib.MachineLearning.StatisticalQuery.disagreement`.

## Main results

* `Papers.arxiv_2310_17716.isExactLearningProblem_iff_eq_of_nonempty_inter`: equivalence of
  exactness (`c = 1`) with pairwise equality or disjointness of solution sets.
* `Papers.arxiv_2310_17716.isBoostable_singleton_iff_isExact`: equivalence of the special case
  `ε₀ = ε₁ < ⊤` with exactness (`c = 1`).
* `Papers.arxiv_2310_17716.isExactLearningProblem_decisionProblem`: `Dec(S, s*)` is an exact
  learning problem (Example A.1).
* `Papers.arxiv_2310_17716.not_isBoostable_metricOpenBall_Icc_one_real` and
  `Papers.arxiv_2310_17716.not_isBoostable_metricOpenBall_Icc_one_unitDiam`: counterexamples
  showing strict open metric balls `< ε` on `[0, 1]` fail boostability for unbounded metrics and
  even for diameter-`1` metrics.
* `Papers.arxiv_2310_17716.isBoostableWith_three_metricOpenBall_top`,
  `Papers.arxiv_2310_17716.isBoostableWith_three_metricClosedBall`,
  `Papers.arxiv_2310_17716.isBoostableWith_three_metricOpenBall_of_lt`: boostability with `c = 3`
  via the triangle inequality (Example A.1).
* `Papers.arxiv_2310_17716.isBoostableWith_three_pacLearningOpen_top`,
  `Papers.arxiv_2310_17716.isBoostableWith_three_pacLearningClosed_one`, and
  `Papers.arxiv_2310_17716.isBoostableWith_three_sqDisagreementClosed_one`: boostability of PAC
  learning (Example A.1).
-/

public section

open scoped ENNReal NNReal
open MeasureTheory Set

namespace Papers.arxiv_2310_17716

section BoostableDefinitions

/-- The parameter interval `I` of Definition A.1 (`def:boostablelearning`, `main.tex:821`):
`[ε₀, ε₁]` when `ε₁ < ⊤`, and `[ε₀, ⊤)` when `ε₁ = ⊤`. -/
noncomputable def paramSet (ε₀ ε₁ : ℝ≥0∞) : Set ℝ≥0∞ :=
  if ε₁ = ⊤ then Set.Ico ε₀ ⊤ else Set.Icc ε₀ ε₁

/-- Characterization of membership in `paramSet` for finite upper endpoint `ε₁ ≠ ⊤`. -/
theorem mem_paramSet_of_ne_top {ε₀ ε₁ ε : ℝ≥0∞} (h₁ : ε₁ ≠ ⊤) :
    ε ∈ paramSet ε₀ ε₁ ↔ ε₀ ≤ ε ∧ ε ≤ ε₁ := by
  simp [paramSet, h₁]

/-- Characterization of membership in `paramSet` for infinite upper endpoint `ε₁ = ⊤`. -/
theorem mem_paramSet_top {ε₀ ε : ℝ≥0∞} :
    ε ∈ paramSet ε₀ ⊤ ↔ ε₀ ≤ ε ∧ ε < ⊤ := by
  simp [paramSet]

/-- Every element of `paramSet ε₀ ε₁` lies between `ε₀` and `ε₁`. -/
theorem paramSet_subset_Icc (ε₀ ε₁ : ℝ≥0∞) : paramSet ε₀ ε₁ ⊆ Set.Icc ε₀ ε₁ := by
  intro ε hε
  by_cases h₁ : ε₁ = ⊤
  · subst h₁
    rw [mem_paramSet_top] at hε
    exact ⟨hε.1, le_top⟩
  · rw [mem_paramSet_of_ne_top h₁] at hε
    exact hε

/-- The rescaled accuracy parameter `c * min(ε, c⁻¹ * ε₁)` appearing in Definition A.1
(`def:boostablelearning`, `main.tex:827–829`). -/
noncomputable def boostedParam (ε₁ : ℝ≥0∞) (c : ℝ≥0) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  (c : ℝ≥0∞) * min ε ((c : ℝ≥0∞)⁻¹ * ε₁)

/-- For `c ≠ 0`, `boostedParam ε₁ c ε` simplifies to `min (c * ε) ε₁`. -/
theorem boostedParam_eq_min {ε₁ ε : ℝ≥0∞} {c : ℝ≥0} (hc : c ≠ 0) :
    boostedParam ε₁ c ε = min ((c : ℝ≥0∞) * ε) ε₁ := by
  have hc0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc
  have hct : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  unfold boostedParam
  rcases le_total ε ((c : ℝ≥0∞)⁻¹ * ε₁) with h | h
  · have hmul : (c : ℝ≥0∞) * ε ≤ ε₁ := by
      calc (c : ℝ≥0∞) * ε ≤ (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * ε₁) := mul_le_mul_right h _
        _ = ε₁ := ENNReal.mul_inv_cancel_left hc0 hct
    rw [min_eq_left h, min_eq_left hmul]
  · have hmul : ε₁ ≤ (c : ℝ≥0∞) * ε := by
      calc ε₁ = (c : ℝ≥0∞) * ((c : ℝ≥0∞)⁻¹ * ε₁) := (ENNReal.mul_inv_cancel_left hc0 hct).symm
        _ ≤ (c : ℝ≥0∞) * ε := mul_le_mul_right h _
    rw [min_eq_right h, min_eq_right hmul, ENNReal.mul_inv_cancel_left hc0 hct]

/-- When `ε₁ = ⊤` and `c ≠ 0`, `boostedParam ⊤ c ε = c * ε`. -/
@[simp]
theorem boostedParam_top {ε : ℝ≥0∞} {c : ℝ≥0} (hc : c ≠ 0) :
    boostedParam ⊤ c ε = (c : ℝ≥0∞) * ε := by
  rw [boostedParam_eq_min hc, min_eq_left le_top]

/-- When `c = 1` and `ε ≤ ε₁`, `boostedParam ε₁ 1 ε = ε`. -/
@[simp]
theorem boostedParam_one {ε₁ ε : ℝ≥0∞} (hε : ε ≤ ε₁) :
    boostedParam ε₁ 1 ε = ε := by
  rw [boostedParam_eq_min one_ne_zero]
  simp [hε]

/-- For `1 ≤ c` and `ε ∈ paramSet ε₀ ε₁`, the rescaled parameter `boostedParam ε₁ c ε` remains
inside `paramSet ε₀ ε₁`. -/
theorem boostedParam_mem {ε₀ ε₁ ε : ℝ≥0∞} {c : ℝ≥0} (hc : 1 ≤ c) (hε : ε ∈ paramSet ε₀ ε₁) :
    boostedParam ε₁ c ε ∈ paramSet ε₀ ε₁ := by
  have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
  have hc1 : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast hc
  have hle_mul : ε ≤ (c : ℝ≥0∞) * ε := by
    calc ε = 1 * ε := (one_mul ε).symm
      _ ≤ (c : ℝ≥0∞) * ε := mul_le_mul_left hc1 ε
  rw [boostedParam_eq_min hc0]
  by_cases h₁ : ε₁ = ⊤
  · subst h₁
    rw [mem_paramSet_top] at hε ⊢
    rw [min_eq_left le_top]
    exact ⟨le_trans hε.1 hle_mul, ENNReal.mul_lt_top ENNReal.coe_lt_top hε.2⟩
  · rw [mem_paramSet_of_ne_top h₁] at hε ⊢
    exact ⟨le_min (le_trans hε.1 hle_mul) (le_trans hε.1 hε.2), min_le_right _ _⟩

/-- A parameter family of learning problems `Z : ℝ≥0∞ → S → Set T` over `paramSet ε₀ ε₁` is
*boostable with constant `c`* (`c ≥ 1`) if overlapping solution sets at scale `ε` merge into
`Z (boostedParam ε₁ c ε) s` (Definition A.1, `def:boostablelearning`, `main.tex:820–829`). -/
def IsBoostableWith {S T : Type*} (Z : ℝ≥0∞ → S → Set T) (ε₀ ε₁ : ℝ≥0∞) (c : ℝ≥0) : Prop :=
  1 ≤ c ∧ ∀ ε ∈ paramSet ε₀ ε₁, ∀ s r : S,
    (Z ε s ∩ Z ε r).Nonempty → Z ε r ∪ Z ε s ⊆ Z (boostedParam ε₁ c ε) s

/-- A parameter family of learning problems `Z` over `paramSet ε₀ ε₁` is *boostable* if it is
boostable with some constant `c ≥ 1` (Definition A.1, `def:boostablelearning`, `main.tex:823`). -/
def IsBoostable {S T : Type*} (Z : ℝ≥0∞ → S → Set T) (ε₀ ε₁ : ℝ≥0∞) : Prop :=
  ∃ c : ℝ≥0, IsBoostableWith Z ε₀ ε₁ c

/-- An *exact learning problem* is the `c = 1` special case of a boostable learning problem
(Definition A.1, `def:boostablelearning`, `main.tex:830`). -/
def IsExactLearningProblem {S T : Type*} (Z : ℝ≥0∞ → S → Set T) (ε₀ ε₁ : ℝ≥0∞) : Prop :=
  IsBoostableWith Z ε₀ ε₁ 1

/-- Every exact learning problem is boostable (with constant `c = 1`). -/
theorem IsExactLearningProblem.isBoostable {S T : Type*} {Z : ℝ≥0∞ → S → Set T}
    {ε₀ ε₁ : ℝ≥0∞} (h : IsExactLearningProblem Z ε₀ ε₁) : IsBoostable Z ε₀ ε₁ :=
  ⟨1, h⟩

/-- A parameter family of learning problems is exact (`c = 1`) if and only if for every parameter
`ε ∈ paramSet ε₀ ε₁`, overlapping solution sets are equal (so solution sets partition the
nonempty instances). -/
theorem isExactLearningProblem_iff_eq_of_nonempty_inter {S T : Type*}
    {Z : ℝ≥0∞ → S → Set T} {ε₀ ε₁ : ℝ≥0∞} :
    IsExactLearningProblem Z ε₀ ε₁ ↔
      ∀ ε ∈ paramSet ε₀ ε₁, ∀ s r : S, (Z ε s ∩ Z ε r).Nonempty → Z ε r = Z ε s := by
  constructor
  · intro ⟨_, hZ⟩ ε hε s r hne
    have hεle : ε ≤ ε₁ := (paramSet_subset_Icc ε₀ ε₁ hε).2
    have h1 : Z ε r ⊆ Z ε s := by
      have hsub := hZ ε hε s r hne
      rw [boostedParam_one hεle] at hsub
      exact Set.subset_union_left.trans hsub
    have h2 : Z ε s ⊆ Z ε r := by
      have hne' : (Z ε r ∩ Z ε s).Nonempty := by rwa [Set.inter_comm]
      have hsub := hZ ε hε r s hne'
      rw [boostedParam_one hεle] at hsub
      exact Set.subset_union_left.trans hsub
    exact Set.Subset.antisymm h1 h2
  · intro h
    refine ⟨le_rfl, fun ε hε s r hne ↦ ?_⟩
    have hεle : ε ≤ ε₁ := (paramSet_subset_Icc ε₀ ε₁ hε).2
    rw [boostedParam_one hεle, h ε hε s r hne, Set.union_self]

/-- On a singleton finite parameter interval `ε₀ = ε₁ < ⊤`, boostability for any `c ≥ 1` is
equivalent to exactness (`c = 1`), formalizing the equivalence noted in Definition A.1
(`def:boostablelearning`, `main.tex:830`). -/
theorem isBoostable_singleton_iff_isExact {S T : Type*} {Z : ℝ≥0∞ → S → Set T}
    {ε₀ : ℝ≥0∞} (h₀ : ε₀ ≠ ⊤) :
    IsBoostable Z ε₀ ε₀ ↔ IsExactLearningProblem Z ε₀ ε₀ := by
  constructor
  · rintro ⟨c, hc, hZ⟩
    have hc0 : c ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hc)
    have hc1 : (1 : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by exact_mod_cast hc
    refine ⟨le_rfl, fun ε hε s r hne ↦ ?_⟩
    rw [mem_paramSet_of_ne_top h₀] at hε
    have hεeq : ε = ε₀ := le_antisymm hε.2 hε.1
    subst hεeq
    have hsub := hZ ε ((mem_paramSet_of_ne_top h₀).mpr ⟨le_rfl, le_rfl⟩) s r hne
    have hboost : boostedParam ε c ε = ε := by
      rw [boostedParam_eq_min hc0, min_eq_right]
      calc ε = 1 * ε := (one_mul ε).symm
        _ ≤ (c : ℝ≥0∞) * ε := mul_le_mul_left hc1 ε
    rw [hboost] at hsub
    rw [boostedParam_one le_rfl]
    exact hsub
  · exact IsExactLearningProblem.isBoostable

end BoostableDefinitions

section DecisionExample

/-- The decision problem `Dec(S, s*)` from Example A.1 (`main.tex:846`): maps elements of `S`
to `{true}` and `s*` to `{false}` (requiring `s* ∉ S` for well-separated classes). -/
def decisionProblem {U : Type*} (S : Set U) (sStar : U) (s : U) : Set Bool :=
  {b : Bool | (b = true ∧ s ∈ S) ∨ (b = false ∧ s = sStar)}

/-- Example A.1 (Part 1, `main.tex:846`): for any `S ⊆ U` and `s* ∉ S`, the decision problem
`Dec(S, s*)` (as a constant parameter family over any interval `paramSet ε₀ ε₁`) is an exact
learning problem. -/
theorem isExactLearningProblem_decisionProblem {U : Type*} (S : Set U) (sStar : U)
    (hsStar : sStar ∉ S) (ε₀ ε₁ : ℝ≥0∞) :
    IsExactLearningProblem (fun _ ↦ decisionProblem S sStar) ε₀ ε₁ := by
  rw [isExactLearningProblem_iff_eq_of_nonempty_inter]
  intro _ _ s r ⟨b, hbs, hbr⟩
  ext x
  simp only [decisionProblem, mem_ofPred_eq] at hbs hbr ⊢
  rcases hbs with ⟨rfl, hsS⟩ | ⟨rfl, rfl⟩
  · rcases hbr with ⟨_, hrS⟩ | ⟨hfalse, _⟩
    · have hsne : s ≠ sStar := fun h ↦ hsStar (h ▸ hsS)
      have hrne : r ≠ sStar := fun h ↦ hsStar (h ▸ hrS)
      simp [hsS, hrS, hsne, hrne]
    · simp at hfalse
  · rcases hbr with ⟨htrue, _⟩ | ⟨_, rfl⟩
    · simp at htrue
    · rfl

end DecisionExample

section MetricBallExamples

/-- Open metric-ball learning problem `Z^ε(s) = {t ∈ T | d(t, f(s)) < ε}` from Example A.1
(`main.tex:847`). -/
def metricOpenBallProblem {S T : Type*} [PseudoMetricSpace T] (f : S → T)
    (ε : ℝ≥0∞) (s : S) : Set T :=
  {t : T | edist t (f s) < ε}

/-- Closed metric-ball learning problem `Z^ε(s) = {t ∈ T | d(t, f(s)) ≤ ε}`, used to handle the
boundary `ε₁ = 1` on bounded-diameter metric spaces. -/
def metricClosedBallProblem {S T : Type*} [PseudoMetricSpace T] (f : S → T)
    (ε : ℝ≥0∞) (s : S) : Set T :=
  {t : T | edist t (f s) ≤ ε}

/-- Counterexample (Formalization Note on Example A.1, `main.tex:847`): on an unbounded metric
space (`ℝ`, with `f = id`), the open metric-ball problem `{t | d(t, s) < ε}` is **not** boostable
over the bounded parameter set `I = [0, 1]`, because for `ε = 1/2` the triangle inequality yields
distances up to `3/2 > 1 ≥ c * min(ε, c⁻¹ * 1)`. -/
theorem not_isBoostable_metricOpenBall_Icc_one_real :
    ¬ IsBoostable (metricOpenBallProblem (id : ℝ → ℝ)) 0 1 := by
  rintro ⟨c, hc, hZ⟩
  have hε : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∈ paramSet 0 1 := by
    rw [mem_paramSet_of_ne_top ENNReal.one_ne_top]
    refine ⟨bot_le, ?_⟩
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
  have hne : (metricOpenBallProblem id ((1 / 2 : ℝ≥0) : ℝ≥0∞) (0 : ℝ) ∩
      metricOpenBallProblem id ((1 / 2 : ℝ≥0) : ℝ≥0∞) (4 / 5 : ℝ)).Nonempty := by
    refine ⟨(2 / 5 : ℝ), ?_, ?_⟩
    · change edist (2 / 5 : ℝ) 0 < ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by norm_num)]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · change edist (2 / 5 : ℝ) (4 / 5) < ((1 / 2 : ℝ≥0) : ℝ≥0∞)
      rw [edist_dist, Real.dist_eq, show (2 / 5 : ℝ) - 4 / 5 = -(2 / 5) by norm_num,
        abs_neg, abs_of_pos (by norm_num)]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hmem : (6 / 5 : ℝ) ∈ metricOpenBallProblem id ((1 / 2 : ℝ≥0) : ℝ≥0∞) (4 / 5 : ℝ) := by
    change edist (6 / 5 : ℝ) (4 / 5) < ((1 / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, Real.dist_eq, show (6 / 5 : ℝ) - 4 / 5 = 2 / 5 by norm_num,
      abs_of_pos (by norm_num)]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsub := hZ _ hε (0 : ℝ) (4 / 5 : ℝ) hne (Or.inl hmem)
  have hle : boostedParam 1 c ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [boostedParam_eq_min (ne_of_gt (lt_of_lt_of_le zero_lt_one hc))]
    exact min_le_right _ _
  have hlt1 : edist (6 / 5 : ℝ) 0 < 1 := lt_of_lt_of_le hsub hle
  rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by norm_num), ← ENNReal.ofReal_one] at hlt1
  have hbad : (6 / 5 : ℝ) < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hlt1
  linarith

/-- Counterexample (Formalization Note on Example A.1, `main.tex:847`): even for a metric space of
diameter `1` (`Set.Icc (0 : ℝ) 1`), strict open metric balls `{t | d(t, f(s)) < ε}` fail
boostability over `I = [0, 1]`, because `d(1, 0) = 1` is not strictly less than
`c * min(ε, c⁻¹ * 1) ≤ 1`. -/
theorem not_isBoostable_metricOpenBall_Icc_one_unitDiam :
    ¬ IsBoostable (metricOpenBallProblem (id : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1)) 0 1 := by
  rintro ⟨c, hc, hZ⟩
  let s0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let r0 : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hε : ((3 / 4 : ℝ≥0) : ℝ≥0∞) ∈ paramSet 0 1 := by
    rw [mem_paramSet_of_ne_top ENNReal.one_ne_top]
    refine ⟨bot_le, ?_⟩
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    norm_num
  have hne : (metricOpenBallProblem id ((3 / 4 : ℝ≥0) : ℝ≥0∞) s0 ∩
      metricOpenBallProblem id ((3 / 4 : ℝ≥0) : ℝ≥0∞) r0).Nonempty := by
    refine ⟨r0, ?_, ?_⟩
    · change edist r0 s0 < ((3 / 4 : ℝ≥0) : ℝ≥0∞)
      rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
      simp only [r0, s0, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
    · change edist r0 r0 < ((3 / 4 : ℝ≥0) : ℝ≥0∞)
      rw [edist_self]
      exact ENNReal.coe_pos.mpr (by norm_num)
  have hmem : t0 ∈ metricOpenBallProblem id ((3 / 4 : ℝ≥0) : ℝ≥0∞) r0 := by
    change edist t0 r0 < ((3 / 4 : ℝ≥0) : ℝ≥0∞)
    rw [edist_dist, Subtype.dist_eq, Real.dist_eq]
    simp only [t0, r0, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have hsub := hZ _ hε s0 r0 hne (Or.inl hmem)
  have hle : boostedParam 1 c ((3 / 4 : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [boostedParam_eq_min (ne_of_gt (lt_of_lt_of_le zero_lt_one hc))]
    exact min_le_right _ _
  have hlt1 : edist t0 s0 < 1 := lt_of_lt_of_le hsub hle
  rw [edist_dist, Subtype.dist_eq, Real.dist_eq] at hlt1
  simp only [t0, s0, sub_zero, abs_one, ENNReal.ofReal_one] at hlt1
  exact lt_irrefl 1 hlt1

private lemma one_le_three_ennreal : (1 : ℝ≥0∞) ≤ ((3 : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
  norm_num

private lemma add_add_eq_three_mul (ε : ℝ≥0∞) : ε + ε + ε = ((3 : ℝ≥0) : ℝ≥0∞) * ε := by
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 1 + 1 + 1 := by norm_num
  rw [h3, add_mul, add_mul, one_mul]

private lemma lt_three_mul_of_lt {a ε : ℝ≥0∞} (h : a < ε) : a < ((3 : ℝ≥0) : ℝ≥0∞) * ε :=
  calc a < ε := h
    _ = 1 * ε := (one_mul ε).symm
    _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) * ε := mul_le_mul_left one_le_three_ennreal ε

private lemma le_three_mul_of_le {a ε : ℝ≥0∞} (h : a ≤ ε) : a ≤ ((3 : ℝ≥0) : ℝ≥0∞) * ε :=
  calc a ≤ ε := h
    _ = 1 * ε := (one_mul ε).symm
    _ ≤ ((3 : ℝ≥0) : ℝ≥0∞) * ε := mul_le_mul_left one_le_three_ennreal ε

private lemma edist_lt_three_mul_of_inter {T : Type*} [PseudoMetricSpace T]
    {ε : ℝ≥0∞} {x y z w : T}
    (h1 : edist x y < ε) (h2 : edist w y < ε) (h3 : edist w z < ε) :
    edist x z < ((3 : ℝ≥0) : ℝ≥0∞) * ε :=
  calc edist x z
      ≤ edist x y + edist y z := edist_triangle _ _ _
    _ ≤ edist x y + (edist y w + edist w z) := add_le_add_right (edist_triangle _ _ _) _
    _ = edist x y + edist w y + edist w z := by rw [edist_comm y w, add_assoc]
    _ < ε + ε + ε := ENNReal.add_lt_add (ENNReal.add_lt_add h1 h2) h3
    _ = ((3 : ℝ≥0) : ℝ≥0∞) * ε := add_add_eq_three_mul ε

private lemma edist_le_three_mul_of_inter {T : Type*} [PseudoMetricSpace T]
    {ε : ℝ≥0∞} {x y z w : T}
    (h1 : edist x y ≤ ε) (h2 : edist w y ≤ ε) (h3 : edist w z ≤ ε) :
    edist x z ≤ ((3 : ℝ≥0) : ℝ≥0∞) * ε :=
  calc edist x z
      ≤ edist x y + edist y z := edist_triangle _ _ _
    _ ≤ edist x y + (edist y w + edist w z) := add_le_add_right (edist_triangle _ _ _) _
    _ = edist x y + edist w y + edist w z := by rw [edist_comm y w, add_assoc]
    _ ≤ ε + ε + ε := add_le_add (add_le_add h1 h2) h3
    _ = ((3 : ℝ≥0) : ℝ≥0∞) * ε := add_add_eq_three_mul ε

/-- Example A.1 (Part 2, `main.tex:847`, unbounded parameter interval `I = [ε₀, ∞)`):
for any pseudometric space `T` and any target map `f : S → T`, the open metric-ball learning
problem `{t | d(t, f(s)) < ε}` is boostable with constant `c = 3` by the triangle inequality. -/
theorem isBoostableWith_three_metricOpenBall_top {S T : Type*} [PseudoMetricSpace T]
    (f : S → T) (ε₀ : ℝ≥0∞) :
    IsBoostableWith (metricOpenBallProblem f) ε₀ ⊤ 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨t₀, ht₀s, ht₀r⟩ t ht ↦ ?_⟩
  rw [boostedParam_top (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change edist t (f s) < ((3 : ℝ≥0) : ℝ≥0∞) * ε
  rcases ht with htr | hts
  · exact edist_lt_three_mul_of_inter htr ht₀r ht₀s
  · exact lt_three_mul_of_lt hts

/-- Example A.1 (Part 2, `main.tex:847`, bounded diameter with closed balls): for any pseudometric
space `T` of diameter at most `ε₁` and any `f : S → T`, the closed metric-ball learning problem
`{t | d(t, f(s)) ≤ ε}` is boostable over `paramSet ε₀ ε₁` with constant `c = 3`. -/
theorem isBoostableWith_three_metricClosedBall {S T : Type*} [PseudoMetricSpace T]
    (f : S → T) {ε₀ ε₁ : ℝ≥0∞} (hdiam : ∀ t₁ t₂ : T, edist t₁ t₂ ≤ ε₁) :
    IsBoostableWith (metricClosedBallProblem f) ε₀ ε₁ 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨t₀, ht₀s, ht₀r⟩ t ht ↦ ?_⟩
  rw [boostedParam_eq_min (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change edist t (f s) ≤ min (((3 : ℝ≥0) : ℝ≥0∞) * ε) ε₁
  refine le_min ?_ (hdiam t (f s))
  rcases ht with htr | hts
  · exact edist_le_three_mul_of_inter htr ht₀r ht₀s
  · exact le_three_mul_of_le hts

/-- Example A.1 (Part 2, `main.tex:847`, strict diameter bound with open balls): if every pair of
points in `T` has distance strictly less than `ε₁`, then the open metric-ball learning problem
`{t | d(t, f(s)) < ε}` is boostable over `paramSet ε₀ ε₁` with constant `c = 3`. -/
theorem isBoostableWith_three_metricOpenBall_of_lt {S T : Type*} [PseudoMetricSpace T]
    (f : S → T) {ε₀ ε₁ : ℝ≥0∞} (hdiam : ∀ t₁ t₂ : T, edist t₁ t₂ < ε₁) :
    IsBoostableWith (metricOpenBallProblem f) ε₀ ε₁ 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨t₀, ht₀s, ht₀r⟩ t ht ↦ ?_⟩
  rw [boostedParam_eq_min (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change edist t (f s) < min (((3 : ℝ≥0) : ℝ≥0∞) * ε) ε₁
  refine lt_min ?_ (hdiam t (f s))
  rcases ht with htr | hts
  · exact edist_lt_three_mul_of_inter htr ht₀r ht₀s
  · exact lt_three_mul_of_lt hts

end MetricBallExamples

section PACLearningExample

/-- The disagreement error `μ {x | h x ≠ c x}` equals `Cslib.MachineLearning.PACLearning.error`
under the realizable joint distribution `μ.map (fun x ↦ (x, c x))`. -/
theorem pacLearning_error_map_graph_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (c h : α → β) (hc : Measurable c)
    (hset : MeasurableSet {p : α × β | h p.1 ≠ p.2}) :
    Cslib.MachineLearning.PACLearning.error (μ.map (fun x ↦ (x, c x))) h =
      μ {x : α | h x ≠ c x} := by
  have hm : Measurable (fun x : α ↦ (x, c x)) := measurable_id.prodMk hc
  exact Measure.map_apply hm hset

/-- Realizable PAC learning problem (open balls) over a concept class `C` and marginal measure `μ`:
a hypothesis `h` is a valid `ε`-solution for `c ∈ C` if `μ {x | h x ≠ c x} < ε`. -/
noncomputable def pacLearningOpenProblem {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (C : Cslib.MachineLearning.PACLearning.ConceptClass α β)
    (ε : ℝ≥0∞) (c : C) : Set (α → β) :=
  {h : α → β | μ {x : α | h x ≠ c.1 x} < ε}

/-- Realizable PAC learning problem (closed balls) over a concept class `C` and marginal measure
`μ`: a hypothesis `h` is a valid `ε`-solution for `c ∈ C` if `μ {x | h x ≠ c x} ≤ ε`. -/
noncomputable def pacLearningClosedProblem {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (C : Cslib.MachineLearning.PACLearning.ConceptClass α β)
    (ε : ℝ≥0∞) (c : C) : Set (α → β) :=
  {h : α → β | μ {x : α | h x ≠ c.1 x} ≤ ε}

private lemma measure_ne_triangle {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h : α → β) :
    μ {x : α | f x ≠ h x} ≤ μ {x : α | f x ≠ g x} + μ {x : α | g x ≠ h x} := by
  have hsub : {x : α | f x ≠ h x} ⊆ {x : α | f x ≠ g x} ∪ {x : α | g x ≠ h x} := by
    intro x hx
    by_cases hfg : f x = g x
    · refine Or.inr ?_
      change g x ≠ h x
      rw [← hfg]
      exact hx
    · exact Or.inl hfg
  exact (measure_mono hsub).trans (measure_union_le _ _)

private lemma measure_ne_triple {α β : Type*} [MeasurableSpace α] (μ : Measure α)
    (h r h₀ s : α → β) :
    μ {x : α | h x ≠ s x} ≤
      μ {x : α | h x ≠ r x} + μ {x : α | h₀ x ≠ r x} + μ {x : α | h₀ x ≠ s x} := by
  have hsym : {x : α | r x ≠ h₀ x} = {x : α | h₀ x ≠ r x} := by ext x; exact ne_comm
  calc μ {x : α | h x ≠ s x}
      ≤ μ {x : α | h x ≠ r x} + μ {x : α | r x ≠ s x} := measure_ne_triangle μ h r s
    _ ≤ μ {x : α | h x ≠ r x} + (μ {x : α | r x ≠ h₀ x} + μ {x : α | h₀ x ≠ s x}) :=
        add_le_add_right (measure_ne_triangle μ r h₀ s) _
    _ = μ {x : α | h x ≠ r x} + μ {x : α | h₀ x ≠ r x} + μ {x : α | h₀ x ≠ s x} := by
        rw [hsym, add_assoc]

/-- Example A.1 (Part 3, `main.tex:848`): realizable PAC learning (with open error balls on
`I = [ε₀, ∞)`) is boostable with constant `c = 3` by subadditivity of the disagreement measure. -/
theorem isBoostableWith_three_pacLearningOpen_top {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) (C : Cslib.MachineLearning.PACLearning.ConceptClass α β) (ε₀ : ℝ≥0∞) :
    IsBoostableWith (pacLearningOpenProblem μ C) ε₀ ⊤ 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨h₀, hh₀s, hh₀r⟩ h hh ↦ ?_⟩
  rw [boostedParam_top (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change μ {x : α | h x ≠ s.1 x} < ((3 : ℝ≥0) : ℝ≥0∞) * ε
  rcases hh with hhr | hhs
  · exact lt_of_le_of_lt (measure_ne_triple μ h r.1 h₀ s.1)
      (by rw [← add_add_eq_three_mul]; exact ENNReal.add_lt_add (ENNReal.add_lt_add hhr hh₀r) hh₀s)
  · exact lt_three_mul_of_lt hhs

/-- Example A.1 (Part 3, `main.tex:848`): for any probability measure `μ`, realizable PAC learning
with closed error balls `{h | μ {x | h x ≠ c x} ≤ ε}` is boostable on `I = [ε₀, 1]` with constant
`c = 3`. -/
theorem isBoostableWith_three_pacLearningClosed_one {α β : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (C : Cslib.MachineLearning.PACLearning.ConceptClass α β) (ε₀ : ℝ≥0∞) :
    IsBoostableWith (pacLearningClosedProblem μ C) ε₀ 1 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨h₀, hh₀s, hh₀r⟩ h hh ↦ ?_⟩
  rw [boostedParam_eq_min (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change μ {x : α | h x ≠ s.1 x} ≤ min (((3 : ℝ≥0) : ℝ≥0∞) * ε) 1
  refine le_min ?_ prob_le_one
  rcases hh with hhr | hhs
  · exact (measure_ne_triple μ h r.1 h₀ s.1).trans
      (by rw [← add_add_eq_three_mul]; exact add_le_add (add_le_add hhr hh₀r) hh₀s)
  · exact le_three_mul_of_le hhs

/-- Closed-ball PAC learning problem over a finite domain `X` using
`Cslib.MachineLearning.StatisticalQuery.disagreement`. -/
noncomputable def sqDisagreementClosedProblem {X : Type} [Fintype X]
    (D : PMF X) (C : Cslib.MachineLearning.PACLearning.ConceptClass X Bool)
    (ε : ℝ≥0∞) (c : C) : Set (X → Bool) :=
  {h : X → Bool | ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h c.1) ≤ ε}

private lemma sq_disagreement_nonneg {X : Type} [Fintype X] (D : PMF X) (f g : X → Bool) :
    0 ≤ Cslib.MachineLearning.StatisticalQuery.disagreement D f g := by
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  split_ifs <;> norm_num

private lemma sq_disagreement_le_one {X : Type} [Fintype X] (D : PMF X) (f g : X → Bool) :
    Cslib.MachineLearning.StatisticalQuery.disagreement D f g ≤ 1 := by
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  calc ∑ x : X, (D x).toReal * (if f x = g x then (0 : ℝ) else 1)
      ≤ ∑ x : X, (D x).toReal := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        split_ifs
        · simp
        · simp
    _ = 1 := Cslib.Probability.PMF.sum_toReal D

private lemma sq_disagreement_comm {X : Type} [Fintype X] (D : PMF X) (f g : X → Bool) :
    Cslib.MachineLearning.StatisticalQuery.disagreement D f g =
      Cslib.MachineLearning.StatisticalQuery.disagreement D g f := by
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases h : f x = g x <;> simp [h, eq_comm]

private lemma sq_disagreement_triangle {X : Type} [Fintype X] (D : PMF X) (f g h : X → Bool) :
    Cslib.MachineLearning.StatisticalQuery.disagreement D f h ≤
      Cslib.MachineLearning.StatisticalQuery.disagreement D f g +
        Cslib.MachineLearning.StatisticalQuery.disagreement D g h := by
  unfold Cslib.MachineLearning.StatisticalQuery.disagreement
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  cases f x <;> cases g x <;> cases h x <;> simp

/-- Example A.1 (Part 3, finite SQ/PAC setting): `sqDisagreementClosedProblem` using
`Cslib.MachineLearning.StatisticalQuery.disagreement` is boostable on `I = [ε₀, 1]` with constant
`c = 3`. -/
theorem isBoostableWith_three_sqDisagreementClosed_one {X : Type} [Fintype X]
    (D : PMF X) (C : Cslib.MachineLearning.PACLearning.ConceptClass X Bool) (ε₀ : ℝ≥0∞) :
    IsBoostableWith (sqDisagreementClosedProblem D C) ε₀ 1 3 := by
  refine ⟨by norm_num, fun ε _ s r ⟨h₀, hh₀s, hh₀r⟩ h hh ↦ ?_⟩
  rw [boostedParam_eq_min (by norm_num : (3 : ℝ≥0) ≠ 0)]
  change ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h s.1) ≤
    min (((3 : ℝ≥0) : ℝ≥0∞) * ε) 1
  refine le_min ?_ ?_
  · rcases hh with hhr | hhs
    · have htri : Cslib.MachineLearning.StatisticalQuery.disagreement D h s.1 ≤
          Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1 +
            Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ r.1 +
            Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ s.1 := by
        calc Cslib.MachineLearning.StatisticalQuery.disagreement D h s.1
            ≤ Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1 +
                Cslib.MachineLearning.StatisticalQuery.disagreement D r.1 s.1 :=
              sq_disagreement_triangle D h r.1 s.1
          _ ≤ Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1 +
                (Cslib.MachineLearning.StatisticalQuery.disagreement D r.1 h₀ +
                  Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ s.1) :=
              add_le_add_right (sq_disagreement_triangle D r.1 h₀ s.1) _
          _ = Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1 +
                Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ r.1 +
                Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ s.1 := by
              rw [sq_disagreement_comm D r.1 h₀, add_assoc]
      calc ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h s.1)
          ≤ ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1 +
              Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ r.1 +
              Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ s.1) :=
            ENNReal.ofReal_le_ofReal htri
        _ = ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h r.1) +
              ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ r.1) +
              ENNReal.ofReal (Cslib.MachineLearning.StatisticalQuery.disagreement D h₀ s.1) := by
            rw [ENNReal.ofReal_add (add_nonneg (sq_disagreement_nonneg D _ _)
                  (sq_disagreement_nonneg D _ _)) (sq_disagreement_nonneg D _ _),
              ENNReal.ofReal_add (sq_disagreement_nonneg D _ _) (sq_disagreement_nonneg D _ _)]
        _ ≤ ε + ε + ε := add_le_add (add_le_add hhr hh₀r) hh₀s
        _ = ((3 : ℝ≥0) : ℝ≥0∞) * ε := add_add_eq_three_mul ε
    · exact le_three_mul_of_le hhs
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sq_disagreement_le_one D h s.1)

end PACLearningExample

section NonVacuityWitnesses

/-- Concrete non-vacuity witness for Appendix A: on `Fin 3` with `S = {0, 1}` and `s* = 2`,
the decision problem is exact, and the metric-ball problem on `ℝ` is boostable on `[0, ∞)` with
`c = 3` (with genuinely distinct overlapping solution sets). -/
theorem boostableLearning_nonvacuity :
    IsExactLearningProblem
        (fun _ ↦ decisionProblem ({(0 : Fin 3), 1} : Set (Fin 3)) (2 : Fin 3)) 0 1 ∧
      IsBoostableWith (metricOpenBallProblem (id : ℝ → ℝ)) 0 ⊤ 3 :=
  ⟨isExactLearningProblem_decisionProblem {(0 : Fin 3), 1} 2 (by decide) 0 1,
    isBoostableWith_three_metricOpenBall_top id 0⟩

end NonVacuityWitnesses

end Papers.arxiv_2310_17716
