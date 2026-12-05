module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babooshka Shavazipour, Theodor J. Stewart,
   "A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
   robust decision-making under deep uncertainty", arXiv:2312.11745,
   https://arxiv.org/abs/2312.11745, DOI: https://doi.org/10.1016/j.omega.2025.103405. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Tactic.Linarith

/-!
# Multi-Stage Multi-Scenario Multi-Objective Optimization Framework

Formalization of Sections 2.1, 3.1, 3.2, 3.2.1, and 3.3 of Babooshka Shavazipour and Theodor J.
Stewart, *A novel multi-stage multi-scenario multi-objective optimisation framework for adaptive
robust decision-making under deep uncertainty* (`arXiv:2312.11745`,
`main.tex`), verified in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_11745.scenarioObjVec`, `Papers.arxiv_2312_11745.multiScenarioObj`,
  `Papers.arxiv_2312_11745.IsMultiScenarioParetoOptimal`,
  `Papers.arxiv_2312_11745.isMultiScenarioParetoOptimal_iff`,
  `Papers.arxiv_2312_11745.sbmop_printedInequality_counterexample`.
- `Papers.arxiv_2312_11745.ScenarioPrefix`, `Papers.arxiv_2312_11745.ScenarioPath`,
  `Papers.arxiv_2312_11745.truncatePath`, `Papers.arxiv_2312_11745.MultiStagePolicy`,
  `Papers.arxiv_2312_11745.metaDecision`,
  `Papers.arxiv_2312_11745.metaDecision_nonanticipative`,
  `Papers.arxiv_2312_11745.prefixDecisionChain`, `Papers.arxiv_2312_11745.MetaObjective`,
  `Papers.arxiv_2312_11745.card_metaObjective`.
- `Papers.arxiv_2312_11745.GeneralMultiStageProgram`,
  `Papers.arxiv_2312_11745.LinearMultiStageProgram`,
  `Papers.arxiv_2312_11745.LinearMultiStageProgram.convex_linearFeasibleSet`,
  `Papers.arxiv_2312_11745.LinearMultiStageProgram.toGeneralProgram_isFeasible_iff`.
- `Papers.arxiv_2312_11745.twoStageScenarios`,
  `Papers.arxiv_2312_11745.MultiStagePolicy.twoStageTruncate`,
  `Papers.arxiv_2312_11745.twoStageTruncate_isFeasible_of_isFeasible`,
  `Papers.arxiv_2312_11745.image_twoStageTruncate_feasibleSet_subset`,
  `Papers.arxiv_2312_11745.twoStageTruncate_isLinearFeasible_of_isLinearFeasible`,
  `Papers.arxiv_2312_11745.image_twoStageTruncate_linearFeasibleSet_subset`,
  `Papers.arxiv_2312_11745.exists_twoStage_isLinearFeasible_not_extendable`,
  `Papers.arxiv_2312_11745.exists_twoStage_isLinearFeasible_not_extendable_unit`,
  `Papers.arxiv_2312_11745.exists_twoStage_isFeasible_not_extendable`.

## Source correspondence

- Section 2.1: `scenarioObjVec`, `multiScenarioObj`,
  `IsMultiScenarioParetoOptimal`, `isMultiScenarioParetoOptimal_iff`,
  `sbmop_printedInequality_counterexample`.
- Section 3 & 3.1: `ScenarioPrefix`,
  `ScenarioPath`, `truncatePath`, `truncatePrefix`, `card_scenarioPath`, `card_scenarioPrefix`,
  `MultiStagePolicy`, `metaDecision`, `metaDecision_zero`, `metaDecision_succ`,
  `metaDecision_nonanticipative`, `prefixDecisionChain`, `prefixDecisionChain_truncatePath`,
  `MetaObjective`, `card_metaObjective`, `card_metaObjective_eq_mul`.
- Section 3.2: `StageObjIndex`, `StageConstraintIndex`,
  `card_stageObjIndex`, `card_stageObjIndex_of_one_le`, `card_stageConstraintIndex`,
  `card_stageConstraintIndex_of_one_le`, `GeneralMultiStageProgram`,
  `GeneralMultiStageProgram.evalObj`, `GeneralMultiStageProgram.IsFeasible`,
  `GeneralMultiStageProgram.feasibleSet`, `GeneralMultiStageProgram.IsParetoOptimal`.
- Section 3.2.1: `LinearMultiStageProgram`,
  `LinearMultiStageProgram.linearMetaObj`, `LinearMultiStageProgram.IsLinearFeasible`,
  `LinearMultiStageProgram.linearFeasibleSet`, `LinearMultiStageProgram.IsLinearParetoOptimal`,
  `LinearMultiStageProgram.convex_linearFeasibleSet`, `LinearMultiStageProgram.toGeneralProgram`,
  `LinearMultiStageProgram.toGeneralProgram_isFeasible_iff`.
- Section 3.3: `twoStageScenarios`, `MultiStagePolicy.twoStageTruncate`,
  `GeneralMultiStageProgram.twoStageTruncate`, `LinearMultiStageProgram.twoStageTruncate`,
  `twoStageTruncate_isFeasible_of_isFeasible`, `image_twoStageTruncate_feasibleSet_subset`,
  `twoStageTruncate_isFeasible_of_isParetoOptimal`,
  `twoStageTruncate_isLinearFeasible_of_isLinearFeasible`,
  `image_twoStageTruncate_linearFeasibleSet_subset`, `truncate_isFeasible_of_isFeasible`,
  `truncate_isLinearFeasible_of_isLinearFeasible`,
  `exists_twoStage_isLinearFeasible_not_extendable`,
  `exists_twoStage_isLinearFeasible_not_extendable_unit`,
  `exists_twoStage_isFeasible_not_extendable`.

## Formalization Notes

- Section 2.1 (`\label{eq:sbmop}`, `main.tex` line 179): the inline dominance inequalities swap
  `x*` and `xHat` relative to minimization; `IsMultiScenarioParetoOptimal` formalizes minimization
  efficiency, and `sbmop_printedInequality_counterexample` witnesses the discrepancy.
- Section 3.2 (`main.tex` lines 311, 315, 336, 416, 422): minor typographical indices (`u_r^2`,
  `p(t)`, `1 + ... + R_t`) are formalized with exact stage and row types `t : Fin T` and
  `r : Fin (R t)`.
-/

@[expose] public section

namespace Papers.arxiv_2312_11745

open Multiobjective

/-! ### Multi-scenario multi-objective optimization -/

section MultiScenario

variable {m s n : ℕ}

/-- Objective vector `(f 0 p x, ..., f (m - 1) p x)` of `x ∈ ℝ^n` in scenario `p : Fin s`. -/
def scenarioObjVec (f : Fin m → Fin s → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (p : Fin s) :
    Fin m → ℝ := fun i ↦ f i p x
theorem scenarioObjVec_def (f : Fin m → Fin s → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (p : Fin s) :
    scenarioObjVec f x p = fun i ↦ f i p x := rfl
@[simp, grind =] theorem scenarioObjVec_apply (f : Fin m → Fin s → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (p : Fin s) (i : Fin m) : scenarioObjVec f x p i = f i p x := rfl

/-- Flattened multi-scenario objective map `(i, p) ↦ f i p x` on `Fin m × Fin s`. -/
def multiScenarioObj (f : Fin m → Fin s → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (q : Fin m × Fin s) : ℝ := f q.1 q.2 x
theorem multiScenarioObj_def (f : Fin m → Fin s → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (q : Fin m × Fin s) : multiScenarioObj f x q = f q.1 q.2 x := rfl
@[simp, grind =] theorem multiScenarioObj_apply (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) (q : Fin m × Fin s) : multiScenarioObj f x q = f q.1 q.2 x := rfl

/-- Decision vector `xStar` is multi-scenario Pareto optimal on `X ⊆ ℝ^n` for `f` if `xStar` is
Pareto efficient on `X` for `(i, p) ↦ f i p x`. -/
def IsMultiScenarioParetoOptimal (X : Set (Fin n → ℝ)) (f : Fin m → Fin s → (Fin n → ℝ) → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  IsEfficient X (fun x (q : Fin m × Fin s) ↦ f q.1 q.2 x) xStar

/-- Feasibility projection for `IsMultiScenarioParetoOptimal`. -/
theorem IsMultiScenarioParetoOptimal.mem {X : Set (Fin n → ℝ)}
    {f : Fin m → Fin s → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ}
    (h : IsMultiScenarioParetoOptimal X f xStar) : xStar ∈ X := IsEfficient.mem h

/-- Componentwise characterization of `IsMultiScenarioParetoOptimal`: `xStar ∈ X` and no feasible
`xHat ∈ X` satisfies `f i p xHat ≤ f i p xStar` for all `(i, p)` with `f j q xHat < f j q xStar`
for at least one `(j, q)`. -/
@[simp, grind =] theorem isMultiScenarioParetoOptimal_iff {X : Set (Fin n → ℝ)}
    {f : Fin m → Fin s → (Fin n → ℝ) → ℝ} {xStar : Fin n → ℝ} :
    IsMultiScenarioParetoOptimal X f xStar ↔
      xStar ∈ X ∧ ¬ ∃ xHat ∈ X, (∀ i p, f i p xHat ≤ f i p xStar) ∧
        ∃ j q, f j q xHat < f j q xStar := by
  change IsEfficient _ _ _ ↔ _
  rw [isEfficient_iff]
  exact and_congr_right fun _ ↦ by
    simp only [Pi.lt_def, Pi.le_def, Prod.forall, Prod.exists, not_exists, not_and]

/-- Counterexample to the inline dominance inequalities printed in `\label{eq:sbmop}`
(`main.tex` line 179): on `X := {x : Fin 1 → ℝ | 1 ≤ x 0 ∧ x 0 ≤ 2}` with constant two-scenario
bi-objective map `f _ _ x = x 0`, the unique Pareto-optimal decision `xMin := fun _ ↦ 1` fails
the literal printed non-dominance condition (`∀ i p, f i p x* ≤ f i p xHat` with `∃ j q, <`),
whereas the dominated feasible point `xMax := fun _ ↦ 2` satisfies the printed condition. -/
theorem sbmop_printedInequality_counterexample :
    let X : Set (Fin 1 → ℝ) := {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
    let f : Fin 2 → Fin 2 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ x 0
    let xMin : Fin 1 → ℝ := fun _ ↦ 1
    let xMax : Fin 1 → ℝ := fun _ ↦ 2
    xMin ∈ X ∧ xMax ∈ X ∧
      IsMultiScenarioParetoOptimal X f xMin ∧ ¬ IsMultiScenarioParetoOptimal X f xMax ∧
      (¬ ∃ xHat ∈ X, (∀ i p, f i p xMax ≤ f i p xHat) ∧ ∃ j q, f j q xMax < f j q xHat) ∧
      (∃ xHat ∈ X, (∀ i p, f i p xMin ≤ f i p xHat) ∧ ∃ j q, f j q xMin < f j q xHat) := by
  intro X f xMin xMax
  have hxMin : xMin ∈ X := ⟨le_rfl, by norm_num⟩
  have hxMax : xMax ∈ X := ⟨by norm_num, le_rfl⟩
  refine ⟨hxMin, hxMax, isMultiScenarioParetoOptimal_iff.mpr ⟨hxMin, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨xHat, hxHat, hle, j, q, hlt⟩
    have hx1 : (1 : ℝ) ≤ xHat 0 := hxHat.1
    have hle' : xHat 0 ≤ 1 := hle j q
    linarith [hlt]
  · intro hopt
    rw [isMultiScenarioParetoOptimal_iff] at hopt
    exact hopt.2 ⟨xMin, hxMin, fun _ _ ↦ by norm_num [f, xMin, xMax],
      0, 0, by norm_num [f, xMin, xMax]⟩
  · rintro ⟨xHat, hxHat, -, j, q, hlt⟩
    have hx2 : xHat 0 ≤ 2 := hxHat.2
    have hlt' : (2 : ℝ) < xHat 0 := hlt
    linarith
  · exact ⟨xMax, hxMax, fun _ _ ↦ by norm_num [f, xMin, xMax],
      0, 0, by norm_num [f, xMin, xMax]⟩

end MultiScenario

/-! ### Scenario prefixes, scenario paths, policies, meta-decisions, and meta-objectives -/

section ScenarioPrefixes

variable {k : ℕ}

/-- Scenario history prefix `(k(1), ..., k(len))` of length `len ≤ k` under `p : Fin k → ℕ`. -/
abbrev ScenarioPrefix (p : Fin k → ℕ) (len : ℕ) (hlen : len ≤ k) : Type :=
  ∀ s : Fin len, Fin (p ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen⟩)

/-- Full scenario path `(k(1), ..., k(k))` across `k` scenario-realization stages. -/
abbrev ScenarioPath (p : Fin k → ℕ) : Type := ∀ t : Fin k, Fin (p t)

/-- Truncates a full scenario path `π` to its initial prefix of length `len ≤ k`. -/
def truncatePath {p : Fin k → ℕ} (π : ScenarioPath p) (len : ℕ) (hlen : len ≤ k) :
    ScenarioPrefix p len hlen := fun s ↦ π ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen⟩
theorem truncatePath_def {p : Fin k → ℕ} (π : ScenarioPath p) (len : ℕ) (hlen : len ≤ k) :
    truncatePath π len hlen = fun s : Fin len ↦ π ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen⟩ := rfl
@[simp, grind =] theorem truncatePath_apply {p : Fin k → ℕ} (π : ScenarioPath p) (len : ℕ)
    (hlen : len ≤ k) (s : Fin len) :
    truncatePath π len hlen s = π ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen⟩ := rfl

/-- Truncates a scenario prefix `hist` of length `len₂ ≤ k` to length `len₁ ≤ len₂`. -/
def truncatePrefix {p : Fin k → ℕ} {len₂ : ℕ} {hlen₂ : len₂ ≤ k}
    (hist : ScenarioPrefix p len₂ hlen₂) (len₁ : ℕ) (hlen₁ : len₁ ≤ len₂) :
    ScenarioPrefix p len₁ (Nat.le_trans hlen₁ hlen₂) :=
  fun s ↦ hist ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen₁⟩
theorem truncatePrefix_def {p : Fin k → ℕ} {len₂ : ℕ} {hlen₂ : len₂ ≤ k}
    (hist : ScenarioPrefix p len₂ hlen₂) (len₁ : ℕ) (hlen₁ : len₁ ≤ len₂) :
    truncatePrefix hist len₁ hlen₁ =
      fun s : Fin len₁ ↦ hist ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen₁⟩ := rfl
@[simp, grind =] theorem truncatePrefix_apply {p : Fin k → ℕ} {len₂ : ℕ} {hlen₂ : len₂ ≤ k}
    (hist : ScenarioPrefix p len₂ hlen₂) (len₁ : ℕ) (hlen₁ : len₁ ≤ len₂) (s : Fin len₁) :
    truncatePrefix hist len₁ hlen₁ s = hist ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen₁⟩ := rfl
@[simp, grind =] theorem truncatePrefix_self {p : Fin k → ℕ} {len : ℕ} {hlen : len ≤ k}
    (hist : ScenarioPrefix p len hlen) : truncatePrefix hist len (le_refl len) = hist := rfl
@[simp, grind =] theorem truncatePrefix_truncatePath {p : Fin k → ℕ} (π : ScenarioPath p)
    (len₂ : ℕ) (hlen₂ : len₂ ≤ k) (len₁ : ℕ) (hlen₁ : len₁ ≤ len₂) :
    truncatePrefix (truncatePath π len₂ hlen₂) len₁ hlen₁ =
      truncatePath π len₁ (Nat.le_trans hlen₁ hlen₂) := rfl

/-- The cardinality of `ScenarioPath p` equals `∏ t : Fin k, p t`. -/
theorem card_scenarioPath (p : Fin k → ℕ) :
    Fintype.card (ScenarioPath p) = ∏ t : Fin k, p t := by
  simp only [Fintype.card_pi, Fintype.card_fin]

/-- The cardinality of `ScenarioPrefix p len hlen` equals the product of the first `len` stage
scenario counts. -/
theorem card_scenarioPrefix (p : Fin k → ℕ) (len : ℕ) (hlen : len ≤ k) :
    Fintype.card (ScenarioPrefix p len hlen) =
      ∏ s : Fin len, p ⟨s.val, Nat.lt_of_lt_of_le s.isLt hlen⟩ := by
  simp only [Fintype.card_pi, Fintype.card_fin]

end ScenarioPrefixes

/-- Non-anticipative `T`-stage decision policy in `ℝ^n` under `p : Fin (T - 1) → ℕ`. -/
@[ext]
structure MultiStagePolicy (T : ℕ) (p : Fin (T - 1) → ℕ) (n : ℕ) where
  /-- Scenario-free initial decision vector `x⁰ ∈ ℝ^n` implemented at stage `0`. -/
  init : Fin n → ℝ
  /-- Contingency (recourse) decision vector `x^{t+1}_{k(1)..k(t+1)} ∈ ℝ^n` at stage `t + 1`. -/
  recourse : (t : Fin (T - 1)) →
    ScenarioPrefix p (t.val + 1) (Nat.succ_le_of_lt t.isLt) → Fin n → ℝ

section PolicyEval

variable {T n : ℕ} {p : Fin (T - 1) → ℕ}

/-- Extracts the `T`-stage chain of decisions (meta-decision) of policy `X` along scenario path `π`
at `stage : Fin T`. -/
def metaDecision (X : MultiStagePolicy T p n) (π : ScenarioPath p) (stage : Fin T) : Fin n → ℝ :=
  if h : stage.val = 0 then X.init
  else X.recourse ⟨stage.val - 1, by omega⟩ (truncatePath π (stage.val - 1 + 1) (by omega))
theorem metaDecision_def (X : MultiStagePolicy T p n) (π : ScenarioPath p) (stage : Fin T) :
    metaDecision X π stage =
      if h : stage.val = 0 then X.init
      else X.recourse ⟨stage.val - 1, by omega⟩
        (truncatePath π (stage.val - 1 + 1) (by omega)) := rfl

/-- At stage `0`, `metaDecision` returns `X.init`. -/
@[simp, grind =] theorem metaDecision_zero [NeZero T] (X : MultiStagePolicy T p n)
    (π : ScenarioPath p) : metaDecision X π 0 = X.init := by
  simp only [metaDecision, Fin.val_zero, ↓reduceDIte]
/-- At any stage index with `stage.val = 0`, `metaDecision` returns `X.init`. -/
theorem metaDecision_of_val_eq_zero (X : MultiStagePolicy T p n) (π : ScenarioPath p)
    {stage : Fin T} (h : stage.val = 0) : metaDecision X π stage = X.init := by
  simp only [metaDecision, h, ↓reduceDIte]
/-- At successor stage `t.succ`, `metaDecision` evaluates `X.recourse` on the truncated path. -/
@[simp, grind =] theorem metaDecision_succ {q : Fin ((T + 1) - 1) → ℕ}
    (X : MultiStagePolicy (T + 1) q n) (π : ScenarioPath q) (t : Fin T) :
    metaDecision X π t.succ =
      X.recourse ⟨t.val, by omega⟩ (truncatePath π (t.val + 1) (by omega)) := by
  simp only [metaDecision, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
  rfl
/-- Evaluation of `metaDecision` at an explicit successor stage `⟨t.val + 1, ht⟩`. -/
theorem metaDecision_mk_succ (X : MultiStagePolicy T p n) (π : ScenarioPath p) (t : Fin (T - 1))
    (ht : t.val + 1 < T := by omega) :
    metaDecision X π ⟨t.val + 1, ht⟩ =
      X.recourse t (truncatePath π (t.val + 1) (Nat.succ_le_of_lt t.isLt)) := by
  simp only [metaDecision, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]; rfl

/-- Non-anticipativity of `metaDecision`: if two scenario paths `π₁` and `π₂` agree on all
scenario realizations strictly preceding `stage`, then `metaDecision X π₁ stage =
metaDecision X π₂ stage`. -/
theorem metaDecision_nonanticipative (X : MultiStagePolicy T p n) {π₁ π₂ : ScenarioPath p}
    (stage : Fin T) (hagree : ∀ s : Fin (T - 1), s.val < stage.val → π₁ s = π₂ s) :
    metaDecision X π₁ stage = metaDecision X π₂ stage := by
  simp only [metaDecision]; split_ifs with h0
  · rfl
  · refine congrArg _ (funext fun s ↦ ?_)
    have hs_lt : s.val < stage.val := by omega
    exact hagree ⟨s.val, by omega⟩ hs_lt

/-- Extracts the stage-`0`-through-`t` decision chain `(x⁰, ..., x^t_{k(1)..k(t)})` of `X` along
`hist : ScenarioPrefix p t ht`. -/
def prefixDecisionChain (X : MultiStagePolicy T p n) {t : ℕ} {ht : t ≤ T - 1}
    (hist : ScenarioPrefix p t ht) : Fin (t + 1) → Fin n → ℝ := fun s ↦
  if hs : s.val = 0 then X.init
  else X.recourse ⟨s.val - 1, by omega⟩ (truncatePrefix hist (s.val - 1 + 1) (by omega))
theorem prefixDecisionChain_def (X : MultiStagePolicy T p n) {t : ℕ} {ht : t ≤ T - 1}
    (hist : ScenarioPrefix p t ht) : prefixDecisionChain X hist = fun s ↦
      if hs : s.val = 0 then X.init
      else X.recourse ⟨s.val - 1, by omega⟩
        (truncatePrefix hist (s.val - 1 + 1) (by omega)) := rfl
@[simp, grind =] theorem prefixDecisionChain_zero (X : MultiStagePolicy T p n) {t : ℕ}
    {ht : t ≤ T - 1} (hist : ScenarioPrefix p t ht) :
    prefixDecisionChain X hist 0 = X.init := by
  simp only [prefixDecisionChain, Fin.val_zero, ↓reduceDIte]
@[simp, grind =] theorem prefixDecisionChain_succ (X : MultiStagePolicy T p n) {t : ℕ}
    {ht : t ≤ T - 1} (hist : ScenarioPrefix p t ht) (s : Fin t) :
    prefixDecisionChain X hist s.succ =
      X.recourse ⟨s.val, by omega⟩ (truncatePrefix hist (s.val + 1) (by omega)) := by
  simp only [prefixDecisionChain, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte]; rfl
/-- At stage `0`, `prefixDecisionChain X hist` equals `![X.init]`. -/
theorem prefixDecisionChain_len_zero (X : MultiStagePolicy T p n)
    (hist : ScenarioPrefix p 0 (Nat.zero_le _)) : prefixDecisionChain X hist = ![X.init] := by
  ext s j; fin_cases s; simp only [Fin.zero_eta, prefixDecisionChain_zero, Matrix.cons_val_zero]
/-- At stage `1` (`2 ≤ T`), `prefixDecisionChain X hist` equals
`![X.init, X.recourse ⟨0, _⟩ hist]`. -/
theorem prefixDecisionChain_len_one (hT : 2 ≤ T) (X : MultiStagePolicy T p n)
    (hist : ScenarioPrefix p 1 (by omega)) :
    prefixDecisionChain X hist = ![X.init, X.recourse ⟨0, by omega⟩ hist] := by
  ext s j; fin_cases s
  · simp only [Fin.zero_eta, prefixDecisionChain_zero, Matrix.cons_val_zero]
  · change prefixDecisionChain X hist (0 : Fin 1).succ j = X.recourse ⟨0, by omega⟩ hist j
    simp only [prefixDecisionChain_succ, Fin.val_zero, truncatePrefix_self]
/-- Evaluating `prefixDecisionChain` at `Fin.last (t + 1)` recovers `X.recourse t hist`. -/
@[simp, grind =] theorem prefixDecisionChain_last_succ (X : MultiStagePolicy T p n)
    (t : Fin (T - 1)) (hist : ScenarioPrefix p (t.val + 1) (Nat.succ_le_of_lt t.isLt)) :
    prefixDecisionChain X hist (Fin.last (t.val + 1)) = X.recourse t hist := by
  simp only [prefixDecisionChain, Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte]; rfl
/-- Compatibility between `prefixDecisionChain` along `truncatePath π t` and `metaDecision X π`. -/
@[simp, grind =] theorem prefixDecisionChain_truncatePath (X : MultiStagePolicy T p n)
    (π : ScenarioPath p) {t : ℕ} (ht : t < T) (s : Fin (t + 1)) :
    prefixDecisionChain X (truncatePath π t (Nat.le_sub_one_of_lt ht)) s =
      metaDecision X π ⟨s.val, by omega⟩ := rfl
end PolicyEval

/-- Meta-objective pairing an objective index in `Fin m` with a scenario path. -/
abbrev MetaObjective (m : ℕ) {k : ℕ} (p : Fin k → ℕ) : Type := Fin m × ScenarioPath p
/-- The number of meta-objectives equals `m * ∏ t : Fin k, p t`. -/
theorem card_metaObjective (m : ℕ) {k : ℕ} (p : Fin k → ℕ) :
    Fintype.card (MetaObjective m p) = m * ∏ t : Fin k, p t := by
  rw [Fintype.card_prod, Fintype.card_fin, card_scenarioPath]
/-- When `pTotal = ∏ t : Fin k, p t`, the number of meta-objectives equals `m * pTotal`. -/
theorem card_metaObjective_eq_mul (m : ℕ) {k : ℕ} (p : Fin k → ℕ) {pTotal : ℕ}
    (hp : pTotal = ∏ t : Fin k, p t) :
    Fintype.card (MetaObjective m p) = m * pTotal := by rw [card_metaObjective, hp]

/-! ### Vector-space structure on multi-stage policies -/

section PolicyModule

namespace MultiStagePolicy

variable {T n : ℕ} {p : Fin (T - 1) → ℕ}

/-- Zero multi-stage policy. -/
instance instZero : Zero (MultiStagePolicy T p n) := ⟨⟨0, 0⟩⟩
/-- Pointwise sum of two `T`-stage decision policies. -/
instance instAdd : Add (MultiStagePolicy T p n) :=
  ⟨fun X Y ↦ ⟨X.init + Y.init, X.recourse + Y.recourse⟩⟩
/-- Pointwise negation of a `T`-stage decision policy. -/
instance instNeg : Neg (MultiStagePolicy T p n) := ⟨fun X ↦ ⟨-X.init, -X.recourse⟩⟩
/-- Pointwise difference of two `T`-stage decision policies. -/
instance instSub : Sub (MultiStagePolicy T p n) :=
  ⟨fun X Y ↦ ⟨X.init - Y.init, X.recourse - Y.recourse⟩⟩
/-- Pointwise scalar multiplication `c • X` on `MultiStagePolicy T p n` for `[SMul R ℝ]`. -/
instance instSMul {R : Type*} [SMul R ℝ] : SMul R (MultiStagePolicy T p n) :=
  ⟨fun c X ↦ ⟨c • X.init, c • X.recourse⟩⟩

@[simp, grind =] theorem zero_init : (0 : MultiStagePolicy T p n).init = 0 := rfl
@[simp, grind =] theorem zero_recourse : (0 : MultiStagePolicy T p n).recourse = 0 := rfl
@[simp, grind =] theorem add_init (X Y : MultiStagePolicy T p n) :
    (X + Y).init = X.init + Y.init := rfl
@[simp, grind =] theorem add_recourse (X Y : MultiStagePolicy T p n) :
    (X + Y).recourse = X.recourse + Y.recourse := rfl
@[simp, grind =] theorem smul_init {R : Type*} [SMul R ℝ] (c : R) (X : MultiStagePolicy T p n) :
    (c • X).init = c • X.init := rfl
@[simp, grind =] theorem smul_recourse {R : Type*} [SMul R ℝ] (c : R) (X : MultiStagePolicy T p n) :
    (c • X).recourse = c • X.recourse := rfl

/-- Additive commutative group structure on `MultiStagePolicy T p n`. -/
instance instAddCommGroup : AddCommGroup (MultiStagePolicy T p n) :=
  Function.Injective.addCommGroup (fun X : MultiStagePolicy T p n ↦ (X.init, X.recourse))
    (fun X Y h ↦ by cases X; cases Y; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real vector-space (`Module ℝ`) structure on `MultiStagePolicy T p n`. -/
instance instModuleReal : Module ℝ (MultiStagePolicy T p n) :=
  Function.Injective.module ℝ
    { toFun := fun X : MultiStagePolicy T p n ↦ (X.init, X.recourse),
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun X Y h ↦ by cases X; cases Y; cases h; rfl) (fun _ _ ↦ rfl)

end MultiStagePolicy

variable {T n : ℕ} {p : Fin (T - 1) → ℕ}

@[simp] theorem metaDecision_zero_policy (π : ScenarioPath p) (stage : Fin T) :
    metaDecision (0 : MultiStagePolicy T p n) π stage = 0 := by
  simp only [metaDecision]; split_ifs <;> rfl
@[simp] theorem metaDecision_add (X Y : MultiStagePolicy T p n) (π : ScenarioPath p)
    (stage : Fin T) :
    metaDecision (X + Y) π stage = metaDecision X π stage + metaDecision Y π stage := by
  simp only [metaDecision]; split_ifs <;> rfl
@[simp] theorem metaDecision_smul (c : ℝ) (X : MultiStagePolicy T p n) (π : ScenarioPath p)
    (stage : Fin T) : metaDecision (c • X) π stage = c • metaDecision X π stage := by
  simp only [metaDecision]; split_ifs <;> rfl
@[simp] theorem prefixDecisionChain_zero_policy {t : ℕ} {ht : t ≤ T - 1}
    (hist : ScenarioPrefix p t ht) : prefixDecisionChain (0 : MultiStagePolicy T p n) hist = 0 := by
  ext s j; simp only [prefixDecisionChain]; split_ifs <;> rfl
@[simp] theorem prefixDecisionChain_add (X Y : MultiStagePolicy T p n) {t : ℕ} {ht : t ≤ T - 1}
    (hist : ScenarioPrefix p t ht) :
    prefixDecisionChain (X + Y) hist = prefixDecisionChain X hist + prefixDecisionChain Y hist := by
  ext s j; simp only [prefixDecisionChain, Pi.add_apply]; split_ifs <;> rfl
@[simp] theorem prefixDecisionChain_smul (c : ℝ) (X : MultiStagePolicy T p n) {t : ℕ}
    {ht : t ≤ T - 1} (hist : ScenarioPrefix p t ht) :
    prefixDecisionChain (c • X) hist = c • prefixDecisionChain X hist := by
  ext s j; simp only [prefixDecisionChain, Pi.smul_apply]; split_ifs <;> rfl

end PolicyModule

/-! ### General `T`-stage multi-scenario multi-objective optimization program -/

section GeneralProgram

/-- Index type `(t, hist, i)` of all stagewise objective components across a `T`-stage tree. -/
abbrev StageObjIndex (T : ℕ) (p : Fin (T - 1) → ℕ) (m : ℕ) : Type :=
  Σ t : Fin T, ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) × Fin m

/-- Index type `(t, hist, r)` of all stagewise inequality constraints across a `T`-stage tree. -/
abbrev StageConstraintIndex (T : ℕ) (p : Fin (T - 1) → ℕ) (R : Fin T → ℕ) : Type :=
  Σ t : Fin T, ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) × Fin (R t)
/-- Total number of stagewise objectives: `(∑ t : Fin T, ∏ s : Fin t.val, p s) * m`. -/
theorem card_stageObjIndex (T : ℕ) (p : Fin (T - 1) → ℕ) (m : ℕ) :
    Fintype.card (StageObjIndex T p m) =
      (∑ t : Fin T, ∏ s : Fin t.val, p ⟨s.val, by omega⟩) * m := by
  rw [Fintype.card_sigma, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Fintype.card_prod, card_scenarioPrefix, Fintype.card_fin]
/-- Expanded tree-sum formula `[1 + p(1) + ... + p(1)...p(T - 1)] * m` when `1 ≤ T`. -/
theorem card_stageObjIndex_of_one_le {T : ℕ} (hT : 1 ≤ T) (p : Fin (T - 1) → ℕ) (m : ℕ) :
    Fintype.card (StageObjIndex T p m) =
      (1 + ∑ t : Fin (T - 1), ∏ s : Fin (t.val + 1), p ⟨s.val, by omega⟩) * m := by
  rw [card_stageObjIndex]; congr 1; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Fin.sum_univ_succ, Finset.prod_eq_one fun s _ ↦ absurd s.isLt (by simp)]; rfl
/-- Total number of stagewise inequality constraints: `∑ t : Fin T, R t * ∏ s : Fin t.val, p s`. -/
theorem card_stageConstraintIndex (T : ℕ) (p : Fin (T - 1) → ℕ) (R : Fin T → ℕ) :
    Fintype.card (StageConstraintIndex T p R) =
      ∑ t : Fin T, R t * ∏ s : Fin t.val, p ⟨s.val, by omega⟩ := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [Fintype.card_prod, card_scenarioPrefix, Fintype.card_fin, mul_comm]
/-- Expanded tree-sum formula `R_0 + R_1 p(1) + ... + R_{T-1} p(1)...p(T-1)` when `1 ≤ T`. -/
theorem card_stageConstraintIndex_of_one_le {T : ℕ} (hT : 1 ≤ T) (p : Fin (T - 1) → ℕ)
    (R : Fin T → ℕ) :
    Fintype.card (StageConstraintIndex T p R) =
      R ⟨0, hT⟩ + ∑ t : Fin (T - 1),
        R ⟨t.val + 1, by omega⟩ * ∏ s : Fin (t.val + 1), p ⟨s.val, by omega⟩ := by
  rw [card_stageConstraintIndex]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  rw [Fin.sum_univ_succ, Finset.prod_eq_one fun s _ ↦ absurd s.isLt (by simp), mul_one]; rfl

/-- General `T`-stage multi-scenario multi-objective optimization program. -/
@[ext]
structure GeneralMultiStageProgram (T : ℕ) (p : Fin (T - 1) → ℕ) (n m : ℕ) (R : Fin T → ℕ) where
  /-- Stagewise inequality constraint functions `u_r^t(x⁰, ..., x^t_{k(1)..k(t)}) ≤ 0`. -/
  stageConstraint : (t : Fin T) → ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) →
    Fin (R t) → (Fin (t.val + 1) → Fin n → ℝ) → ℝ
  /-- Stagewise objective functions `f_{i,k(1)..k(t)}^t(x⁰, ..., x^t_{k(1)..k(t)})`. -/
  stageObj : (t : Fin T) → ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) →
    Fin m → (Fin (t.val + 1) → Fin n → ℝ) → ℝ

namespace GeneralMultiStageProgram
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}

/-- Evaluates the tree-indexed family `F(X)` of stagewise objectives of `P` at policy `X`. -/
def evalObj (P : GeneralMultiStageProgram T p n m R) (X : MultiStagePolicy T p n)
    (q : StageObjIndex T p m) : ℝ := P.stageObj q.1 q.2.1 q.2.2 (prefixDecisionChain X q.2.1)
theorem evalObj_def (P : GeneralMultiStageProgram T p n m R) (X : MultiStagePolicy T p n)
    (q : StageObjIndex T p m) :
    P.evalObj X q = P.stageObj q.1 q.2.1 q.2.2 (prefixDecisionChain X q.2.1) := rfl
@[simp, grind =] theorem evalObj_apply (P : GeneralMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) (t : Fin T)
    (hist : ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt)) (i : Fin m) :
    P.evalObj X ⟨t, hist, i⟩ = P.stageObj t hist i (prefixDecisionChain X hist) := rfl
/-- Policy `X` is feasible for `P` if every stagewise inequality constraint is `≤ 0`. -/
def IsFeasible (P : GeneralMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) : Prop :=
  ∀ (t : Fin T) (hist : ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt)) (r : Fin (R t)),
    P.stageConstraint t hist r (prefixDecisionChain X hist) ≤ 0
@[simp, grind =] theorem isFeasible_iff {P : GeneralMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} : P.IsFeasible X ↔
      ∀ (t : Fin T) (hist : ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt))
        (r : Fin (R t)), P.stageConstraint t hist r (prefixDecisionChain X hist) ≤ 0 := Iff.rfl
/-- Feasible set `{X | P.IsFeasible X}` of `P`. -/
def feasibleSet (P : GeneralMultiStageProgram T p n m R) : Set (MultiStagePolicy T p n) :=
  {X | P.IsFeasible X}
theorem feasibleSet_def (P : GeneralMultiStageProgram T p n m R) :
    P.feasibleSet = {X | P.IsFeasible X} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {P : GeneralMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} : X ∈ P.feasibleSet ↔ P.IsFeasible X := Iff.rfl
/-- Policy `X` is Pareto optimal for `P` if `X` is Pareto efficient on `P.feasibleSet` with respect
to `P.evalObj`. -/
def IsParetoOptimal (P : GeneralMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) : Prop :=
  IsEfficient P.feasibleSet P.evalObj X
@[simp, grind =] theorem isParetoOptimal_iff {P : GeneralMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} :
    P.IsParetoOptimal X ↔ IsEfficient P.feasibleSet P.evalObj X := Iff.rfl
/-- Every Pareto-optimal policy of `P` is feasible for `P`. -/
theorem IsParetoOptimal.isFeasible {P : GeneralMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} (h : P.IsParetoOptimal X) : P.IsFeasible X := IsEfficient.mem h
end GeneralMultiStageProgram
end GeneralProgram

/-! ### Linear `T`-stage multi-scenario multi-objective programming model -/

section LinearProgram

/-- Linear `T`-stage multi-scenario multi-objective program (MS2MOLP). -/
@[ext]
structure LinearMultiStageProgram (T : ℕ) (p : Fin (T - 1) → ℕ) (n m : ℕ) (R : Fin T → ℕ) where
  /-- Linear objective cost coefficients `c^τ_{i,j,k(1)..k(θ)}`. -/
  costCoeff : (θ : Fin T) → ScenarioPrefix p θ.val (Nat.le_sub_one_of_lt θ.isLt) →
    Fin (θ.val + 1) → Fin m → Fin n → ℝ
  /-- Linear constraint matrix entries `a^τ_{r,j,k(1)..k(t)}`. -/
  constrMat : (t : Fin T) → ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) →
    Fin (t.val + 1) → Fin (R t) → Fin n → ℝ
  /-- Right-hand side bounds `b^t_{r,k(1)..k(t)}`. -/
  constrRhs : (t : Fin T) → ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt) → Fin (R t) → ℝ

namespace LinearMultiStageProgram

variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}

/-- Cumulative pathwise linear objective `Z_{i,k(1)..k(T-1)}(X)` at `q = (i, π)`. -/
def linearMetaObj (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n)
    (q : MetaObjective m p) : ℝ :=
  ∑ θ : Fin T, ∑ τ : Fin (θ.val + 1), ∑ j : Fin n,
    L.costCoeff θ (truncatePath q.2 θ.val (Nat.le_sub_one_of_lt θ.isLt)) τ q.1 j *
      metaDecision X q.2 ⟨τ.val, by omega⟩ j
theorem linearMetaObj_def (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n)
    (q : MetaObjective m p) :
    L.linearMetaObj X q =
      ∑ θ : Fin T, ∑ τ : Fin (θ.val + 1), ∑ j : Fin n,
        L.costCoeff θ (truncatePath q.2 θ.val (Nat.le_sub_one_of_lt θ.isLt)) τ q.1 j *
          metaDecision X q.2 ⟨τ.val, by omega⟩ j := rfl
@[simp, grind =] theorem linearMetaObj_apply (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) (i : Fin m) (π : ScenarioPath p) :
    L.linearMetaObj X (i, π) =
      ∑ θ : Fin T, ∑ τ : Fin (θ.val + 1), ∑ j : Fin n,
        L.costCoeff θ (truncatePath π θ.val (Nat.le_sub_one_of_lt θ.isLt)) τ i j *
          metaDecision X π ⟨τ.val, by omega⟩ j := rfl

@[simp] theorem linearMetaObj_zero (L : LinearMultiStageProgram T p n m R)
    (q : MetaObjective m p) : L.linearMetaObj 0 q = 0 := by
  simp only [linearMetaObj_def, metaDecision_zero_policy, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero]
@[simp] theorem linearMetaObj_add (L : LinearMultiStageProgram T p n m R)
    (X Y : MultiStagePolicy T p n) (q : MetaObjective m p) :
    L.linearMetaObj (X + Y) q = L.linearMetaObj X q + L.linearMetaObj Y q := by
  simp only [linearMetaObj_def, metaDecision_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
@[simp] theorem linearMetaObj_smul (L : LinearMultiStageProgram T p n m R) (c : ℝ)
    (X : MultiStagePolicy T p n) (q : MetaObjective m p) :
    L.linearMetaObj (c • X) q = c * L.linearMetaObj X q := by
  simp only [linearMetaObj_def, metaDecision_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    Finset.mul_sum]

/-- Policy `X` is feasible for `L` if all stagewise linear constraints and non-negativity bounds
hold. -/
def IsLinearFeasible (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) : Prop :=
  (∀ (t : Fin T) (hist : ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt)) (r : Fin (R t)),
    (∑ τ : Fin (t.val + 1), ∑ j : Fin n,
      L.constrMat t hist τ r j * prefixDecisionChain X hist τ j) ≤ L.constrRhs t hist r) ∧
  (∀ j : Fin n, 0 ≤ X.init j) ∧
  ∀ (t : Fin (T - 1)) (hist : ScenarioPrefix p (t.val + 1) (Nat.succ_le_of_lt t.isLt))
    (j : Fin n), 0 ≤ X.recourse t hist j
@[simp, grind =] theorem isLinearFeasible_iff {L : LinearMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} :
    L.IsLinearFeasible X ↔
      (∀ (t : Fin T) (hist : ScenarioPrefix p t.val (Nat.le_sub_one_of_lt t.isLt)) (r : Fin (R t)),
        (∑ τ : Fin (t.val + 1), ∑ j : Fin n,
          L.constrMat t hist τ r j * prefixDecisionChain X hist τ j) ≤ L.constrRhs t hist r) ∧
      (∀ j : Fin n, 0 ≤ X.init j) ∧
      ∀ (t : Fin (T - 1)) (hist : ScenarioPrefix p (t.val + 1) (Nat.succ_le_of_lt t.isLt))
        (j : Fin n), 0 ≤ X.recourse t hist j := Iff.rfl

/-- Polyhedral feasible set `{X | L.IsLinearFeasible X}` of `L`. -/
def linearFeasibleSet (L : LinearMultiStageProgram T p n m R) : Set (MultiStagePolicy T p n) :=
  {X | L.IsLinearFeasible X}
theorem linearFeasibleSet_def (L : LinearMultiStageProgram T p n m R) :
    L.linearFeasibleSet = {X | L.IsLinearFeasible X} := rfl
@[simp, grind =] theorem mem_linearFeasibleSet_iff {L : LinearMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} : X ∈ L.linearFeasibleSet ↔ L.IsLinearFeasible X := Iff.rfl

/-- Policy `X` is Pareto optimal for `L` if `X` is Pareto efficient on `L.linearFeasibleSet` with
respect to `L.linearMetaObj`. -/
def IsLinearParetoOptimal (L : LinearMultiStageProgram T p n m R)
    (X : MultiStagePolicy T p n) : Prop := IsEfficient L.linearFeasibleSet L.linearMetaObj X
@[simp, grind =] theorem isLinearParetoOptimal_iff {L : LinearMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} :
    L.IsLinearParetoOptimal X ↔ IsEfficient L.linearFeasibleSet L.linearMetaObj X := Iff.rfl

/-- Every Pareto-optimal policy of `L` belongs to `L.linearFeasibleSet`. -/
theorem IsLinearParetoOptimal.isLinearFeasible {L : LinearMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} (h : L.IsLinearParetoOptimal X) : L.IsLinearFeasible X :=
  IsEfficient.mem h

/-- The feasible set `L.linearFeasibleSet` of any linear `T`-stage program is convex over `ℝ`. -/
theorem convex_linearFeasibleSet (L : LinearMultiStageProgram T p n m R) :
    Convex ℝ L.linearFeasibleSet := by
  intro X ⟨hXc, hXi, hXr⟩ Y ⟨hYc, hYi, hYr⟩ a b ha hb hab
  refine ⟨fun t hist r ↦ ?_, fun j ↦ add_nonneg (mul_nonneg ha (hXi j)) (mul_nonneg hb (hYi j)),
    fun t hist j ↦ add_nonneg (mul_nonneg ha (hXr t hist j)) (mul_nonneg hb (hYr t hist j))⟩
  let sX := ∑ τ : Fin (t.val + 1), ∑ j : Fin n,
    L.constrMat t hist τ r j * prefixDecisionChain X hist τ j
  let sY := ∑ τ : Fin (t.val + 1), ∑ j : Fin n,
    L.constrMat t hist τ r j * prefixDecisionChain Y hist τ j
  have hsum : (∑ τ : Fin (t.val + 1), ∑ j : Fin n,
      L.constrMat t hist τ r j * prefixDecisionChain (a • X + b • Y) hist τ j) =
      a * sX + b * sY := by
    simp only [sX, sY, prefixDecisionChain_add, prefixDecisionChain_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, mul_add, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]
  calc _ = a * sX + b * sY := hsum
    _ ≤ a * L.constrRhs t hist r + b * L.constrRhs t hist r :=
      add_le_add (mul_le_mul_of_nonneg_left (hXc t hist r) ha)
        (mul_le_mul_of_nonneg_left (hYc t hist r) hb)
    _ = L.constrRhs t hist r := by rw [← add_mul, hab, one_mul]

/-- Canonical embedding of `L` into `GeneralMultiStageProgram` appending the `n` non-negativity
constraints `-x^t_j ≤ 0` at each stage `t : Fin T` (`R' t = R t + n`). -/
def toGeneralProgram (L : LinearMultiStageProgram T p n m R) :
    GeneralMultiStageProgram T p n m (fun t ↦ R t + n) where
  stageConstraint t hist :=
    Fin.addCases
      (fun r xChain ↦ (∑ τ : Fin (t.val + 1), ∑ j : Fin n, L.constrMat t hist τ r j * xChain τ j) -
        L.constrRhs t hist r)
      (fun j xChain ↦ -xChain (Fin.last t.val) j)
  stageObj θ hist i xChain :=
    ∑ τ : Fin (θ.val + 1), ∑ j : Fin n, L.costCoeff θ hist τ i j * xChain τ j

/-- Linear feasibility of `X` implies feasibility of `X` for `L.toGeneralProgram`. -/
theorem IsLinearFeasible.toGeneralProgram_isFeasible {L : LinearMultiStageProgram T p n m R}
    {X : MultiStagePolicy T p n} (hX : L.IsLinearFeasible X) :
    L.toGeneralProgram.IsFeasible X := by
  obtain ⟨hc, hi, hr⟩ := hX; intro t hist r'
  refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) r'
  · simp only [toGeneralProgram, Fin.addCases_left, sub_nonpos]; exact hc t hist r
  · simp only [toGeneralProgram, Fin.addCases_right, neg_nonpos]
    rcases t with ⟨_ | t', ht⟩
    · exact hi j
    · rw [show prefixDecisionChain X hist (Fin.last (t' + 1)) = X.recourse ⟨t', by omega⟩ hist from
        prefixDecisionChain_last_succ X ⟨t', by omega⟩ hist]
      exact hr ⟨t', by omega⟩ hist j

/-- Exact equivalence between `L.toGeneralProgram.IsFeasible X` and `L.IsLinearFeasible X` for any
nonempty horizon (`[NeZero T]`). -/
@[grind =] theorem toGeneralProgram_isFeasible_iff [NeZero T]
    (L : LinearMultiStageProgram T p n m R) (X : MultiStagePolicy T p n) :
    L.toGeneralProgram.IsFeasible X ↔ L.IsLinearFeasible X := by
  refine ⟨fun h ↦ ⟨fun t hist r ↦ ?_, fun j ↦ ?_, fun t hist j ↦ ?_⟩,
    fun h ↦ h.toGeneralProgram_isFeasible⟩
  · simpa only [toGeneralProgram, Fin.addCases_left, sub_nonpos] using h t hist (Fin.castAdd n r)
  · let t0 : Fin T := ⟨0, NeZero.pos T⟩
    simpa only [t0, toGeneralProgram, Fin.addCases_right, Fin.last_zero, prefixDecisionChain_zero,
      neg_nonpos] using h t0 (fun s ↦ s.elim0) (Fin.natAdd (R t0) j)
  · let stage : Fin T := ⟨t.val + 1, by omega⟩
    simpa only [stage, toGeneralProgram, Fin.addCases_right, prefixDecisionChain_last_succ,
      neg_nonpos] using h stage hist (Fin.natAdd (R stage) j)

end LinearMultiStageProgram

end LinearProgram

/-! ### Two-stage and prefix horizon truncations versus `T`-stage structure -/

section HorizonTruncation

section PrefixTruncate
variable {T' T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
/-- Truncated stage scenario counts for a prefix horizon `T' ≤ T`. -/
abbrev truncateScenarios (hT' : T' ≤ T) (p : Fin (T - 1) → ℕ) : Fin (T' - 1) → ℕ :=
  fun s ↦ p ⟨s.val, by omega⟩
/-- Truncated stage constraint counts for a prefix horizon `T' ≤ T`. -/
abbrev truncateConstraintCounts (hT' : T' ≤ T) (R : Fin T → ℕ) : Fin T' → ℕ :=
  fun t ↦ R ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩
/-- Restricts a `T`-stage policy `X` to its first `T'` stages (`T' ≤ T`). -/
def MultiStagePolicy.truncate (hT' : T' ≤ T) (X : MultiStagePolicy T p n) :
    MultiStagePolicy T' (truncateScenarios hT' p) n :=
  ⟨X.init, fun t hist ↦ X.recourse ⟨t.val, by omega⟩ hist⟩
/-- Restricts a general `T`-stage program `P` to its first `T'` stages (`T' ≤ T`). -/
def GeneralMultiStageProgram.truncate (hT' : T' ≤ T) (P : GeneralMultiStageProgram T p n m R) :
    GeneralMultiStageProgram T' (truncateScenarios hT' p) n m (truncateConstraintCounts hT' R) :=
  ⟨fun t hist r xChain ↦ P.stageConstraint ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist r xChain,
   fun t hist i xChain ↦ P.stageObj ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist i xChain⟩
/-- Restricts a linear `T`-stage program `L` to its first `T'` stages (`T' ≤ T`). -/
def LinearMultiStageProgram.truncate (hT' : T' ≤ T) (L : LinearMultiStageProgram T p n m R) :
    LinearMultiStageProgram T' (truncateScenarios hT' p) n m (truncateConstraintCounts hT' R) :=
  ⟨fun θ hist τ i j ↦ L.costCoeff ⟨θ.val, Nat.lt_of_lt_of_le θ.isLt hT'⟩ hist τ i j,
   fun t hist τ r j ↦ L.constrMat ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist τ r j,
   fun t hist r ↦ L.constrRhs ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist r⟩
@[simp] theorem prefixDecisionChain_truncate (hT' : T' ≤ T) (X : MultiStagePolicy T p n) {t : ℕ}
    {ht : t ≤ T' - 1} (hist : ScenarioPrefix (truncateScenarios hT' p) t ht) :
    prefixDecisionChain (X.truncate hT') hist = prefixDecisionChain X (ht := by omega) hist := by
  ext s j; simp only [prefixDecisionChain, MultiStagePolicy.truncate]; split_ifs <;> rfl
/-- Any feasible policy of `P` truncates to a feasible policy of `P.truncate hT'` (`T' ≤ T`). -/
theorem truncate_isFeasible_of_isFeasible (hT' : T' ≤ T) (P : GeneralMultiStageProgram T p n m R)
    {X : MultiStagePolicy T p n} (hX : P.IsFeasible X) :
    (P.truncate hT').IsFeasible (X.truncate hT') := fun t hist r ↦ by
  rw [prefixDecisionChain_truncate]; exact hX ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist r
/-- Any feasible policy of `L` truncates to a feasible policy of `L.truncate hT'` (`T' ≤ T`). -/
theorem truncate_isLinearFeasible_of_isLinearFeasible (hT' : T' ≤ T)
    (L : LinearMultiStageProgram T p n m R) {X : MultiStagePolicy T p n}
    (hX : L.IsLinearFeasible X) : (L.truncate hT').IsLinearFeasible (X.truncate hT') := by
  obtain ⟨hc, hi, hr⟩ := hX
  refine ⟨fun t hist r ↦ ?_, hi, fun t hist j ↦ hr ⟨t.val, by omega⟩ hist j⟩
  rw [prefixDecisionChain_truncate]; exact hc ⟨t.val, Nat.lt_of_lt_of_le t.isLt hT'⟩ hist r
end PrefixTruncate

section TwoStage
variable {T n m : ℕ} {p : Fin (T - 1) → ℕ} {R : Fin T → ℕ}
/-- First-period scenario count function `Fin (2 - 1) → ℕ` extracted from `p : Fin (T - 1) → ℕ`. -/
def twoStageScenarios (hT : 2 ≤ T) (p : Fin (T - 1) → ℕ) : Fin (2 - 1) → ℕ :=
  fun _ ↦ p ⟨0, by omega⟩
theorem twoStageScenarios_def (hT : 2 ≤ T) (p : Fin (T - 1) → ℕ) :
    twoStageScenarios hT p = fun _ ↦ p ⟨0, by omega⟩ := rfl
@[simp, grind =] theorem twoStageScenarios_apply (hT : 2 ≤ T) (p : Fin (T - 1) → ℕ)
    (s : Fin (2 - 1)) : twoStageScenarios hT p s = p ⟨0, by omega⟩ := rfl
/-- Stage-`0` and stage-`1` constraint counts `Fin 2 → ℕ` extracted from `R : Fin T → ℕ`. -/
abbrev twoStageConstraintCounts (hT : 2 ≤ T) (R : Fin T → ℕ) : Fin 2 → ℕ :=
  fun t ↦ R ⟨t.val, by omega⟩
/-- Reindexes a scenario prefix of the two-stage truncation (`len ≤ 1`) into the `T`-stage tree. -/
def liftTwoStagePrefix (hT : 2 ≤ T) {len : ℕ} (hlen : len ≤ 2 - 1)
    (hist : ScenarioPrefix (twoStageScenarios hT p) len hlen) : ScenarioPrefix p len (by omega) :=
  fun s ↦ ⟨(hist s).val, by
    have hs := (hist s).isLt; have hs0 : s.val = 0 := by omega
    simpa only [twoStageScenarios_apply, hs0] using hs⟩
/-- Extracts the two-stage policy `(x⁰, x¹_{k(1)})` from a `T`-stage policy `X` (`2 ≤ T`). -/
def MultiStagePolicy.twoStageTruncate (hT : 2 ≤ T) (X : MultiStagePolicy T p n) :
    MultiStagePolicy 2 (twoStageScenarios hT p) n :=
  ⟨X.init, fun t hist ↦
    X.recourse ⟨t.val, by omega⟩ (liftTwoStagePrefix hT (Nat.succ_le_of_lt t.isLt) hist)⟩
@[simp, grind =] theorem MultiStagePolicy.twoStageTruncate_init (hT : 2 ≤ T)
    (X : MultiStagePolicy T p n) : (X.twoStageTruncate hT).init = X.init := rfl
@[simp, grind =] theorem MultiStagePolicy.twoStageTruncate_recourse (hT : 2 ≤ T)
    (X : MultiStagePolicy T p n) (t : Fin (2 - 1))
    (hist : ScenarioPrefix (twoStageScenarios hT p) (t.val + 1) (Nat.succ_le_of_lt t.isLt)) :
    (X.twoStageTruncate hT).recourse t hist =
      X.recourse ⟨t.val, by omega⟩ (liftTwoStagePrefix hT (Nat.succ_le_of_lt t.isLt) hist) := rfl
@[simp, grind =] theorem prefixDecisionChain_twoStageTruncate (hT : 2 ≤ T)
    (X : MultiStagePolicy T p n) {t : ℕ} {ht : t ≤ 2 - 1}
    (hist : ScenarioPrefix (twoStageScenarios hT p) t ht) :
    prefixDecisionChain (X.twoStageTruncate hT) hist =
      prefixDecisionChain X (liftTwoStagePrefix hT ht hist) := by
  ext s j; simp only [prefixDecisionChain, MultiStagePolicy.twoStageTruncate]; split_ifs <;> rfl
/-- Restricts a general `T`-stage program `P` (`2 ≤ T`) to its two-stage truncation. -/
def GeneralMultiStageProgram.twoStageTruncate (hT : 2 ≤ T)
    (P : GeneralMultiStageProgram T p n m R) :
    GeneralMultiStageProgram 2 (twoStageScenarios hT p) n m (twoStageConstraintCounts hT R) :=
  ⟨fun t hist r xChain ↦ P.stageConstraint ⟨t.val, by omega⟩
      (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt t.isLt) hist) r xChain,
   fun t hist i xChain ↦ P.stageObj ⟨t.val, by omega⟩
      (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt t.isLt) hist) i xChain⟩
/-- Restricts a linear `T`-stage program `L` (`2 ≤ T`) to its two-stage truncation. -/
def LinearMultiStageProgram.twoStageTruncate (hT : 2 ≤ T) (L : LinearMultiStageProgram T p n m R) :
    LinearMultiStageProgram 2 (twoStageScenarios hT p) n m (twoStageConstraintCounts hT R) :=
  ⟨fun θ hist τ ↦ L.costCoeff ⟨θ.val, by omega⟩
      (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt θ.isLt) hist) τ,
   fun t hist τ ↦ L.constrMat ⟨t.val, by omega⟩
      (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt t.isLt) hist) τ,
   fun t hist ↦ L.constrRhs ⟨t.val, by omega⟩
      (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt t.isLt) hist)⟩
@[simp] theorem LinearMultiStageProgram.twoStageTruncate_toGeneralProgram (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) :
    (L.twoStageTruncate hT).toGeneralProgram = L.toGeneralProgram.twoStageTruncate hT := rfl

/-- Any feasible solution `X` of a general `T`-stage program `P` (`2 ≤ T`) projects to a feasible
solution `X.twoStageTruncate hT` of `P.twoStageTruncate hT`. -/
theorem twoStageTruncate_isFeasible_of_isFeasible (hT : 2 ≤ T)
    (P : GeneralMultiStageProgram T p n m R) {X : MultiStagePolicy T p n} (hX : P.IsFeasible X) :
    (P.twoStageTruncate hT).IsFeasible (X.twoStageTruncate hT) := fun t hist r ↦ by
  rw [prefixDecisionChain_twoStageTruncate]
  exact hX ⟨t.val, by omega⟩ (liftTwoStagePrefix hT (Nat.le_sub_one_of_lt t.isLt) hist) r

/-- The feasible set of `P.twoStageTruncate hT` contains the image of `P.feasibleSet` under
`MultiStagePolicy.twoStageTruncate hT`. -/
theorem image_twoStageTruncate_feasibleSet_subset (hT : 2 ≤ T)
    (P : GeneralMultiStageProgram T p n m R) :
    (MultiStagePolicy.twoStageTruncate hT) '' P.feasibleSet ⊆
      (P.twoStageTruncate hT).feasibleSet := by
  rintro _ ⟨X, hX, rfl⟩; exact twoStageTruncate_isFeasible_of_isFeasible hT P hX

/-- The two-stage truncation of any Pareto-optimal policy of `P` (`2 ≤ T`) is feasible for
`P.twoStageTruncate hT`. -/
theorem twoStageTruncate_isFeasible_of_isParetoOptimal (hT : 2 ≤ T)
    (P : GeneralMultiStageProgram T p n m R) {X : MultiStagePolicy T p n}
    (hX : P.IsParetoOptimal X) : (P.twoStageTruncate hT).IsFeasible (X.twoStageTruncate hT) :=
  twoStageTruncate_isFeasible_of_isFeasible hT P hX.isFeasible

/-- Any feasible solution `X` of a linear `T`-stage program `L` (`2 ≤ T`) projects to a feasible
solution `X.twoStageTruncate hT` of `L.twoStageTruncate hT`. -/
theorem twoStageTruncate_isLinearFeasible_of_isLinearFeasible (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) {X : MultiStagePolicy T p n}
    (hX : L.IsLinearFeasible X) :
    (L.twoStageTruncate hT).IsLinearFeasible (X.twoStageTruncate hT) := by
  rw [← (L.twoStageTruncate hT).toGeneralProgram_isFeasible_iff,
    LinearMultiStageProgram.twoStageTruncate_toGeneralProgram]
  exact twoStageTruncate_isFeasible_of_isFeasible hT L.toGeneralProgram
    hX.toGeneralProgram_isFeasible

/-- The linear feasible set of `L.twoStageTruncate hT` contains the image of `L.linearFeasibleSet`
under `MultiStagePolicy.twoStageTruncate hT`. -/
theorem image_twoStageTruncate_linearFeasibleSet_subset (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) :
    (MultiStagePolicy.twoStageTruncate hT) '' L.linearFeasibleSet ⊆
      (L.twoStageTruncate hT).linearFeasibleSet := by
  rintro _ ⟨X, hX, rfl⟩; exact twoStageTruncate_isLinearFeasible_of_isLinearFeasible hT L hX

/-- The two-stage truncation of any Pareto-optimal policy of `L` (`2 ≤ T`) is feasible for
`L.twoStageTruncate hT`. -/
theorem twoStageTruncate_isLinearFeasible_of_isLinearParetoOptimal (hT : 2 ≤ T)
    (L : LinearMultiStageProgram T p n m R) {X : MultiStagePolicy T p n}
    (hX : L.IsLinearParetoOptimal X) :
    (L.twoStageTruncate hT).IsLinearFeasible (X.twoStageTruncate hT) :=
  twoStageTruncate_isLinearFeasible_of_isLinearFeasible hT L hX.isLinearFeasible
end TwoStage

/-! #### Explicit non-extendability witnesses for `T ≥ 3` -/

private noncomputable def nonExtendableLinearWitness (T n m : ℕ) (p : Fin (T - 1) → ℕ) :
    LinearMultiStageProgram T p n m (fun _ ↦ 1) :=
  ⟨fun θ _ τ _ _ ↦ if θ.val = 0 ∧ τ.val = 0 then -1 else 0,
   fun t _ _ _ _ ↦ if t.val = 0 ∨ t.val = 2 then 1 else 0,
   fun t _ _ ↦ if t.val = 2 then 1 / 2 else 1⟩
private noncomputable def strictlyFeasibleWitness (T n : ℕ) (p : Fin (T - 1) → ℕ) :
    MultiStagePolicy T p n := ⟨fun _ ↦ 1 / (8 * (n : ℝ)), fun _ _ _ ↦ 1 / (8 * (n : ℝ))⟩
private def nonExtendableTwoStagePolicy {T n : ℕ} (hT : 2 ≤ T) (hn : 0 < n)
    (p : Fin (T - 1) → ℕ) : MultiStagePolicy 2 (twoStageScenarios hT p) n :=
  ⟨fun j ↦ if j = ⟨0, hn⟩ then 1 else 0, 0⟩
private lemma sum_nonExtendableTwoStagePolicy_init {T n : ℕ} (hT : 2 ≤ T) (hn : 0 < n)
    (p : Fin (T - 1) → ℕ) : (∑ j : Fin n, (nonExtendableTwoStagePolicy hT hn p).init j) = 1 := by
  simp only [nonExtendableTwoStagePolicy, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma strictlyFeasibleWitness_isLinearFeasible {T n m : ℕ} (hn : 0 < n)
    (p : Fin (T - 1) → ℕ) :
    (nonExtendableLinearWitness T n m p).IsLinearFeasible (strictlyFeasibleWitness T n p) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hpos : 0 ≤ 1 / (8 * (n : ℝ)) := by positivity
  have hval : ∀ {t : ℕ} {ht : t ≤ T - 1} (hist : ScenarioPrefix p t ht) (τ : Fin (t + 1))
      (j : Fin n),
      prefixDecisionChain (strictlyFeasibleWitness T n p) hist τ j = 1 / (8 * (n : ℝ)) := by
    intro t ht hist τ j; simp only [prefixDecisionChain, strictlyFeasibleWitness]; split_ifs <;> rfl
  refine ⟨fun t hist _ ↦ ?_, fun _ ↦ hpos, fun _ _ _ ↦ hpos⟩
  simp only [hval, nonExtendableLinearWitness]
  rcases t with ⟨_ | _ | _ | tv, hlt⟩
  · dsimp only; simp only [true_or, ↓reduceIte, Nat.zero_ne_add_one, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp; norm_num
  · dsimp only; norm_num
  · dsimp only; have h2 : (0 + 1 + 1 : ℕ) = 2 := rfl
    simp only [h2, or_true, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp; norm_num
  · dsimp only; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.reduceEqDiff,
      or_self, ↓reduceIte, zero_mul, Finset.sum_const_zero]; norm_num

private lemma nonExtendableTwoStagePolicy_isLinearFeasible {T n m : ℕ} (hT : 3 ≤ T) (hn : 0 < n)
    (p : Fin (T - 1) → ℕ) :
    ((nonExtendableLinearWitness T n m p).twoStageTruncate (by omega : 2 ≤ T)).IsLinearFeasible
      (nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p) := by
  refine ⟨fun t hist _ ↦ ?_, fun j ↦ ?_, fun _ _ _ ↦ le_rfl⟩
  · rcases t with ⟨_ | _ | tv, hlt⟩
    · dsimp only [LinearMultiStageProgram.twoStageTruncate, nonExtendableLinearWitness]
      rw [Fin.sum_univ_one, prefixDecisionChain_zero]
      simp only [true_or, ↓reduceIte, Nat.zero_ne_add_one, one_mul,
        sum_nonExtendableTwoStagePolicy_init, le_refl]
    · dsimp only [LinearMultiStageProgram.twoStageTruncate, nonExtendableLinearWitness]; norm_num
    · omega
  · simp only [nonExtendableTwoStagePolicy]; split_ifs <;> norm_num

private lemma sum_init_le_one_of_twoStage {T n m : ℕ} (hT : 3 ≤ T) {p : Fin (T - 1) → ℕ}
    {Y : MultiStagePolicy 2 (twoStageScenarios (by omega : 2 ≤ T) p) n}
    (hY : ((nonExtendableLinearWitness T n m p).twoStageTruncate
      (by omega : 2 ≤ T)).IsLinearFeasible Y) : (∑ j : Fin n, Y.init j) ≤ 1 := by
  have hY0 := hY.1 ⟨0, Nat.two_pos⟩ (fun s ↦ s.elim0) 0
  dsimp only [LinearMultiStageProgram.twoStageTruncate, nonExtendableLinearWitness] at hY0
  rw [Fin.sum_univ_one, prefixDecisionChain_zero] at hY0
  simpa only [true_or, ↓reduceIte, Nat.zero_ne_add_one, one_mul] using hY0

private lemma nonExtendableTwoStagePolicy_isLinearParetoOptimal {T n m : ℕ} (hT : 3 ≤ T)
    (hn : 0 < n) (p : Fin (T - 1) → ℕ) :
    ((nonExtendableLinearWitness T n m p).twoStageTruncate
      (by omega : 2 ≤ T)).IsLinearParetoOptimal
      (nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p) := by
  let L₂ := (nonExtendableLinearWitness T n m p).twoStageTruncate (by omega : 2 ≤ T)
  let X₂ := nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p
  have hobj : ∀ Y q, L₂.linearMetaObj Y q = -(∑ j : Fin n, Y.init j) := by
    rintro Y ⟨i, π₂⟩; rw [LinearMultiStageProgram.linearMetaObj_apply, Fin.sum_univ_two]
    dsimp only [L₂, LinearMultiStageProgram.twoStageTruncate, nonExtendableLinearWitness,
      Fin.val_zero, Fin.val_one]
    rw [Fin.sum_univ_one, Fin.sum_univ_two]; dsimp only [Fin.val_zero, Fin.val_one]
    simp only [true_and, one_ne_zero, false_and, ↓reduceIte, neg_mul, one_mul, zero_mul,
      Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero]
    rw [metaDecision_of_val_eq_zero Y π₂ rfl]
  refine isEfficient_of_forall_isMinOn
    (nonExtendableTwoStagePolicy_isLinearFeasible hT hn p) fun q Y hY ↦ ?_
  have hY0 := sum_init_le_one_of_twoStage hT hY
  have hX₂_init := sum_nonExtendableTwoStagePolicy_init (by omega : 2 ≤ T) hn p
  change L₂.linearMetaObj X₂ q ≤ L₂.linearMetaObj Y q; rw [hobj X₂ q, hobj Y q]; linarith

private lemma not_isLinearFeasible_of_init_eq {T n m : ℕ} (hT : 3 ≤ T) (hn : 0 < n)
    {p : Fin (T - 1) → ℕ} (hp : ∀ t, 0 < p t) {X : MultiStagePolicy T p n}
    (hinit : X.init = (nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p).init) :
    ¬ (nonExtendableLinearWitness T n m p).IsLinearFeasible X := by
  rintro ⟨hc, _, hr⟩
  let hist₂ : ScenarioPrefix p 2 (by omega) := fun s ↦ ⟨0, hp ⟨s.val, by omega⟩⟩
  have hc2 := hc ⟨2, hT⟩ hist₂ 0
  dsimp only [nonExtendableLinearWitness] at hc2
  rw [Fin.sum_univ_three, prefixDecisionChain_zero] at hc2
  simp only [or_true, ↓reduceIte, one_mul] at hc2
  have hrec : ∀ s : Fin 2, 0 ≤ ∑ j : Fin n, prefixDecisionChain X hist₂ s.succ j := fun s ↦
    Finset.sum_nonneg fun j _ ↦ by rw [prefixDecisionChain_succ]; exact hr ⟨s.val, by omega⟩ _ j
  have hrec1 : 0 ≤ ∑ j : Fin n, prefixDecisionChain X hist₂ 1 j := hrec 0
  have hrec2 : 0 ≤ ∑ j : Fin n, prefixDecisionChain X hist₂ 2 j := hrec 1
  have hsum0 : (∑ j : Fin n, X.init j) = 1 := by
    rw [hinit]; exact sum_nonExtendableTwoStagePolicy_init (by omega : 2 ≤ T) hn p
  linarith

/-- For every horizon `T ≥ 3`, positive dimensions `n, m ≥ 1`, and positive scenario counts
`p : Fin (T - 1) → ℕ`, there exist a feasible linear `T`-stage program `L` and a two-stage policy
`X₂` that is both feasible and Pareto optimal for `L.twoStageTruncate`, yet no `T`-stage policy `X`
sharing `X₂.init` (and hence no `X` with `X.twoStageTruncate = X₂`) is feasible for `L`. -/
theorem exists_twoStage_isLinearFeasible_not_extendable {T n m : ℕ} (hT : 3 ≤ T) (hn : 0 < n)
    (hm : 0 < m) {p : Fin (T - 1) → ℕ} (hp : ∀ t, 0 < p t) :
    ∃ (L : LinearMultiStageProgram T p n m (fun _ ↦ 1))
      (X₂ : MultiStagePolicy 2 (twoStageScenarios (by omega : 2 ≤ T) p) n),
      L.linearFeasibleSet.Nonempty ∧ Nonempty (MetaObjective m p) ∧
      (L.twoStageTruncate (by omega : 2 ≤ T)).IsLinearFeasible X₂ ∧
      (L.twoStageTruncate (by omega : 2 ≤ T)).IsLinearParetoOptimal X₂ ∧
      (∀ X : MultiStagePolicy T p n, X.init = X₂.init → ¬ L.IsLinearFeasible X) ∧
      (∀ X : MultiStagePolicy T p n,
        X.twoStageTruncate (by omega : 2 ≤ T) = X₂ → ¬ L.IsLinearFeasible X) :=
  ⟨nonExtendableLinearWitness T n m p, nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p,
    ⟨strictlyFeasibleWitness T n p, strictlyFeasibleWitness_isLinearFeasible hn p⟩,
    ⟨(⟨0, hm⟩, fun t ↦ ⟨0, hp t⟩)⟩, nonExtendableTwoStagePolicy_isLinearFeasible hT hn p,
    nonExtendableTwoStagePolicy_isLinearParetoOptimal hT hn p,
    fun _ hinit ↦ not_isLinearFeasible_of_init_eq hT hn hp hinit,
    fun _ htrunc ↦ not_isLinearFeasible_of_init_eq hT hn hp (congrArg MultiStagePolicy.init htrunc)⟩

/-- Unit-scenario specialization (`n = 1, m = 2, p = fun _ ↦ 1`) showing that for every `T ≥ 3`,
two-stage linear feasibility and Pareto optimality do not guarantee `T`-stage feasibility. -/
theorem exists_twoStage_isLinearFeasible_not_extendable_unit {T : ℕ} (hT : 3 ≤ T) :
    ∃ (L : LinearMultiStageProgram T (fun _ ↦ 1) 1 2 (fun _ ↦ 1))
      (X₂ : MultiStagePolicy 2 (twoStageScenarios (by omega : 2 ≤ T) (fun _ ↦ 1)) 1),
      L.linearFeasibleSet.Nonempty ∧
      (L.twoStageTruncate (by omega : 2 ≤ T)).IsLinearFeasible X₂ ∧
      (L.twoStageTruncate (by omega : 2 ≤ T)).IsLinearParetoOptimal X₂ ∧
      (∀ X : MultiStagePolicy T (fun _ ↦ 1) 1, X.init = X₂.init → ¬ L.IsLinearFeasible X) ∧
      (∀ X : MultiStagePolicy T (fun _ ↦ 1) 1,
        X.twoStageTruncate (by omega : 2 ≤ T) = X₂ → ¬ L.IsLinearFeasible X) := by
  obtain ⟨L, X₂, hne, _, hfeas, hpar, hno_init, hno_trunc⟩ :=
    exists_twoStage_isLinearFeasible_not_extendable hT Nat.one_pos Nat.two_pos
      (p := fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
  exact ⟨L, X₂, hne, hfeas, hpar, hno_init, hno_trunc⟩

/-- General-program counterpart for `T ≥ 3`: there exist a feasible general `T`-stage program `P`
and a two-stage policy `X₂` that is both feasible and Pareto optimal for `P.twoStageTruncate`, yet
no `T`-stage policy `X` with `X.init = X₂.init` is feasible for `P`, so the feasible-region image
inclusion is strict (`⊂`). -/
theorem exists_twoStage_isFeasible_not_extendable {T n m : ℕ} (hT : 3 ≤ T) (hn : 0 < n)
    (hm : 0 < m) {p : Fin (T - 1) → ℕ} (hp : ∀ t, 0 < p t) :
    ∃ (P : GeneralMultiStageProgram T p n m (fun _ ↦ 1 + n))
      (X₂ : MultiStagePolicy 2 (twoStageScenarios (by omega : 2 ≤ T) p) n),
      P.feasibleSet.Nonempty ∧ Nonempty (StageObjIndex T p m) ∧
      (P.twoStageTruncate (by omega : 2 ≤ T)).IsFeasible X₂ ∧
      (P.twoStageTruncate (by omega : 2 ≤ T)).IsParetoOptimal X₂ ∧
      (∀ X : MultiStagePolicy T p n, X.init = X₂.init → ¬ P.IsFeasible X) ∧
      (∀ X : MultiStagePolicy T p n,
        X.twoStageTruncate (by omega : 2 ≤ T) = X₂ → ¬ P.IsFeasible X) ∧
      (MultiStagePolicy.twoStageTruncate (by omega : 2 ≤ T)) '' P.feasibleSet ⊂
        (P.twoStageTruncate (by omega : 2 ≤ T)).feasibleSet := by
  have hT_nz : NeZero T := ⟨by omega⟩
  let L := nonExtendableLinearWitness T n m p
  let P := L.toGeneralProgram
  let X₂ := nonExtendableTwoStagePolicy (by omega : 2 ≤ T) hn p
  have hX₂_feas : (P.twoStageTruncate (by omega : 2 ≤ T)).IsFeasible X₂ := by
    rw [← LinearMultiStageProgram.twoStageTruncate_toGeneralProgram]
    exact (nonExtendableTwoStagePolicy_isLinearFeasible hT hn p).toGeneralProgram_isFeasible
  have hX₂_par : (P.twoStageTruncate (by omega : 2 ≤ T)).IsParetoOptimal X₂ := by
    refine isEfficient_of_forall_isMinOn hX₂_feas fun ⟨θ, hist, i⟩ Y hY ↦ ?_
    have hY_lin : (L.twoStageTruncate (by omega : 2 ≤ T)).IsLinearFeasible Y := by
      rwa [← (L.twoStageTruncate (by omega : 2 ≤ T)).toGeneralProgram_isFeasible_iff,
        LinearMultiStageProgram.twoStageTruncate_toGeneralProgram]
    change (P.twoStageTruncate (by omega : 2 ≤ T)).evalObj X₂ ⟨θ, hist, i⟩ ≤
      (P.twoStageTruncate (by omega : 2 ≤ T)).evalObj Y ⟨θ, hist, i⟩
    rw [GeneralMultiStageProgram.evalObj_apply, GeneralMultiStageProgram.evalObj_apply]
    rcases θ with ⟨_ | _ | θv, hlt⟩
    · have hY0 := sum_init_le_one_of_twoStage hT hY_lin
      have hX₂0 := sum_nonExtendableTwoStagePolicy_init (by omega : 2 ≤ T) hn p
      dsimp only [P, GeneralMultiStageProgram.twoStageTruncate,
        LinearMultiStageProgram.toGeneralProgram, L, nonExtendableLinearWitness]
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Fin.val_zero, true_and, ↓reduceIte, prefixDecisionChain_zero, neg_mul, one_mul,
        Finset.sum_neg_distrib]; linarith
    · dsimp only [P, GeneralMultiStageProgram.twoStageTruncate,
        LinearMultiStageProgram.toGeneralProgram, L, nonExtendableLinearWitness]
      simp only [Nat.zero_add, one_ne_zero, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
        le_refl]
    · omega
  have hno_init : ∀ X : MultiStagePolicy T p n, X.init = X₂.init → ¬ P.IsFeasible X :=
    fun X hinit hP ↦ not_isLinearFeasible_of_init_eq (m := m) hT hn hp hinit
      ((L.toGeneralProgram_isFeasible_iff X).mp hP)
  have hno_trunc : ∀ X : MultiStagePolicy T p n,
      X.twoStageTruncate (by omega : 2 ≤ T) = X₂ → ¬ P.IsFeasible X :=
    fun X htr ↦ hno_init X (congrArg MultiStagePolicy.init htr)
  refine ⟨P, X₂, ⟨strictlyFeasibleWitness T n p,
      (strictlyFeasibleWitness_isLinearFeasible (m := m) hn p).toGeneralProgram_isFeasible⟩,
    ⟨⟨⟨0, by omega⟩, ((fun s : Fin 0 ↦ s.elim0), ⟨0, hm⟩)⟩⟩, hX₂_feas, hX₂_par, hno_init,
    hno_trunc, ⟨image_twoStageTruncate_feasibleSet_subset (by omega : 2 ≤ T) P, fun hsub ↦ ?_⟩⟩
  obtain ⟨X, hX, htr⟩ := hsub hX₂_feas
  exact hno_trunc X htr hX

end HorizonTruncation

end Papers.arxiv_2312_11745
