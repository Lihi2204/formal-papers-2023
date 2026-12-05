module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengda Zeng, Stanislaw Migorski, Domingo
   A. Tarzia, Lang Zou, Van Thien Nguyen, "A class of elliptic mixed boundary value problems
   with $(p,q)$-Laplacian: existence, comparison and optimal control", arXiv:2309.08458,
   https://arxiv.org/abs/2309.08458, DOI: https://doi.org/10.1007/s00033-022-01789-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Nonlinear Dual-Valued Operators, Pseudomonotonicity, and Brézis–Browder Surjectivity

Nonlinear dual-operator preliminaries for `arXiv:2309.08458v1` (*A class of elliptic mixed boundary
value problems with $(p,q)$-Laplacian: existence, comparison and optimal control*, Section 2),
developed over arbitrary real normed spaces `Y` with continuous dual `StrongDual ℝ Y`.

Sequential `limsup` and `liminf` conditions on scalar pairings are formulated in `EReal`
(`CompleteLinearOrder`) to avoid totalized `ConditionedCompleteLinearOrder` defaults on unbounded
real sequences, accompanied by `∀ᶠ` neighborhood characterizations at `atTop`.

## Main declarations

* **Operator classes and characterizations**:
  `IsBoundedDualOp`, `IsMonotoneDualOp`, `IsStrictlyMonotoneDualOp`,
  `IsStrictlyMonotoneDualOp.isMonotoneDualOp`, `IsMaximalMonotoneDualOp`, `IsTypeSPlusOp`,
  `IsPseudomonotoneOp`, `IsCoerciveDualOp`, `isCoerciveDualOp_iff`, `IsHemicontinuousOp`,
  `IsDemicontinuousOp`.
* **Sequential and Minty characterizations**:
  `tendsto_apply_of_tendsto_toWeakSpace`, `tendsto_apply_sub_of_tendsto_toWeakSpace`,
  `limsup_coe_le_coe_iff`, `coe_le_liminf_coe_iff`,
  `isTypeSPlusOp_iff_eventually`, `isPseudomonotoneOp_iff_eventually`,
  `isPseudomonotoneOp_iff_tendsto_and_eval`, `tendsto_toWeakSpace_strongDual_iff_forall_eval`,
  `isPseudomonotoneOp_iff_tendsto_and_toWeakSpace`, `IsPseudomonotoneOp.isDemicontinuousOp`,
  `isMaximalMonotoneDualOp_of_monotone_hemicontinuous`,
  `isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus`,
  `isPseudomonotoneOp_of_nonneg_continuousLinearMap`.
* **Monotone hemicontinuity, sum closure, and Brézis–Browder surjectivity**:
  `isPseudomonotoneOp_of_bounded_hemicontinuous_monotone`, `IsPseudomonotoneOp.add`,
  `isPseudomonotoneOp_monotone_and_add`,
  `surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp`.

## Source correspondence

* `main.tex`, Section 2 (`\label{Section2}`, lines 341–375):
  `IsBoundedDualOp`, `IsMonotoneDualOp`, `IsStrictlyMonotoneDualOp`, `IsTypeSPlusOp`,
  `IsPseudomonotoneOp`, `IsCoerciveDualOp`, `IsHemicontinuousOp`, `IsDemicontinuousOp`.
* `main.tex`, lines 376–386: `isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus`,
  `isPseudomonotoneOp_iff_tendsto_and_eval`, `isPseudomonotoneOp_iff_tendsto_and_toWeakSpace`,
  `isPseudomonotoneOp_of_nonneg_continuousLinearMap`.
* `main.tex`, `\label{pseudomonotheorem}` (lines 387–400):
  `isPseudomonotoneOp_of_bounded_hemicontinuous_monotone`, `IsPseudomonotoneOp.add`,
  `isPseudomonotoneOp_monotone_and_add`.
* `main.tex`, `\label{surjecttheorem}` (lines 404–408):
  `surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp`.

## Formalization notes

Three statement discrepancies in Section 2 of `arXiv:2309.08458v1` are repaired here and paired
with counterexamples in `Papers.«arxiv-2309.08458».PseudomonotoneCounterexamples`:
1. Line 376 omits boundedness and demicontinuity when asserting that operators of type $(S)_+$ are
   pseudomonotone; `isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus` supplies the sharp
   sufficient condition.
2. Lines 376–382 assert that pseudomonotonicity implies weak convergence `F y_n ⇀ F y` in `Y^*` on
   an arbitrary Banach space `Y`; `isPseudomonotoneOp_iff_tendsto_and_eval` proves the exact
   general weak* equivalence, while `isPseudomonotoneOp_iff_tendsto_and_toWeakSpace` supplies the
   weak `Y^*` equivalence under reflexivity.
3. `\label{surjecttheorem}` (lines 404–408) omits reflexivity of the Banach space `Y`;
   `surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp` proves surjectivity on every reflexive
   real normed space.
-/

public section

namespace Papers.arxiv_2309_08458

open Bornology Filter Function Metric Set Topology
open scoped InnerProductSpace

/-! ### `EReal` `limsup` and `liminf` characterizations for real sequences -/

section ERealLimsupLiminf

/-- For `u : ℕ → ℝ` and `c : ℝ`, `limsup (u : EReal) ≤ c` iff `u` is eventually below `c + ε` for
every `ε > 0`. -/
theorem limsup_coe_le_coe_iff {u : ℕ → ℝ} {c : ℝ} :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (c : EReal) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n < c + ε := by
  constructor
  · intro h ε hε
    have hlt : Filter.limsup (fun n ↦ (u n : EReal)) atTop < ((c + ε : ℝ) : EReal) :=
      h.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [Filter.eventually_lt_of_limsup_lt hlt] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  · intro h
    rw [Filter.limsup_le_iff]
    intro y hy
    induction y with
    | bot => exact absurd hy not_lt_bot
    | top => exact Eventually.of_forall fun n ↦ EReal.coe_lt_top (u n)
    | coe r =>
      filter_upwards [h (r - c) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hy))] with n hn
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma limsup_coe_nonpos_iff {u : ℕ → ℝ} :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n < ε := by
  simpa using (limsup_coe_le_coe_iff (u := u) (c := 0))

/-- For `u : ℕ → ℝ` and `c : ℝ`, `c ≤ liminf (u : EReal)` iff `u` is eventually above `c - ε` for
every `ε > 0`. -/
theorem coe_le_liminf_coe_iff {u : ℕ → ℝ} {c : ℝ} :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, c - ε < u n := by
  constructor
  · intro h ε hε
    have hlt : ((c - ε : ℝ) : EReal) < Filter.liminf (fun n ↦ (u n : EReal)) atTop :=
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le h
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  · intro h
    rw [Filter.le_liminf_iff]
    intro y hy
    induction y with
    | top => exact absurd hy not_top_lt
    | bot => exact Eventually.of_forall fun n ↦ EReal.bot_lt_coe (u n)
    | coe r =>
      have hrc : r < c := EReal.coe_lt_coe_iff.mp hy
      filter_upwards [h (c - r) (sub_pos.mpr hrc)] with n hn
      exact EReal.coe_lt_coe_iff.mpr (by linarith)

private lemma tendsto_of_limsup_coe_le_of_le_liminf_coe {u : ℕ → ℝ} {c : ℝ}
    (hsup : Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (c : EReal))
    (hinf : (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop) :
    Tendsto u atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [limsup_coe_le_coe_iff.mp hsup ε hε, coe_le_liminf_coe_iff.mp hinf ε hε]
    with n h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma limsup_coe_le_of_tendsto {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (c : EReal) :=
  ((EReal.tendsto_coe.mpr hu).limsup_eq).le

private lemma coe_le_liminf_coe_of_tendsto {u : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c)) :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop :=
  ((EReal.tendsto_coe.mpr hu).liminf_eq).ge

end ERealLimsupLiminf

/-! ### Dual-operator classes on a real normed space -/

section Definitions

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `F : Y → StrongDual ℝ Y` is **bounded** if it maps bounded sets in `Y` to bounded sets. -/
def IsBoundedDualOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (F '' s)

/-- Definitional expansion of `IsBoundedDualOp`. -/
theorem isBoundedDualOp_def (F : Y → StrongDual ℝ Y) :
    IsBoundedDualOp F = ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (F '' s) := by rfl

@[grind =]
theorem isBoundedDualOp_iff {F : Y → StrongDual ℝ Y} :
    IsBoundedDualOp F ↔ ∀ s : Set Y, Bornology.IsBounded s → Bornology.IsBounded (F '' s) := by rfl

/-- Norm-radius characterization of `IsBoundedDualOp`. -/
theorem isBoundedDualOp_iff_forall_norm_le {F : Y → StrongDual ℝ Y} :
    IsBoundedDualOp F ↔ ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Y, ‖y‖ ≤ R → ‖F y‖ ≤ M := by
  constructor
  · intro hF R _
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hF (closedBall 0 R) isBounded_closedBall)
    refine ⟨max C 0, le_max_right C 0, fun y hy ↦ ?_⟩
    have hy' : y ∈ closedBall (0 : Y) R := by simpa using hy
    exact (hC (F y) (mem_image_of_mem F hy')).trans (le_max_left C 0)
  · intro hF s hs
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
    obtain ⟨M, -, hM⟩ := hF (max R 0) (le_max_right R 0)
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hM y ((hR y hy).trans (le_max_left R 0))

/-- `F : Y → StrongDual ℝ Y` is **monotone** if `0 ≤ (F y₁ - F y₂) (y₁ - y₂)` for all `y₁, y₂`. -/
def IsMonotoneDualOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ y₁ y₂ : Y, 0 ≤ (F y₁ - F y₂) (y₁ - y₂)

/-- Definitional expansion of `IsMonotoneDualOp`. -/
theorem isMonotoneDualOp_def (F : Y → StrongDual ℝ Y) :
    IsMonotoneDualOp F = ∀ y₁ y₂ : Y, 0 ≤ (F y₁ - F y₂) (y₁ - y₂) := by rfl

@[grind =]
theorem isMonotoneDualOp_iff {F : Y → StrongDual ℝ Y} :
    IsMonotoneDualOp F ↔ ∀ y₁ y₂ : Y, 0 ≤ (F y₁ - F y₂) (y₁ - y₂) := by rfl

/-- `F : Y → StrongDual ℝ Y` is **strictly monotone** if `0 < (F y₁ - F y₂) (y₁ - y₂)` for
`y₁ ≠ y₂`. -/
def IsStrictlyMonotoneDualOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ y₁ y₂ : Y, y₁ ≠ y₂ → 0 < (F y₁ - F y₂) (y₁ - y₂)

/-- Definitional expansion of `IsStrictlyMonotoneDualOp`. -/
theorem isStrictlyMonotoneDualOp_def (F : Y → StrongDual ℝ Y) :
    IsStrictlyMonotoneDualOp F = ∀ y₁ y₂ : Y, y₁ ≠ y₂ → 0 < (F y₁ - F y₂) (y₁ - y₂) := by rfl

@[grind =]
theorem isStrictlyMonotoneDualOp_iff {F : Y → StrongDual ℝ Y} :
    IsStrictlyMonotoneDualOp F ↔ ∀ y₁ y₂ : Y, y₁ ≠ y₂ → 0 < (F y₁ - F y₂) (y₁ - y₂) := by rfl

/-- Every strictly monotone dual-valued operator is monotone. -/
theorem IsStrictlyMonotoneDualOp.isMonotoneDualOp {F : Y → StrongDual ℝ Y}
    (hF : IsStrictlyMonotoneDualOp F) : IsMonotoneDualOp F := fun y₁ y₂ ↦ by
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · simp
  · exact (hF y₁ y₂ hne).le

/-- `F : Y → StrongDual ℝ Y` is **maximal monotone** if it is monotone and admits no proper
monotone graph extension. -/
def IsMaximalMonotoneDualOp (F : Y → StrongDual ℝ Y) : Prop :=
  IsMonotoneDualOp F ∧
    ∀ (y : Y) (y_star : StrongDual ℝ Y), (∀ v : Y, 0 ≤ (y_star - F v) (y - v)) → y_star = F y

/-- Definitional expansion of `IsMaximalMonotoneDualOp`. -/
theorem isMaximalMonotoneDualOp_def (F : Y → StrongDual ℝ Y) :
    IsMaximalMonotoneDualOp F = (IsMonotoneDualOp F ∧
      ∀ (y : Y) (y_star : StrongDual ℝ Y), (∀ v : Y, 0 ≤ (y_star - F v) (y - v)) → y_star = F y) :=
  by rfl

@[grind =]
theorem isMaximalMonotoneDualOp_iff {F : Y → StrongDual ℝ Y} :
    IsMaximalMonotoneDualOp F ↔ IsMonotoneDualOp F ∧
      ∀ (y : Y) (y_star : StrongDual ℝ Y), (∀ v : Y, 0 ≤ (y_star - F v) (y - v)) → y_star = F y :=
  by rfl

/-- `F : Y → StrongDual ℝ Y` is **of type $(S)_+$** if `y_n ⇀ y₀` weakly and
`limsup ⟨F y_n, y_n - y₀⟩ ≤ 0` imply strong convergence `y_n → y₀`. -/
def IsTypeSPlusOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ (y : ℕ → Y) (y₀ : Y),
    Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
    Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
    Tendsto y atTop (𝓝 y₀)

/-- Definitional expansion of `IsTypeSPlusOp`. -/
theorem isTypeSPlusOp_def (F : Y → StrongDual ℝ Y) :
    IsTypeSPlusOp F = ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
      Tendsto y atTop (𝓝 y₀) := by rfl

@[grind =]
theorem isTypeSPlusOp_iff {F : Y → StrongDual ℝ Y} :
    IsTypeSPlusOp F ↔ ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
      Tendsto y atTop (𝓝 y₀) := by rfl

/-- Neighborhood `∀ᶠ` characterization of `IsTypeSPlusOp`. -/
theorem isTypeSPlusOp_iff_eventually {F : Y → StrongDual ℝ Y} :
    IsTypeSPlusOp F ↔ ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F (y n) (y n - y₀) < ε) →
      Tendsto y atTop (𝓝 y₀) := by
  simp_rw [isTypeSPlusOp_iff, limsup_coe_nonpos_iff]

/-- `F : Y → StrongDual ℝ Y` is **pseudomonotone** if `F` is bounded and `y_n ⇀ y₀` weakly with
`limsup ⟨F y_n, y_n - y₀⟩ ≤ 0` entails `⟨F y₀, y₀ - v⟩ ≤ liminf ⟨F y_n, y_n - v⟩` for all `v`. -/
def IsPseudomonotoneOp (F : Y → StrongDual ℝ Y) : Prop :=
  IsBoundedDualOp F ∧
    ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : Y, ((F y₀ (y₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((F (y n) (y n - v) : ℝ) : EReal)) atTop

/-- Definitional expansion of `IsPseudomonotoneOp`. -/
theorem isPseudomonotoneOp_def (F : Y → StrongDual ℝ Y) :
    IsPseudomonotoneOp F = (IsBoundedDualOp F ∧ ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : Y, ((F y₀ (y₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((F (y n) (y n - v) : ℝ) : EReal)) atTop) := by rfl

@[grind =]
theorem isPseudomonotoneOp_iff {F : Y → StrongDual ℝ Y} :
    IsPseudomonotoneOp F ↔ IsBoundedDualOp F ∧ ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
      ∀ v : Y, ((F y₀ (y₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((F (y n) (y n - v) : ℝ) : EReal)) atTop := by rfl

/-- Neighborhood `∀ᶠ` characterization of `IsPseudomonotoneOp`. -/
theorem isPseudomonotoneOp_iff_eventually {F : Y → StrongDual ℝ Y} :
    IsPseudomonotoneOp F ↔ IsBoundedDualOp F ∧ ∀ (y : ℕ → Y) (y₀ : Y),
      Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, F (y n) (y n - y₀) < ε) →
      ∀ (v : Y) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, F y₀ (y₀ - v) - ε < F (y n) (y n - v) := by
  simp_rw [isPseudomonotoneOp_iff, limsup_coe_nonpos_iff, coe_le_liminf_coe_iff]

/-- `F : Y → StrongDual ℝ Y` is **coercive** if `⟨F y, y⟩ / ‖y‖ → +∞` along `cobounded Y`. -/
def IsCoerciveDualOp (F : Y → StrongDual ℝ Y) : Prop :=
  Tendsto (fun y : Y ↦ ((F y y / ‖y‖ : ℝ) : EReal)) (Bornology.cobounded Y) (𝓝 ⊤)

/-- Definitional expansion of `IsCoerciveDualOp`. -/
theorem isCoerciveDualOp_def (F : Y → StrongDual ℝ Y) :
    IsCoerciveDualOp F =
      Tendsto (fun y : Y ↦ ((F y y / ‖y‖ : ℝ) : EReal)) (Bornology.cobounded Y) (𝓝 ⊤) := by rfl

/-- Explicit growth-radius characterization of `IsCoerciveDualOp` avoiding division by zero. -/
theorem isCoerciveDualOp_iff {F : Y → StrongDual ℝ Y} :
    IsCoerciveDualOp F ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ y : Y, R ≤ ‖y‖ → M * ‖y‖ ≤ F y y := by
  rw [isCoerciveDualOp_def, EReal.tendsto_coe_nhds_top_iff, Filter.tendsto_atTop]
  constructor
  · intro h M
    obtain ⟨C, -, hC⟩ := (Filter.hasBasis_cobounded_norm (E := Y)).eventually_iff.mp (h M)
    refine ⟨max 1 C, by positivity, fun y hy ↦ ?_⟩
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy
    exact (le_div_iff₀ hy_pos).mp (hC ((le_max_right 1 C).trans hy))
  · intro h M
    obtain ⟨R, hRpos, hR⟩ := h M
    refine (Filter.hasBasis_cobounded_norm (E := Y)).eventually_iff.mpr ⟨R, trivial, fun y hy ↦ ?_⟩
    exact (le_div_iff₀ (hRpos.trans_le hy)).mpr (hR y hy)

/-- `F : Y → StrongDual ℝ Y` is **hemicontinuous** if `t ↦ F (u + t • v) w` is continuous on `ℝ`
for all `u, v, w : Y`. -/
def IsHemicontinuousOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ u v w : Y, Continuous fun t : ℝ ↦ F (u + t • v) w

/-- Definitional expansion of `IsHemicontinuousOp`. -/
theorem isHemicontinuousOp_def (F : Y → StrongDual ℝ Y) :
    IsHemicontinuousOp F = ∀ u v w : Y, Continuous fun t : ℝ ↦ F (u + t • v) w := by rfl

@[grind =]
theorem isHemicontinuousOp_iff {F : Y → StrongDual ℝ Y} :
    IsHemicontinuousOp F ↔ ∀ u v w : Y, Continuous fun t : ℝ ↦ F (u + t • v) w := by rfl

/-- `F : Y → StrongDual ℝ Y` is **demicontinuous** if `y_n → y₀` strongly implies
`F (y n) v → F y₀ v` for every `v : Y`. -/
def IsDemicontinuousOp (F : Y → StrongDual ℝ Y) : Prop :=
  ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
    ∀ v : Y, Tendsto (fun n ↦ F (y n) v) atTop (𝓝 (F y₀ v))

/-- Definitional expansion of `IsDemicontinuousOp`. -/
theorem isDemicontinuousOp_def (F : Y → StrongDual ℝ Y) :
    IsDemicontinuousOp F = ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
      ∀ v : Y, Tendsto (fun n ↦ F (y n) v) atTop (𝓝 (F y₀ v)) := by rfl

@[grind =]
theorem isDemicontinuousOp_iff {F : Y → StrongDual ℝ Y} :
    IsDemicontinuousOp F ↔ ∀ (y : ℕ → Y) (y₀ : Y), Tendsto y atTop (𝓝 y₀) →
      ∀ v : Y, Tendsto (fun n ↦ F (y n) v) atTop (𝓝 (F y₀ v)) := by rfl

/-- Every norm-to-norm continuous operator `F : Y → StrongDual ℝ Y` is hemicontinuous. -/
theorem isHemicontinuousOp_of_continuous {F : Y → StrongDual ℝ Y} (hF : Continuous F) :
    IsHemicontinuousOp F :=
  fun _ _ _ ↦ (hF.comp (by fun_prop)).clm_apply continuous_const

/-- Every norm-to-norm continuous operator `F : Y → StrongDual ℝ Y` is demicontinuous. -/
theorem isDemicontinuousOp_of_continuous {F : Y → StrongDual ℝ Y} (hF : Continuous F) :
    IsDemicontinuousOp F := fun _ y₀ hy v ↦
  (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp hF).tendsto y₀).comp hy

@[simp]
theorem isBoundedDualOp_zero : IsBoundedDualOp (0 : Y → StrongDual ℝ Y) :=
  isBoundedDualOp_iff_forall_norm_le.mpr fun _ _ ↦ ⟨0, le_rfl, fun _ _ ↦ by simp⟩

@[simp]
theorem isMonotoneDualOp_zero : IsMonotoneDualOp (0 : Y → StrongDual ℝ Y) := fun _ _ ↦ by simp

@[simp]
theorem isHemicontinuousOp_zero : IsHemicontinuousOp (0 : Y → StrongDual ℝ Y) :=
  fun _ _ _ ↦ by simp [continuous_const]

@[simp]
theorem isDemicontinuousOp_zero : IsDemicontinuousOp (0 : Y → StrongDual ℝ Y) :=
  fun _ _ _ _ ↦ by simp

end Definitions

/-! ### Inline characterizations, Minty maximal monotonicity, and `(S)_+` pseudomonotonicity -/

section Characterizations

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Weak convergence `toWeakSpace ℝ Y (y n) → toWeakSpace ℝ Y y₀` implies convergence of scalar
pairings `φ (y n) → φ y₀` for every `φ : StrongDual ℝ Y`. -/
theorem tendsto_apply_of_tendsto_toWeakSpace {y : ℕ → Y} {y₀ : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)))
    (φ : StrongDual ℝ Y) : Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ y₀)) :=
  ((WeakBilin.eval_continuous (topDualPairing ℝ Y).flip φ).tendsto
    (toWeakSpace ℝ Y y₀)).comp hweak

/-- Weak convergence `toWeakSpace ℝ Y (y n) → toWeakSpace ℝ Y y₀` implies
`φ (y n - v) → φ (y₀ - v)` for every `v : Y` and `φ : StrongDual ℝ Y`. -/
theorem tendsto_apply_sub_of_tendsto_toWeakSpace {y : ℕ → Y} {y₀ : Y} (v : Y)
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)))
    (φ : StrongDual ℝ Y) : Tendsto (fun n ↦ φ (y n - v)) atTop (𝓝 (φ (y₀ - v))) := by
  simpa only [map_sub] using (tendsto_apply_of_tendsto_toWeakSpace hweak φ).sub_const (φ v)

private lemma exists_norm_apply_le_of_bounded_of_weak {F : Y → StrongDual ℝ Y}
    (hbdd : IsBoundedDualOp F) {y : ℕ → Y} {y₀ : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖F (y n)‖ ≤ M := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hbdd (range y) hweak.isBounded_range_of_toWeakSpace)
  exact ⟨max C 0, le_max_right C 0, fun n ↦
    (hC (F (y n)) ⟨y n, mem_range_self n, rfl⟩).trans (le_max_left C 0)⟩

private lemma tendsto_diag_zero_of_bounded_of_tendsto {F : Y → StrongDual ℝ Y}
    (hbdd : IsBoundedDualOp F) {y : ℕ → Y} {y₀ : Y} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ F (y n) (y n - y₀)) atTop (𝓝 0) := by
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) :=
    ((toWeakSpaceCLM ℝ Y).continuous.tendsto y₀).comp hy
  obtain ⟨M, -, hM⟩ := exists_norm_apply_le_of_bounded_of_weak hbdd hweak
  have hnorm : Tendsto (fun n ↦ M * ‖y n - y₀‖) atTop (𝓝 0) := by
    simpa using ((tendsto_sub_nhds_zero_iff.mpr hy).norm).const_mul M
  refine squeeze_zero_norm (fun n ↦ ?_) hnorm
  calc ‖F (y n) (y n - y₀)‖ ≤ ‖F (y n)‖ * ‖y n - y₀‖ := (F (y n)).le_opNorm _
    _ ≤ M * ‖y n - y₀‖ := mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _)

/-- `F` is pseudomonotone iff `F` is bounded and `y_n ⇀ y₀` with `limsup ⟨F y_n, y_n - y₀⟩ ≤ 0`
implies both `⟨F y_n, y_n - y₀⟩ → 0` and `F y_n z → F y₀ z` for every `z : Y`. -/
theorem isPseudomonotoneOp_iff_tendsto_and_eval {F : Y → StrongDual ℝ Y} :
    IsPseudomonotoneOp F ↔
      IsBoundedDualOp F ∧
        ∀ (y : ℕ → Y) (y₀ : Y),
          Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
          Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
          Tendsto (fun n ↦ F (y n) (y n - y₀)) atTop (𝓝 0) ∧
            ∀ z : Y, Tendsto (fun n ↦ F (y n) z) atTop (𝓝 (F y₀ z)) := by
  constructor
  · rintro ⟨hbdd, hF⟩
    refine ⟨hbdd, fun y y₀ hweak hlimsup ↦ ?_⟩
    have hinf₀ : (0 : EReal) ≤
        Filter.liminf (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop := by
      simpa using hF y y₀ hweak hlimsup y₀
    have hdiag := tendsto_of_limsup_coe_le_of_le_liminf_coe hlimsup hinf₀
    refine ⟨hdiag, fun z ↦ ?_⟩
    have hlower (w : Y) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, F y₀ w - ε < F (y n) w := by
      have hw := coe_le_liminf_coe_iff.mp (hF y y₀ hweak hlimsup (y₀ - w)) (ε / 2) (half_pos hε)
      have hd := (Metric.tendsto_nhds.mp hdiag) (ε / 2) (half_pos hε)
      filter_upwards [hw, hd] with n hn₁ hn₂
      have heq₂ : F (y n) (y n - (y₀ - w)) = F (y n) (y n - y₀) + F (y n) w := by
        rw [← sub_add, map_add]
      rw [sub_sub_cancel y₀ w, heq₂] at hn₁
      rw [Real.dist_eq, sub_zero, abs_lt] at hn₂
      linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hlower z ε hε, hlower (-z) ε hε] with n hpos hneg
    simp only [map_neg] at hneg
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hbdd, hF⟩
    refine ⟨hbdd, fun y y₀ hweak hlimsup v ↦ ?_⟩
    obtain ⟨hdiag, heval⟩ := hF y y₀ hweak hlimsup
    have hlim : Tendsto (fun n ↦ F (y n) (y n - v)) atTop (𝓝 (F y₀ (y₀ - v))) := by
      simpa only [zero_add, ← map_add, sub_add_sub_cancel] using hdiag.add (heval (y₀ - v))
    exact coe_le_liminf_coe_of_tendsto hlim

/-- On a reflexive normed space `Y`, weak convergence of a sequence in `StrongDual ℝ Y` is
equivalent to pointwise convergence at every vector `z : Y`. -/
theorem tendsto_toWeakSpace_strongDual_iff_forall_eval
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {g : ℕ → StrongDual ℝ Y} {g₀ : StrongDual ℝ Y} :
    Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) ↔
      ∀ z : Y, Tendsto (fun n ↦ g n z) atTop (𝓝 (g₀ z)) := by
  have hinj : Function.Injective (topDualPairing ℝ (StrongDual ℝ Y)).flip := by
    intro φ₁ φ₂ h
    by_contra hne
    obtain ⟨Φ, hΦ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
    exact hΦ congr($h Φ)
  have hbilin := WeakBilin.tendsto_iff_forall_eval_tendsto
    (B := (topDualPairing ℝ (StrongDual ℝ Y)).flip)
    (f := fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n))
    (x := toWeakSpace ℝ (StrongDual ℝ Y) g₀) (l := atTop) hinj
  refine hbilin.trans ⟨fun h z ↦ h (NormedSpace.inclusionInDoubleDual ℝ Y z), fun h Φ ↦ ?_⟩
  obtain ⟨z, rfl⟩ := hY Φ
  exact h z

/-- On a reflexive normed space `Y`, `F` is pseudomonotone iff `F` is bounded and `y_n ⇀ y₀` with
`limsup ⟨F y_n, y_n - y₀⟩ ≤ 0` implies `⟨F y_n, y_n - y₀⟩ → 0` and `F y_n ⇀ F y₀` weakly in `Y*`. -/
theorem isPseudomonotoneOp_iff_tendsto_and_toWeakSpace
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {F : Y → StrongDual ℝ Y} :
    IsPseudomonotoneOp F ↔
      IsBoundedDualOp F ∧
        ∀ (y : ℕ → Y) (y₀ : Y),
          Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)) →
          Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 →
          Tendsto (fun n ↦ F (y n) (y n - y₀)) atTop (𝓝 0) ∧
            Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (F (y n))) atTop
              (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) (F y₀))) := by
  rw [isPseudomonotoneOp_iff_tendsto_and_eval]
  simp_rw [tendsto_toWeakSpace_strongDual_iff_forall_eval hY]

/-- Every pseudomonotone operator `F : Y → StrongDual ℝ Y` is demicontinuous. -/
theorem IsPseudomonotoneOp.isDemicontinuousOp {F : Y → StrongDual ℝ Y}
    (hF : IsPseudomonotoneOp F) : IsDemicontinuousOp F := by
  obtain ⟨hbdd, hchar⟩ := isPseudomonotoneOp_iff_tendsto_and_eval.mp hF
  intro y y₀ hy v
  have hweak := ((toWeakSpaceCLM ℝ Y).continuous.tendsto y₀).comp hy
  exact (hchar y y₀ hweak
    (limsup_coe_le_of_tendsto (tendsto_diag_zero_of_bounded_of_tendsto hbdd hy))).2 v

/-- **Minty's theorem**: every monotone hemicontinuous operator `F : Y → StrongDual ℝ Y` is
maximal monotone. -/
theorem isMaximalMonotoneDualOp_of_monotone_hemicontinuous {F : Y → StrongDual ℝ Y}
    (hmono : IsMonotoneDualOp F) (hhemi : IsHemicontinuousOp F) :
    IsMaximalMonotoneDualOp F := by
  refine ⟨hmono, fun y y_star h ↦ ?_⟩
  have hnonneg (w : Y) : 0 ≤ (y_star - F y) w := by
    let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have ht_pos (k : ℕ) : 0 < tSeq k := by dsimp [tSeq]; positivity
    have hstep (k : ℕ) : 0 ≤ (y_star - F (y + tSeq k • (-w))) w := by
      have hv := h (y + tSeq k • (-w))
      have hsub : y - (y + tSeq k • (-w)) = tSeq k • w := by
        rw [smul_neg, sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg]
      rw [hsub, map_smul, smul_eq_mul] at hv
      exact nonneg_of_mul_nonneg_right hv (ht_pos k)
    have hf : Continuous fun t : ℝ ↦ y_star w - F (y + t • (-w)) w :=
      continuous_const.sub (hhemi y (-w) w)
    have hcont : Tendsto (fun k ↦ (y_star - F (y + tSeq k • (-w))) w) atTop
        (𝓝 ((y_star - F y) w)) := by
      simpa [Function.comp_def, tSeq] using
        (hf.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    exact ge_of_tendsto hcont (Eventually.of_forall hstep)
  ext w
  have h1 := hnonneg w; have h2 := hnonneg (-w)
  simp only [sub_apply, map_neg] at h1 h2; linarith

/-- Every bounded, demicontinuous operator of type $(S)_+$ is pseudomonotone. -/
theorem isPseudomonotoneOp_of_bounded_demicontinuous_typeSPlus {F : Y → StrongDual ℝ Y}
    (hbdd : IsBoundedDualOp F) (hdemi : IsDemicontinuousOp F) (hsplus : IsTypeSPlusOp F) :
    IsPseudomonotoneOp F := by
  refine isPseudomonotoneOp_iff_tendsto_and_eval.mpr ⟨hbdd, fun y y₀ hweak hlimsup ↦ ?_⟩
  have hy := hsplus y y₀ hweak hlimsup
  exact ⟨tendsto_diag_zero_of_bounded_of_tendsto hbdd hy, hdemi y y₀ hy⟩

end Characterizations

/-! ### Monotone hemicontinuous operators and sum closure -/

section MonotoneHemicontinuousAndSum

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every bounded, hemicontinuous, monotone operator `F : Y → StrongDual ℝ Y` is pseudomonotone. -/
theorem isPseudomonotoneOp_of_bounded_hemicontinuous_monotone {F : Y → StrongDual ℝ Y}
    (hbdd : IsBoundedDualOp F) (hhemi : IsHemicontinuousOp F) (hmono : IsMonotoneDualOp F) :
    IsPseudomonotoneOp F := by
  refine ⟨hbdd, fun y y₀ hweak hlimsup v ↦ ?_⟩
  have hinf₀ : (0 : EReal) ≤
      Filter.liminf (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop := by
    have hlow : Tendsto (fun n ↦ F y₀ (y n - y₀)) atTop (𝓝 0) := by
      simpa using tendsto_apply_sub_of_tendsto_toWeakSpace y₀ hweak (F y₀)
    change ((0 : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop
    rw [coe_le_liminf_coe_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hlow) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn
    have hm := hmono (y n) y₀
    simp only [sub_apply] at hm
    linarith
  have hdiag := tendsto_of_limsup_coe_le_of_le_liminf_coe hlimsup hinf₀
  have hline (t : ℝ) (ht₀ : 0 < t) :
      ((F (y₀ + t • (v - y₀)) (y₀ - v) : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((F (y n) (y n - v) : ℝ) : EReal)) atTop := by
    set wt : Y := y₀ + t • (v - y₀)
    have hwt_lim : Tendsto (fun n ↦ (1 / t) * (F wt (y n - wt) -
        (1 - t) * F (y n) (y n - y₀))) atTop (𝓝 (F wt (y₀ - v))) := by
      have h1 := tendsto_apply_sub_of_tendsto_toWeakSpace wt hweak (F wt)
      have hsub : y₀ - wt = t • (y₀ - v) := by
        simp only [wt, sub_add_eq_sub_sub, sub_self, zero_sub, ← smul_neg, neg_sub]
      have hval : (1 / t) * (F wt (y₀ - wt) - (1 - t) * 0) = F wt (y₀ - v) := by
        rw [hsub, map_smul, smul_eq_mul, mul_zero, sub_zero]
        field_simp [ht₀.ne']
      exact hval ▸ (h1.sub (hdiag.const_mul (1 - t))).const_mul (1 / t)
    refine (coe_le_liminf_coe_of_tendsto hwt_lim).trans (Filter.liminf_le_liminf ?_)
    refine Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr ?_
    have hm := hmono (y n) wt
    have hsplit : y n - wt = (1 - t) • (y n - y₀) + t • (y n - v) := by simp only [wt]; module
    simp only [sub_apply] at hm
    have hexp : F (y n) (y n - wt) = (1 - t) * F (y n) (y n - y₀) + t * F (y n) (y n - v) := by
      rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ ht₀]
    linarith
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht₀ (k : ℕ) : 0 < tSeq k := by dsimp [tSeq]; positivity
  have hcont : Tendsto (fun k ↦ ((F (y₀ + tSeq k • (v - y₀)) (y₀ - v) : ℝ) : EReal)) atTop
      (𝓝 ((F y₀ (y₀ - v) : ℝ) : EReal)) := by
    rw [EReal.tendsto_coe]
    simpa [Function.comp_def, tSeq] using
      ((hhemi y₀ (v - y₀) (y₀ - v)).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto' hcont fun k ↦ hline (tSeq k) (ht₀ k)

/-- Every nonnegative continuous linear operator `L : Y →L[ℝ] StrongDual ℝ Y` is pseudomonotone. -/
theorem isPseudomonotoneOp_of_nonneg_continuousLinearMap (L : Y →L[ℝ] StrongDual ℝ Y)
    (hL : ∀ y : Y, 0 ≤ L y y) : IsPseudomonotoneOp L := by
  refine isPseudomonotoneOp_of_bounded_hemicontinuous_monotone
    (fun _ hs ↦ L.lipschitzWith.isBounded_image hs) (isHemicontinuousOp_of_continuous L.continuous)
    fun y₁ y₂ ↦ ?_
  have heq : (L y₁ - L y₂) (y₁ - y₂) = L (y₁ - y₂) (y₁ - y₂) := by rw [← map_sub]
  exact heq ▸ hL (y₁ - y₂)

/-- The sum of two bounded dual-valued operators is bounded. -/
theorem IsBoundedDualOp.add {F G : Y → StrongDual ℝ Y}
    (hF : IsBoundedDualOp F) (hG : IsBoundedDualOp G) : IsBoundedDualOp (F + G) := by
  rw [isBoundedDualOp_iff_forall_norm_le] at hF hG ⊢
  intro R hR
  obtain ⟨M₁, hM₁₀, hM₁⟩ := hF R hR
  obtain ⟨M₂, hM₂₀, hM₂⟩ := hG R hR
  exact ⟨M₁ + M₂, add_nonneg hM₁₀ hM₂₀, fun y hy ↦
    (norm_add_le (F y) (G y)).trans (add_le_add (hM₁ y hy) (hM₂ y hy))⟩

private lemma limsup_nonpos_left_of_add_of_pseudomonotone {F G : Y → StrongDual ℝ Y}
    (hG : IsPseudomonotoneOp G) {y : ℕ → Y} {y₀ : Y}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ Y (y n)) atTop (𝓝 (toWeakSpace ℝ Y y₀)))
    (hlimsup : Filter.limsup (fun n ↦ (((F + G) (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0) :
    Filter.limsup (fun n ↦ ((F (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 := by
  by_contra hnot
  rw [limsup_coe_nonpos_iff] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  obtain ⟨σ, hσ, hσ_ge⟩ := Filter.extraction_of_frequently_atTop hfreq
  have hweak_sub := hweak.comp hσ.tendsto_atTop
  have hG_limsup : Filter.limsup
      (fun k ↦ ((G (y (σ k)) (y (σ k) - y₀) : ℝ) : EReal)) atTop ≤ 0 := by
    rw [limsup_coe_nonpos_iff]
    intro ε hε
    have hsum' : ∀ᶠ k in atTop, (F + G) (y (σ k)) (y (σ k) - y₀) < ε :=
      hσ.tendsto_atTop.eventually (limsup_coe_nonpos_iff.mp hlimsup ε hε)
    filter_upwards [hsum'] with k hk
    simp only [Pi.add_apply, add_apply] at hk
    linarith [hσ_ge k]
  have hG_zero : Tendsto (fun k ↦ G (y (σ k)) (y (σ k) - y₀)) atTop (𝓝 0) :=
    ((isPseudomonotoneOp_iff_tendsto_and_eval.mp hG).2 (y ∘ σ) y₀ hweak_sub hG_limsup).1
  have hG_small := (Metric.tendsto_nhds.mp hG_zero) (δ / 2) (half_pos hδ)
  have hFG_small : ∀ᶠ k in atTop, (F + G) (y (σ k)) (y (σ k) - y₀) < δ / 2 :=
    hσ.tendsto_atTop.eventually (limsup_coe_nonpos_iff.mp hlimsup (δ / 2) (half_pos hδ))
  obtain ⟨k, hk₁, hk₂⟩ := (hG_small.and hFG_small).exists
  rw [Real.dist_eq, sub_zero, abs_lt] at hk₁
  simp only [Pi.add_apply, add_apply] at hk₂
  linarith [hσ_ge k]

/-- The sum of two pseudomonotone operators on a real normed space is pseudomonotone. -/
theorem IsPseudomonotoneOp.add {F G : Y → StrongDual ℝ Y}
    (hF : IsPseudomonotoneOp F) (hG : IsPseudomonotoneOp G) : IsPseudomonotoneOp (F + G) := by
  refine isPseudomonotoneOp_iff_tendsto_and_eval.mpr ⟨hF.1.add hG.1, fun y y₀ hweak hlimsup ↦ ?_⟩
  have hF_sup := limsup_nonpos_left_of_add_of_pseudomonotone hG hweak hlimsup
  have hlimsup_comm :
      Filter.limsup (fun n ↦ (((G + F) (y n) (y n - y₀) : ℝ) : EReal)) atTop ≤ 0 := by
    rwa [add_comm G F]
  have hG_sup := limsup_nonpos_left_of_add_of_pseudomonotone hF hweak hlimsup_comm
  obtain ⟨hF₀, hFz⟩ := (isPseudomonotoneOp_iff_tendsto_and_eval.mp hF).2 y y₀ hweak hF_sup
  obtain ⟨hG₀, hGz⟩ := (isPseudomonotoneOp_iff_tendsto_and_eval.mp hG).2 y y₀ hweak hG_sup
  refine ⟨?_, fun z ↦ ?_⟩
  · simpa [Pi.add_apply, add_apply] using hF₀.add hG₀
  · simpa [Pi.add_apply, add_apply] using (hFz z).add (hGz z)

/-- Combined statement of pseudomonotonicity of bounded hemicontinuous monotone operators and
additive closure of pseudomonotone operators on a real normed space. -/
theorem isPseudomonotoneOp_monotone_and_add (F G : Y → StrongDual ℝ Y) :
    (IsBoundedDualOp F → IsHemicontinuousOp F → IsMonotoneDualOp F → IsPseudomonotoneOp F) ∧
      (IsPseudomonotoneOp F → IsPseudomonotoneOp G → IsPseudomonotoneOp (F + G)) :=
  ⟨isPseudomonotoneOp_of_bounded_hemicontinuous_monotone, IsPseudomonotoneOp.add⟩

end MonotoneHemicontinuousAndSum

/-! ### Brézis–Browder surjectivity on reflexive normed spaces -/

section Surjectivity

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma exists_galerkin_zero_on_submodule {F : Y → StrongDual ℝ Y}
    (hdemi : IsDemicontinuousOp F) {f : StrongDual ℝ Y} {R : ℝ}
    (hcoerc : ∀ y : Y, R ≤ ‖y‖ → 0 < (F y - f) y)
    (W : Submodule ℝ Y) [FiniteDimensional ℝ W] :
    ∃ u ∈ W, u ∈ closedBall (0 : Y) R ∧ ∀ w ∈ W, (F u - f) w = 0 := by
  let d := Module.finrank ℝ W
  let e : W ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclidean
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun i : Fin d ↦
      (F (e.symm x : Y) - f) (e.symm (EuclideanSpace.single i 1) : Y)
  have hΦ_inner (x z : EuclideanSpace ℝ (Fin d)) :
      ⟪Φ x, z⟫_ℝ = (F (e.symm x : Y) - f) (e.symm z : Y) := by
    have hz_sum : z = ∑ i : Fin d, z.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hz_sum]
    simp only [Φ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_sum, map_smul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_eq_mul]
  have hΦ_cont : Continuous Φ := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    refine SeqContinuous.continuous fun xSeq x₀ hx ↦ ?_
    have hxY : Tendsto (fun n ↦ (e.symm (xSeq n) : Y)) atTop (𝓝 (e.symm x₀ : Y)) :=
      ((W.subtypeL.comp e.symm.toContinuousLinearMap).continuous.tendsto x₀).comp hx
    simpa [Function.comp_def, sub_apply] using
      (hdemi _ _ hxY (e.symm (EuclideanSpace.single i 1) : Y)).sub_const _
  set RW : ℝ := max 1 (R * (‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1))
  have hRW_pos : 0 < RW := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexists_zero : ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) RW, Φ x = 0 := by
    by_contra! hno
    set C : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 RW
    let coeff : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -(RW / ‖Φ x‖)
    let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ coeff x • Φ x
    have hcoeff_cont : ContinuousOn coeff C := ContinuousOn.neg <|
      continuousOn_const.div hΦ_cont.norm.continuousOn fun x hx ↦ norm_ne_zero_iff.mpr (hno x hx)
    have hg_cont : ContinuousOn g C := hcoeff_cont.smul hΦ_cont.continuousOn
    have hg_norm {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) : ‖g x‖ = RW := by
      have hpos : 0 < ‖Φ x‖ := norm_pos_iff.mpr (hno x hx)
      simp only [g, coeff, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (div_pos hRW_pos hpos)]
      exact div_mul_cancel₀ RW hpos.ne'
    have hg_maps : MapsTo g C C := fun x hx ↦ by
      simp only [C, mem_closedBall, dist_zero_right, hg_norm hx, le_rfl]
    obtain ⟨⟨x₀, hx₀⟩, hfix⟩ := TauCeti.brouwerFixedPoint_closedBall (0 : EuclideanSpace ℝ (Fin d))
      hRW_pos.le ⟨hg_maps.restrict g C C, hg_cont.mapsToRestrict hg_maps⟩
    have hgx₀ : g x₀ = x₀ := congrArg Subtype.val hfix
    have hx₀_norm : ‖x₀‖ = RW := hgx₀ ▸ hg_norm hx₀
    have hy₀_ge : R ≤ ‖(e.symm x₀ : Y)‖ := by
      have h1 : R * (‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1) ≤ RW := le_max_right _ _
      have h2 : RW ≤ (‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1) * ‖(e.symm x₀ : W)‖ := by
        calc RW = ‖e (e.symm x₀)‖ := by simp [hx₀_norm]
          _ ≤ ‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ * ‖e.symm x₀‖ :=
              (e : W →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm _
          _ ≤ (‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1) * ‖e.symm x₀‖ := by
              nlinarith [norm_nonneg (e.symm x₀)]
      have he_pos : 0 < ‖(e : W →L[ℝ] EuclideanSpace ℝ (Fin d))‖ + 1 := by positivity
      rw [Submodule.norm_coe]
      nlinarith
    have hinner_pos : 0 < ⟪Φ x₀, x₀⟫_ℝ := hΦ_inner x₀ x₀ ▸ hcoerc (e.symm x₀ : Y) hy₀_ge
    have hpos : 0 < ‖Φ x₀‖ := norm_pos_iff.mpr (hno x₀ hx₀)
    have heq : ⟪Φ x₀, x₀⟫_ℝ = -(RW / ‖Φ x₀‖) * ‖Φ x₀‖ ^ 2 := by
      calc ⟪Φ x₀, x₀⟫_ℝ = ⟪Φ x₀, g x₀⟫_ℝ := by rw [hgx₀]
        _ = coeff x₀ * ⟪Φ x₀, Φ x₀⟫_ℝ := inner_smul_right _ _ _
        _ = -(RW / ‖Φ x₀‖) * ‖Φ x₀‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ RW / ‖Φ x₀‖ * ‖Φ x₀‖ ^ 2 := by positivity
    linarith
  obtain ⟨x, -, hx_zero⟩ := hexists_zero
  refine ⟨(e.symm x : Y), (e.symm x).2, ?_, fun w hw ↦ ?_⟩
  · have hzero_self : (F (e.symm x : Y) - f) (e.symm x : Y) = 0 := by
      rw [← hΦ_inner, hx_zero, inner_zero_left]
    simp only [mem_closedBall, dist_zero_right]
    by_contra! hlt
    exact (hcoerc _ hlt.le).ne' hzero_self
  · have hw_eq : (w : Y) = (e.symm (e ⟨w, hw⟩) : Y) := by simp
    rw [hw_eq, ← hΦ_inner, hx_zero, inner_zero_left]

/-- **Brézis–Browder surjectivity theorem**: on any reflexive real normed space `Y`, every
pseudomonotone coercive operator `F : Y → StrongDual ℝ Y` is surjective. -/
theorem surjective_of_isPseudomonotoneOp_of_isCoerciveDualOp
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y))
    {F : Y → StrongDual ℝ Y} (hF : IsPseudomonotoneOp F) (hcoerc : IsCoerciveDualOp F) :
    Function.Surjective F := by
  classical
  intro f
  obtain ⟨R, hRpos, hR⟩ := isCoerciveDualOp_iff.mp hcoerc (‖f‖ + 1)
  have hcoerc' (y : Y) (hy : R ≤ ‖y‖) : 0 < (F y - f) y := by
    have hy_pos : 0 < ‖y‖ := hRpos.trans_le hy
    have hfy : f y ≤ ‖f‖ * ‖y‖ := (le_abs_self (f y)).trans (f.le_opNorm y)
    have hFyy := hR y hy
    simp only [sub_apply]
    linarith
  let K : Finset Y → Set Y := fun s ↦
    {u ∈ closedBall (0 : Y) R | ∃ W : Submodule ℝ Y, FiniteDimensional ℝ W ∧
      (s : Set Y) ⊆ (W : Set Y) ∧ u ∈ W ∧ ∀ w ∈ W, (F u - f) w = 0}
  have hK_anti {s₁ s₂ : Finset Y} (hs : s₁ ⊆ s₂) : K s₂ ⊆ K s₁ := by
    rintro u ⟨huB, W, hWfin, hs₂W, huW, hWu⟩
    exact ⟨huB, W, hWfin, Subset.trans (Finset.coe_subset.mpr hs) hs₂W, huW, hWu⟩
  have hK_nonempty (s : Finset Y) : (K s).Nonempty := by
    let W : Submodule ℝ Y := Submodule.span ℝ (s : Set Y)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ s.finite_toSet
    obtain ⟨u, huW, huB, hWu⟩ := exists_galerkin_zero_on_submodule hF.isDemicontinuousOp hcoerc' W
    exact ⟨u, huB, W, inferInstance, Submodule.subset_span, huW, hWu⟩
  set Bw : Set (WeakSpace ℝ Y) := toWeakSpace ℝ Y '' closedBall (0 : Y) R
  have hBw_compact : IsCompact Bw := TauCeti.isCompact_toWeakSpace_closedBall hY 0 R
  let C : Finset Y → Set (WeakSpace ℝ Y) := fun s ↦ closure (toWeakSpace ℝ Y '' K s)
  have hC_inter : (Bw ∩ ⋂ s : Finset Y, C s).Nonempty := by
    refine hBw_compact.inter_iInter_nonempty C (fun _ ↦ isClosed_closure) fun ℱ ↦ ?_
    let s₀ : Finset Y := ℱ.biUnion id
    obtain ⟨u, hu⟩ := hK_nonempty s₀
    refine ⟨toWeakSpace ℝ Y u, mem_image_of_mem _ hu.1, mem_iInter₂.mpr fun s hs ↦ ?_⟩
    exact subset_closure
      (mem_image_of_mem _ (hK_anti (Finset.subset_biUnion_of_mem id hs) hu))
  obtain ⟨_, ⟨u_star, -, rfl⟩, hu_mem⟩ := hC_inter
  refine ⟨u_star, ?_⟩
  have hineq (v : Y) : F u_star (u_star - v) ≤ f (u_star - v) := by
    let s₀ : Finset Y := {u_star, v}
    have hz : toWeakSpace ℝ Y u_star ∈ closure (toWeakSpace ℝ Y '' K s₀) :=
      mem_iInter.mp hu_mem s₀
    have hφ := mem_closure_image
      (NormedSpace.inclusionInDoubleDualWeak ℝ Y).continuous.continuousAt hz
    obtain ⟨uSeq, huSeq, huniq⟩ := TauCeti.exists_seq_inclusionInDoubleDualWeak_eq_of_mem_closure hφ
    have hBw_seq : IsSeqCompact Bw := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hBw_compact
    obtain ⟨_, ⟨x, -, rfl⟩, σ, hσ, hlim⟩ := hBw_seq fun n ↦
      mem_image_of_mem (toWeakSpace ℝ Y) (huSeq n).1
    have hxu : x = u_star := (toWeakSpace ℝ Y).injective <|
      (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ Y).injective (huniq x σ hσ hlim)
    rw [hxu] at hlim
    set wSeq : ℕ → Y := fun n ↦ uSeq (σ n)
    have hlim' : Tendsto (fun n ↦ toWeakSpace ℝ Y (wSeq n)) atTop (𝓝 (toWeakSpace ℝ Y u_star)) :=
      hlim
    have hw_eq (z : Y) (hz₀ : z ∈ s₀) (n : ℕ) : F (wSeq n) (wSeq n - z) = f (wSeq n - z) := by
      obtain ⟨-, W, -, hs₀W, hwW, hWzero⟩ := huSeq (σ n)
      have h := hWzero (wSeq n - z) (W.sub_mem hwW (hs₀W hz₀))
      simp only [sub_apply, sub_eq_zero] at h
      exact h
    have hdiag_lim : Tendsto (fun n ↦ F (wSeq n) (wSeq n - u_star)) atTop (𝓝 0) := by
      simp_rw [hw_eq u_star (by simp [s₀])]
      simpa using tendsto_apply_sub_of_tendsto_toWeakSpace u_star hlim' f
    have hv_lim : Tendsto (fun n ↦ F (wSeq n) (wSeq n - v)) atTop (𝓝 (f (u_star - v))) := by
      simp_rw [hw_eq v (by simp [s₀])]
      exact tendsto_apply_sub_of_tendsto_toWeakSpace v hlim' f
    have hpseudo := hF.2 wSeq u_star hlim' (limsup_coe_le_of_tendsto hdiag_lim) v
    have hliminf_eq := (EReal.tendsto_coe.mpr hv_lim).liminf_eq
    exact EReal.coe_le_coe_iff.mp (hliminf_eq ▸ hpseudo)
  ext w
  have h1 : F u_star w ≤ f w := by simpa using hineq (u_star - w)
  have h2 : F u_star (-w) ≤ f (-w) := by simpa using hineq (u_star - (-w))
  simp only [map_neg] at h2
  linarith

end Surjectivity

end Papers.arxiv_2309_08458
